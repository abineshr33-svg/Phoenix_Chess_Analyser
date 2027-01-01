"""Phoenix's public Chess.com archive reader and persistent Coach queue planner.

Moves come from public completed-game archives. Stats signal publication delays. The API is not a live feed:
a game becomes available when Chess.com publishes it. No account-specific URLs,
opponents, or time-control filters are embedded here.
"""
from datetime import datetime, timezone, timedelta
from email.utils import parsedate_to_datetime
import hashlib
import json
import os
from pathlib import Path
import tempfile
import time
import re
import threading
from contextlib import contextmanager
from typing import NamedTuple

BASELINE_LIMIT = 100
SYNC_VERSION = 2
POLL_MS = 120_000
FOCUS_MIN_SECONDS = 30
_API = "https://api.chess.com/pub/player"
_HEADERS = {"User-Agent": "PhoenixChessAnalyzer/2.0 (personal completed-game analysis)"}
_LOCK = threading.Lock()
_CACHE = {}
_FLIGHTS = {}
_FLIGHT_LOCK = threading.Lock()
_RECENT_LOCK = threading.Lock()
_EXTRA_CHECKS = {}
_HISTORY_RETRIES = {}
_RECENT_LIMIT = 100
_RETRY_DELAYS = (1.0, 2.0, 4.0)  # up to four attempts per required request
_RATE_LIMIT_UNTIL = 0.0

_GAME_RE = re.compile(r"/game/(?:live/|daily/)?(\d+)(?:[/?#]|$)", re.I)
_UUID_VALUE = r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"
_UUID_RE = re.compile(r"/game/(?:live/|daily/)?(" + _UUID_VALUE + r")(?:[/?#]|$)", re.I)
_UUID_VALUE_RE = re.compile(_UUID_VALUE, re.I)
_HEADER_RE = re.compile(r'^\[([A-Za-z0-9_]+)\s+"((?:[^"\\]|\\.)*)"\]\s*$', re.M)
_MONTH_RE = re.compile(r"/games/(\d{4}/(?:0[1-9]|1[0-2]))/?$")


def game_headers(pgn):
    return dict(_HEADER_RE.findall(pgn or ""))


def game_uuid(row, headers=None):
    value = str(row.get("uuid") or row.get("chesscom_uuid") or "").strip()
    if _UUID_VALUE_RE.fullmatch(value):
        return value.lower()
    if headers is None:
        headers = game_headers(str(row.get("pgn") or ""))
    for value in (str(row.get("url") or ""), headers.get("Link", ""), headers.get("Site", "")):
        match = _UUID_RE.search(value)
        if match:
            return match.group(1).lower()
    key = str(row.get("game_key") or "")
    if key.startswith("chesscom-uuid:") and _UUID_VALUE_RE.fullmatch(key[14:]):
        return key[14:].lower()
    return ""


def _numeric_key(row, headers=None):
    saved = str(row.get("game_key") or "")
    if re.fullmatch(r"chesscom:\d+", saved):
        return saved
    match = _GAME_RE.search(str(row.get("url") or ""))
    if match:
        return "chesscom:" + match.group(1)
    h = game_headers(str(row.get("pgn") or "")) if headers is None else headers
    for value in (h.get("Link", ""), h.get("Site", "")):
        match = _GAME_RE.search(value)
        if match:
            return "chesscom:" + match.group(1)
    game_id = str(row.get("chesscom_game_id") or "")
    if game_id.isdigit():
        return "chesscom:" + game_id
    return ""


def game_key(row):
    numeric = _numeric_key(row)
    if numeric:
        return numeric
    uuid = game_uuid(row)
    if uuid:
        return "chesscom-uuid:" + uuid
    pgn = str(row.get("pgn") or "")
    return str(row.get("game_key") or "") or "pgn-sha256:" + hashlib.sha256(pgn.strip().encode("utf-8", "replace")).hexdigest()


class _Indexed(NamedTuple):
    row: dict
    key: str
    numeric: str
    uuid_key: str
    ended: int

    def aliases(self):
        return {self.key, self.uuid_key, self.numeric, str(self.row.get("game_key") or "")} - {""}


def _index_row(row):
    # Keep this index local to a single operation. Callers may mutate a row later.
    url = str(row.get("url") or "")
    raw_uuid = str(row.get("uuid") or row.get("chesscom_uuid") or "").strip()
    headers = {}
    if not (_GAME_RE.search(url) and _UUID_VALUE_RE.fullmatch(raw_uuid)):
        headers = game_headers(str(row.get("pgn") or ""))
    numeric = _numeric_key(row, headers)
    uuid = game_uuid(row, headers)
    uuid_key = "chesscom-uuid:" + uuid if uuid else ""
    key = numeric or uuid_key or str(row.get("game_key") or "")
    if not key:
        pgn = str(row.get("pgn") or "").strip()
        key = "pgn-sha256:" + hashlib.sha256(pgn.encode("utf-8", "replace")).hexdigest()
    return _Indexed(row, key, numeric, uuid_key, end_time(row))


def _aliases_for(indexed, previous=None):
    aliases = dict(previous or {})
    for entry in indexed:
        if entry.uuid_key and entry.numeric:
            aliases[entry.uuid_key] = entry.numeric
    return aliases


def _alias_map(rows, previous=None):
    return _aliases_for((_index_row(r) for r in rows if isinstance(r, dict)), previous)


def record_aliases(row):
    return _index_row(row).aliases()


def end_time(row):
    try:
        return max(0, int(row.get("end_time") or 0))
    except (ValueError, TypeError, OverflowError):
        return 0


def _candidates(rows):
    return [_index_row(r) for r in rows if isinstance(r, dict) and str(r.get("pgn") or "").strip()]


def _ordered(entries):
    # Resolve aliases only after seeing this entire batch. A tie keeps the first
    # record and a numeric JSON record takes precedence over an export-only PGN.
    aliases = _aliases_for(entries)
    unique = {}
    for entry in entries:
        key = aliases.get(entry.key, entry.key)
        prev = unique.get(key)
        if prev is None or (bool(entry.numeric), entry.ended) > (bool(prev.numeric), prev.ended):
            unique[key] = entry
    return sorted(unique.values(), key=lambda e: (e.ended, e.key), reverse=True)


def sort_games(rows):
    return [e.row for e in _ordered(_candidates(rows))]


def time_class(row):
    # The API's speed category is authoritative. Only derive it if missing.
    category = str(row.get("time_class") or "").strip().lower()
    if category and category != "unknown":
        return category
    control = str(row.get("time_control") or game_headers(str(row.get("pgn") or "")).get("TimeControl", ""))
    if "/" in control and ":" not in control:
        return "daily"
    m = re.fullmatch(r"(\d+)(?:\+(\d+))?", control)
    if m:
        estimated = int(m[1]) + 40 * int(m[2] or 0)
        return "bullet" if estimated < 180 else "blitz" if estimated < 600 else "rapid"
    return "unknown"


def metadata(row):
    return {**row, "time_class": time_class(row)}


class RateLimited(RuntimeError):
    pass


class ArchiveUnavailable(RuntimeError):
    """A temporary network, HTTP or malformed-payload failure, not an empty archive."""


def _check_interrupted(interrupted):
    if interrupted and interrupted():
        raise InterruptedError("Game download was cancelled.")


def _retry_wait(seconds, interrupted):
    # Sleep in short intervals in the worker, never in the GUI thread, and
    # never while holding the shared request lock.
    deadline = time.monotonic() + seconds
    while True:
        _check_interrupted(interrupted)
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return
        time.sleep(min(0.1, remaining))


def _retry_after(response, default):
    raw = response.headers.get("Retry-After")
    if raw:
        try:
            if str(raw).strip().isdigit():
                return max(1, int(raw))
            return max(1, (parsedate_to_datetime(raw) - datetime.now(timezone.utc)).total_seconds())
        except (ValueError, TypeError, OverflowError):
            pass
    return default


def _rate_limited_message():
    wait = max(1, int(_RATE_LIMIT_UNTIL - time.monotonic() + 0.999))
    return f"Chess.com is temporarily rate-limiting requests. Try refreshing in about {wait} seconds."


def _valid_json_payload(url, data):
    if not isinstance(data, dict):
        return False
    path = url.split("?", 1)[0].rstrip("/")
    if path.endswith("/archives"):
        return isinstance(data.get("archives"), list)
    if _MONTH_RE.search(path):
        return isinstance(data.get("games"), list)
    return True


class _Flight:
    """Only the current HTTP response is shared. Lists and plans remain private."""
    def __init__(self):
        self.done = threading.Event()
        self.waiters = 0
        self.value = None
        self.error = None


def _get(url, *, text=False, missing_ok=False, transport=None, fresh=False,
         remember=True, interrupted=None, attempts=None, snapshot=False):
    _check_interrupted(interrupted)
    # URLs are constructed internally from the normalized account and month.
    # Never share copied-history searches (remember=False) across profiles.
    if not remember:
        return _request(url, text=text, missing_ok=missing_ok, transport=transport,
                        fresh=fresh, remember=False, interrupted=interrupted, attempts=attempts)
    key = (url, text, missing_ok, fresh, attempts, id(transport), snapshot)
    with _FLIGHT_LOCK:
        flight = _FLIGHTS.get(key)
        owner = flight is None
        if owner:
            flight = _FLIGHTS[key] = _Flight()
        else:
            flight.waiters += 1
    if not owner:
        try:
            while not flight.done.wait(0.05):
                _check_interrupted(interrupted)
        finally:
            with _FLIGHT_LOCK:
                flight.waiters -= 1
    else:
        def abandoned():
            # Each worker polls only its own Qt interruption flag. Keep the
            # request alive while somebody else still needs its result.
            if not (interrupted and interrupted()):
                return False
            with _FLIGHT_LOCK:
                if flight.waiters:
                    return False
                if _FLIGHTS.get(key) is flight:
                    del _FLIGHTS[key]
                return True

        try:
            if not snapshot or _reserve_snapshot(url):
                flight.value = _request(url, text=text, missing_ok=missing_ok,
                                        transport=transport, fresh=fresh, remember=True,
                                        interrupted=abandoned, attempts=attempts)
        except BaseException as exc:
            flight.error = exc
        finally:
            with _FLIGHT_LOCK:
                if _FLIGHTS.get(key) is flight:
                    del _FLIGHTS[key]
                flight.done.set()
    _check_interrupted(interrupted)
    if flight.error is not None:
        raise flight.error
    return flight.value


@contextmanager
def _request_slot(interrupted):
    # A cancelled lookup for a different account need not wait through an
    # unrelated transport timeout. Keep requests to the provider serialized.
    while not _LOCK.acquire(timeout=0.05):
        _check_interrupted(interrupted)
    try:
        yield
    finally:
        _LOCK.release()


def _request(url, *, text=False, missing_ok=False, transport=None, fresh=False,
         remember=True, interrupted=None, attempts=None):
    """Serial HTTP requests with bounded retry on temporary failures.

    Never store malformed responses, retry permanent HTTP errors, treat a
    decoding error as zero games, or ignore a provider rate-limit cooldown.
    """
    global _RATE_LIMIT_UNTIL
    if transport is None:
        import requests
        transport = requests.get
    accept = "application/x-chess-pgn" if text else "application/json"
    if "?callback=" in url:
        accept = "application/javascript, application/json"
    key = (url, text)
    total = len(_RETRY_DELAYS) + 1 if attempts is None else max(1, min(attempts, len(_RETRY_DELAYS) + 1))
    reason = "temporary response error"
    for attempt in range(total):
        _check_interrupted(interrupted)
        if attempt:
            _retry_wait(_RETRY_DELAYS[attempt - 1], interrupted)
        with _request_slot(interrupted):
            _check_interrupted(interrupted)
            if time.monotonic() < _RATE_LIMIT_UNTIL:
                raise RateLimited(_rate_limited_message())
            cached = _CACHE.get(key)
            headers = dict(_HEADERS, Accept=accept)
            # Retry with revalidation, not a conditional validator from a
            # failed response. Do not add cache-busting URL query parameters.
            if fresh or attempt:
                headers["Cache-Control"] = "no-cache"
            elif cached:
                if cached[0]:
                    headers["If-None-Match"] = cached[0]
                if cached[1]:
                    headers["If-Modified-Since"] = cached[1]
            try:
                response = transport(url, headers=headers, timeout=(8, 20))
            except InterruptedError:
                raise
            except OSError:
                # requests connection/time-out errors inherit OSError.
                reason = "connection interrupted or timed out"
                continue
            status = response.status_code
            # Even if the last view closes during this call, respect a
            # server-requested pause on every subsequent request.
            if status == 429 or (status == 503 and response.headers.get("Retry-After")):
                delay = _retry_after(response, POLL_MS / 1000)
                _RATE_LIMIT_UNTIL = max(_RATE_LIMIT_UNTIL, time.monotonic() + delay)
                _check_interrupted(interrupted)
                raise RateLimited(_rate_limited_message())
            _check_interrupted(interrupted)
            if status == 304:
                if not (fresh or attempt) and cached is not None:
                    return cached[2]
                reason = "unexpected empty conditional response"
                continue
            if status == 404 and missing_ok:
                return None
            if status in (408, 425) or 500 <= status <= 599:
                reason = f"temporary HTTP {status} response"
                continue
            # Permanent HTTP errors must not be disguised as missing games.
            response.raise_for_status()
            try:
                data = response.text if text else response.json()
                if not text and not _valid_json_payload(url, data):
                    raise ValueError("Unexpected JSON structure")
            except (ValueError, UnicodeError):
                reason = "empty, invalid or unexpected JSON response"
                continue
            if remember:
                _CACHE[key] = (response.headers.get("ETag"), response.headers.get("Last-Modified"), data)
                if len(_CACHE) > 80:
                    _CACHE.pop(next(iter(_CACHE)))
            return data
    raise ArchiveUnavailable(
        f"Chess.com did not return a valid response after {total} attempts ({reason}). "
        "Please try refreshing in a moment. Previously saved games have not been removed."
    )


def _pgn_archive_rows(pgn_text, username, month):
    """Read only completed PGNs with an explicit game link and end timestamp.

    The documented monthly PGN export can be cached independently of JSON.
    Do not guess a finish time from the start timestamp or invent API metadata.
    """
    pgn_text = (pgn_text or "").lstrip("\ufeff").replace("\r\n", "\n")
    blocks = re.split(r'(?m)(?=^\[Event\s+")', pgn_text or "")
    for block in blocks:
        block = block.strip()
        if not block:
            continue
        h = game_headers(block)
        url = h.get("Link", "") or h.get("Site", "")
        if not (_GAME_RE.search(url) or _UUID_RE.search(url)) or h.get("Result") not in ("1-0", "0-1", "1/2-1/2"):
            continue
        if username.casefold() not in (h.get("White", "").casefold(), h.get("Black", "").casefold()):
            continue
        try:
            finished = datetime.strptime(h["EndDate"] + " " + h["EndTime"], "%Y.%m.%d %H:%M:%S").replace(tzinfo=timezone.utc)
        except (ValueError, KeyError):
            continue
        if finished.strftime("%Y/%m") != month:
            continue
        result = h["Result"]
        yield {
            "url": url, "uuid": game_uuid({"url": url}), "pgn": block, "end_time": int(finished.timestamp()),
            "time_control": h.get("TimeControl", ""), "rules": "chess" if not h.get("Variant") else h["Variant"],
            "white": {"username": h.get("White", ""), "rating": h.get("WhiteElo"),
                      "result": "win" if result == "1-0" else "agreed" if result == "1/2-1/2" else "loss"},
            "black": {"username": h.get("Black", ""), "rating": h.get("BlackElo"),
                      "result": "win" if result == "0-1" else "agreed" if result == "1/2-1/2" else "loss"},
        }


class RecentGames(list):
    """Normal game rows plus a short source status for the review window."""

    def __init__(self, rows, status):
        super().__init__(rows)
        self.status = status
        self.pending_publication = False
        self.cached_only = False


def _belongs_to(row, username):
    if not isinstance(row, dict) or not isinstance(row.get("pgn"), str):
        return False
    return any(isinstance(row.get(side), dict) and
               str(row[side].get("username", "")).casefold() == username
               for side in ("white", "black"))


def _merge_recent(username, path, downloaded, limit, floor_month, notes, *, archive=True, indexed=None):
    # Read and replace under one lock. Either worker may finish first.
    with _RECENT_LOCK:
        previous = []
        if path is not None:
            path = Path(path)
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
                if (isinstance(data, dict) and data.get("profile") == username
                        and isinstance(data.get("games"), list)):
                    previous = [r for r in data["games"] if _belongs_to(r, username)
                                and 0 < end_time(r) < 32503680000]
            except FileNotFoundError:
                pass
            except (OSError, ValueError, RecursionError):
                notes.append("Could not read the saved game list")
        if floor_month:
            previous = [r for r in previous
                        if datetime.fromtimestamp(end_time(r), timezone.utc).strftime("%Y/%m") >= floor_month]
        batch = _candidates(downloaded) if indexed is None else indexed
        combined = [e.row for e in _ordered(batch + _candidates(previous))]
        # Only the local safety copy is capped. A later Coach cycle can exceed 100.
        recent = combined[:_RECENT_LIMIT]
        if path is not None and recent and recent != previous:
            temp = None
            try:
                path.parent.mkdir(parents=True, exist_ok=True)
                with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent,
                                                delete=False, suffix=".tmp") as out:
                    temp = Path(out.name)
                    json.dump({"profile": username, "games": recent}, out, ensure_ascii=False)
                os.replace(temp, path)
            except (OSError, ValueError):
                notes.append("Could not save the recent game list")
            finally:
                if temp is not None:
                    try:
                        temp.unlink(missing_ok=True)
                    except OSError:
                        pass
        remote_end = max((end_time(r) for r in downloaded), default=0)
        if archive and combined and end_time(combined[0]) > remote_end:
            notes.append("Chess.com returned older data. Kept newer saved games")
        return RecentGames(combined[:limit], " · ".join(notes))



def _rating_times(username, transport, now, interrupted=None):
    """Use stats as a signal only. Ratings can't supply moves or prove a game is absent."""
    data = _get(f"{_API}/{username}/stats", fresh=True, missing_ok=True, transport=transport, interrupted=interrupted, attempts=2)
    result = {}
    for speed in ("bullet", "blitz", "rapid", "daily"):
        entry = (data or {}).get("chess_" + speed)
        last = entry.get("last") if isinstance(entry, dict) else None
        stamp = end_time({"end_time": last.get("date")}) if isinstance(last, dict) else 0
        if 0 < stamp <= now.timestamp() + 300:
            result[speed] = stamp
    return result


def _ahead(rows, stamps):
    latest = {}
    for row in rows:
        speed = time_class(row)
        latest[speed] = max(latest.get(speed, 0), end_time(row))
    floor = min((end_time(r) for r in rows), default=0)
    return [(t, speed) for speed, t in stamps.items()
            if t >= floor and t > latest.get(speed, 0) + 2]


_NAME = r"[A-Za-z0-9_-]{2,30}"
_PAIR = re.compile(rf"(?<![\w-])({_NAME})\s*\(\d{{1,5}}\??\)\s*({_NAME})\s*\(\d{{1,5}}\??\)")
_LINK = re.compile(r"""href\s*=\s*["'](?:https?://(?:www\.)?chess\.com)?/(?:analysis/)?game/(?:live/|daily/)?(\d{1,20})(?=[?/#"'])""", re.I)
_ROW = re.compile(r"""<(?:div|tr)\b[^>]*\bclass=["'][^"']*\bgame-history-games-row\b[^"']*["'][^>]*>""", re.I)
_USER = re.compile(rf"""<(?:div|span|a)\b[^>]*\bclass=["'][^"']*\bcc-user-(?:username-component|block-username)\b[^"']*["'][^>]*>\s*({_NAME})\s*<""", re.I)
_AVATAR = re.compile(rf"""\balt=["']Avatar of ({_NAME})["']""", re.I)


def _copied_history(username, html, text):
    """Read at most five profile rows, never follow a URL from the clipboard."""
    def pair(a, b):
        return a.casefold() != b.casefold() and username in (a.casefold(), b.casefold())

    if len(html) + len(text) > 8_000_000:
        raise ValueError("Copy just the Game History section and try again.")
    text = text.replace("\u200b", "").replace("\xa0", " ")
    plain = [(a.lower(), b.lower()) for a, b in _PAIR.findall(text) if pair(a, b)][:5]
    targets = []
    for block in _ROW.split(html)[1:6]:
        names = _USER.findall(block)
        if len(names) < 2:
            names = _AVATAR.findall(block)
        if len(names) < 2 or not pair(*names[:2]):
            continue
        a, b = (x.lower() for x in names[:2])
        link = _LINK.search(block)
        targets.append((a, b, "chesscom:" + link[1] if link else ""))
    # Some browsers strip CSS classes. Use the player pairs in the text then.
    if not targets:
        targets = [(a, b, "") for a, b in plain]
    if not targets:
        raise ValueError("Open the active player's Chess.com profile, copy Game History with Ctrl+A, Ctrl+C, then try again.")
    return targets


def _verified_pair(row, white, black, headers=None):
    if not _belongs_to(row, white) or not _belongs_to(row, black) or not (0 < end_time(row) < 32503680000):
        return False
    h = headers if headers is not None else game_headers(row["pgn"])
    return (str(row["white"]["username"]).casefold() == h.get("White", "").casefold() == white
            and str(row["black"]["username"]).casefold() == h.get("Black", "").casefold() == black
            and h.get("Result") in ("1-0", "0-1", "1/2-1/2")
            and bool(_numeric_key(row, h) or game_uuid(row, h))
            and bool(re.search(r"(?m)^\s*\d+\.", row["pgn"])))


def sync_copied_history(username, html, text, cache_path, *, interrupted=None, transport=None, now=None):
    """Optional batch recovery via opponents' public archives. No page or clipboard upload."""
    username = username.strip().lower()
    if not re.fullmatch(_NAME, username):
        raise ValueError("Choose a valid profile.")
    now = now or datetime.now(timezone.utc)
    targets = _copied_history(username, html, text)
    saved = _merge_recent(username, cache_path, [], _RECENT_LIMIT, "", [], archive=False)
    downloaded, waiting, notes = _opponent_games(username, targets, saved, now, interrupted, transport)
    if not downloaded and not notes and not waiting:
        notes.append("These games are already in the saved list")
    if waiting:
        notes.append(f"{len(waiting)} copied row(s) still unavailable. Automatic checks continue")
    result = _merge_recent(username, cache_path, downloaded, 50, "", notes, archive=False)
    result.pending_publication = bool(waiting)
    # Keep only player pairs and game IDs for bounded retries during this session.
    # No clipboard HTML, ratings, or text is retained in this queue.
    key = (username, str(cache_path))
    with _RECENT_LOCK:
        if waiting and cache_path is not None:
            _HISTORY_RETRIES[key] = (time.monotonic() + POLL_MS / 1000, 5, waiting)
            if len(_HISTORY_RETRIES) > 20:
                _HISTORY_RETRIES.pop(next(iter(_HISTORY_RETRIES)))
        else:
            _HISTORY_RETRIES.pop(key, None)
    return result


def _opponent_games(username, targets, saved, now, interrupted, transport):
    known = {alias for g in saved for alias in record_aliases(g)}
    months = [now.strftime("%Y/%m")]
    if now.day <= 3:
        months.append((now.replace(day=1) - timedelta(days=1)).strftime("%Y/%m"))
    downloaded, notes, archives = [], [], {}
    waiting = []
    for i, (white, black, wanted) in enumerate(targets):
        if wanted and wanted in known:
            continue
        opponent = black if username == white else white
        try:
            for month in months:
                if interrupted and interrupted():
                    raise InterruptedError("Game download was cancelled.")
                url = f"{_API}/{opponent}/games/{month}"
                if url not in archives:
                    response = _get(url, fresh=True, missing_ok=True, transport=transport, remember=False, interrupted=interrupted)
                    archives[url] = (response or {}).get("games") or []
                matches = [r for r in archives[url] if _verified_pair(r, white, black)
                           and (not wanted or wanted in record_aliases(r))]
                if matches:
                    # A plain-text copy may omit links. Keep only actual meetings
                    # of both players in this colour order, never an inferred game.
                    downloaded.extend(sort_games(matches)[:5])
                    break
            else:
                waiting.append(targets[i])
        except InterruptedError:
            raise
        except RateLimited as exc:
            notes.append(str(exc))
            waiting.extend(targets[i:])
            break
        except Exception:
            waiting.append(targets[i])
    return downloaded, waiting, notes


def _retry_history(username, path, current, now, interrupted, transport):
    """Only retry user-requested lookups. Coach and Review share one schedule."""
    key = (username, str(path))
    with _RECENT_LOCK:
        job = _HISTORY_RETRIES.get(key)
        if not job:
            return [], False, []
        due, attempts, targets = job
        known = {alias for g in current[:_RECENT_LIMIT] for alias in record_aliases(g)}
        targets = [t for t in targets if not t[2] or t[2] not in known]
        if not targets:
            del _HISTORY_RETRIES[key]
            return [], False, []
        if time.monotonic() < due:
            return [], True, []
        del _HISTORY_RETRIES[key]
    try:
        rows, waiting, notes = _opponent_games(username, targets, current, now, interrupted, transport)
    except InterruptedError:
        # Cancelling a view must not spend a retry or replace a newer copy.
        with _RECENT_LOCK:
            _HISTORY_RETRIES.setdefault(key, job)
        raise
    if waiting and attempts > 1:
        with _RECENT_LOCK:
            _HISTORY_RETRIES.setdefault(key, (time.monotonic() + POLL_MS / 1000, attempts - 1, waiting))
    return rows, bool(waiting), notes


def _reserve_snapshot(url):
    with _RECENT_LOCK:
        now = time.monotonic()
        if now - _EXTRA_CHECKS.get(url, -1e9) < POLL_MS / 1000:
            return False
        _EXTRA_CHECKS[url] = now
        if len(_EXTRA_CHECKS) > 50:
            _EXTRA_CHECKS.pop(next(iter(_EXTRA_CHECKS)))
    return True


def _additional_snapshot(url, transport, revision=0, interrupted=None):
    """Check JSONP once per polling period and known rating update. Never execute script."""
    callback = "phoenixGames" + (str(int(revision)) if revision else "")
    url += "?callback=" + callback
    raw = _get(url, text=True, fresh=True,
               missing_ok=True, transport=transport, interrupted=interrupted, attempts=2, snapshot=True)
    if not raw:
        return None
    raw = raw.strip()
    wrapper = re.fullmatch(r"(?:/\*\*/\s*)?" + re.escape(callback) + r"\s*\((.*)\)\s*;?", raw, re.S)
    payload = json.loads(wrapper[1] if wrapper else raw)
    if not isinstance(payload, dict) or not isinstance(payload.get("games"), list):
        raise ValueError("Invalid monthly game list")
    return payload["games"]


_GAME_URL = re.compile(
    r"(?:https?://)?(?:www\.)?chess\.com/(?:analysis/)?game/"
    r"(?:(live|daily)/)?([0-9]+|" + _UUID_VALUE + r")(?:[/?#].*)?", re.I
)


def parse_game_url(url):
    match = _GAME_URL.fullmatch((url or "").strip())
    if not match:
        raise ValueError("Please enter a valid Chess.com game URL, such as "
                         "https://www.chess.com/game/190832997324 or "
                         "https://www.chess.com/game/live/190832997324.")
    return (match[1] or "").lower(), match[2].lower()


def _validated_match(rows, username, target, *, cached=False):
    """Trust only a completed, replayable match for this account and exact ID."""
    import io
    import chess.pgn

    kind, wanted = target
    matches = []
    identities = set()
    for row in rows:
        if not _belongs_to(row, username) or not 0 < end_time(row) < 32503680000:
            continue
        # Filter unrelated games before parsing PGN. UUID-only exports may
        # carry their link in the header instead of an explicit UUID field.
        primary = _GAME_URL.fullmatch(str(row.get("url") or "").strip())
        if primary and primary[2].isdigit() == wanted.isdigit() and primary[2].lower() != wanted:
            continue
        if not wanted.isdigit() and row.get("uuid") and str(row["uuid"]).lower() != wanted:
            continue
        h = game_headers(row["pgn"])
        white, black = (h.get(side, "").casefold() for side in ("White", "Black"))
        if (not white or not black or white == black or username not in (white, black)
                or not _verified_pair(row, white, black, h)):
            continue
        links = [str(row.get("url") or ""), h.get("Link", ""), h.get("Site", "")]
        parsed = [_GAME_URL.fullmatch(link.strip()) for link in links]
        if cached and (not parsed[0] or not any(parsed[1:])):
            continue
        if any("/game/" in link.lower() and not match for link, match in zip(links, parsed)):
            continue
        kinds = {m[1].lower() for m in parsed if m and m[1]}
        ids = {m[2].lower() for m in parsed if m}
        uid = str(row.get("uuid") or row.get("chesscom_uuid") or "").strip().lower()
        if _UUID_VALUE_RE.fullmatch(uid):
            ids.add(uid)
        if wanted not in ids or len(kinds | ({kind} if kind else set())) > 1:
            continue
        if (len([v for v in ids if v.isdigit()]) > 1 or len([v for v in ids if not v.isdigit()]) > 1
                or (cached and uid and not _UUID_VALUE_RE.fullmatch(uid))):
            continue
        if cached and not any(m and m[2].lower() in {parsed[0][2].lower(), uid} for m in parsed[1:]):
            continue
        if cached:
            saved_key = str(row.get("game_key") or "")
            saved_id = str(row.get("chesscom_game_id") or "")
            if saved_key.startswith(("chesscom:", "chesscom-uuid:")) and saved_key.split(":", 1)[1].lower() not in ids:
                continue
            if saved_id and saved_id not in ids:
                continue
        pgn = row["pgn"].strip()
        if not pgn.endswith(h["Result"]):
            continue
        try:
            stream = io.StringIO(pgn)
            game = chess.pgn.read_game(stream)
            if (game is None or game.errors or not game.variations or game.headers.get("Result") != h["Result"]
                    or stream.read().strip()):
                continue
            moves = tuple(m.uci() for m in game.mainline_moves())
        except (ValueError, IndexError, TypeError, RecursionError):
            continue
        identities.add((white, black, h["Result"], moves))
        matches.append(row)
    if len(identities) == 1:
        return sort_games(matches)[0]
    return None


def fetch_game_by_url(game_url, username, *, interrupted=None, cache_path=None, transport=None, now=None):
    """A direct lookup can stop early. Coach and recent lists never take this path."""
    target = parse_game_url(game_url)
    username = str(username or "").strip().lower()
    if not re.fullmatch(_NAME, username):
        raise ValueError("Enter a valid Chess.com username.")
    _check_interrupted(interrupted)
    if cache_path is not None:
        try:
            with _RECENT_LOCK:
                saved = json.loads(Path(cache_path).read_text(encoding="utf-8"))
            if (isinstance(saved, dict) and saved.get("profile") == username
                    and isinstance(saved.get("games"), list)):
                hit = _validated_match(saved["games"], username, target, cached=True)
                if hit is not None:
                    _check_interrupted(interrupted)
                    return hit
        except InterruptedError:
            raise
        except (OSError, ValueError, TypeError, RecursionError):
            pass  # Fall back to the public archive.
    return _fetch_recent_games(username, None, interrupted=interrupted, cache_path=cache_path,
                               now=now, transport=transport, target=target)


def _fetch_recent_games(username, limit=50, *, since_end_time=0, interrupted=None,
                        transport=None, now=None, cache_path=None, target=None):
    """Newest complete games from every published time control, newest first.

    Read the current and previous UTC month even if the archive index is stale.
    The first baseline only reads enough months for 100 games; later scans
    revisit the fixed baseline month so delayed games and unfinished work survive.
    """
    username = str(username or "").strip().lower()
    if not re.fullmatch(r"[a-z0-9_-]{2,30}", username):
        raise ValueError("Enter a valid Chess.com username.")
    if limit is not None:
        limit = int(limit)
        if limit <= 0:
            return []
    now = now or datetime.now(timezone.utc)
    current = now.strftime("%Y/%m")
    previous = (now.replace(day=1) - timedelta(days=1)).strftime("%Y/%m")
    base = f"{_API}/{username}/games"

    def check_interrupt():
        if interrupted and interrupted():
            raise InterruptedError("Game download was cancelled.")

    floor_month = datetime.fromtimestamp(since_end_time, timezone.utc).strftime("%Y/%m") if since_end_time else ""
    found = []
    ordered = []
    checked = set()
    notes = []

    stamps = {}
    limited = False

    def order_found():
        nonlocal found, ordered
        # Previously sorted rows stay at the front until the next batch is
        # appended. Resolve aliases across both before discarding duplicates.
        ordered = _ordered(ordered + _candidates(found[len(ordered):]))
        found = [e.row for e in ordered]

    def match(batch):
        if target is None:
            return None
        hit = _validated_match(batch, username, target)
        if hit is not None:
            check_interrupt()
            if cache_path is not None:
                _merge_recent(username, cache_path, [hit], _RECENT_LIMIT, "", [], archive=False)
        return hit

    def finish():
        check_interrupt()
        result = _merge_recent(username, cache_path, found, limit, floor_month, notes, indexed=ordered)
        recovered, waiting, retry_notes = [], False, []
        if not limited:
            recovered, waiting, retry_notes = _retry_history(
                username, cache_path, result, now, interrupted, transport)
        if recovered:
            result = _merge_recent(username, cache_path, found + recovered, limit, floor_month, notes)
        if target is not None:
            hit = _validated_match(recovered, username, target)
            if hit is not None:
                return hit
            raise ValueError("Game not yet available in this account's public Chess.com archives. "
                             "Chess.com can publish completed games later than its website.")
        if waiting:
            result.pending_publication = True
            retry_notes.append("Waiting for copied games to appear in the public archives")
        result.status = " · ".join(filter(None, [result.status] + retry_notes))
        lag = _ahead(result, stamps)
        if lag:
            stamp, speed = max(lag)
            when = datetime.fromtimestamp(stamp).strftime("%d %b %H:%M:%S")
            result.pending_publication = True
            result.status = (f"Chess.com stats show a later {speed} result at {when}. "
                             "Waiting for the moves. " + result.status).strip()
        return result

    def read_month(month, listed=False):
        nonlocal found, limited
        if month in checked or (floor_month and month < floor_month):
            return
        check_interrupt()
        url = base + "/" + month
        active = month in (current, previous)
        archive = _get(url, missing_ok=not listed, transport=transport, fresh=active, interrupted=interrupted)
        if archive is not None:
            rows = archive.get("games")
            if not isinstance(rows, list):
                raise ValueError("Chess.com returned an invalid monthly archive.")
            if target is not None:
                hit = match(rows)
                if hit is not None:
                    return hit
            found.extend(r for r in rows if _belongs_to(r, username))
        if active:
            check_interrupt()
            try:
                pgn = _get(url + "/pgn", text=True, missing_ok=True, transport=transport, fresh=True, interrupted=interrupted, attempts=2)
                exported = list(_pgn_archive_rows(pgn, username, month))
                if target is not None:
                    hit = match(exported)
                    if hit is not None:
                        return hit
                found.extend(exported)
            except RateLimited as exc:
                if limit is None or len(sort_games(found)) < limit:
                    raise
                notes.append(str(exc))
                limited = True
                order_found()
                return
            except InterruptedError:
                raise
            except Exception:
                notes.append("PGN check unavailable")
        if month == current and cache_path is not None:
            newest = max((end_time(r) for r in found if r.get("pgn")), default=0)
            check_interrupt()
            try:
                stamps.update(_rating_times(username, transport, now, interrupted))
            except RateLimited as exc:
                # A complete review list is still useful when optional stats fail.
                # An incomplete Coach scan must never establish a partial baseline.
                if limit is None or len(sort_games(found)) < limit:
                    raise
                notes.append(str(exc))
                limited = True
                order_found()
                return
            except InterruptedError:
                raise
            except Exception:
                notes.append("Stats check unavailable")
            lag = _ahead(found, stamps)
            revision = max((stamp for stamp, _ in lag
                            if datetime.fromtimestamp(stamp, timezone.utc).strftime("%Y/%m") == month), default=0)
            if revision or now.timestamp() - newest >= POLL_MS / 1000:
                check_interrupt()
                try:
                    extra = _additional_snapshot(url, transport, revision, interrupted)
                    if extra:
                        if target is not None:
                            hit = match(extra)
                            if hit is not None:
                                return hit
                        found.extend(r for r in extra if _belongs_to(r, username))
                except RateLimited as exc:
                    if limit is None or len(sort_games(found)) < limit:
                        raise
                    notes.append(str(exc))
                    limited = True
                    order_found()
                    return
                except InterruptedError:
                    raise
                except Exception:
                    notes.append("Extra archive check unavailable")
        if archive is not None or listed:
            checked.add(month)
        order_found()

    # Fast path: the live calendar month is known without downloading the
    # archive index. A busy player usually already has 50/100 games here.
    hit = read_month(current)
    if hit is not None:
        return hit
    if limit is not None and len(found) >= limit:
        check_interrupt()
        return finish()

    check_interrupt()
    index = _get(base + "/archives", transport=transport, fresh=True, interrupted=interrupted)
    if not isinstance(index.get("archives"), list):
        raise ValueError("Chess.com returned an invalid archive index.")
    listed = {m.group(1) for item in index["archives"] if (m := _MONTH_RE.search(str(item)))}
    months = sorted(listed | {current, previous}, reverse=True)
    for month in months:
        if floor_month and month < floor_month:
            break
        # A month claimed by the index but absent on the initial fast path
        # should not be silently treated as empty.
        hit = read_month(month, listed=month in listed)
        if hit is not None:
            return hit
        if limit is not None and len(found) >= limit:
            break
    check_interrupt()
    return finish()


def fetch_recent_games(username, limit=50, *, since_end_time=0, interrupted=None,
                       transport=None, now=None, cache_path=None, allow_cached_on_error=False):
    """Fetch fresh games; optionally show a clearly labelled saved review list.

    Coach training and direct URL searches must never use this failure fallback.
    Only the recent-game viewer opts in.
    """
    try:
        return _fetch_recent_games(
            username, limit, since_end_time=since_end_time, interrupted=interrupted,
            transport=transport, now=now, cache_path=cache_path,
        )
    except (ArchiveUnavailable, RateLimited) as exc:
        if not allow_cached_on_error or cache_path is None or since_end_time or limit is None:
            raise
        _check_interrupted(interrupted)
        account = str(username or "").strip().lower()
        # Read the last successful list only; never rewrite it on a failed scan.
        with _RECENT_LOCK:
            try:
                saved = json.loads(Path(cache_path).read_text(encoding="utf-8"))
                if not isinstance(saved, dict) or saved.get("profile") != account:
                    raise ValueError("Wrong cached profile")
                rows = saved.get("games")
                if not isinstance(rows, list):
                    raise ValueError("Invalid cached list")
                rows = sort_games(r for r in rows if _belongs_to(r, account)
                                  and 0 < end_time(r) < 32503680000)
            except (OSError, ValueError, TypeError, RecursionError):
                rows = []
        if not rows:
            raise exc
        result = RecentGames(rows[:limit], f"Showing saved games — live refresh unsuccessful. {exc}")
        result.cached_only = True
        return result


def plan_coach_cycle(rows, state, saved_records):
    """Build a fixed baseline plus all later games, including late publications.

    A high-water mark that moves every cycle loses older late-published games.
    The initial newest timestamp is instead immutable. Known IDs are removed
    from the queue, and pending IDs remain durable even if a response is stale.
    """
    indexed = _ordered(_candidates(rows))
    saved = [_index_row(r) for r in saved_records if isinstance(r, dict)]
    last = state.get("last_cycle") or {}
    if not isinstance(last, dict):
        last = {}
    aliases = _aliases_for(indexed + saved, last.get("identity_aliases"))

    def canonical(key):
        return aliases.get(key, key)

    def row_key(entry):
        return canonical(entry.key)

    by_key = {}
    for entry in indexed:
        key = row_key(entry)
        if key not in by_key or entry.numeric:
            by_key[key] = entry
    games = sorted(by_key.values(), key=lambda e: (e.ended, row_key(e)), reverse=True)
    known = {canonical(key) for entry in saved for key in entry.aliases()}
    hashes = {str(e.row["pgn_sha256"]) for e in saved if e.row.get("pgn_sha256")}
    if hashes:
        for key, entry in by_key.items():
            if key in known:
                continue
            pgn = str(entry.row["pgn"])
            if any(hashlib.sha256(text.encode("utf-8", "replace")).hexdigest() in hashes
                   for text in dict.fromkeys((pgn, pgn.strip()))):
                known.add(key)
    fresh = not last and not state.get("cycles")
    if last.get("sync_version") == SYNC_VERSION:
        baseline = {canonical(k) for k in last.get("baseline_game_keys", [])}
        anchor = int(last.get("baseline_latest_end_time") or 0)
        floor = int(last.get("baseline_floor_end_time") or 0)
        scope = {canonical(k) for k in last.get("scope_game_keys", [])} | baseline | {canonical(k) for k in last.get("pending_game_keys", [])}
    elif fresh:
        selected = games[:BASELINE_LIMIT]
        baseline = {row_key(row) for row in selected}
        anchor = max((row.ended for row in selected), default=0)
        floor = min((row.ended for row in selected if row.ended), default=0)
        scope = set(baseline)
    else:
        # Migrate legacy snapshots ONCE. Preserve all completed records. Recover
        # the original cutoff from the earliest saved cycle, rather than treating
        # the old accidental lifetime queue as legitimate pending work.
        snapshots = [c for c in state.get("cycles", []) if isinstance(c, dict)] + [last]
        first = next((c for c in snapshots if end_time({"end_time": c.get("scope_latest_end_time")})), {})
        anchor = end_time({"end_time": first.get("scope_latest_end_time")})
        if not anchor:
            anchor = max([r.ended for r in saved] +
                         [r.ended for k, r in by_key.items() if k in known] + [0])
        if not anchor and games:
            anchor = games[0].ended
        selected = [r for r in games if r.ended <= anchor][:BASELINE_LIMIT]
        baseline = {row_key(r) for r in selected}
        first_keys = {canonical(k) for k in first.get("scope_game_keys", [])}
        if first_keys and len(first_keys) <= BASELINE_LIMIT:
            # Preserve selected IDs missing from a temporarily stale response.
            baseline = first_keys | set(row_key(r) for r in selected[:max(0, BASELINE_LIMIT-len(first_keys))] if row_key(r) not in first_keys)
            for r in selected:
                if len(baseline) >= BASELINE_LIMIT:
                    break
                baseline.add(row_key(r))
        floor = min((by_key[k].ended for k in baseline if k in by_key and by_key[k].ended), default=0) if baseline <= by_key.keys() else 0
        scope = set(baseline)
        # Do not allow the legacy oversized scope to reintroduce older games.
        # Legitimate later games are rediscovered below without any new cap.
    if not fresh:
        for row in games:
            key, ended = row_key(row), row.ended
            if key in scope or (ended and (not anchor or ended >= anchor)):
                scope.add(key)
    pending = scope - known
    queue = []
    for entry in games:
        key = row_key(entry)
        if key in pending:
            queue.append({"key": key, "pgn": str(entry.row["pgn"]).strip(),
                          "metadata": {**metadata(entry.row), "_phoenix_key": key}})
    return {
        "identity_aliases": {uid: numeric for uid, numeric in aliases.items() if numeric in scope},
        "baseline_game_keys": sorted(baseline),
        "baseline_latest_end_time": anchor, "baseline_floor_end_time": floor,
        "scope_game_keys": sorted(scope), "pending_game_keys": sorted(pending),
        "queue": queue, "baseline_completed_keys": sorted(baseline & known),
        "missing_pending": len(pending) - len(queue),
        "scope_latest_end_time": max([r.ended for k, r in by_key.items() if k in scope] + [anchor]),
    }
