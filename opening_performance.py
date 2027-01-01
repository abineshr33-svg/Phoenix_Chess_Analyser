"""Phoenix Chess Analyzer — Premium-level Opening Performance Lab.

This module builds a local, transparent analogue of Chess.com's Diamond-only
Advanced Stats: Openings category. It stores only summaries from games that the
user has completed reviewing in Phoenix. It does not fetch or analyse games in
the background, and it does not claim parity with Chess.com's private formula.
"""
from __future__ import annotations

import hashlib
import json
import math
import re
import tempfile
from collections import Counter, defaultdict
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Any

ERROR_CLASSIFICATIONS = {"Inaccuracy", "Mistake", "Blunder", "Miss"}
OPENING_WINDOW_PLIES = 20  # first 10 full moves; shown explicitly in the UI
SCHEMA_VERSION = 1



# Shared, versioned numerical model used by Review, Coach and Opening Lab.
ACCURACY_MODEL = "phoenix-position-v2"
ACCURACY_FORMULA = "win-chance move quality; mean and RMS-loss blend"


def finite_number(value):
    try:
        v = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return v if math.isfinite(v) else None


def _white_cp(text):
    if isinstance(text, str):
        if "for White" in text and text.startswith("Mate"):
            return 10000.0
        if "for Black" in text and text.startswith("Mate"):
            return -10000.0
    v = finite_number(text)
    return v * 100 if v is not None else None


def move_accuracy(row):
    """Position-sensitive move quality. Legacy rows lacking position scores use CPL."""
    if not isinstance(row, dict):
        return None
    cpl = finite_number(row.get("centipawn_loss"))
    if row.get("played_is_best") is True or cpl == 0:
        return 100.0
    best = finite_number(row.get("best_score_cp"))
    played = finite_number(row.get("played_score_cp"))
    side = row.get("player")
    if (best is None or played is None) and side in ("White", "Black"):
        before = _white_cp(row.get("evaluation_before_text"))
        after = _white_cp(row.get("evaluation_text"))
        sign = 1 if side == "White" else -1
        if before is not None and after is not None:
            best, played = sign * before, sign * after
    if best is None or played is None:
        if cpl is None:
            return None
        # Legacy data without full scores: preserve the original per-move evidence.
        return 100 * math.exp(-max(0, min(2000, cpl)) / 100)
    def win(cp):
        return 100 / (1 + math.exp(-0.00368208 * max(-10000, min(10000, cp))))
    # Public Lichess move quality curve, used with Phoenix's same-root scores.
    loss = max(0.0, win(best) - win(played))
    return max(0.0, min(100.0, 103.1668 * math.exp(-0.04354 * loss) - 3.1669))


def accuracy_from_totals(count, total, squared_loss):
    """Blend the mean with RMS loss, rewarding consistency without one move dominating."""
    if not count:
        return None
    mean = total / count
    rms_quality = 100 - math.sqrt(max(0.0, squared_loss / count))
    return max(0.0, min(100.0, (mean + rms_quality) / 2))


def accuracy_summary(rows):
    values = [v for row in rows if (v := move_accuracy(row)) is not None]
    total = math.fsum(values)
    squared_loss = math.fsum((100-v)**2 for v in values)
    return {"count": len(values), "sum": total, "loss_sq_sum": squared_loss,
            "score": accuracy_from_totals(len(values), total, squared_loss)}


def phase_for_board(board):
    """Use the same practical phase definition throughout the project."""
    import chess
    if board.fullmove_number <= 10:
        return "Opening"
    queens = board.pieces(chess.QUEEN, chess.WHITE) or board.pieces(chess.QUEEN, chess.BLACK)
    material = sum(len(board.pieces(piece, color))*value
                   for color in (chess.WHITE, chess.BLACK)
                   for piece, value in ((chess.KNIGHT,3),(chess.BISHOP,3),(chess.ROOK,5),(chess.QUEEN,9)))
    return "Endgame" if not queens and material <= 13 else "Middlegame"


def rating_estimate(accuracy, other_accuracy, opponent_rating, result, moves):
    """Experimental opponent-anchored estimate, not a calibrated performance Elo."""
    a, b, rating, result = map(finite_number, (accuracy, other_accuracy, opponent_rating, result))
    if any(v is None for v in (a,b,rating,result)) or moves < 10 or not 0 < rating <= 4000 or result not in (0,.5,1):
        return None
    quality = (a + 100 - b) / 200
    proxy = max(.05,min(.95,.75*quality + .25*result))
    return round(max(100,min(4000,rating+400*math.log10(proxy/(1-proxy)))) / 10)*10


def review_side_metrics(rows, side):
    selected = [r for r in rows if isinstance(r, dict) and r.get("player") == side]
    groups = {phase: accuracy_summary(r for r in selected if r.get("phase") == phase)
              for phase in ("Opening", "Middlegame", "Endgame")}
    tactical = accuracy_summary(r for r in selected if r.get("tactical_opportunity") is True)
    strategy = accuracy_summary(r for r in selected if r.get("phase") == "Middlegame" and r.get("tactical_opportunity") is False)
    spent = [v for r in selected if (v := finite_number(r.get("move_seconds"))) is not None and v >= 0]
    return {"accuracy": accuracy_summary(selected), "phases":groups,
            "tactics":tactical, "strategy":strategy,
            "counts":Counter(r.get("classification","Unclassified") for r in selected),
            "time_count":len(spent), "average_seconds":math.fsum(spent)/len(spent) if spent else None,
            "moves":len(selected)}


def _safe_int(value: Any, default: int = 0) -> int:
    try:
        return int(value)
    except (TypeError, ValueError, OverflowError):
        return default


def _opening_name(headers: dict[str, Any]) -> tuple[str, str]:
    eco = str(headers.get("ECO", "") or "").strip().upper()
    name = str(headers.get("Opening", "") or "").strip()
    variation = str(headers.get("Variation", "") or "").strip()
    if name:
        if variation and variation.casefold() not in name.casefold():
            name = f"{name}: {variation}"
        return name, eco
    if variation:
        return variation, eco

    # Chess.com PGNs often include ECOUrl rather than a human-readable Opening tag.
    eco_url = str(headers.get("ECOUrl", "") or "").strip()
    match = re.search(r"/openings/([^?#]+)", eco_url, re.IGNORECASE)
    if match:
        slug = match.group(1).strip("/ ")
        decoded = re.sub(r"[-_]+", " ", slug)
        decoded = re.sub(r"\s+", " ", decoded).strip()
        if decoded:
            return decoded, eco

    if eco:
        return f"Unclassified opening ({eco})", eco
    return "Unclassified opening", ""


def _parse_date(headers: dict[str, Any], metadata: dict[str, Any]) -> str:
    end_time = metadata.get("end_time")
    if end_time:
        try:
            return datetime.fromtimestamp(float(end_time), tz=timezone.utc).date().isoformat()
        except (TypeError, ValueError, OSError, OverflowError):
            pass
    for key in ("UTCDate", "Date"):
        value = str(headers.get(key, "") or "").strip()
        if re.fullmatch(r"\d{4}\.\d{2}\.\d{2}", value):
            return value.replace(".", "-")
        if re.fullmatch(r"\d{4}-\d{2}-\d{2}", value):
            return value
    return date.today().isoformat()


def _time_class(headers: dict[str, Any], metadata: dict[str, Any]) -> str:
    supplied = str(metadata.get("time_class", "") or "").strip().lower()
    if supplied:
        aliases = {"classical": "classical", "daily": "daily", "bullet": "bullet", "blitz": "blitz", "rapid": "rapid"}
        return aliases.get(supplied, supplied)
    raw = str(headers.get("TimeControl", "") or "").strip()
    if raw in {"", "-", "?"}:
        return "unknown"
    if raw.lower() in {"daily", "correspondence"}:
        return "daily"
    try:
        base = float(raw.split("+", 1)[0])
    except (TypeError, ValueError):
        return "unknown"
    if base >= 86400:
        return "daily"
    if base < 180:
        return "bullet"
    if base < 600:
        return "blitz"
    return "rapid"


def _result_for_user(result: str, user_side: str) -> tuple[str, float | None]:
    result = (result or "*").strip()
    if result == "1/2-1/2":
        return "Draw", 0.5
    if result == "1-0":
        return ("Win", 1.0) if user_side == "White" else ("Loss", 0.0)
    if result == "0-1":
        return ("Win", 1.0) if user_side == "Black" else ("Loss", 0.0)
    return "Unknown", None


def build_opening_record(
    headers: dict[str, Any],
    analysis_results: list[dict[str, Any]],
    user_side: str,
    pgn_text: str,
    metadata: dict[str, Any] | None = None,
    book_tracking_available: bool = False,
    username: str = "",
) -> dict[str, Any]:
    """Build an anonymised opening summary from a completed Phoenix review.

    Opening metrics use the first 20 reviewed plies (10 moves per side). CPL
    accuracy follows the shared versioned Phoenix position-sensitive model.
    """
    metadata = metadata if isinstance(metadata, dict) else {}
    headers = headers if isinstance(headers, dict) else {}
    user_side = "Black" if str(user_side).lower() == "black" else "White"
    username = str(username or headers.get(user_side) or "").strip()
    if username and str(headers.get(user_side) or "").strip().casefold() != username.casefold():
        raise ValueError("The reviewed side does not belong to this Chess.com username.")
    opening_name, eco = _opening_name(headers)
    result_label, score_points = _result_for_user(str(headers.get("Result", "*")), user_side)

    link = str(metadata.get("url") or headers.get("Link") or "").strip()
    game_key = link or hashlib.sha256((pgn_text or "").encode("utf-8", "replace")).hexdigest()
    date_text = _parse_date(headers, metadata)
    time_control = _time_class(headers, metadata)

    opening_rows: list[dict[str, Any]] = []
    for index, item in enumerate(analysis_results or [], start=1):
        if not isinstance(item, dict):
            continue
        ply = _safe_int(item.get("ply"), index)
        if ply > OPENING_WINDOW_PLIES:
            continue
        if str(item.get("player", "")) != user_side:
            continue
        classification = str(item.get("classification", "Unclassified"))
        raw_cpl = item.get("centipawn_loss")
        try:
            cpl = max(0.0, float(raw_cpl)) if raw_cpl is not None else None
        except (TypeError, ValueError, OverflowError):
            cpl = None
        accuracy = move_accuracy(item)
        opening_rows.append({
            "classification": classification,
            "centipawn_loss": cpl,
            "accuracy": accuracy,
            "book_move": bool(item.get("book_move", False)),
        })

    valid_accuracy = [row["accuracy"] for row in opening_rows if row["accuracy"] is not None]
    loss_sq_sum = math.fsum((100-v)**2 for v in valid_accuracy)
    valid_cpl = [row["centipawn_loss"] for row in opening_rows if row["centipawn_loss"] is not None]
    errors = sum(1 for row in opening_rows if row["classification"] in ERROR_CLASSIFICATIONS)
    book_moves = sum(1 for row in opening_rows if row["book_move"])
    book_available = bool(book_tracking_available)

    header_rated = metadata.get("rated")
    if header_rated is None:
        header_rated = str(headers.get("Event", "")).lower().find("rated") >= 0

    return {
        "schema_version": SCHEMA_VERSION,
        "game_key": game_key,
        "username": username,
        "url": link,
        "pgn_sha256": hashlib.sha256(pgn_text.encode("utf-8", "replace")).hexdigest() if pgn_text else None,
        "date": date_text,
        "time_class": time_control,
        "eco": eco,
        "opening": opening_name,
        "user_side": user_side,
        "result": result_label,
        "score_points": score_points,
        "opening_window_plies": OPENING_WINDOW_PLIES,
        "user_move_count": len(opening_rows),
        "accuracy_model": ACCURACY_MODEL,
        "accuracy_loss_sq_sum": loss_sq_sum,
        "accuracy_count": len(valid_accuracy),
        "accuracy_sum": round(sum(valid_accuracy), 4),
        "opening_accuracy_pct": accuracy_from_totals(len(valid_accuracy), sum(valid_accuracy), loss_sq_sum),
        "cpl_count": len(valid_cpl),
        "cpl_sum": round(sum(valid_cpl), 4),
        "opening_avg_cpl": round(sum(valid_cpl) / len(valid_cpl), 2) if valid_cpl else None,
        "error_count": errors,
        "opening_error_rate_pct": round(errors / len(opening_rows) * 100.0, 2) if opening_rows else None,
        "book_tracking_available": book_available,
        "book_move_count": book_moves if book_available else None,
        "book_match_rate_pct": round(book_moves / len(opening_rows) * 100.0, 2) if book_available and opening_rows else None,
        "classification_counts": dict(Counter(row["classification"] for row in opening_rows)),
        "rated": bool(header_rated),
        "reviewed_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
    }


class OpeningPerformanceStore:
    """Atomic JSON store with strictly separate Chess.com account histories."""

    def __init__(self, path: str | Path, max_records: int = 2000):
        self.path = Path(path)
        self.max_records = max(100, int(max_records))

    @staticmethod
    def _username_key(username: Any) -> str:
        return str(username or "").strip().casefold()

    def records(self, username: str | None = None) -> list[dict[str, Any]]:
        if not self.path.is_file():
            return []
        try:
            payload = json.loads(self.path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            raise RuntimeError(f"Opening history could not be read: {self.path.name}. It was not overwritten.") from exc
        if (not isinstance(payload, dict) or payload.get("schema_version") != SCHEMA_VERSION
                or not isinstance(payload.get("games"), list)):
            raise RuntimeError(f"Invalid opening history: {self.path.name}. It was not overwritten.")
        rows = [row for row in payload.get("games", [])
                if isinstance(row, dict) and row.get("game_key")]
        if username is None:
            return rows
        key = self._username_key(username)
        if not key:
            return []
        return [row for row in rows if self._username_key(row.get("username")) == key]

    def assign_unowned_records(self, username: str) -> int:
        """Preserve pre-account-scoping history under the configured default account."""
        if not self._username_key(username) or not self.path.is_file():
            return 0
        rows = self.records()
        changed = 0
        for row in rows:
            if not self._username_key(row.get("username")):
                row["username"] = str(username).strip()
                changed += 1
        if changed:
            self._write_rows(rows)
        return changed

    def add(self, record: dict[str, Any]) -> int:
        if not isinstance(record, dict) or not record.get("game_key"):
            raise ValueError("Opening review record is missing its game identifier.")
        username = str(record.get("username") or "").strip()
        if not username:
            raise ValueError("Opening review record is missing its Chess.com username.")
        rows = self.records()
        key = self._username_key(username)
        aliases = opening_identity_aliases(record)
        rows = [row for row in rows if not (
            self._username_key(row.get("username")) == key
            and aliases.intersection(opening_identity_aliases(row))
        )]
        rows.append(dict(record))
        rows.sort(key=lambda row: (str(row.get("date", "")), str(row.get("reviewed_at", ""))))
        self._write_rows(rows[-self.max_records:])
        return len(rows[-self.max_records:])

    def _write_rows(self, rows: list[dict[str, Any]]) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        payload = {"schema_version": SCHEMA_VERSION, "games": rows[-self.max_records:]}
        temp_path = None
        try:
            with tempfile.NamedTemporaryFile(
                "w", encoding="utf-8", newline="\n", dir=self.path.parent,
                prefix=self.path.name + ".", suffix=".tmp", delete=False
            ) as handle:
                temp_path = Path(handle.name)
                json.dump(payload, handle, ensure_ascii=False, indent=2)
                handle.write("\n")
            temp_path.replace(self.path)
        finally:
            if temp_path is not None and temp_path.exists():
                try:
                    temp_path.unlink()
                except OSError:
                    pass



def opening_identity_aliases(row: dict[str, Any]) -> set[str]:
    """Link legacy URLs, canonical IDs, UUIDs and PGN digests for one game."""
    aliases = set()
    for field in ("game_key", "url", "chesscom_game_id", "chesscom_uuid", "pgn_sha256"):
        value = str(row.get(field) or "").strip().lower()
        if not value:
            continue
        if field == "game_key":
            aliases.add(value)
        match = re.search(r"(?:chesscom:|/game/(?:live|daily)/|/analysis/game/(?:live|daily)/)([0-9]+)(?:[^0-9]|$)", value)
        if match:
            aliases.add("chesscom:" + match.group(1))
        elif field == "chesscom_game_id" and value.isdigit():
            aliases.add("chesscom:" + value)
        uuid = re.search(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}", value)
        if uuid:
            aliases.add("chesscom-uuid:" + uuid.group())
        if re.fullmatch(r"(?:pgn-sha256:)?[0-9a-f]{64}", value):
            aliases.add("pgn-sha256:" + value.split(":")[-1])
    return aliases


def opening_from_coach(row: dict[str, Any], username: str) -> dict[str, Any] | None:
    """Re-use a completed coach review, without running Stockfish again."""
    key = username.strip().casefold()
    if not key or not isinstance(row, dict) or str(row.get("username") or "").strip().casefold() != key:
        return None
    side = row.get("user_side")
    if side not in ("White", "Black"):
        return None
    if str(row.get(side.lower()) or "").strip().casefold() != key:
        return None
    results = row.get("analysis_results")
    if not isinstance(results, list) or not results or not row.get("game_key"):
        return None
    score = row.get("score_points")
    result = "1/2-1/2" if score == 0.5 else "*"
    if score in (0, 1):
        result = "1-0" if (score == 1) == (side == "White") else "0-1"
    headers = {"White": row.get("white"), "Black": row.get("black"),
               "Result": result, "Opening": row.get("opening"), "ECO": row.get("eco"),
               "Date": row.get("date")}
    record = build_opening_record(headers, results, side, "",
        metadata={k: row.get(k) for k in ("url", "end_time", "rated", "time_class")},
        book_tracking_available=any(isinstance(x, dict) and x.get("book_move") for x in results),
        username=username)
    for field in ("game_key", "chesscom_game_id", "chesscom_uuid", "pgn_sha256", "reviewed_at"):
        if row.get(field):
            record[field] = row[field]
    record["source"] = "coach"
    return record


def profile_opening_records(username: str, store: OpeningPerformanceStore,
                            coach_games=(), legacy_store=None, legacy_owner="") -> list[dict[str, Any]]:
    """Read-only merge. Scoped unowned rows stay in their original profile;
    unowned shared legacy rows belong only to the original default profile."""
    key = username.strip().casefold()
    if not key:
        return []
    groups = []
    def include(row, allow_unowned=False):
        owner = str(row.get("username") or "").strip().casefold()
        if owner != key and not (allow_unowned and not owner):
            return
        candidate = dict(row, username=username)
        ids = opening_identity_aliases(candidate)
        if not ids:
            return
        matched = [i for i, (_, aliases) in enumerate(groups) if ids & aliases]
        for i in reversed(matched):
            previous, previous_ids = groups.pop(i)
            ids.update(previous_ids)
            if candidate.get("accuracy_model") != ACCURACY_MODEL and previous.get("accuracy_model") == ACCURACY_MODEL:
                for field in ("accuracy_model","accuracy_loss_sq_sum","accuracy_count","accuracy_sum","opening_accuracy_pct"):
                    candidate[field] = previous.get(field)
        groups.append((candidate, ids))
    # Coach supplies previously analysed games; explicit review history takes
    # precedence if the same game was manually reviewed.
    for game in coach_games:
        row = opening_from_coach(game, username)
        if row is not None:
            include(row)
    if legacy_store is not None:
        for row in legacy_store.records():
            include(row, key == legacy_owner.strip().casefold())
    for row in store.records():
        include(row, True)
    return [row for row, _ in groups]


def _aggregate(rows: list[dict[str, Any]]) -> dict[str, Any]:
    moves = sum(_safe_int(row.get("user_move_count")) for row in rows)
    modern = [row for row in rows if row.get("accuracy_model") == ACCURACY_MODEL and _safe_int(row.get("accuracy_count")) > 0]
    accuracy_rows = modern or rows
    accuracy_count = sum(_safe_int(row.get("accuracy_count")) for row in accuracy_rows)
    accuracy_sum = sum(float(row.get("accuracy_sum") or 0.0) for row in accuracy_rows)
    squared_loss = sum(float(row.get("accuracy_loss_sq_sum") or 0.0) for row in modern)
    accuracy_pct = (accuracy_from_totals(accuracy_count, accuracy_sum, squared_loss) if modern
                    else accuracy_sum / accuracy_count if accuracy_count else None)
    cpl_count = sum(_safe_int(row.get("cpl_count")) for row in rows)
    cpl_sum = sum(float(row.get("cpl_sum") or 0.0) for row in rows)
    errors = sum(_safe_int(row.get("error_count")) for row in rows)
    scored = [row for row in rows if row.get("score_points") is not None]
    book_rows = [row for row in rows if row.get("book_tracking_available")]
    book_moves_total = sum(_safe_int(row.get("user_move_count")) for row in book_rows)
    book_matches = sum(_safe_int(row.get("book_move_count")) for row in book_rows)
    return {
        "games": len(rows),
        "moves": moves,
        "accuracy_pct": accuracy_pct,
        "accuracy_model": ACCURACY_MODEL if modern else "legacy",
        "avg_cpl": cpl_sum / cpl_count if cpl_count else None,
        "error_rate_pct": 100.0 * errors / moves if moves else None,
        "score_pct": 100.0 * sum(float(row["score_points"]) for row in scored) / len(scored) if scored else None,
        "scored_games": len(scored),
        "book_games": len(book_rows),
        "book_match_pct": 100.0 * book_matches / book_moves_total if book_moves_total else None,
        "book_tracking_available": bool(book_rows),
    }


def aggregate_opening_records(
    records: list[dict[str, Any]],
    time_class: str = "All",
    user_side: str = "All",
    period_days: int | None = None,
    today: date | None = None,
) -> dict[str, Any]:
    today = today or date.today()
    filtered = []
    cutoff = today - timedelta(days=period_days) if period_days else None
    for row in records or []:
        if not isinstance(row, dict):
            continue
        if time_class != "All" and str(row.get("time_class", "unknown")).casefold() != time_class.casefold():
            continue
        if user_side != "All" and row.get("user_side") != user_side:
            continue
        if cutoff:
            try:
                row_date = date.fromisoformat(str(row.get("date", "")))
            except ValueError:
                continue
            if row_date < cutoff:
                continue
        filtered.append(row)

    grouped: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for row in filtered:
        grouped[(str(row.get("eco", "") or ""), str(row.get("opening", "Unclassified opening") or "Unclassified opening"))].append(row)

    opening_rows = []
    for (eco, opening), games in grouped.items():
        stats = _aggregate(games)
        stats.update({"eco": eco, "opening": opening, "last_played": max(str(g.get("date", "")) for g in games)})
        opening_rows.append(stats)
    opening_rows.sort(key=lambda row: (-row["games"], row["opening"].casefold(), row["eco"]))
    filtered_sorted = sorted(filtered, key=lambda row: (str(row.get("date", "")), str(row.get("reviewed_at", ""))), reverse=True)
    overall = _aggregate(filtered)
    overall.update({"openings": opening_rows, "recent_games": filtered_sorted, "sample_note": "" if filtered else "No reviewed games match these filters."})
    return overall


# The pure metric/store functions above remain importable without Qt so they can
# be tested independently. The desktop dialog is enabled in Phoenix's PySide6 app.
try:
    from PySide6.QtCore import Qt
    from PySide6.QtGui import QFont
    from PySide6.QtWidgets import (
        QAbstractItemView, QComboBox, QDialog, QFrame, QHBoxLayout, QHeaderView,
        QLabel, QPushButton, QTableWidget, QTableWidgetItem, QTabWidget,
        QVBoxLayout, QWidget,
    )
    _QT_AVAILABLE = True
except ImportError:  # pragma: no cover - build environments may not include Qt
    _QT_AVAILABLE = False


if _QT_AVAILABLE:
    class OpeningPerformanceDialog(QDialog):
        """Diamond-style opening analytics built from completed Phoenix reviews."""

        def __init__(self, records: list[dict[str, Any]], parent=None, username: str = "", records_loader=None):
            super().__init__(parent)
            self.records = list(records or [])
            self.records_loader = records_loader
            account_label = str(username or "").strip()
            suffix = f" · {account_label}" if account_label else ""
            self.setWindowTitle(f"Phoenix — Opening Performance Lab{suffix}")
            self.resize(1120, 760)
            self.setMinimumSize(900, 620)

            root = QVBoxLayout(self)
            root.setContentsMargins(18, 16, 18, 16)
            root.setSpacing(12)

            title = QLabel(f"♜  OPENING PERFORMANCE LAB{suffix}")
            title.setStyleSheet("font-size:23px;font-weight:800;color:#f1f1f1;")
            root.addWidget(title)
            intro = QLabel(
                "Diamond-style Advanced Stats: Openings. Phoenix aggregates the first 10 full moves "
                "from your completed manual reviews and automatic Coach training. This is Phoenix's transparent metric set, "
                "not Chess.com's private rating formula or a peer-percentile rating."
            )
            intro.setWordWrap(True)
            intro.setStyleSheet("color:#b7b7b7;font-size:13px;")
            root.addWidget(intro)

            filters = QHBoxLayout()
            filters.addWidget(QLabel("Time control"))
            self.time_filter = QComboBox()
            self.time_filter.addItems(["All", "bullet", "blitz", "rapid", "classical", "daily", "unknown"])
            filters.addWidget(self.time_filter)
            filters.addSpacing(12)
            filters.addWidget(QLabel("Your side"))
            self.side_filter = QComboBox()
            self.side_filter.addItems(["All", "White", "Black"])
            filters.addWidget(self.side_filter)
            filters.addSpacing(12)
            filters.addWidget(QLabel("Period"))
            self.period_filter = QComboBox()
            self.period_filter.addItem("All time", 0)
            self.period_filter.addItem("Last 30 days", 30)
            self.period_filter.addItem("Last 90 days", 90)
            self.period_filter.addItem("Last year", 365)
            filters.addWidget(self.period_filter)
            filters.addStretch(1)
            self.refresh_button = QPushButton("Refresh")
            filters.addWidget(self.refresh_button)
            root.addLayout(filters)

            self.metric_labels: dict[str, QLabel] = {}
            metric_row = QHBoxLayout()
            for key, label in (
                ("games", "Reviewed games"),
                ("accuracy_pct", "Opening accuracy"),
                ("avg_cpl", "Average CPL"),
                ("error_rate_pct", "Error rate"),
                ("score_pct", "Game score"),
                ("book_match_pct", "Book-match rate"),
            ):
                card = QFrame()
                card.setStyleSheet("QFrame{background:#292929;border:1px solid #414141;border-radius:8px;}")
                layout = QVBoxLayout(card)
                layout.setContentsMargins(9, 8, 9, 8)
                heading = QLabel(label)
                heading.setStyleSheet("color:#b7b7b7;font-size:10px;")
                value = QLabel("—")
                value.setStyleSheet("color:#c9f0a7;font-size:20px;font-weight:800;")
                layout.addWidget(heading)
                layout.addWidget(value)
                self.metric_labels[key] = value
                metric_row.addWidget(card, 1)
            root.addLayout(metric_row)

            note = QLabel(
                "Opening window: first 10 moves by each side. Error rate counts Inaccuracy, Mistake, Blunder and Miss. "
                "Book-match rate needs a real local opening book. Accuracy uses v2 where available; old summary-only records keep their legacy scores and are excluded from v2 aggregates."
            )
            note.setWordWrap(True)
            note.setStyleSheet("color:#999;font-size:11px;")
            root.addWidget(note)

            self.sections = QTabWidget()
            root.addWidget(self.sections, 1)

            openings_page = QWidget()
            openings_layout = QVBoxLayout(openings_page)
            openings_layout.setContentsMargins(4, 8, 4, 4)
            self.openings_table = QTableWidget(0, 8)
            self.openings_table.setHorizontalHeaderLabels([
                "Opening", "ECO", "Games", "Score", "Accuracy", "Avg CPL", "Error rate", "Book match"
            ])
            self.openings_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
            for col in range(1, 8):
                self.openings_table.horizontalHeader().setSectionResizeMode(col, QHeaderView.ResizeMode.ResizeToContents)
            self._configure_table(self.openings_table)
            openings_layout.addWidget(self.openings_table)
            self.sections.addTab(openings_page, "By opening")

            recent_page = QWidget()
            recent_layout = QVBoxLayout(recent_page)
            recent_layout.setContentsMargins(4, 8, 4, 4)
            self.recent_table = QTableWidget(0, 8)
            self.recent_table.setHorizontalHeaderLabels([
                "Date", "Time control", "Side", "Result", "Opening", "Accuracy", "Avg CPL", "Errors"
            ])
            self.recent_table.horizontalHeader().setSectionResizeMode(4, QHeaderView.ResizeMode.Stretch)
            for col in (0, 1, 2, 3, 5, 6, 7):
                self.recent_table.horizontalHeader().setSectionResizeMode(col, QHeaderView.ResizeMode.ResizeToContents)
            self._configure_table(self.recent_table)
            recent_layout.addWidget(self.recent_table)
            self.sections.addTab(recent_page, "Reviewed games")

            footer = QHBoxLayout()
            self.sample_label = QLabel("")
            self.sample_label.setStyleSheet("color:#999;font-size:11px;")
            footer.addWidget(self.sample_label, 1)
            close_button = QPushButton("Close")
            close_button.clicked.connect(self.accept)
            footer.addWidget(close_button)
            root.addLayout(footer)

            self.time_filter.currentTextChanged.connect(self.refresh)
            self.side_filter.currentTextChanged.connect(self.refresh)
            self.period_filter.currentIndexChanged.connect(self.refresh)
            self.refresh_button.clicked.connect(self.reload_records)
            self.refresh()

        @staticmethod
        def _configure_table(table: QTableWidget) -> None:
            table.verticalHeader().setVisible(False)
            table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            table.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
            table.setAlternatingRowColors(True)

        @staticmethod
        def _fmt_pct(value: Any) -> str:
            return "—" if value is None else f"{float(value):.1f}%"

        @staticmethod
        def _fmt_num(value: Any) -> str:
            return "—" if value is None else f"{float(value):.1f}"

        @staticmethod
        def _set_cell(table: QTableWidget, row: int, col: int, value: Any, bold: bool = False) -> None:
            cell = QTableWidgetItem(str(value))
            cell.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
            if bold:
                cell.setFont(QFont("Segoe UI", 9, QFont.Weight.Bold))
            table.setItem(row, col, cell)

        def reload_records(self, *_args) -> None:
            if self.records_loader is not None:
                try:
                    self.records = list(self.records_loader())
                except Exception as exc:
                    self.sample_label.setText(f"Refresh failed; showing previous data: {exc}")
                    return
            self.refresh()

        def refresh(self, *_args) -> None:
            period_days = self.period_filter.currentData()
            stats = aggregate_opening_records(
                self.records,
                time_class=self.time_filter.currentText(),
                user_side=self.side_filter.currentText(),
                period_days=int(period_days) if period_days else None,
            )
            self.metric_labels["games"].setText(str(stats["games"]))
            self.metric_labels["accuracy_pct"].setText(self._fmt_pct(stats["accuracy_pct"]) + (" (legacy)" if stats.get("accuracy_model") == "legacy" and stats["accuracy_pct"] is not None else ""))
            self.metric_labels["avg_cpl"].setText(self._fmt_num(stats["avg_cpl"]))
            self.metric_labels["error_rate_pct"].setText(self._fmt_pct(stats["error_rate_pct"]))
            self.metric_labels["score_pct"].setText(self._fmt_pct(stats["score_pct"]))
            self.metric_labels["book_match_pct"].setText(self._fmt_pct(stats["book_match_pct"]))

            openings = stats["openings"]
            self.openings_table.setRowCount(len(openings))
            for row_index, opening in enumerate(openings):
                book_value = self._fmt_pct(opening["book_match_pct"]) if opening["book_tracking_available"] else "Not configured"
                values = [
                    opening["opening"], opening["eco"] or "—", opening["games"],
                    self._fmt_pct(opening["score_pct"]), self._fmt_pct(opening["accuracy_pct"]) + (" (legacy)" if opening.get("accuracy_model") == "legacy" and opening["accuracy_pct"] is not None else ""),
                    self._fmt_num(opening["avg_cpl"]), self._fmt_pct(opening["error_rate_pct"]), book_value,
                ]
                for col, value in enumerate(values):
                    self._set_cell(self.openings_table, row_index, col, value, bold=(col == 0))

            recent = stats["recent_games"]
            self.recent_table.setRowCount(len(recent))
            for row_index, game in enumerate(recent):
                values = [
                    game.get("date", "—"), game.get("time_class", "unknown").title(),
                    game.get("user_side", "—"), game.get("result", "Unknown"),
                    game.get("opening", "Unclassified opening"),
                    self._fmt_pct(game.get("opening_accuracy_pct")) + (" (legacy)" if game.get("accuracy_model") != ACCURACY_MODEL and game.get("opening_accuracy_pct") is not None else ""),
                    self._fmt_num(game.get("opening_avg_cpl")),
                    game.get("error_count", 0),
                ]
                for col, value in enumerate(values):
                    self._set_cell(self.recent_table, row_index, col, value, bold=(col == 4))

            self.sample_label.setText(
                f"{stats['games']} analyzed game(s) in this filter · "
                f"{stats['moves']} of your opening moves · first {OPENING_WINDOW_PLIES // 2} full moves per side."
                if stats["games"] else "No analyzed games match these filters. Review a game or let Coach training finish, then Refresh."
            )
else:
    class OpeningPerformanceDialog:  # pragma: no cover - fallback for static tests
        def __init__(self, *_args, **_kwargs):
            raise RuntimeError("Opening Performance Lab requires PySide6 in the Phoenix desktop app.")
