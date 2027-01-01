"""Phoenix Chess Analyzer — Personalized Chess Coach data and profile engine.

This module is deliberately independent of the PySide6 UI and Stockfish worker.
It accepts completed Phoenix analysis results, stores each reviewed game once,
aggregates transparent player metrics, and records profile snapshots.

Accuracy is Phoenix's position-sensitive estimate, NOT Chess.com's proprietary CAPS2.
Tactical findings are detector candidates, not proof of a forced win.
"""
from __future__ import annotations

import hashlib
from concurrent.futures import ThreadPoolExecutor
import json
import math
import os
import re
import tempfile
from collections import Counter, defaultdict
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path
from typing import Any
from opening_performance import ACCURACY_MODEL, ACCURACY_FORMULA, accuracy_summary, phase_for_board
from chesscom_sync import SYNC_VERSION, plan_coach_cycle, game_key as archive_game_key, game_uuid as archive_game_uuid, record_aliases, time_class as archive_time_class

from PySide6.QtWidgets import (
    QDialog, QVBoxLayout, QHBoxLayout, QLabel, QPushButton,
    QProgressBar, QTextEdit, QFrame, QGridLayout, QWidget, QTabWidget, QComboBox,
    QTableWidget, QTableWidgetItem, QHeaderView, QAbstractItemView, QMessageBox,
)

from PySide6.QtCore import Qt, QTimer, QPointF, QRectF
from PySide6.QtGui import QPainter, QPixmap, QColor, QPen

try:
    import chess
    import chess.pgn
except ImportError:  # Keep storage/profile helpers importable without python-chess.
    chess = None

SCHEMA_VERSION = 1
ERROR_LABELS = {"Inaccuracy", "Mistake", "Blunder", "Miss"}
SEVERE_LABELS = {"Mistake", "Blunder", "Miss"}
VALID_PHASES = ("Opening", "Middlegame", "Endgame")


def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def _finite_number(value: Any) -> float | None:
    try:
        number = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return number if math.isfinite(number) else None


def _safe_text(value: Any, default: str = "") -> str:
    return str(value if value is not None else default).strip()


def _game_identity(pgn_text: str, metadata: dict[str, Any] | None) -> tuple[str, str]:
    metadata = metadata if isinstance(metadata, dict) else {}
    row = {**metadata, "pgn": pgn_text}
    canonical = _safe_text(metadata.get("_phoenix_key"))
    # This key is only set by our queue planner when the UUID-to-ID mapping
    # is already known from a real archive response.
    if not re.fullmatch(r"chesscom:\d+|chesscom-uuid:[0-9a-f-]{36}|pgn-sha256:[0-9a-f]{64}", canonical):
        canonical = archive_game_key(row)
    return canonical, canonical.split(":", 1)[1] if canonical.startswith("chesscom:") else ""


def _user_side(headers: dict[str, Any], username: str, metadata: dict[str, Any]) -> str:
    white = _safe_text(headers.get("White"))
    black = _safe_text(headers.get("Black"))
    account = _safe_text(username).casefold()
    if account and white.casefold() == account:
        return "White"
    if account and black.casefold() == account:
        return "Black"
    # Chess.com archive metadata is authoritative when available.
    players = metadata.get("players")
    if isinstance(players, dict):
        for side in ("white", "black"):
            player = players.get(side)
            if isinstance(player, dict) and _safe_text(player.get("username")).casefold() == account and account:
                return side.title()
    raise ValueError(
        "Phoenix could not identify which PGN side belongs to the Chess.com username. "
        "Check the username and White/Black PGN headers; the game was not saved."
    )


def _game_result(headers: dict[str, Any], side: str) -> tuple[str, float | None]:
    result = _safe_text(headers.get("Result"), "*")
    if result == "1/2-1/2":
        return "Draw", 0.5
    if result == "1-0":
        return ("Win", 1.0) if side == "White" else ("Loss", 0.0)
    if result == "0-1":
        return ("Win", 1.0) if side == "Black" else ("Loss", 0.0)
    return "Unknown", None


def _phase_for_board(board: Any) -> str:
    return phase_for_board(board)


def _move_metrics(results: list[dict[str, Any]], side: str) -> dict[str, Any]:
    rows = [row for row in results if isinstance(row, dict) and row.get("player") == side]
    cpls = [max(0.0, min(2000.0, value)) for row in rows
            if (value := _finite_number(row.get("centipawn_loss"))) is not None]
    accuracy = accuracy_summary(rows)
    classifications = Counter(_safe_text(row.get("classification"), "Unclassified") for row in rows)
    losses = [max(0.0, min(1.0, value)) for row in rows
              if (value := _finite_number(row.get("expected_points_lost"))) is not None]
    return {
        "move_count": len(rows),
        "accuracy_pct": round(accuracy["score"], 2) if accuracy["score"] is not None else None,
        "accuracy_sample_moves": accuracy["count"],
        "accuracy_model": ACCURACY_MODEL,
        "average_centipawn_loss": round(math.fsum(cpls) / len(cpls), 2) if cpls else None,
        "cpl_sample_moves": len(cpls),
        "average_expected_points_lost": round(math.fsum(losses) / len(losses), 4) if losses else None,
        "classification_counts": dict(classifications),
        "inaccuracies": classifications["Inaccuracy"],
        "mistakes": classifications["Mistake"],
        "blunders": classifications["Blunder"],
        "missed_opportunities": classifications["Miss"],
    }


def _phase_metrics(pgn_text: str, results: list[dict[str, Any]], side: str) -> dict[str, Any]:
    if chess is None:
        return {}
    game = chess.pgn.read_game(__import__("io").StringIO(pgn_text))
    if game is None:
        return {}
    board = game.board()
    buckets: dict[str, list[dict[str, Any]]] = {phase: [] for phase in VALID_PHASES}
    by_ply = {int(row.get("ply", i + 1)): row for i, row in enumerate(results)
              if isinstance(row, dict) and str(row.get("ply", "")).isdigit()}
    for index, move in enumerate(game.mainline_moves(), start=1):
        if move not in board.legal_moves:
            break
        phase = _phase_for_board(board)
        row = by_ply.get(index)
        if row and row.get("player") == side:
            buckets[phase].append(row)
        board.push(move)
    output = {}
    for phase, rows in buckets.items():
        metric = _move_metrics(rows, side)
        output[phase.lower()] = {
            "move_count": metric["move_count"],
            "accuracy_pct": metric["accuracy_pct"],
            "average_centipawn_loss": metric["average_centipawn_loss"],
            "classification_counts": metric["classification_counts"],
            "accuracy_model": ACCURACY_MODEL,
            "phase_rule": "Opening: through move 10; Endgame: queens off and <=13 points of non-pawn material; otherwise Middlegame.",
        }
    return output



@lru_cache(maxsize=512)
def _phase_labels(initial_fen: str, uci_moves: tuple[str, ...]) -> tuple[str, ...]:
    """Cache only position-derived labels, never player records or scores."""
    board = chess.Board(initial_fen) if initial_fen else chess.Board()
    labels = []
    for uci in uci_moves:
        move = chess.Move.from_uci(uci)
        if move not in board.legal_moves:
            raise ValueError("Invalid saved move")
        labels.append(_phase_for_board(board))
        board.push(move)
    return tuple(labels)


def _record_phase_metrics(record):
    """Recompute display-only phase accuracy from existing saved legal moves."""
    rows = record.get("analysis_results", [])
    side = record.get("user_side")
    fallback = record.get("game_metrics", {}).get("phases", {})
    if not isinstance(rows, list) or not rows or side not in ("White", "Black"):
        return {k:dict(v, accuracy_pct=None) for k,v in fallback.items() if isinstance(v,dict)}
    phases = {phase:[] for phase in VALID_PHASES}
    if all(isinstance(r,dict) and r.get("phase") in phases for r in rows):
        for row in rows:
            phases[row["phase"]].append(row)
    elif chess is not None:
        try:
            fen = record.get("initial_fen") or ""
            moves = tuple(row["played_move_uci"] for row in rows if isinstance(row, dict))
            if len(moves) != len(rows) or not isinstance(fen, str) or not all(isinstance(m, str) for m in moves):
                raise ValueError("Missing or invalid saved move")
            # Very long games still get the full legality check without occupying cache space.
            replay = _phase_labels if len(moves) <= 512 and len(fen) <= 256 else _phase_labels.__wrapped__
            for phase, row in zip(replay(fen, moves), rows):
                phases[phase].append(row)
        except (ValueError, KeyError, TypeError):
            return {k:dict(v, accuracy_pct=None) for k,v in fallback.items() if isinstance(v,dict)}
    else:
        return {k:dict(v, accuracy_pct=None) for k,v in fallback.items() if isinstance(v,dict)}
    return {phase.lower():_move_metrics(bucket,side) for phase,bucket in phases.items()}


def build_game_record(
    pgn_text: str,
    analysis_results: list[dict[str, Any]],
    username: str,
    metadata: dict[str, Any] | None = None,
    tactical_findings: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Convert one completed Phoenix analysis into a durable player-game record."""
    if chess is None:
        raise RuntimeError("python-chess is required to build a player performance record.")
    if not isinstance(pgn_text, str) or not pgn_text.strip():
        raise ValueError("A non-empty PGN is required.")
    if not isinstance(analysis_results, list) or not analysis_results:
        raise ValueError("Completed Stockfish analysis results are required.")
    metadata = metadata if isinstance(metadata, dict) else {}
    game = chess.pgn.read_game(__import__("io").StringIO(pgn_text))
    if game is None:
        raise ValueError("The PGN could not be parsed.")
    moves = list(game.mainline_moves())
    if len(moves) != len(analysis_results):
        raise ValueError(
            f"Analysis/PGN mismatch: {len(moves)} PGN plies but "
            f"{len(analysis_results)} analysis rows. The game was not saved."
        )
    headers = dict(game.headers)
    side = _user_side(headers, username, metadata)
    game_key, chesscom_id = _game_identity(pgn_text, metadata)
    result_label, score_points = _game_result(headers, side)
    user_metrics = _move_metrics(analysis_results, side)
    opponent_side = "Black" if side == "White" else "White"
    opponent_metrics = _move_metrics(analysis_results, opponent_side)

    # Keep the full move-level analysis, but strip unknown non-JSON objects.
    clean_results = []
    for row in analysis_results:
        if not isinstance(row, dict):
            raise ValueError("Analysis contains an invalid move row.")
        clean = {}
        for key, value in row.items():
            if value is None or isinstance(value, (str, int, float, bool)):
                clean[str(key)] = value
            elif isinstance(value, (list, tuple)):
                clean[str(key)] = [v for v in value if v is None or isinstance(v, (str, int, float, bool))]
        clean_results.append(clean)

    opening = _safe_text(headers.get("Opening"))
    if not opening:
        eco_url = _safe_text(headers.get("ECOUrl"))
        match = re.search(r"/openings/([^?#]+)", eco_url, re.IGNORECASE)
        opening = re.sub(r"[-_]+", " ", match.group(1)).strip() if match else (
            f"Unclassified opening ({headers.get('ECO')})" if headers.get("ECO") else "Unclassified opening"
        )
    tactical_counts = Counter(
        _safe_text(item.get("pattern"), "Unknown")
        for item in (tactical_findings or [])
        if isinstance(item, dict) and item.get("side") == side
    )
    return {
        "schema_version": SCHEMA_VERSION,
        "game_key": game_key,
        "chesscom_game_id": chesscom_id or None,
        "chesscom_uuid": archive_game_uuid({**metadata, "pgn": pgn_text}) or None,
        "url": _safe_text(metadata.get("url")) or None,
        "date": _safe_text(headers.get("UTCDate") or headers.get("Date")) or None,
        "end_time": metadata.get("end_time"),
        "time_class": archive_time_class({**metadata, "pgn": pgn_text}),
        "rated": metadata.get("rated"),
        "username": _safe_text(username),
        "user_side": side,
        "white": _safe_text(headers.get("White")),
        "black": _safe_text(headers.get("Black")),
        "white_rating": (_finite_number(metadata["white"].get("rating")) if isinstance(metadata.get("white"), dict) else None) or _finite_number(headers.get("WhiteElo")),
        "black_rating": (_finite_number(metadata["black"].get("rating")) if isinstance(metadata.get("black"), dict) else None) or _finite_number(headers.get("BlackElo")),
        "user_result": result_label,
        "score_points": score_points,
        "opening": opening,
        "eco": _safe_text(headers.get("ECO")),
        "accuracy_model": ACCURACY_MODEL,
        "published_accuracies": {side: v for side in ("white","black")
            if isinstance(metadata.get("accuracies"),dict)
            and (v := _finite_number(metadata["accuracies"].get(side))) is not None and 0 <= v <= 100},
        "game_metrics": {
            "user": user_metrics,
            "opponent": opponent_metrics,
            "phases": _phase_metrics(pgn_text, analysis_results, side),
            "tactical_candidate_counts": dict(tactical_counts),
            "tactical_findings_are_candidates": True,
        },
        "initial_fen": game.board().fen(),
        "analysis_results": clean_results,
        "pgn_sha256": hashlib.sha256(pgn_text.encode("utf-8", "replace")).hexdigest(),
        "reviewed_at": _now(),
        "source": "Phoenix completed Stockfish review",
    }


_JSON_SPACE = re.compile(r"[ \r\n\t]*")


def _read_history(path, field):
    """Decode long top-level arrays one record at a time so Qt can run between rows.

    The standard decoder handles all keys and values. Fall back to its full
    document parser for unusual layouts or syntax errors, never a partial file.
    """
    text = path.read_text(encoding="utf-8")
    if len(text) < 512_000:
        return json.loads(text)
    decode = json.JSONDecoder().raw_decode

    def skip(pos):
        return _JSON_SPACE.match(text, pos).end()

    try:
        pos = skip(0)
        if text[pos] != "{":
            return json.loads(text)
        result = {}
        while True:
            name, pos = decode(text, skip(pos + 1))
            pos = skip(pos)
            if not isinstance(name, str) or text[pos] != ":":
                break
            pos = skip(pos + 1)
            if name == field and text[pos] == "[":
                rows = []
                pos = skip(pos + 1)
                if text[pos] != "]":
                    while True:
                        row, pos = decode(text, pos)
                        rows.append(row)
                        pos = skip(pos)
                        if text[pos] != ",":
                            break
                        pos = skip(pos + 1)
                if text[pos] != "]":
                    break
                result[name] = rows
                pos += 1
            else:
                result[name], pos = decode(text, pos)
            pos = skip(pos)
            if text[pos] == "}" and skip(pos + 1) == len(text):
                return result
            if text[pos] != ",":
                break
    except (IndexError, json.JSONDecodeError):
        pass
    return json.loads(text)


def _dump_payload(handle, payload):
    if not isinstance(payload, dict) or not ("games" in payload or "snapshots" in payload):
        # Preserve formatting and support for legacy non-Coach documents.
        json.dump(payload, handle, ensure_ascii=False, indent=2, allow_nan=False)
        return
    # Use the native encoder in bounded chunks for the large row arrays.
    # One large dumps() would hold the GIL through the entire history.
    handle.write("{")
    for index, (name, value) in enumerate(payload.items()):
        if index:
            handle.write(",")
        handle.write(json.dumps(name, ensure_ascii=False) + ":")
        if isinstance(value, list):
            handle.write("[")
            for i, row in enumerate(value):
                if i:
                    handle.write(",")
                handle.write(json.dumps(row, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
            handle.write("]")
        else:
            handle.write(json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
    handle.write("}")


def _atomic_write(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temp_name = None
    try:
        with tempfile.NamedTemporaryFile(
            "w", encoding="utf-8", newline="\n", dir=path.parent,
            prefix=path.name + ".", suffix=".tmp", delete=False
        ) as handle:
            temp_name = handle.name
            _dump_payload(handle, payload)
            handle.write("\n")
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp_name, path)
    finally:
        if temp_name and os.path.exists(temp_name):
            try:
                os.unlink(temp_name)
            except OSError:
                pass


def _file_version(path):
    """A missing or inaccessible file never authorizes a cache hit."""
    try:
        stat = path.stat()
    except OSError:
        return None
    return (path.absolute(), stat.st_dev, stat.st_ino, stat.st_size,
            stat.st_mtime_ns, stat.st_ctime_ns)


class _LastSummary:
    """One private JSON summary per operation and store. Never cache full games."""
    def __init__(self):
        self.entry = None

    def read(self, key):
        entry = self.entry
        if entry and entry[0] == key:
            return tuple(json.loads(entry[1]))
        return None

    def remember(self, key, value):
        if None in key:
            return
        try:
            encoded = json.dumps(value, ensure_ascii=True, allow_nan=False)
        except (ValueError, TypeError, RecursionError):
            return
        if len(encoded) <= 1_048_576:
            self.entry = (key, encoded)


def _archive_version(rows):
    # A repeated idle check can skip planning only for the same ordered
    # archive, including late games, aliases and corrected metadata.
    if not isinstance(rows, (list, tuple)):
        return None
    digest = hashlib.sha256()
    try:
        for row in rows:
            digest.update(json.dumps(row, ensure_ascii=True, allow_nan=False,
                                     separators=(",", ":")).encode("ascii"))
            digest.update(b"\n")
    except (ValueError, TypeError, RecursionError):
        return None
    return digest.digest()


class PlayerPerformanceStore:
    """Independent, atomic store for the coach; never edits other Phoenix JSON files."""
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self._info_summary = _LastSummary()
        self._settings_summary = _LastSummary()
        self._idle_check = None

    def _load(self) -> dict[str, Any]:
        try:
            payload = _read_history(self.path, "games")
        except FileNotFoundError:
            return {
                "schema_version": SCHEMA_VERSION,
                "username": "",
                "baseline": {"status": "not_started", "target_games": 100, "completed_games": 0, "game_keys": []},
                "games": [],
                "coach_sync": {"cycles": [], "last_cycle": None},
                "updated_at": None,
            }
        except (OSError, json.JSONDecodeError) as exc:
            raise RuntimeError(f"Coach database could not be read safely ({exc}). It was not overwritten.") from exc
        if not isinstance(payload, dict) or payload.get("schema_version") != SCHEMA_VERSION:
            raise RuntimeError("Unsupported or invalid coach database schema. The file was not overwritten.")
        if not isinstance(payload.get("games"), list) or not isinstance(payload.get("baseline"), dict):
            raise RuntimeError("Coach database structure is invalid. The file was not overwritten.")
        state = payload.get("coach_sync", {})
        if (not isinstance(state, dict) or not isinstance(state.get("cycles", []), list)
                or not isinstance(state.get("last_cycle"), (type(None), dict))
                or not isinstance(payload.get("snapshot_recovery", []), list)
                or any(not isinstance(g, dict) for g in payload["games"])):
            raise RuntimeError("Invalid Coach records or progress. The file was not overwritten.")
        for row in payload.get("snapshot_recovery", []):
            if (not isinstance(row, dict) or not isinstance(row.get("profile"), dict)
                    or not row.get("snapshot_id") or not row.get("profile_fingerprint")
                    or _safe_text(row["profile"].get("username")).casefold() != _safe_text(payload.get("username")).casefold()):
                raise RuntimeError("Invalid Coach recovery data. The file was not overwritten.")
        return payload

    def games(self) -> list[dict[str, Any]]:
        return list(self._load()["games"])

    def game_keys(self) -> set[str]:
        return self.keys_for_games(self.games())

    @staticmethod
    def keys_for_games(games) -> set[str]:
        return {str(row.get("game_key")) for row in games if isinstance(row, dict)}

    def training_info(self):
        version = _file_version(self.path)
        cached = self._info_summary.read((version,))
        if cached is not None:
            return cached
        games, _, state = self.dashboard_data()
        result = len(self.keys_for_games(games)), state["last_cycle"]
        if version == _file_version(self.path):
            self._info_summary.remember((version,), result)
        return result

    def dashboard_data(self):
        """One validated read per operation. No shared mutable store cache."""
        payload = self._load()
        return payload["games"], payload["baseline"], self._sync_state(payload)

    def add_game(self, record: dict[str, Any]) -> tuple[bool, int]:
        payload = self._load()
        result = self._stage_add_game(payload, record)
        _atomic_write(self.path, payload)
        return result

    @staticmethod
    def _stage_add_game(payload, record: dict[str, Any]) -> tuple[bool, int]:
        key = _safe_text(record.get("game_key")) if isinstance(record, dict) else ""
        if not key:
            raise ValueError("Game record is missing its unique key.")
        games = payload["games"]
        digest = record.get("pgn_sha256")
        aliases = record_aliases(record)
        existing = next((i for i, row in enumerate(games)
                         if isinstance(row, dict) and (
                             bool(aliases & record_aliases(row)) or
                             (digest and row.get("pgn_sha256") == digest)
                         )), None)
        if existing is not None:
            # A later, deliberate re-review refreshes that game; it never creates a duplicate.
            previous = games[existing]
            merged = dict(record)
            if str(previous.get("game_key", "")).startswith("chesscom:") and not key.startswith("chesscom:"):
                merged["game_key"] = previous["game_key"]
                merged["chesscom_game_id"] = previous.get("chesscom_game_id") or previous["game_key"].split(":", 1)[1]
                if previous.get("url"):
                    merged["url"] = previous["url"]
            if not merged.get("chesscom_uuid"):
                merged["chesscom_uuid"] = previous.get("chesscom_uuid")
            prior_refs = previous.get("published_accuracies")
            new_refs = merged.get("published_accuracies")
            if isinstance(prior_refs, dict) or isinstance(new_refs, dict):
                merged["published_accuracies"] = {**(prior_refs if isinstance(prior_refs, dict) else {}), **(new_refs if isinstance(new_refs, dict) else {})}
            games[existing] = merged
            inserted = False
        else:
            games.append(dict(record))
            inserted = True
        games.sort(key=lambda row: (str(row.get("date") or ""), str(row.get("reviewed_at") or "")))
        payload["games"] = games
        payload["updated_at"] = _now()
        if record.get("username"):
            payload["username"] = record["username"]
        return inserted, len(games)

    def set_baseline(
        self, status: str, target_games: int = 100, username: str = "",
        game_keys: list[str] | None = None,
    ) -> dict[str, Any]:
        payload = self._load()
        result = self._stage_set_baseline(payload, status, target_games, username, game_keys)
        _atomic_write(self.path, payload)
        return result

    @staticmethod
    def _stage_set_baseline(
        payload, status: str, target_games: int = 100, username: str = "",
        game_keys: list[str] | None = None,
    ) -> dict[str, Any]:
        if status not in {"not_started", "in_progress", "completed", "failed"}:
            raise ValueError("Invalid baseline status.")
        previous = payload.get("baseline", {})
        keys = game_keys if game_keys is not None else previous.get("game_keys", [])
        keys = sorted({str(key) for key in keys if key})
        payload["baseline"] = {
            "status": status,
            "target_games": max(0, int(target_games)),
            "completed_games": len(keys),
            "game_keys": keys,
            "updated_at": _now(),
        }
        if username:
            payload["username"] = username
        payload["updated_at"] = _now()
        return dict(payload["baseline"])

    def baseline(self) -> dict[str, Any]:
        return dict(self._load()["baseline"])

    def coach_sync_state(self) -> dict[str, Any]:
        """Return persisted automatic-sync history without mutating older databases."""
        return self._sync_state(self._load())

    @staticmethod
    def _sync_state(payload) -> dict[str, Any]:
        state = payload.get("coach_sync", {})
        if not isinstance(state, dict):
            state = {}
        cycles = state.get("cycles", [])
        if not isinstance(cycles, list):
            cycles = []
        return {
            "cycles": list(cycles),
            "last_cycle": state.get("last_cycle"),
            "scope_game_keys": list(state.get("scope_game_keys", [])),
            "scope_latest_end_time": int(state.get("scope_latest_end_time", 0) or 0),
        }

    def save_coach_sync_cycle(self, cycle: dict[str, Any]) -> dict[str, Any]:
        payload = self._load()
        result = self._stage_save_coach_sync_cycle(payload, cycle)
        _atomic_write(self.path, payload)
        return result

    @staticmethod
    def _stage_save_coach_sync_cycle(payload, cycle: dict[str, Any]) -> dict[str, Any]:
        """Persist the latest cycle snapshot atomically in this profile's own database."""
        if not isinstance(cycle, dict):
            raise ValueError("Invalid Coach sync cycle.")
        state = payload.get("coach_sync", {})
        if not isinstance(state, dict):
            state = {}
        cycles = state.get("cycles", [])
        if not isinstance(cycles, list):
            cycles = []
        snapshot = dict(cycle)
        snapshot.setdefault("updated_at", _now())
        cycle_id = _safe_text(snapshot.get("cycle_id"))
        if cycle_id:
            existing = next((i for i, row in enumerate(cycles)
                             if isinstance(row, dict) and row.get("cycle_id") == cycle_id), None)
            if existing is None:
                cycles.append(snapshot)
            else:
                cycles[existing] = snapshot
        else:
            cycles.append(snapshot)
        state = {
            "cycles": cycles[-100:],
            "last_cycle": snapshot,
            "scope_game_keys": list(snapshot.get("scope_game_keys", state.get("scope_game_keys", []))),
            "scope_latest_end_time": int(snapshot.get("scope_latest_end_time", state.get("scope_latest_end_time", 0)) or 0),
        }
        payload["coach_sync"] = state
        payload["updated_at"] = _now()
        return dict(snapshot)

    def _owned_payload(self, username):
        payload = self._load()
        if any(_safe_text(owner).casefold() not in ("", username.casefold())
               for owner in [payload.get("username"), *(g.get("username") for g in payload["games"])]):
            raise ValueError("Coach file belongs to another player.")
        return payload

    def prepare_cycle(self, username, rows, cycle_id, started):
        """Plan against the latest committed view, including reviews during fetch."""
        archive = _archive_version(rows)
        version = _file_version(self.path)
        check = (username.casefold(), version, archive)
        if self._idle_check == check:
            return None
        payload = self._owned_payload(username)
        state = self._sync_state(payload)
        last = state["last_cycle"] or {}
        plan = plan_coach_cycle(rows, state, payload["games"])
        pending = plan["pending_game_keys"]
        if (last.get("sync_version") == SYNC_VERSION
                and set(last.get("scope_game_keys", [])) == set(plan["scope_game_keys"])
                and not last.get("pending_game_keys") and not pending):
            if archive is not None and version is not None and version == _file_version(self.path):
                self._idle_check = check
            return None
        cycle = {key: plan[key] for key in (
            "scope_game_keys", "scope_latest_end_time", "identity_aliases",
            "baseline_game_keys", "baseline_latest_end_time", "baseline_floor_end_time")}
        cycle.update(sync_version=SYNC_VERSION, username=username, cycle_id=cycle_id,
                     started_at=started, status="running" if pending else "idle",
                     completed=0, failed=0, total=len(pending), completed_game_keys=[],
                     pending_game_keys=pending)
        self._stage_save_coach_sync_cycle(payload, cycle)
        target = len(plan["baseline_game_keys"])
        keys = plan["baseline_completed_keys"]
        self._stage_set_baseline(payload, "completed" if len(keys) >= target else "in_progress",
                                 target, username, keys)
        _atomic_write(self.path, payload)
        return plan

    def finish_cycle(self, username, cycle_id, failed, *, paused=False):
        """Only touch this cycle. A queued last game may have committed already."""
        payload = self._owned_payload(username)
        last = self._sync_state(payload)["last_cycle"] or {}
        if last.get("cycle_id") != cycle_id or last.get("status") != "running":
            return
        partial = paused or failed or last.get("pending_game_keys")
        self._stage_save_coach_sync_cycle(payload, dict(
            last, status="partial" if partial else "completed", failed=failed, updated_at=_now()))
        _atomic_write(self.path, payload)

    def _stage_progress(self, payload, username, last, known):
        if last.get("sync_version") != SYNC_VERSION:
            return
        baseline = set(last["baseline_game_keys"])
        aliases = last.get("identity_aliases", {})
        known.update(payload["baseline"].get("game_keys", []))
        known.update(aliases.get(k, k) for k in tuple(known))
        done = baseline & known
        self._stage_set_baseline(payload, "completed" if done == baseline else "in_progress",
                                 len(baseline), username, sorted(done))

    def refresh_baseline(self, username):
        payload = self._owned_payload(username)
        last = self._sync_state(payload)["last_cycle"] or {}
        if last.get("sync_version") == SYNC_VERSION:
            self._stage_progress(payload, username, last, self.keys_for_games(payload["games"]))
            _atomic_write(self.path, payload)

    def commit_review(self, username, record, snapshots, *, cycle_id=None, key=None,
                      failed=0, final=False):
        """The game, pending list and baseline share one atomic commit point."""
        payload = self._owned_payload(username)
        if _safe_text(record.get("username")).casefold() != username.casefold():
            raise ValueError("Review belongs to another player.")
        last = self._sync_state(payload)["last_cycle"] or {}
        if cycle_id:
            if (last.get("cycle_id") != cycle_id or last.get("status") != "running"
                    or key not in last["pending_game_keys"] or key != record.get("game_key")):
                raise ValueError("This game is no longer pending in the selected training cycle.")
            completed = [*last["completed_game_keys"], key]
            pending = [k for k in last["pending_game_keys"] if k != key]
            status = ("partial" if failed or pending else "completed") if final else "running"
            last = self._stage_save_coach_sync_cycle(payload, dict(
                last, completed_game_keys=completed, pending_game_keys=pending,
                completed=len(completed), failed=failed, status=status, updated_at=_now()))
        self._stage_add_game(payload, record)
        keys = self.keys_for_games(payload["games"])
        self._stage_progress(payload, username, last, keys | record_aliases(record))

        # Keep the latest snapshot in the main transaction until the next save
        # confirms delivery. A crash on either side of the second replace is safe.
        reason = "automatic_coach_sync" if cycle_id else "game_review"
        history = None
        warning = ""
        try:
            history = snapshots.snapshots()
        except Exception as exc:
            warning = str(exc)
        pending_rows = payload.get("snapshot_recovery", [])
        if history and pending_rows:
            pending_rows = snapshots.undelivered(history, pending_rows)
        previous = pending_rows or history
        try:
            profile = build_player_profile(payload["games"], username)
            snapshot = snapshots.make_snapshot(profile, reason)
            if (not previous or previous[-1].get("profile_fingerprint") != snapshot["profile_fingerprint"]
                    or previous[-1].get("reason") != reason):
                pending_rows.append(snapshot)
        except Exception as exc:
            warning = str(exc)
        if pending_rows:
            payload["snapshot_recovery"] = pending_rows
        else:
            payload.pop("snapshot_recovery", None)
        _atomic_write(self.path, payload)
        if history is not None and pending_rows:
            try:
                snapshots.deliver(history, pending_rows)
            except Exception as exc:
                warning = str(exc)
        return len(keys), warning

    def fetch_settings(self, username, snapshots):
        # The recovery journal can be replayed if either file changes.
        # Never remember a warning or a delivery that changed the file.
        def version():
            return username.casefold(), _file_version(self.path)

        stamp = version()
        history_version = _file_version(snapshots.path)
        cached = (self._settings_summary.read(stamp)
                  or self._settings_summary.read(stamp + (history_version,)))
        if cached is not None:
            return cached
        payload = self._owned_payload(username)
        warning = ""
        pending = payload.get("snapshot_recovery", [])
        if pending:
            try:
                snapshots.deliver(snapshots.snapshots(), pending)
            except Exception as exc:
                warning = str(exc)
        state = self._sync_state(payload)
        last = state["last_cycle"] or {}
        fresh = not last and not state["cycles"]
        floor = int(last.get("baseline_floor_end_time") or 0) if last.get("sync_version") == SYNC_VERSION else 0
        result = fresh, floor, warning
        if not warning and stamp == version():
            if not pending:
                self._settings_summary.remember(stamp, result)
            elif history_version == _file_version(snapshots.path):
                self._settings_summary.remember(stamp + (history_version,), result)
        return result


class PlayerProfileSnapshotStore:
    """Append-only profile history with duplicate snapshot suppression."""
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self._summary = _LastSummary()

    def _dashboard_summary(self, username):
        version = _file_version(self.path)
        key = (username.casefold(), version, ACCURACY_MODEL)
        cached = self._summary.read(key)
        if cached is not None:
            return cached
        history = self.snapshots()
        valid = [x for x in history if isinstance(x, dict) and isinstance(x.get("profile"), dict)
                 and _safe_text(x["profile"].get("username")).casefold() == username.casefold()]
        compatible = [x for x in valid if x["profile"].get("accuracy", {}).get("model") == ACCURACY_MODEL]
        endpoints = [compatible[0], compatible[-1]] if len(compatible) >= 2 else []
        result = len(valid), endpoints
        if version == _file_version(self.path):
            self._summary.remember(key, result)
        return result

    @staticmethod
    def undelivered(history, pending):
        # A temporary read error can leave an already delivered prefix in
        # recovery. Match complete rows, including creation time, on retry.
        if not pending or not history:
            return pending
        if history[-1] == pending[-1]:
            return []
        candidates = {row.get("snapshot_id"): row for row in history}
        return [row for row in pending if candidates.get(row["snapshot_id"]) != row]

    def deliver(self, history, pending):
        missing = self.undelivered(history, pending)
        if missing:
            _atomic_write(self.path, {"schema_version": SCHEMA_VERSION, "snapshots": history + missing})

    def snapshots(self) -> list[dict[str, Any]]:
        try:
            payload = _read_history(self.path, "snapshots")
        except FileNotFoundError:
            return []
        except (OSError, json.JSONDecodeError) as exc:
            raise RuntimeError(f"Snapshot history could not be read safely ({exc}); it was not overwritten.") from exc
        if not isinstance(payload, dict) or payload.get("schema_version") != SCHEMA_VERSION or not isinstance(payload.get("snapshots"), list):
            raise RuntimeError("Snapshot history has an unsupported or invalid structure; it was not overwritten.")
        if not all(isinstance(row, dict) for row in payload["snapshots"]):
            raise RuntimeError("Invalid snapshot records. The file was not overwritten.")
        return list(payload["snapshots"])

    @staticmethod
    def make_snapshot(profile, reason):
        games_count = int(profile.get("games", 0))
        # Ignore the volatile generation timestamp when detecting an unchanged
        # profile, otherwise identical refreshes would create noisy snapshots.
        stable_profile = {k: v for k, v in profile.items() if k != "generated_at"}
        fingerprint = hashlib.sha256(
            json.dumps(stable_profile, sort_keys=True, ensure_ascii=False).encode("utf-8")
        ).hexdigest()
        snapshot = {
            "snapshot_id": hashlib.sha256(
                f"{games_count}|{fingerprint}|{reason}".encode()
            ).hexdigest()[:20],
            "created_at": _now(),
            "reason": reason,
            "games": games_count,
            "profile_fingerprint": fingerprint,
            "profile": profile,
        }
        return snapshot

    def add_snapshot(self, profile: dict[str, Any], reason: str = "game_review") -> int:
        snapshot = self.make_snapshot(profile, reason)
        fingerprint = snapshot["profile_fingerprint"]
        rows = self.snapshots()
        if rows and rows[-1].get("profile_fingerprint") == fingerprint and rows[-1].get("reason") == reason:
            return len(rows)
        rows.append(snapshot)
        _atomic_write(self.path, {"schema_version": SCHEMA_VERSION, "snapshots": rows})
        return len(rows)


def build_player_profile(games: list[dict[str, Any]], username: str = "") -> dict[str, Any]:
    """Aggregate only saved game records; metrics retain sample counts and limitations."""
    valid = [g for g in games if isinstance(g, dict) and isinstance(g.get("game_metrics"), dict)]
    all_moves = []
    for game in valid:
        rows = game.get("analysis_results", [])
        side = game.get("user_side")
        all_moves.extend(row for row in rows if isinstance(row, dict) and row.get("player") == side)
    # Aggregate move rows directly because a player's colour can differ per game.
    classifications = Counter(_safe_text(row.get("classification"), "Unclassified") for row in all_moves)
    cpls = [max(0.0, min(2000.0, v)) for row in all_moves
            if (v := _finite_number(row.get("centipawn_loss"))) is not None]
    accuracy_values = accuracy_summary(all_moves)
    scored = [g for g in valid if g.get("score_points") is not None]
    wins = sum(g.get("user_result") == "Win" for g in valid)
    draws = sum(g.get("user_result") == "Draw" for g in valid)
    losses = sum(g.get("user_result") == "Loss" for g in valid)

    phase_rows: dict[str, list[dict[str, Any]]] = {p.lower(): [] for p in VALID_PHASES}
    tactical = Counter()
    openings: dict[str, dict[str, Any]] = defaultdict(lambda: {"games": 0, "wins": 0, "score_sum": 0.0, "scored": 0})
    for game in valid:
        phases = _record_phase_metrics(game)
        for phase in phase_rows:
            phase_data = phases.get(phase, {})
            # Per-game values are averaged at game level to avoid long games dominating phase trends.
            if phase_data.get("accuracy_pct") is not None:
                phase_rows[phase].append(phase_data)
        tactical.update(game.get("game_metrics", {}).get("tactical_candidate_counts", {}))
        name = _safe_text(game.get("opening"), "Unclassified opening")
        row = openings[name]
        row["games"] += 1
        row["wins"] += game.get("user_result") == "Win"
        if game.get("score_points") is not None:
            row["score_sum"] += float(game["score_points"])
            row["scored"] += 1

    phase_profile = {}
    for phase, rows in phase_rows.items():
        values = [float(r["accuracy_pct"]) for r in rows if _finite_number(r.get("accuracy_pct")) is not None]
        phase_profile[phase] = {
            "games_with_data": len(values),
            "average_accuracy_pct": round(math.fsum(values) / len(values), 2) if values else None,
            "average_cpl": round(math.fsum(float(r["average_centipawn_loss"]) for r in rows if _finite_number(r.get("average_centipawn_loss")) is not None) /
                                 len([r for r in rows if _finite_number(r.get("average_centipawn_loss")) is not None]), 2)
                if any(_finite_number(r.get("average_centipawn_loss")) is not None for r in rows) else None,
        }

    weakness_labels = sorted(
        ((label, count) for label, count in classifications.items() if label in ERROR_LABELS),
        key=lambda pair: (-pair[1], pair[0])
    )
    recommendations = []
    if classifications["Blunder"]:
        recommendations.append({"priority": "High", "focus": "Blunder prevention", "evidence": f"{classifications['Blunder']} blunders across {len(valid)} reviewed games.", "action": "Before each move, check opponent checks, captures and threats."})
    if classifications["Mistake"] + classifications["Inaccuracy"]:
        recommendations.append({"priority": "High", "focus": "Move safety and calculation", "evidence": f"{classifications['Mistake']} mistakes and {classifications['Inaccuracy']} inaccuracies.", "action": "Practise candidate-move calculation and verify the opponent's strongest reply."})
    if phase_profile["endgame"]["average_accuracy_pct"] is not None and phase_profile["opening"]["average_accuracy_pct"] is not None and phase_profile["endgame"]["average_accuracy_pct"] < phase_profile["opening"]["average_accuracy_pct"] - 8:
        recommendations.append({"priority": "Medium", "focus": "Endgame technique", "evidence": "Endgame accuracy is at least 8 points below opening accuracy.", "action": "Practise king activity, pawn races and basic rook/pawn endings."})
    if tactical:
        most_common = tactical.most_common(3)
        recommendations.append({"priority": "Medium", "focus": "Tactical pattern review", "evidence": "Detector candidate motifs: " + ", ".join(f"{name} ({count})" for name, count in most_common) + ".", "action": "Review these candidate positions and verify each with the Stockfish line."})
    if not recommendations:
        recommendations.append({"priority": "Starter", "focus": "Build a reliable sample", "evidence": "Not enough repeated error evidence for a targeted weakness yet.", "action": "Review more games; the coach will personalise this plan as evidence accumulates."})

    opening_profile = [
        {"opening": name, **stats, "score_pct": round(100 * stats["score_sum"] / stats["scored"], 2) if stats["scored"] else None}
        for name, stats in openings.items()
    ]
    opening_profile.sort(key=lambda row: (-row["games"], row["opening"].casefold()))
    return {
        "schema_version": SCHEMA_VERSION,
        "username": username or (valid[-1].get("username") if valid else ""),
        "generated_at": _now(),
        "games": len(valid),
        "results": {"wins": wins, "draws": draws, "losses": losses, "scored_games": len(scored),
                    "score_pct": round(100 * math.fsum(float(g["score_points"]) for g in scored) / len(scored), 2) if scored else None},
        "user_moves": len(all_moves),
        "accuracy": {"label": "Phoenix position-sensitive accuracy v2 (not Chess.com CAPS2)",
                     "model": ACCURACY_MODEL,
                     "formula": ACCURACY_FORMULA,
                     "accuracy_pct": round(accuracy_values["score"], 2) if accuracy_values["score"] is not None else None,
                     "sample_moves": accuracy_values["count"]},
        "average_centipawn_loss": round(math.fsum(cpls) / len(cpls), 2) if cpls else None,
        "cpl_sample_moves": len(cpls),
        "classification_counts": dict(classifications),
        "weakness_signals": [{"classification": label, "count": count} for label, count in weakness_labels],
        "phase_performance": phase_profile,
        "tactical_candidate_counts": dict(tactical),
        "opening_performance": opening_profile,
        "recommendations": recommendations,
        "limitations": [
            "Accuracy is Phoenix's position-sensitive v2 estimate, not Chess.com's proprietary CAPS2.",
            "Opening ends after move 10; endgame uses a documented material heuristic, so phase boundaries are approximate.",
            "Tactical detector results are candidate motifs and must be checked against Stockfish.",
            "Playing strength/Elo is not estimated from these metrics; no official rating claim is made.",
            "Only games with completed Phoenix Stockfish analysis are included.",
        ],
    }



# Dashboard calculations are separate from the saved profile format. Old games
# and snapshots remain readable and the archive/training planner is unchanged.
def _chronological_key(game):
    ts = _finite_number(game.get("end_time"))
    if not ts:
        try:
            ts = datetime.strptime(str(game.get("date")), "%Y.%m.%d").replace(tzinfo=timezone.utc).timestamp()
        except (ValueError, TypeError):
            ts = 0
    numeric = str(game.get("game_key", "")).removeprefix("chesscom:")
    return (ts, int(numeric) if numeric.isdigit() else 0, str(game.get("reviewed_at", "")))


def coach_games(games, username, side="All", speed="All"):
    unique = {}
    for game in games:
        if not isinstance(game, dict) or _safe_text(game.get("username")).casefold() != username.casefold():
            continue
        if game.get("user_side") not in ("White", "Black") or not isinstance(game.get("game_metrics"), dict):
            continue
        if side != "All" and game["user_side"] != side:
            continue
        if speed != "All" and _safe_text(game.get("time_class"), "unknown").lower() != speed.lower():
            continue
        key = game.get("game_key")
        if key:
            unique[key] = game
    return sorted(unique.values(), key=_chronological_key)


def _user_rows(game):
    return [r for r in game.get("analysis_results", []) if isinstance(r, dict)
            and r.get("player") == game["user_side"]]


def accuracy_history_points(games):
    """One point per filtered, unique saved game in chronological order.

    Use the same accuracy model as Game Review; never mix in the opponent's
    moves, the old aggregate profile value or Chess.com's published accuracy.
    """
    points = []
    for index, game in enumerate(sorted(games, key=_chronological_key), 1):
        rows = game.get("analysis_results")
        user_rows = [r for r in rows if isinstance(r, dict)
                     and r.get("player") == game["user_side"]] if isinstance(rows, list) else []
        score = _finite_number(accuracy_summary(user_rows)["score"])
        if score is None:
            # Some older records may retain only a compatible per-game score.
            # Never treat an incompatible legacy score as a current estimate.
            metrics = game.get("game_metrics", {}).get("user")
            if isinstance(metrics, dict) and metrics.get("accuracy_model") == ACCURACY_MODEL:
                score = _finite_number(metrics.get("accuracy_pct"))
        if score is not None and not 0 <= score <= 100:
            score = None
        date_text = "Unknown date"
        timestamp = _finite_number(game.get("end_time"))
        if timestamp is not None and timestamp > 0:
            try:
                date_text = datetime.fromtimestamp(timestamp, timezone.utc).strftime("%d %b %Y %H:%M UTC")
            except (ValueError, OSError, OverflowError):
                pass
        if date_text == "Unknown date":
            try:
                date_text = datetime.strptime(str(game.get("date")), "%Y.%m.%d").strftime("%d %b %Y")
            except (ValueError, TypeError):
                pass
        opponent = game.get("black" if game["user_side"] == "White" else "white")
        # Equal weight per game, not per move. The first nine points use
        # the available prefix; unavailable scores remain gaps, not zeroes.
        window = [p["accuracy"] for p in points[-9:] if p["accuracy"] is not None]
        if score is not None:
            window.append(score)
        points.append({
            "index": index, "key": game.get("game_key"), "date": date_text,
            "opponent": _safe_text(opponent) or "Unknown opponent",
            "side": game["user_side"], "speed": _safe_text(game.get("time_class")) or "Unknown",
            "result": _safe_text(game.get("user_result")) or "Unknown",
            "accuracy": score,
            "rolling": math.fsum(window) / len(window) if score is not None else None,
            "rolling_sample": len(window) if score is not None else 0,
        })
    return points


def _statistics(games):
    rows = [r for g in games for r in _user_rows(g)]
    cpl = [max(0., min(2000., v)) for r in rows if (v := _finite_number(r.get("centipawn_loss"))) is not None]
    counts = Counter(r.get("classification") or "Unclassified" for r in rows)
    scored = [v for g in games if (v := _finite_number(g.get("score_points"))) in (0., .5, 1.)]
    return {"games":len(games), "moves":len(rows), "samples":len(cpl),
            "wins":sum(g.get("user_result") == "Win" for g in games),
            "draws":sum(g.get("user_result") == "Draw" for g in games),
            "losses":sum(g.get("user_result") == "Loss" for g in games),
            "score":100*sum(scored)/len(scored) if scored else None,
            "accuracy":accuracy_summary(rows)["score"],
            "cpl":sum(cpl)/len(cpl) if cpl else None,
            "counts":counts,
            "errors":100*sum(counts[k] for k in SEVERE_LABELS)/len(rows) if rows else None,
            "blunders":100*counts["Blunder"]/len(rows) if rows else None}


def _performance_elo(games):
    # Estimate a rating from results against actual opponents, within one pool.
    # Solve expected Elo score vs the individual opponent ratings by bisection.
    pairs = []
    for g in games:
        opponent = "black_rating" if g["user_side"] == "White" else "white_rating"
        r, s = _finite_number(g.get(opponent)), _finite_number(g.get("score_points"))
        if r is not None and 0 < r <= 4000 and s in (0., .5, 1.) and g.get("rated") is not False:
            pairs.append((r, s))
    if len(pairs) < 10:
        return None, len(pairs)
    actual = sum(s for _, s in pairs)/len(pairs)
    if not 0 < actual < 1:
        return None, len(pairs)
    low, high = -1000., 5000.
    for _ in range(50):
        mid = (low+high)/2
        expectation = sum(1/(1+10**((r-mid)/400)) for r,_ in pairs)/len(pairs)
        if expectation < actual:
            low = mid
        else:
            high = mid
    return round((low+high)/2), len(pairs)


def _phase_report(games):
    result = {}
    all_phases = [_record_phase_metrics(g) for g in games]
    for phase in ("opening","middlegame","endgame"):
        entries = [p.get(phase,{}) for p in all_phases]
        entries = [e for e in entries if isinstance(e, dict) and (_finite_number(e.get("move_count")) or 0)>0]
        moves = sum(int(e["move_count"]) for e in entries)
        counts = Counter()
        for e in entries:
            counts.update(e.get("classification_counts",{}))
        def mean(field):
            values = [v for e in entries if (v := _finite_number(e.get(field))) is not None]
            return sum(values)/len(values) if values else None
        result[phase] = {"games":len(entries),"moves":moves,"accuracy":mean("accuracy_pct"),
                         "cpl":mean("average_centipawn_loss"),"counts":counts,
                         "errors":100*sum(counts[k] for k in SEVERE_LABELS)/moves if moves else None}
    return result


def accuracy_benchmark(games):
    """Compare paired estimates for games carrying a published reference; never tune to it."""
    errors = []
    for game in games:
        refs = game.get("published_accuracies")
        if not isinstance(refs, dict):
            continue
        side = game.get("user_side")
        if side not in ("White", "Black"):
            continue
        ref = _finite_number(refs.get(side.lower()))
        if ref is None or not 0 <= ref <= 100:
            continue
        rows = _user_rows(game)
        # Both models must use the same complete set of moves.
        cpls = [_finite_number(r.get("centipawn_loss")) for r in rows]
        if not rows or any(c is None for c in cpls):
            continue
        current = accuracy_summary(rows)
        if current["count"] != len(rows):
            continue
        old = math.fsum(100 * math.exp(-max(0,min(2000,c))/100) for c in cpls)/len(cpls)
        errors.append((abs(old-ref), abs(current["score"]-ref)))
    n = len(errors)
    return {"count": n, "old_mae": math.fsum(a for a,b in errors)/n if n else None,
            "new_mae": math.fsum(b for a,b in errors)/n if n else None}


def coach_report(games):
    overall = _statistics(games)
    by_side = {s:_statistics([g for g in games if g["user_side"]==s]) for s in ("White","Black")}
    speeds = sorted({g.get("time_class") or "unknown" for g in games})
    by_speed = {}
    for speed in speeds:
        group = [g for g in games if (g.get("time_class") or "unknown")==speed]
        by_speed[speed] = _statistics(group)
        by_speed[speed]["elo"], by_speed[speed]["elo_n"] = _performance_elo(group) if speed in ("bullet","blitz","rapid","daily") else (None,0)
    grouped = defaultdict(list)
    for g in games:
        grouped[(g.get("opening") or "Unclassified opening",g["user_side"])].append(g)
    openings = [(name,side,_statistics(group)) for (name,side),group in grouped.items()]
    openings.sort(key=lambda item:(-item[2]["games"],item[0],item[1]))
    phases = _phase_report(games)
    rows = [r for g in games for r in _user_rows(g)]
    signals = {}
    for field, name in (("missed_win","Missed winning chances"),("allowed_mate","Allowed forced mate"),
                        ("lost_material","Material loss flagged"),("brilliant_candidate","Sound sacrifice candidates"),
                        ("great_candidate","Strong move candidates"),("tricky_candidate","Tactical threat candidates")):
        observed = [r[field] for r in rows if isinstance(r.get(field),bool)]
        signals[name] = (sum(observed),len(observed))
    flags = overall["counts"]
    advice = []
    for label, action in (("Blunder","Check opponent threats, checks and captures before committing."),
                          ("Mistake","Calculate the opponent's strongest reply before choosing a move."),
                          ("Miss","Look for forcing moves before settling for a quiet move."),
                          ("Inaccuracy","Compare two candidate moves and improve piece activity.")):
        if flags[label]:
            advice.append((label, flags[label], action))
    advice.sort(key=lambda x:-x[1])
    weak_phases = [(p,s) for p,s in phases.items() if s["games"]>=5 and s["moves"]>=30 and s["errors"] is not None]
    weak_phase = max(weak_phases,key=lambda x:x[1]["errors"])[0] if weak_phases else None
    weak_openings = [(n,s,v) for n,s,v in openings if v["games"]>=5 and v["errors"] is not None and not n.startswith("Unclassified")]
    weak_opening = max(weak_openings,key=lambda x:x[2]["errors"],default=None)
    # Equal non-overlapping groups; exclude games without any known date.
    dated = [g for g in games if _chronological_key(g)[0]>0]
    n = min(20,len(dated)//2)
    comparison = (_statistics(dated[-2*n:-n]), _statistics(dated[-n:])) if n>=5 else None
    trend = []
    for i in range(0,len(dated),10):
        stat = _statistics(dated[i:i+10])
        trend.append((min(i+10,len(dated)),stat))
    return dict(overall=overall,by_side=by_side,by_speed=by_speed,openings=openings,phases=phases,
                signals=signals,advice=advice,weak_phase=weak_phase,weak_opening=weak_opening,
                comparison=comparison,trend=trend,benchmark=accuracy_benchmark(games))


def coach_practice_puzzles(games, focus="All mistakes", limit=10):
    """Recover playable positions from saved UCI moves, with full legality checks.
    Legacy games without initial FEN use standard initial setup, verified by SAN.
    No new engine analysis, no modified game records.
    """
    if chess is None:
        return []
    entries = []
    seen = set()
    for g in reversed(games):
        try:
            board = chess.Board(g.get("initial_fen") or chess.STARTING_FEN)
            game_entries = []
            for index,row in enumerate(g.get("analysis_results",[]),1):
                if not isinstance(row,dict) or int(row.get("ply",index))!=index:
                    raise ValueError("incomplete review")
                mover = "White" if board.turn else "Black"
                move = chess.Move.from_uci(row["played_move_uci"])
                if mover != row.get("player") or move not in board.legal_moves or board.san(move)!=row.get("played_move"):
                    raise ValueError("saved move sequence mismatch")
                phase = _phase_for_board(board).lower()
                label = row.get("classification")
                selected = focus=="All mistakes" or focus==label or focus==phase.title()
                if mover==g["user_side"] and label in ERROR_LABELS and selected:
                    try:
                        best = chess.Move.from_uci(row["best_move_uci"])
                        if best in board.legal_moves and best!=move:
                            line_board = board.copy()
                            line = []
                            san = []
                            raw = row.get("best_line_uci")
                            if not isinstance(raw,list) or not raw or raw[0]!=best.uci():
                                raw = [best.uci()]
                            for uci in raw[:12]:
                                candidate = chess.Move.from_uci(uci)
                                if candidate not in line_board.legal_moves:
                                    break
                                san.append(line_board.san(candidate))
                                line.append(uci)
                                line_board.push(candidate)
                            if line:
                                game_entries.append({
                                    "puzzle_id":f"{g['game_key']}:{index}", "game_key":g["game_key"],
                                    "source_kind":"review", "source_game":f"{g.get('white','White')} vs {g.get('black','Black')} ({g.get('date') or 'Date unknown'})",
                                    "fen":board.fen(),"orientation":board.turn,
                                    "best_move_uci":best.uci(),"best_move":board.san(best),
                                    "best_line":" ".join(san),"best_line_uci":line,"best_line_plies":len(line),
                                    "played_move":board.san(move),"classification":label,"move_number":board.fullmove_number,
                                    "player":mover,"centipawn_loss":row.get("centipawn_loss"),
                                    "_training_themes":[phase.title(),label],
                                    "why":row.get("explanation") or "Follow the stored Stockfish continuation.",
                                })
                    except (KeyError, TypeError, ValueError):
                        pass
                board.push(move)
            # Do not use even early positions from a mismatched legacy game.
            for puzzle in game_entries:
                key = (" ".join(puzzle["fen"].split()[:4]),puzzle["best_move_uci"])
                if key not in seen:
                    seen.add(key)
                    entries.append(puzzle)
        except (KeyError, TypeError, ValueError, AttributeError):
            continue
    severity = {"Blunder":3,"Miss":3,"Mistake":2,"Inaccuracy":1}
    entries.sort(key=lambda p:(-severity[p["classification"]], -(_finite_number(p.get("centipawn_loss")) or 0)))
    return entries[:limit]

def _number(value, suffix="", digits=1):
    return f"{value:.{digits}f}{suffix}" if value is not None else "—"


class AccuracyHistoryChart(QWidget):
    """Responsive, read-only graph using only already-trained game records."""

    def __init__(self, detail_label, parent=None):
        super().__init__(parent)
        self.points = []
        self.hover_index = None
        self.detail_label = detail_label
        self.setMinimumHeight(245)
        self.setMouseTracking(True)

    def set_points(self, points):
        self.points = list(points)
        self.hover_index = None
        self._show_detail()
        self.update()

    def _plot(self):
        return QRectF(52, 16, max(1, self.width() - 74), max(1, self.height() - 56))

    def _x(self, index, area):
        if len(self.points) <= 1:
            return area.center().x()
        return area.left() + area.width() * index / (len(self.points) - 1)

    def _show_detail(self):
        if not self.points:
            self.detail_label.setText("No trained games match this profile and filters.")
            return
        i = self.hover_index if self.hover_index is not None else len(self.points) - 1
        point = self.points[i]
        self.detail_label.setText(
            f"Game {point['index']} of {len(self.points)} · {point['date']} · "
            f"{point['side']} vs {point['opponent']} · {point['speed'].title()} · "
            f"{point['result']}\n"
            f"Accuracy: {_number(point['accuracy'], '%')}   |   "
            f"Rolling average: {_number(point['rolling'], '%')} "
            f"({point['rolling_sample']} scored games in window)"
        )

    def mouseMoveEvent(self, event):
        area = self._plot()
        hovered = None
        position = event.position()
        if self.points and area.contains(position):
            ratio = (position.x() - area.left()) / area.width()
            hovered = max(0, min(len(self.points)-1, int(round(ratio * (len(self.points)-1)))))
        if hovered != self.hover_index:
            self.hover_index = hovered
            self._show_detail()
            self.update()

    def leaveEvent(self, event):
        self.hover_index = None
        self._show_detail()
        self.update()
        super().leaveEvent(event)

    def paintEvent(self, event):
        painter = QPainter(self)
        try:
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            painter.fillRect(self.rect(), QColor("#252a26"))
            area = self._plot()
            for value in (0, 25, 50, 75, 100):
                y = area.bottom() - area.height() * value / 100
                painter.setPen(QColor("#424c44"))
                painter.drawLine(QPointF(area.left(), y), QPointF(area.right(), y))
                painter.setPen(QColor("#c0c9c0"))
                painter.drawText(5, int(y)+4, f"{value}%")
            n = len(self.points)
            if not any(p["accuracy"] is not None for p in self.points):
                painter.setPen(QColor("#c0c9c0"))
                painter.drawText(area, Qt.AlignmentFlag.AlignCenter, "No saved accuracy values yet")
            else:
                # Pale blue: each game. Green: rolling average. Missing games
                # break both lines, never connecting across unknown data.
                for field, color, width in (("accuracy", "#76bce4", 1), ("rolling", "#a4d86d", 2)):
                    painter.setPen(QPen(QColor(color), width))
                    painter.setBrush(QColor(color))
                    previous = None
                    for i, point in enumerate(self.points):
                        value = point[field]
                        if value is None:
                            previous = None
                            continue
                        current = QPointF(self._x(i, area), area.bottom()-area.height()*value/100)
                        if previous is not None:
                            painter.drawLine(previous, current)
                        if n <= 200 or n == 1 or i == n - 1 or previous is None:
                            painter.drawEllipse(current, 2 if field == "accuracy" else 2.5,
                                                2 if field == "accuracy" else 2.5)
                        previous = current
                if self.hover_index is not None:
                    i = self.hover_index
                    x = self._x(i, area)
                    painter.setPen(QPen(QColor("#e1e8e1"), 1, Qt.PenStyle.DashLine))
                    painter.drawLine(QPointF(x, area.top()), QPointF(x, area.bottom()))
                    value = self.points[i]["accuracy"]
                    if value is not None:
                        painter.setPen(QPen(QColor("#eeeeee"), 1))
                        painter.setBrush(QColor("#76bce4"))
                        painter.drawEllipse(QPointF(x, area.bottom()-area.height()*value/100), 4, 4)
            painter.setPen(QColor("#c0c9c0"))
            if n:
                labels = sorted({round(i*(n-1)/4) for i in range(5)}) if n >= 5 else list(range(n))
                for i in labels:
                    label = str(i + 1)
                    x = self._x(i, area)
                    painter.drawText(int(x-painter.fontMetrics().horizontalAdvance(label)/2),
                                     int(area.bottom())+17, label)
            painter.drawText(QRectF(area.left(), area.bottom()+19, area.width(), 18),
                             Qt.AlignmentFlag.AlignCenter, "Saved games (oldest to newest)")
        finally:
            painter.end()


def _calculate_dashboard(username, performance, snapshots, games, key):
    """Runs without Qt objects. The input game list is read-only for this view."""
    summary = None
    if games is None:
        games, baseline, state = performance.dashboard_data()
        warning = ""
        try:
            count, endpoints = snapshots._dashboard_summary(username)
        except Exception as exc:
            count, endpoints = 0, []
            warning = f"Snapshot history unavailable. {exc}"
        summary = baseline, state.get("last_cycle") or {}, count, endpoints, warning
    filtered = coach_games(games, username, *key)
    return games, summary, (accuracy_history_points(filtered), coach_report(filtered))


class PersonalizedCoachDialog(QDialog):
    """Read-only dashboard over existing Coach records, with optional practice."""
    def __init__(self, username, performance_store, snapshot_store, parent=None, practice_callback=None, *, executor=None):
        super().__init__(parent)
        self.username = username
        self.performance_store = performance_store
        self.snapshot_store = snapshot_store
        self.practice_callback = practice_callback
        self.setWindowTitle(f"Personalized Chess Coach — {username}")
        self.resize(1120, 760)
        self.setMinimumSize(780, 570)
        root = QVBoxLayout(self)
        heading = QLabel(f"PERSONALIZED CHESS COACH   ·   {username}")
        heading.setStyleSheet("font-size:20px;font-weight:800;color:#c9f0a7;")
        root.addWidget(heading)
        self.baseline_label = QLabel()
        root.addWidget(self.baseline_label)
        self.baseline_bar = QProgressBar()
        root.addWidget(self.baseline_bar)
        filters = QHBoxLayout()
        self.side = QComboBox()
        self.side.addItems(["All","White","Black"])
        self.speed = QComboBox()
        self.speed.addItems(["All","Bullet","Blitz","Rapid","Daily","Unknown"])
        filters.addWidget(QLabel("Side"))
        filters.addWidget(self.side)
        filters.addWidget(QLabel("Time control"))
        filters.addWidget(self.speed)
        filters.addStretch()
        refresh = QPushButton("Refresh dashboard")
        refresh.clicked.connect(self.refresh_dashboard)
        filters.addWidget(refresh)
        root.addLayout(filters)
        self.tabs = QTabWidget()
        root.addWidget(self.tabs,1)
        self.overview = self._page("Overview")
        self.comparison = self._page("Performance")
        self.openings = self._page("Openings")
        self.progress = self._page("Progress")
        self.accuracy_history = self._page("Accuracy history")
        self.training = self._page("Training plan")
        self.metrics = {}
        cards = QGridLayout()
        for i,(key,label) in enumerate([("games","Games analyzed"),("accuracy","Accuracy estimate"),("cpl","Average CPL"),("score","Game score")]):
            card = QFrame()
            card.setStyleSheet("QFrame{background:#303830;border:1px solid #435345;border-radius:8px;}")
            layout = QVBoxLayout(card)
            layout.addWidget(QLabel(label))
            value = QLabel("—")
            value.setStyleSheet("font-size:26px;font-weight:800;color:#cbeca9;border:0;")
            layout.addWidget(value)
            self.metrics[key] = value
            cards.addWidget(card,0,i)
        self.overview.addLayout(cards)
        self.overview_text = self._text(self.overview)
        self.phase_table = self._table(self.comparison,["Phase","Games","Moves","Accuracy","Avg CPL","Severe errors /100"])
        self.comparison.addWidget(QLabel("Performance by side"))
        self.side_table = self._table(self.comparison,["Side","Games","W / D / L","Score","Accuracy","Avg CPL","Errors /100"])
        self.comparison.addWidget(QLabel("Performance by time control"))
        self.speed_table = self._table(self.comparison,["Speed","Games","W / D / L","Score","Accuracy","Avg CPL","Est. Elo","Rating sample"])
        rating_note = QLabel("Elo estimate uses results against known opponent ratings within each speed. At least 10 games and a mixed score are required. Games explicitly marked unrated are excluded.")
        rating_note.setWordWrap(True)
        self.comparison.addWidget(rating_note)
        self.opening_note = QLabel()
        self.opening_note.setWordWrap(True)
        self.openings.addWidget(self.opening_note)
        self.opening_table = self._table(self.openings,["Opening","Side","Games","W / D / L","Score","Accuracy","Errors /100"])
        self.progress_text = QLabel()
        self.progress_text.setWordWrap(True)
        self.progress.addWidget(self.progress_text)
        chart_controls = QHBoxLayout()
        chart_controls.addWidget(QLabel("Chart metric"))
        self.chart_metric = QComboBox()
        self.chart_metric.addItems(["Accuracy", "Average CPL", "Blunders /100 moves", "Severe errors /100 moves"])
        chart_controls.addWidget(self.chart_metric)
        chart_controls.addStretch()
        self.progress.addLayout(chart_controls)
        self.chart = QLabel()
        self.chart.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.chart.setMinimumHeight(220)
        self.progress.addWidget(self.chart)
        self.progress_table = self._table(self.progress,["Games through","Block size","Accuracy","Avg CPL","Blunders /100","Errors /100"])
        self.snapshot_text = QLabel()
        self.snapshot_text.setWordWrap(True)
        self.progress.addWidget(self.snapshot_text)
        self.accuracy_history_summary = QLabel()
        self.accuracy_history_summary.setWordWrap(True)
        self.accuracy_history_summary.setTextFormat(Qt.TextFormat.PlainText)
        self.accuracy_history_summary.setStyleSheet("font-size:15px;font-weight:700;color:#c9f0a7;")
        self.accuracy_history.addWidget(self.accuracy_history_summary)
        legend = QLabel(
            '<span style="color:#76bce4;">● Game accuracy</span>'
            '&nbsp;&nbsp;&nbsp;<span style="color:#a4d86d;">● Rolling 10-game average</span>'
        )
        self.accuracy_history.addWidget(legend)
        self.accuracy_history_detail = QLabel()
        self.accuracy_history_detail.setWordWrap(True)
        self.accuracy_history_detail.setTextFormat(Qt.TextFormat.PlainText)
        self.accuracy_history_detail.setMinimumHeight(54)
        self.accuracy_history_chart = AccuracyHistoryChart(self.accuracy_history_detail)
        self.accuracy_history.addWidget(self.accuracy_history_chart, 1)
        self.accuracy_history.addWidget(self.accuracy_history_detail)
        note = QLabel(
            "Hover over a game to see its exact score. The graph uses Phoenix accuracy for your side "
            "only; the rolling line averages the last 10 games (or fewer at the beginning). "
            "Missing scores are gaps. Undated games appear first; their exact play order may be unknown. "
            "Newly trained games appear automatically."
        )
        note.setWordWrap(True)
        self.accuracy_history.addWidget(note)
        self.plan_text = self._text(self.training)
        actions = QHBoxLayout()
        self.focus = QComboBox()
        self.focus.addItems(["All mistakes","Blunder","Mistake","Miss","Inaccuracy","Opening","Middlegame","Endgame"])
        actions.addWidget(QLabel("Practice focus"))
        actions.addWidget(self.focus,1)
        self.practice = QPushButton("Practice up to 10 positions")
        self.practice.clicked.connect(self._practice)
        self.practice.setEnabled(practice_callback is not None)
        actions.addWidget(self.practice)
        self.training.addLayout(actions)
        close = QPushButton("Close")
        close.clicked.connect(self.accept)
        root.addWidget(close)
        self.filtered_games = []
        self.trend = []
        self.chart_metric.currentTextChanged.connect(lambda *_: self._draw_chart(self.trend))
        self._stamp = None
        self._view_games = None
        self._reports = {}
        self._view_closed = False
        self._executor = executor
        self._own_executor = executor is None
        self._view_request = 0
        self._view_future = None
        self._view_poll = QTimer(self)
        self._view_poll.setInterval(10)
        self._view_poll.timeout.connect(self._receive_view)
        self.finished.connect(self._discard_view)
        self.side.currentTextChanged.connect(self._filter_changed)
        self.speed.currentTextChanged.connect(self._filter_changed)
        self.refresh_dashboard()
        self.timer = QTimer(self)
        self.timer.timeout.connect(self._auto_refresh)
        self.timer.start(5000)

    def _page(self,title):
        page = QWidget()
        layout = QVBoxLayout(page)
        self.tabs.addTab(page,title)
        return layout

    def _text(self, layout):
        editor = QTextEdit()
        editor.setReadOnly(True)
        layout.addWidget(editor,1)
        return editor

    def _table(self,layout,headers):
        table = QTableWidget(0,len(headers))
        table.setHorizontalHeaderLabels(headers)
        table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        table.setAlternatingRowColors(True)
        table.verticalHeader().hide()
        table.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        table.horizontalHeader().setStretchLastSection(True)
        layout.addWidget(table,1)
        return table

    def _fill(self,table,rows):
        table.setRowCount(len(rows))
        for i,row in enumerate(rows):
            for j,value in enumerate(row):
                table.setItem(i,j,QTableWidgetItem(str(value)))

    def _file_stamp(self):
        result = [self.username]
        for store in (self.performance_store, self.snapshot_store):
            try:
                stat = store.path.stat()
                result.append((store.path, stat.st_ino, stat.st_mtime_ns, stat.st_size))
            except OSError:
                result.append((store.path, None))
        return tuple(result)

    def _discard_view(self, *_):
        self.timer.stop()
        self._view_closed = True
        self._cancel_view()
        if self._own_executor and self._executor is not None:
            self._executor.shutdown(wait=False, cancel_futures=True)
            self._executor = None
        self._view_games = None
        self.filtered_games = []
        self._reports.clear()
        self._stamp = None

    def showEvent(self, event):
        super().showEvent(event)
        if self._view_closed:
            self._view_closed = False
            self.refresh_dashboard()
            self.timer.start()

    def _auto_refresh(self):
        if not self._view_closed and self._view_future is None and self._file_stamp() != self._stamp:
            self.refresh_dashboard()

    def _filter_changed(self, *_):
        if self._view_closed:
            return
        if self._view_games is None or self._file_stamp() != self._stamp:
            self.refresh_dashboard()
        else:
            self._render_filter()

    def _practice(self):
        if self._view_future is not None or not self.practice_callback:
            return
        try:
            puzzles = coach_practice_puzzles(self.filtered_games,self.focus.currentText())
            if not puzzles:
                QMessageBox.information(self,"Coach practice","No compatible saved positions for this focus. Try another focus or let more games finish training.")
                return
            self.practice_callback(puzzles,self)
        except Exception as exc:
            QMessageBox.warning(self,"Coach practice",str(exc))

    def _draw_chart(self,trend):
        canvas = QPixmap(860,225)
        canvas.fill(QColor("#252a26"))
        painter = QPainter(canvas)
        try:
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            left,right,top,bottom=55,838,26,187
            painter.setPen(QColor("#cfd9ce"))
            caption = self.chart_metric.currentText()
            key = {"Accuracy":"accuracy","Average CPL":"cpl","Blunders /100 moves":"blunders","Severe errors /100 moves":"errors"}[caption]
            valid = [(count,s[key]) for count,s in trend if s[key] is not None]
            scale = 100 if key=="accuracy" else max(4,math.ceil(max((v for _,v in valid),default=0)/4)*4)
            painter.drawText(10,17,f"{caption} by chronological blocks of 10 games")
            for step in range(5):
                val = scale*step/4
                y=bottom-(bottom-top)*val/scale
                painter.setPen(QColor("#465248"))
                painter.drawLine(left,int(y),right,int(y))
                painter.setPen(QColor("#b4beb4"))
                painter.drawText(8,int(y)+4,f"{val:.0f}" + ("%" if key=="accuracy" else ""))
            if not valid:
                painter.drawText(270,110,"Waiting for analyzed moves")
            prev=None
            for count,value in valid:
                x=left+(right-left)*count/max(1,trend[-1][0])
                y=bottom-(bottom-top)*value/scale
                painter.setPen(QPen(QColor("#a4d86d"),2))
                point=QPointF(x,y)
                if prev is not None:
                    painter.drawLine(prev,point)
                painter.setBrush(QColor("#a4d86d"))
                painter.drawEllipse(point,3,3)
                prev=point
            painter.setPen(QColor("#b4beb4"))
            painter.drawText(left,212,"0")
            if trend:
                painter.drawText(right-70,212,f"{trend[-1][0]} games")
        finally:
            painter.end()
        self.chart.setPixmap(canvas.scaled(780,204,Qt.AspectRatioMode.KeepAspectRatio,Qt.TransformationMode.SmoothTransformation))

    def _refresh_accuracy_history(self, points):
        self.accuracy_history_chart.set_points(points)
        values = [p["accuracy"] for p in points if p["accuracy"] is not None]
        latest = points[-1] if points else {}
        average = math.fsum(values)/len(values) if values else None
        self.accuracy_history_summary.setText(
            f"{self.username} · {len(points)} games · {len(values)} with accuracy  |  "
            f"Latest {_number(latest.get('accuracy'), '%')}  |  "
            f"Mean per game {_number(average, '%')}  |  Best {_number(max(values) if values else None, '%')}"
        )

    def refresh_dashboard(self,*_):
        if self._view_closed:
            return
        self._stamp = None
        self._view_games = None
        self._reports.clear()
        self.baseline_label.setText("Refreshing Coach data…")
        self._request_view()

    def _cancel_view(self):
        self._view_request += 1
        self._view_poll.stop()
        if self._view_future is not None:
            self._view_future.cancel()
            self._view_future = None

    def _request_view(self):
        self._cancel_view()
        key = self.side.currentText(), self.speed.currentText()
        self.practice.setEnabled(False)
        if self._executor is None:
            self._executor = ThreadPoolExecutor(max_workers=1, thread_name_prefix="PhoenixDashboard")
        stamp = self._stamp if self._view_games is not None else self._file_stamp()
        self._view_token = self._view_request, stamp, key
        self._view_future = self._executor.submit(
            _calculate_dashboard, self.username, self.performance_store, self.snapshot_store,
            self._view_games, key)
        self._view_poll.start()

    def _receive_view(self):
        future = self._view_future
        if future is None or not future.done():
            return
        self._view_poll.stop()
        self._view_future = None
        request, stamp, key = self._view_token
        if self._view_closed or request != self._view_request:
            return
        if stamp != self._file_stamp() or key != (self.side.currentText(), self.speed.currentText()):
            self.refresh_dashboard()
            return
        try:
            games, summary, report = future.result()
            if summary is not None:
                self._render_header(len(games), *summary)
            self._view_games = games
            self._stamp = stamp
            self._reports[key] = report
            self._render_filter()
        except Exception as exc:
            self._stamp = self._view_games = None
            self._reports.clear()
            self.baseline_label.setText(f"Could not refresh Coach data. {exc}")
            self.filtered_games = []
            self.practice.setEnabled(False)

    def _render_header(self, count, baseline, cycle, valid_count, compatible, snapshot_warning):
        target = max(0,int(baseline.get("target_games",100)))
        completed = min(target,int(baseline.get("completed_games",0)))
        self.baseline_bar.setRange(0,max(1,target))
        self.baseline_bar.setValue(completed if target else 1)
        self.baseline_bar.setFormat(f"{completed} / {target} initial games")
        status = f"Initial training — {baseline.get('status','not started').replace('_',' ').title()}  ·  {count} unique saved games"
        if cycle:
            status += f"  ·  Last cycle {cycle.get('completed',0)}/{cycle.get('total',0)} ({cycle.get('status','unknown')})"
        self.baseline_label.setWordWrap(True)
        self.baseline_label.setText(status)
        if len(compatible)>=2:
            first,last=compatible[0],compatible[-1]
            def acc(x):
                return _finite_number(x["profile"].get("accuracy",{}).get("accuracy_pct"))
            self.snapshot_text.setText(f"Saved profile history (all speeds and sides): {valid_count} snapshots  ·  {first.get('games',0)} → {last.get('games',0)} games  ·  Accuracy {_number(acc(first),'%')} → {_number(acc(last),'%')}. Only v2 snapshots are compared; older snapshots are retained.")
        else:
            self.snapshot_text.setText(f"Saved profile history: {valid_count} snapshots. More v2 snapshots are needed for a same-model accuracy comparison.")
        if snapshot_warning:
            self.snapshot_text.setText(snapshot_warning)

    def _render_filter(self):
        key = self.side.currentText(), self.speed.currentText()
        if key not in self._reports:
            self._request_view()
            return
        self._cancel_view()
        self.filtered_games = coach_games(self._view_games, self.username, *key)
        points, r = self._reports[key]
        self._refresh_accuracy_history(points)
        s = r["overall"]
        def wdl(x):
            return f"{x['wins']} / {x['draws']} / {x['losses']}"
        def metrics(x):
            return [x["games"],wdl(x),_number(x["score"],"%"),_number(x["accuracy"],"%"),_number(x["cpl"])]
        for key in self.metrics:
            self.metrics[key].setText(str(s[key]) if key=="games" else _number(s[key],"%" if key in ("score","accuracy") else ""))
        lines = [f"Record   {wdl(s)} (wins / draws / losses)",f"{s['moves']} moves  ·  {s['samples']} moves with CPL data","","MOVE QUALITY"]
        for label,count in s["counts"].most_common():
            lines.append(f"{label}: {count}")
        lines += ["","STRENGTHS AND WEAKNESSES"]
        sample_phases = [(p,v) for p,v in r["phases"].items()
                         if v["games"]>=5 and v["moves"]>=30 and v["errors"] is not None]
        if len(sample_phases)>=2:
            strong = min(sample_phases,key=lambda pair:pair[1]["errors"])
            weak_phase = max(sample_phases,key=lambda pair:pair[1]["errors"])
            lines.append(f"Lowest severe-error phase: {strong[0].title()} ({_number(strong[1]['errors'])} /100 moves)")
            lines.append(f"Highest severe-error phase: {weak_phase[0].title()} ({_number(weak_phase[1]['errors'])} /100 moves)")
        else:
            lines.append("More games with multiple phases are needed to compare phase strengths.")
        for label,count,action in r["advice"][:3]:
            lines.append(f"Repeated {label.lower()} — {count} recorded. {action}")
        lines += ["","TACTICAL AND RECURRING PATTERNS"]
        for name,(count,n) in r["signals"].items():
            lines.append(f"{name}: {count} / {n} recorded moves" if n else f"{name}: no recorded evidence")
        lines += ["","These are recorded engine signals, not verified motif classifications. Material loss and sacrifice candidates need position review.",
                  "Accuracy is Phoenix's position-sensitive v2 estimate. Severe errors include Mistake, Blunder and Miss."]
        benchmark = r["benchmark"]
        if benchmark["count"]:
            lines += ["", f"Chess.com reference comparison ({benchmark['count']} of your saved games):",
                      f"Mean absolute difference: previous {benchmark['old_mae']:.1f} pp · v2 {benchmark['new_mae']:.1f} pp. Small samples are not a validation."]
        else:
            lines += ["", "Chess.com reference comparison: no paired published scores saved yet."]
        self.overview_text.setPlainText("\n".join(lines))
        self._fill(self.phase_table,[[p.title(),v["games"],v["moves"],_number(v["accuracy"],"%"),_number(v["cpl"]),_number(v["errors"])] for p,v in r["phases"].items()])
        self._fill(self.side_table,[[k,*metrics(v),_number(v["errors"])] for k,v in r["by_side"].items()])
        self._fill(self.speed_table,[[k.title(),*metrics(v),v["elo"] if v["elo"] is not None else "—",v["elo_n"]] for k,v in r["by_speed"].items()])
        self._fill(self.opening_table,[[n,c,v["games"],wdl(v),_number(v["score"],"%"),_number(v["accuracy"],"%"),_number(v["errors"])] for n,c,v in r["openings"]])
        weak=r["weak_opening"]
        self.opening_note.setText(f"Highest severe-error rate with at least 5 games: {weak[0]} as {weak[1]} ({_number(weak[2]['errors'])} per 100 moves)." if weak else "At least 5 games in a named opening and side are needed for a weakness recommendation.")
        if r["comparison"]:
            a,b=r["comparison"]
            def delta(key,suffix):
                return f"{b[key]-a[key]:+.1f}{suffix}" if a[key] is not None and b[key] is not None else "—"
            self.progress_text.setText(f"Recent {b['games']} games vs previous {a['games']} games  ·  Accuracy {delta('accuracy',' pp')}  ·  CPL {delta('cpl','')}  ·  Blunders /100 moves {delta('blunders','')}  ·  Severe errors /100 {delta('errors','')}")
        else:
            self.progress_text.setText("At least 10 dated games are needed for an equal-sized recent vs previous comparison.")
        self.trend = r["trend"]
        self._draw_chart(self.trend)
        self._fill(self.progress_table,[[i,v["games"],_number(v["accuracy"],"%"),_number(v["cpl"]),_number(v["blunders"]),_number(v["errors"])] for i,v in reversed(r["trend"])])
        plan=["PERSONALIZED PRACTICE PLAN",""]
        if r["weak_phase"]:
            plan.append(f"Priority phase: {r['weak_phase'].title()} (highest severe-error rate among phases with enough data).")
        if weak:
            plan.append(f"Review {weak[0]} as {weak[1]}. Compare your early mistakes with the stored engine line.")
        for label,count,action in r["advice"]:
            plan.extend(["",f"{label} — {count} recorded",action])
        if not r["advice"]:
            plan.append("No recorded mistakes in this selection. Try a wider filter or wait for more training.")
        plan += ["","Use the practice focus below to replay real mistakes from your saved games.",
                 "Practice sessions do not retrain the Coach or change your game statistics.",
                 "Legacy games use a verified standard starting position and legal saved move sequence. Unsupported positions are skipped."]
        self.plan_text.setPlainText("\n".join(plan))
        self.practice.setEnabled(bool(self.practice_callback and s["moves"] and r["advice"]))


__all__ = [
    "PlayerPerformanceStore", "PlayerProfileSnapshotStore", "build_game_record",
    "build_player_profile", "PersonalizedCoachDialog", "SCHEMA_VERSION",
]
