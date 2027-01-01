"""Phoenix Chess Analyzer — complete custom training generator.

Sources:
- Temporary mistakes from the currently loaded and analysed game (memory only).
- Imported FEN positions analysed with local Stockfish.
- Imported PGN positions analysed with Stockfish.
- Imported puzzles from the public Lichess CSV / CSV.ZST database.

Only imported puzzles are saved to custom_training_puzzles.json. Reviewed-game
puzzles are generated for the current analysed game only and are never saved.
The legacy training_puzzles.json file is ignored and left untouched.
"""
from __future__ import annotations

import csv
import hashlib
import io
import json
import random
import shutil
from pathlib import Path
from typing import Any

import chess
import chess.engine
import chess.pgn
from PySide6.QtCore import Qt, QThread, Signal, QUrl, QIODevice, QSaveFile
from stockfish_manager import EngineWorkerMixin, StockfishSession
from PySide6.QtGui import QDesktopServices
from PySide6.QtWidgets import (
    QComboBox, QDialog, QFormLayout, QFrame, QHBoxLayout, QLabel,
    QPushButton, QVBoxLayout, QInputDialog, QFileDialog, QMessageBox,
    QSpinBox, QDialogButtonBox,
)

def _best_move_themes(puzzle: dict[str, Any]) -> tuple[list[str], str]:
    """Infer visible tactical motifs from the stored best move.

    These are practical tags, not a claim that every strategic motif can be
    perfectly classified by a simple rule-based detector.
    """
    try:
        board = chess.Board(puzzle["fen"])
        move = chess.Move.from_uci(puzzle["best_move_uci"])
        if move not in board.legal_moves:
            return ["Unclassified"], "Intermediate"

        mover = board.turn
        before = board.copy(stack=False)
        is_capture = before.is_capture(move)
        gives_check = before.gives_check(move)
        is_promotion = move.promotion is not None
        after = before.copy(stack=False)
        after.push(move)

        themes: list[str] = []
        if after.is_checkmate():
            themes.append("Checkmate")
        if gives_check:
            themes.append("Check")
        if is_capture:
            themes.append("Capture")
        if is_promotion:
            themes.append("Promotion")

        moved_piece = after.piece_at(move.to_square)
        if moved_piece is not None:
            attacked_by_moved_piece = []
            for target_square, target_piece in after.piece_map().items():
                if target_piece.color == mover:
                    continue
                if move.to_square in after.attackers(mover, target_square):
                    attacked_by_moved_piece.append((target_square, target_piece))

            major_targets = [
                target for target in attacked_by_moved_piece
                if target[1].piece_type in (chess.QUEEN, chess.ROOK)
            ]
            if len(attacked_by_moved_piece) >= 2 and major_targets:
                themes.append("Fork")
            if major_targets and not is_capture:
                themes.append("Threat to a major piece")

            # A move can uncover a previously blocked friendly slider attack.
            discovered = False
            for target_square, target_piece in after.piece_map().items():
                if target_piece.color == mover or target_piece.piece_type not in (
                    chess.QUEEN, chess.ROOK, chess.KING
                ):
                    continue
                old_attackers = set(before.attackers(mover, target_square))
                new_attackers = set(after.attackers(mover, target_square))
                if any(
                    attacker != move.to_square and attacker not in old_attackers
                    for attacker in new_attackers
                ):
                    discovered = True
                    break
            if discovered:
                themes.append("Discovered attack")

            # Only tag a pin when this move creates a new pin on an enemy piece.
            pin_created = False
            for square, piece in after.piece_map().items():
                if piece.color == mover or piece.piece_type == chess.KING:
                    continue
                try:
                    if after.is_pinned(not mover, square) and not before.is_pinned(not mover, square):
                        pin_created = True
                        break
                except (AttributeError, ValueError):
                    break
            if pin_created:
                themes.append("Pin")

            # Detect a simple skewer along a ray from the piece that just moved.
            if moved_piece.piece_type in (chess.BISHOP, chess.ROOK, chess.QUEEN):
                directions = []
                if moved_piece.piece_type in (chess.BISHOP, chess.QUEEN):
                    directions.extend((1, 1, 1, -1, -1, 1, -1, -1))
                if moved_piece.piece_type in (chess.ROOK, chess.QUEEN):
                    directions.extend((1, 0, -1, 0, 0, 1, 0, -1))
                file0 = chess.square_file(move.to_square)
                rank0 = chess.square_rank(move.to_square)
                skewered = False
                for offset in range(0, len(directions), 2):
                    df, dr = directions[offset], directions[offset + 1]
                    encountered = []
                    file_pos, rank_pos = file0 + df, rank0 + dr
                    while 0 <= file_pos < 8 and 0 <= rank_pos < 8:
                        square = chess.square(file_pos, rank_pos)
                        piece = after.piece_at(square)
                        if piece is not None:
                            if piece.color == mover:
                                break
                            encountered.append(piece)
                            if len(encountered) == 2:
                                break
                        file_pos += df
                        rank_pos += dr
                    if len(encountered) >= 2:
                        first_value = PIECE_VALUES.get(encountered[0].piece_type, 0)
                        second_value = PIECE_VALUES.get(encountered[1].piece_type, 0)
                        if first_value > second_value:
                            skewered = True
                            break
                if skewered:
                    themes.append("Skewer")

        if not themes:
            themes.append("Positional move")

        # A transparent, approximate challenge label based on the motif.
        # It is not a player rating or a measured Elo difficulty.
        if any(theme in themes for theme in ("Checkmate", "Promotion", "Capture", "Check")):
            difficulty = "Beginner"
        elif any(theme in themes for theme in (
            "Fork", "Pin", "Skewer", "Discovered attack", "Threat to a major piece"
        )):
            difficulty = "Intermediate"
        else:
            difficulty = "Advanced"
        return list(dict.fromkeys(themes)), difficulty
    except (KeyError, TypeError, ValueError, IndexError):
        return ["Unclassified"], "Intermediate"



THEME_CHOICES = [
    "Checkmate", "Check", "Capture", "Fork", "Pin", "Skewer",
    "Discovered attack", "Promotion", "Threat to a major piece", "Positional move",
]

DIFFICULTY_ORDER = {"Beginner": 0, "Intermediate": 1, "Advanced": 2}
ERROR_SEVERITY = {"Inaccuracy": 1, "Mistake": 2, "Blunder": 3, "Miss": 4}
PIECE_VALUES = {
    chess.PAWN: 1, chess.KNIGHT: 3, chess.BISHOP: 3,
    chess.ROOK: 5, chess.QUEEN: 9, chess.KING: 100,
}

MAX_TRAINING_LINE_PLIES = 12


LICHESS_THEME_MAP = {
    "mate": "Checkmate", "mateIn1": "Checkmate", "mateIn2": "Checkmate",
    "mateIn3": "Checkmate", "check": "Check", "capture": "Capture",
    "fork": "Fork", "pin": "Pin", "skewer": "Skewer",
    "discoveredAttack": "Discovered attack", "promotion": "Promotion",
    "hangingPiece": "Threat to a major piece", "trappedPiece": "Threat to a major piece",
    "quietMove": "Positional move", "defensiveMove": "Positional move",
    "interference": "Positional move", "deflection": "Positional move",
    "attraction": "Positional move", "sacrifice": "Positional move",
    "clearance": "Positional move", "intermezzo": "Positional move",
}


def _lichess_themes_to_labels(raw: str) -> list[str]:
    labels = []
    for token in (raw or "").split():
        label = LICHESS_THEME_MAP.get(token)
        if label and label not in labels:
            labels.append(label)
    return labels


def _engine_path(project_dir: Path) -> Path:
    candidates = [
        project_dir / "engine" / "stockfish-windows-x86-64-universal.exe",
        project_dir / "engine" / "stockfish.exe",
        project_dir / "stockfish.exe",
    ]
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    found = shutil.which("stockfish")
    if found:
        return Path(found)
    raise FileNotFoundError(
        "Phoenix could not find Stockfish. Keep the executable in the project's "
        "engine folder as engine/stockfish-windows-x86-64-universal.exe."
    )


def _record_from_engine(board: chess.Board, pv: list[chess.Move], *,
                        source_kind: str, source_game: str, puzzle_id: str,
                        played_move: str = "Imported position", rating: int | None = None,
                        extra: dict[str, Any] | None = None) -> dict[str, Any]:
    legal_line: list[chess.Move] = []
    scratch = board.copy(stack=False)
    for move in pv[:MAX_TRAINING_LINE_PLIES]:
        if move not in scratch.legal_moves:
            break
        legal_line.append(move)
        scratch.push(move)
    if not legal_line:
        raise ValueError("Stockfish returned no legal continuation for this position.")

    san_board = board.copy(stack=False)
    san_line = []
    for move in legal_line:
        san_line.append(san_board.san(move))
        san_board.push(move)

    result = {
        "puzzle_id": puzzle_id,
        "game_key": puzzle_id,
        "source_game": source_game,
        "source_kind": source_kind,
        "fen": board.fen(),
        "orientation": board.turn,
        "best_move_uci": legal_line[0].uci(),
        "best_move": san_line[0],
        "best_line": " ".join(san_line),
        "best_line_uci": [move.uci() for move in legal_line],
        "best_line_plies": len(legal_line),
        "played_move": played_move,
        "classification": "Imported",
        "move_number": board.fullmove_number,
        "player": "White" if board.turn == chess.WHITE else "Black",
        "centipawn_loss": None,
        "why": "Imported position. Find the strongest continuation suggested by Stockfish or the source puzzle.",
    }
    if rating is not None:
        result["puzzle_rating"] = int(rating)
    if extra:
        result.update(extra)
    return result


class _CheckedZstdReader(io.RawIOBase):
    """Third-party stream_reader can silently accept a truncated final frame."""
    def __init__(self, path, decompressor):
        super().__init__()
        self._decoder = decompressor
        self._frame = None
        self._pending = b""
        self._output = memoryview(b"")
        self._file = path.open("rb")

    def readable(self):
        return True

    def readinto(self, buffer):
        if not buffer:
            return 0
        while not self._output:
            # Small input chunks also limit expansion on highly repetitive data.
            chunk = self._pending or self._file.read(1024)
            if not chunk:
                if self._frame is not None:
                    raise EOFError("Incomplete Zstandard file. Please download the database again.")
                return 0
            if self._frame is None:
                self._frame = self._decoder.decompressobj()
            self._output = memoryview(self._frame.decompress(chunk))
            self._pending = self._frame.unused_data
            if self._frame.eof:
                self._frame = None
        size = min(len(buffer), len(self._output))
        buffer[:size] = self._output[:size]
        self._output = self._output[size:]
        return size

    def close(self):
        if not self.closed and hasattr(self, "_file"):
            self._file.close()
        super().close()


def _open_csv_or_zstd(path: Path):
    """Open a plain CSV or a Zstandard-compressed CSV as UTF-8 text."""
    if path.name.lower().endswith(".zst"):
        try:
            import compression.zstd as zstd  # Python 3.14 optional stdlib module
            return zstd.open(path, "rt", encoding="utf-8-sig", newline="")
        except ImportError:
            try:
                import zstandard
            except ImportError as exc:
                raise RuntimeError(
                    "This .zst file needs Zstandard support. On Python 3.14, enable "
                    "the optional compression.zstd module; otherwise run: pip install zstandard"
                ) from exc
            reader = _CheckedZstdReader(path, zstandard.ZstdDecompressor())
            return io.TextIOWrapper(io.BufferedReader(reader), encoding="utf-8-sig", newline="")
    return path.open("r", encoding="utf-8-sig", newline="")


class _ImportGameBuilder(chess.pgn.GameBuilder):
    """Let a long game (including variations) yield to cancellation."""
    def __init__(self, interrupted):
        super().__init__()
        self.interrupted = interrupted

    def visit_move(self, board, move):
        if self.interrupted():
            raise InterruptedError("Import cancelled.")
        super().visit_move(board, move)


class _ImportWorker(EngineWorkerMixin, QThread):
    progress = Signal(str)
    completed = Signal(list)
    failed = Signal(str)

    def __init__(self, mode: str, project_dir: Path, *, fen: str = "",
                 pgn_path: str = "", max_puzzles: int = 30,
                 depth: int = 10, parent=None):
        super().__init__(parent)
        self.mode = mode
        self.project_dir = project_dir
        self.fen = fen
        self.pgn_path = pgn_path
        self.max_puzzles = max_puzzles
        self.depth = depth

    def run(self):
        session = None
        try:
            session = self.bind_session(StockfishSession(_engine_path(self.project_dir)))
            engine = session.start()
            if self.isInterruptionRequested():
                return
            if self.mode == "fen":
                board = chess.Board(self.fen)
                if not board.is_valid():
                    raise ValueError("That FEN is not a valid chess position. Check the six FEN fields and king placement.")
                if board.is_game_over(claim_draw=True):
                    raise ValueError("That FEN is already a finished position. Enter a position with legal moves.")
                self.progress.emit("Analysing the FEN with Stockfish…")
                info = engine.analyse(board, chess.engine.Limit(depth=self.depth))
                pv = info.get("pv") or []
                key = hashlib.sha256(board.fen().encode("utf-8")).hexdigest()[:20]
                records = [_record_from_engine(
                    board, pv, source_kind="fen", source_game="Custom FEN position",
                    puzzle_id=f"fen:{key}", played_move="Manual FEN import",
                    extra={"source_themes": []},
                )]
                if not self.isInterruptionRequested():
                    self.completed.emit(records)
                return

            if self.mode == "pgn":
                records = []
                total_plies = 0
                with Path(self.pgn_path).open("r", encoding="utf-8-sig", errors="replace") as handle:
                    game_index = 0
                    while len(records) < self.max_puzzles:
                        if self.isInterruptionRequested():
                            return
                        game = chess.pgn.read_game(
                            handle, Visitor=lambda: _ImportGameBuilder(self.isInterruptionRequested)
                        )
                        if game is None:
                            break
                        game_index += 1
                        if game.errors:
                            self.progress.emit(f"Skipping a PGN game with parse errors (game {game_index}).")
                            continue
                        variant = game.headers.get("Variant", "Standard").strip().lower()
                        if variant not in {"standard", "chess"}:
                            self.progress.emit(f"Skipping non-standard chess variant in PGN game {game_index}.")
                            continue
                        if not game.variations:
                            continue
                        board = game.board()
                        white = game.headers.get("White", "White")
                        black = game.headers.get("Black", "Black")
                        event = game.headers.get("Event", f"Game {game_index}")
                        source = f"PGN: {white} vs {black} — {event}"
                        for ply, played in enumerate(game.mainline_moves(), start=1):
                            if self.isInterruptionRequested():
                                return
                            total_plies += 1
                            if len(records) >= self.max_puzzles or total_plies > 2000:
                                break
                            if played not in board.legal_moves or board.is_game_over(claim_draw=True):
                                break
                            played_san = board.san(played)
                            try:
                                info = engine.analyse(board, chess.engine.Limit(depth=self.depth))
                                pv = info.get("pv") or []
                                if pv and pv[0] in board.legal_moves and pv[0] != played:
                                    uid = hashlib.sha256(
                                        f"{Path(self.pgn_path).resolve()}|{game_index}|{ply}|{board.fen()}".encode("utf-8")
                                    ).hexdigest()[:24]
                                    records.append(_record_from_engine(
                                        board, pv, source_kind="pgn", source_game=source,
                                        puzzle_id=f"pgn:{uid}", played_move=played_san,
                                        extra={"source_themes": [], "pgn_game_index": game_index,
                                               "pgn_ply": ply},
                                    ))
                            except chess.engine.EngineTerminatedError:
                                # A terminated session cannot analyse later plies.
                                if not records:
                                    raise
                                if not self.isInterruptionRequested():
                                    self.completed.emit(records)
                                return
                            except (ValueError, chess.engine.EngineError):
                                pass
                            board.push(played)
                            if total_plies % 10 == 0:
                                self.progress.emit(
                                    f"Analysed {total_plies} PGN plies; found {len(records)} candidate puzzle(s)…"
                                )
                        if total_plies % 10:
                            self.progress.emit(
                                f"Scanned PGN game {game_index}; found {len(records)} candidate puzzle(s)…"
                            )
                        if total_plies > 2000:
                            self.progress.emit("Stopped after 2,000 PGN plies to keep the import bounded.")
                            break
                if not self.isInterruptionRequested():
                    self.completed.emit(records)
                return

            raise ValueError("Unknown import operation.")
        except Exception as exc:
            if not self.isInterruptionRequested():
                self.failed.emit(str(exc))
        finally:
            if session is not None:
                session.close()


class _LichessDatabaseWorker(QThread):
    progress = Signal(str)
    completed = Signal(list)
    failed = Signal(str)

    def __init__(self, file_path: str, *, min_rating: int, max_rating: int,
                 min_popularity: int, theme: str, max_puzzles: int, parent=None):
        super().__init__(parent)
        self.file_path = Path(file_path)
        self.min_rating = min_rating
        self.max_rating = max_rating
        self.min_popularity = min_popularity
        self.theme = theme
        self.max_puzzles = max_puzzles

    def run(self):
        try:
            sample: list[list[str]] = []
            matched = 0
            scanned = 0
            rng = random.SystemRandom()
            with _open_csv_or_zstd(self.file_path) as handle:
                reader = csv.reader(handle)
                names = next(reader, [])
                columns = {name: index for index, name in enumerate(names)}
                if not {"FEN", "Moves", "Rating"}.issubset(columns):
                    raise ValueError("This file does not look like the Lichess puzzle CSV (FEN, Moves and Rating columns are required).")
                rating_col = columns["Rating"]
                popularity_col = columns.get("Popularity")
                theme_col = columns.get("Themes")
                # Filter by column index. Construct mappings only for the bounded
                # reservoir after scanning, never for every row of a large file.
                for row in reader:
                    if self.isInterruptionRequested():
                        return
                    if not row:
                        continue
                    scanned += 1
                    if scanned % 100000 == 0:
                        self.progress.emit(
                            f"Scanned {scanned:,} database rows · {matched:,} match the filters · sampled {len(sample)}…"
                        )
                    try:
                        rating = int(row[rating_col])
                        if not self.min_rating <= rating <= self.max_rating:
                            continue
                        popularity = (int(row[popularity_col] or 0)
                                      if popularity_col is not None and popularity_col < len(row) else 0)
                    except (IndexError, ValueError):
                        continue
                    if popularity < self.min_popularity:
                        continue
                    raw_themes = row[theme_col] if theme_col is not None and theme_col < len(row) else ""
                    if self.theme != "All":
                        mapped = _lichess_themes_to_labels(raw_themes)
                        if self.theme not in mapped:
                            continue
                    matched += 1
                    # Reservoir sampling keeps memory bounded even for the full
                    # 6M+ row public database.
                    if len(sample) < self.max_puzzles:
                        sample.append(row)
                    else:
                        replacement = rng.randrange(matched)
                        if replacement < self.max_puzzles:
                            sample[replacement] = row

            records = []
            invalid = 0
            for fields in sample:
                if self.isInterruptionRequested():
                    return
                row = {key: fields[i] if i < len(fields) else None for key, i in columns.items()}
                try:
                    # A sampled puzzle must keep its own metadata, even if the
                    # final row of the input was filtered out.
                    rating = int(row["Rating"])
                    popularity = int(row.get("Popularity") or 0)
                    base = chess.Board(row["FEN"])
                    if not base.is_valid():
                        invalid += 1
                        continue
                    moves = (row.get("Moves") or "").split()
                    if len(moves) < 2:
                        invalid += 1
                        continue
                    # Lichess stores the opponent's automatic setup move first.
                    # The actual puzzle starts AFTER that move, with Moves[1]
                    # as the first move the solver must find.
                    setup = chess.Move.from_uci(moves[0])
                    if setup not in base.legal_moves:
                        invalid += 1
                        continue
                    base.push(setup)
                    solution = []
                    scratch = base.copy(stack=False)
                    for uci in moves[1:1 + MAX_TRAINING_LINE_PLIES]:
                        try:
                            move = chess.Move.from_uci(uci)
                        except ValueError:
                            break
                        if move not in scratch.legal_moves:
                            break
                        solution.append(move)
                        scratch.push(move)
                    if not solution:
                        invalid += 1
                        continue
                    puzzle_id = row.get("PuzzleId") or hashlib.sha256(row["FEN"].encode()).hexdigest()[:12]
                    raw_themes = row.get("Themes", "") or ""
                    theme_labels = _lichess_themes_to_labels(raw_themes)
                    san_board = base.copy(stack=False)
                    san_line = []
                    for move in solution:
                        san_line.append(san_board.san(move))
                        san_board.push(move)
                    records.append({
                        "puzzle_id": f"lichess:{puzzle_id}",
                        "game_key": f"lichess:{puzzle_id}",
                        "source_game": f"Lichess puzzle {puzzle_id} · rating {rating}",
                        "source_kind": "lichess",
                        "fen": base.fen(),
                        "orientation": base.turn,
                        "best_move_uci": solution[0].uci(),
                        "best_move": san_line[0],
                        "best_line": " ".join(san_line),
                        "best_line_uci": [move.uci() for move in solution],
                        "best_line_plies": len(solution),
                        "played_move": "Lichess puzzle solution",
                        "classification": "Imported",
                        "move_number": base.fullmove_number,
                        "player": "White" if base.turn == chess.WHITE else "Black",
                        "centipawn_loss": None,
                        "why": "Imported from the Lichess public puzzle database. The opponent's first setup move has already been played.",
                        "puzzle_rating": rating,
                        "rating_deviation": row.get("RatingDeviation"),
                        "popularity": popularity,
                        "plays": row.get("NbPlays"),
                        "source_themes": theme_labels,
                        "lichess_themes": raw_themes,
                        "lichess_game_url": row.get("GameUrl", ""),
                    })
                except (KeyError, TypeError, ValueError):
                    invalid += 1
            self.progress.emit(
                f"Finished: scanned {scanned:,} rows, found {matched:,} matches, imported {len(records)} valid puzzles."
            )
            if not records and scanned == 0:
                raise ValueError("The selected Lichess puzzle file was empty.")
            if not records:
                raise ValueError(
                    "No valid puzzles matched those filters. Try a wider rating range, lower popularity threshold, or another theme."
                )
            if not self.isInterruptionRequested():
                self.completed.emit(records)
        except Exception as exc:
            if not self.isInterruptionRequested():
                self.failed.emit(str(exc))


class LichessImportOptionsDialog(QDialog):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Lichess database filters")
        self.setMinimumWidth(420)
        layout = QVBoxLayout(self)
        form = QFormLayout()
        self.min_rating = QSpinBox(); self.min_rating.setRange(400, 3500); self.min_rating.setValue(600)
        self.max_rating = QSpinBox(); self.max_rating.setRange(400, 3500); self.max_rating.setValue(1400)
        self.min_popularity = QSpinBox(); self.min_popularity.setRange(-100, 100); self.min_popularity.setValue(0)
        self.max_puzzles = QSpinBox(); self.max_puzzles.setRange(5, 500); self.max_puzzles.setValue(30)
        self.theme = QComboBox(); self.theme.addItem("Any theme", "All")
        for choice in THEME_CHOICES:
            self.theme.addItem(choice, choice)
        form.addRow("Minimum puzzle rating", self.min_rating)
        form.addRow("Maximum puzzle rating", self.max_rating)
        form.addRow("Minimum popularity (-100 to 100)", self.min_popularity)
        form.addRow("Maximum puzzles to import", self.max_puzzles)
        form.addRow("Tactical theme", self.theme)
        layout.addLayout(form)
        note = QLabel(
            "Lichess puzzle ratings are puzzle difficulty ratings, not your Chess.com player rating. "
            "Phoenix scans the CSV in the background and keeps only the requested sample."
        )
        note.setWordWrap(True); note.setStyleSheet("color:#b7b7b7;")
        layout.addWidget(note)
        buttons = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel)
        buttons.accepted.connect(self.accept); buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)

    def values(self):
        if self.min_rating.value() > self.max_rating.value():
            QMessageBox.warning(self, "Rating range", "Minimum rating must not exceed maximum rating.")
            return None
        return {
            "min_rating": self.min_rating.value(),
            "max_rating": self.max_rating.value(),
            "min_popularity": self.min_popularity.value(),
            "max_puzzles": self.max_puzzles.value(),
            "theme": self.theme.currentData(),
        }


class TrainingGeneratorDialog(QDialog):
    """Build sessions from reviewed puzzles and external/custom sources."""

    def __init__(self, puzzles, user_color, parent=None, custom_bank_path=None):
        super().__init__(parent)
        self.setWindowTitle("Phoenix — Custom Training Generator")
        self.setMinimumSize(650, 720)
        self.resize(740, 820)
        self.user_color = user_color
        self.project_dir = Path(__file__).resolve().parent
        self.custom_bank_path = Path(custom_bank_path) if custom_bank_path else (self.project_dir / "custom_training_puzzles.json")
        self.puzzles: list[dict[str, Any]] = []
        self._selected_puzzles: list[dict[str, Any]] = []
        self._filter_combos: list[QComboBox] = []
        self._active_worker = None
        self._pending_import_description = ""
        self._cancel_requested = False

        combined = []
        seen = set()
        for source in list(puzzles or []) + self._load_custom_bank():
            if not isinstance(source, dict):
                continue
            key = source.get("puzzle_id")
            if key and key in seen:
                continue
            if key:
                seen.add(key)
            combined.append(source)
        for source in combined:
            self.puzzles.append(self._prepare_puzzle(source))

        self._build_ui()
        # Connect after dependent widgets exist to prevent constructor callbacks.
        for combo in self._filter_combos:
            combo.currentIndexChanged.connect(self._update_preview)
        self._update_preview()

    def _load_custom_bank(self):
        if not self.custom_bank_path.exists():
            return []
        try:
            data = json.loads(self.custom_bank_path.read_text(encoding="utf-8"))
            if not isinstance(data, list):
                return []
        except (OSError, json.JSONDecodeError):
            return []
        valid = []
        for puzzle in data:
            try:
                board = chess.Board(puzzle["fen"])
                move = chess.Move.from_uci(puzzle["best_move_uci"])
                if board.is_valid() and move in board.legal_moves and puzzle.get("puzzle_id"):
                    # Everything in this dedicated file is an imported puzzle.
                    # Older custom-bank entries may predate the source_kind field.
                    puzzle = dict(puzzle)
                    puzzle.setdefault("source_kind", "imported")
                    puzzle.setdefault("classification", "Imported")
                    puzzle.setdefault("source_game", "Saved imported puzzles")
                    valid.append(puzzle)
            except (KeyError, TypeError, ValueError):
                continue
        return valid

    def _prepare_puzzle(self, source):
        puzzle = dict(source)
        themes, difficulty = _best_move_themes(puzzle)
        source_themes = puzzle.get("source_themes") or []
        puzzle["_training_themes"] = list(dict.fromkeys(list(source_themes) + themes))
        if puzzle.get("source_kind") == "lichess" and puzzle.get("puzzle_rating") is not None:
            rating = int(puzzle["puzzle_rating"])
            difficulty = "Beginner" if rating < 1100 else "Intermediate" if rating < 1700 else "Advanced"
        puzzle["_training_difficulty"] = difficulty
        puzzle.setdefault("classification", "Imported")
        puzzle.setdefault("source_kind", "review")
        puzzle.setdefault("source_game", "Previously reviewed game")
        puzzle.setdefault("move_number", 1)
        puzzle.setdefault("player", "White" if puzzle.get("orientation", chess.WHITE) else "Black")
        puzzle.setdefault("played_move", "Imported position")
        return puzzle

    def _persist_custom_bank(self, new_puzzles):
        """Merge imported puzzles into a separate file, never touching training_puzzles.json."""
        existing = []
        if self.custom_bank_path.exists():
            try:
                raw = json.loads(self.custom_bank_path.read_text(encoding="utf-8"))
                if (not isinstance(raw, list)
                        or any(not isinstance(x, dict) or not isinstance(x.get("puzzle_id"), str)
                               or not x["puzzle_id"] for x in raw)
                        or len({x["puzzle_id"] for x in raw}) != len(raw)):
                    raise ValueError("Expected a list of puzzles with unique IDs.")
                existing = raw
            except (OSError, json.JSONDecodeError, ValueError) as exc:
                raise RuntimeError(
                    "Phoenix added these puzzles to the current session, but could not safely update "
                    f"custom_training_puzzles.json because the existing file is unreadable: {exc}. "
                    "Your original reviewed-game training_puzzles.json was not changed."
                ) from exc
        by_id = {p.get("puzzle_id"): p for p in existing if isinstance(p, dict) and p.get("puzzle_id")}
        for puzzle in new_puzzles:
            by_id[puzzle["puzzle_id"]] = puzzle
        # Keep every imported record; do not silently trim older custom puzzles.
        merged = list(by_id.values())
        payload = json.dumps(merged, ensure_ascii=False, indent=2, allow_nan=False).encode("utf-8")
        save = QSaveFile(str(self.custom_bank_path))
        save.setDirectWriteFallback(False)
        if not save.open(QIODevice.OpenModeFlag.WriteOnly):
            raise OSError(save.errorString())
        if save.write(payload) != len(payload):
            message = save.errorString()
            save.cancelWriting()
            raise OSError(message)
        if not save.commit():
            raise OSError(save.errorString())

    def _append_imported(self, imported):
        if not imported:
            QMessageBox.information(
                self, "No candidate puzzles found",
                "The selected source produced no candidate puzzles. For PGN files, Phoenix only extracts positions "
                "where the played move differs from Stockfish's top choice. Try another game or source."
            )
            return
        existing_ids = {p.get("puzzle_id") for p in self.puzzles}
        added = []
        for source in imported:
            if not isinstance(source, dict):
                continue
            key = source.get("puzzle_id")
            if not key or key in existing_ids:
                continue
            existing_ids.add(key)
            added.append(self._prepare_puzzle(source))
        if not added:
            QMessageBox.information(self, "No new puzzles", "The import did not add any new puzzles. They may already be in your custom puzzle bank.")
            return
        self.puzzles.extend(added)
        try:
            self._persist_custom_bank(added)
            saved_text = f"Saved separately in {self.custom_bank_path.name}."
        except Exception as exc:
            saved_text = f"Available for this session only. Could not save puzzles: {exc}"
        self._refresh_source_filter()
        self._update_preview()
        QMessageBox.information(
            self, "Puzzles imported",
            f"Added {len(added)} puzzle(s) to this generator.\n{saved_text}\n\n"
            "Your existing training_puzzles.json and saved Position Lab variations were not modified."
        )

    def _refresh_source_filter(self):
        current = self.source_combo.currentData()
        sources = sorted({p.get("source_game", "Previously reviewed game") for p in self.puzzles})
        self.source_combo.blockSignals(True)
        self.source_combo.clear()
        self.source_combo.addItem("All sources", "All")
        for name in sources:
            self.source_combo.addItem(name, name)
        index = self.source_combo.findData(current)
        if index >= 0:
            self.source_combo.setCurrentIndex(index)
        self.source_combo.blockSignals(False)

    def _add_combo(self, form, label, options):
        combo = QComboBox()
        for text, data in options:
            combo.addItem(text, data)
        form.addRow(label, combo)
        self._filter_combos.append(combo)
        return combo

    def _build_ui(self):
        self.setStyleSheet("""
            QDialog, QWidget { background:#202020; color:#f1f1f1; font-family:'Segoe UI',Arial; font-size:13px; }
            QLabel#title { font-size:22px; font-weight:800; }
            QLabel#muted { color:#b7b7b7; }
            QFrame#panel { background:#292929; border:1px solid #414141; border-radius:9px; }
            QComboBox, QSpinBox { background:#343434; color:#f1f1f1; border:1px solid #555; border-radius:5px; padding:7px; min-height:22px; }
            QPushButton { background:#414141; color:#fff; border:0; border-radius:6px; padding:9px 12px; }
            QPushButton#primary { background:#81b64c; color:#15200f; font-weight:700; }
            QPushButton:disabled { color:#777; background:#303030; }
        """)
        root = QVBoxLayout(self)
        root.setContentsMargins(18, 16, 18, 16)
        root.setSpacing(10)

        title = QLabel("♟  CUSTOM TRAINING GENERATOR")
        title.setObjectName("title")
        root.addWidget(title)
        intro = QLabel(
            "Imported FEN, PGN and Lichess puzzles are saved permanently. Mistake puzzles from a game "
            "are temporary: they appear here only while that game is loaded and analysed. Choose which "
            "collection to practise below."
        )
        intro.setObjectName("muted"); intro.setWordWrap(True)
        root.addWidget(intro)

        import_panel = QFrame(); import_panel.setObjectName("panel")
        import_layout = QVBoxLayout(import_panel)
        import_layout.setContentsMargins(12, 10, 12, 10); import_layout.setSpacing(8)
        import_title = QLabel("ADD PUZZLES FROM OTHER SOURCES")
        import_title.setStyleSheet("font-weight:700;color:#c9f0a7;")
        import_layout.addWidget(import_title)
        tools = QHBoxLayout()
        self.fen_button = QPushButton("＋ Add FEN")
        self.pgn_button = QPushButton("＋ Import PGN")
        self.lichess_button = QPushButton("＋ Lichess CSV / .zst")
        self.lichess_web_button = QPushButton("Get Lichess database ↗")
        self.fen_button.clicked.connect(self._import_fen)
        self.pgn_button.clicked.connect(self._import_pgn)
        self.lichess_button.clicked.connect(self._import_lichess)
        self.lichess_web_button.clicked.connect(
            lambda: QDesktopServices.openUrl(QUrl("https://database.lichess.org/"))
        )
        for button in (self.fen_button, self.pgn_button, self.lichess_button, self.lichess_web_button):
            tools.addWidget(button)
        import_layout.addLayout(tools)
        self.import_status = QLabel("FEN and PGN imports are analysed with the Stockfish executable in your engine folder.")
        self.import_status.setObjectName("muted"); self.import_status.setWordWrap(True)
        import_layout.addWidget(self.import_status)
        root.addWidget(import_panel)

        panel = QFrame(); panel.setObjectName("panel")
        panel_layout = QVBoxLayout(panel)
        panel_layout.setContentsMargins(16, 12, 16, 12); panel_layout.setSpacing(8)
        root.addWidget(panel, 1)
        form = QFormLayout()
        form.setVerticalSpacing(9); form.setHorizontalSpacing(14)
        form.setLabelAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        panel_layout.addLayout(form)
        self.theme_combo = self._add_combo(
            form, "Tactical theme",
            [("All themes", "All")] + [(name, name) for name in THEME_CHOICES],
        )
        self.difficulty_combo = self._add_combo(
            form, "Estimated difficulty",
            [("Any difficulty", "All"), ("Beginner", "Beginner"),
             ("Intermediate", "Intermediate"), ("Advanced", "Advanced")],
        )
        self.error_combo = self._add_combo(
            form, "Puzzle type / source",
            [("Any puzzle type", "All"), ("Inaccuracy", "Inaccuracy"),
             ("Mistake", "Mistake"), ("Blunder", "Blunder"), ("Miss", "Miss"),
             ("Imported puzzle", "Imported")],
        )
        self.collection_combo = self._add_combo(
            form, "Puzzle collection",
            [("Imported puzzles (saved)", "imported"),
             ("Current analysed game's puzzles (temporary)", "review"),
             ("Both collections", "all")],
        )
        has_current_game = any(p.get("source_kind", "review") == "review" for p in self.puzzles)
        if not has_current_game:
            model = self.collection_combo.model()
            for disabled_value in ("review", "all"):
                index = self.collection_combo.findData(disabled_value)
                if index >= 0:
                    item = model.item(index)
                    if item is not None:
                        item.setEnabled(False)
        # Imported puzzles are the safe default. Choose the current game or both
        # collections explicitly when a reviewed game has been analysed.
        self.collection_combo.setCurrentIndex(self.collection_combo.findData("imported"))
        self.side_combo = self._add_combo(
            form, "Side to practise",
            [("Any side", "All"), ("White to move", "White"), ("Black to move", "Black")],
        )
        self.side_combo.setToolTip(
            "Both players' mistakes are included. This filters by the colour that has the move in the puzzle."
        )
        sources = sorted({p.get("source_game", "Previously reviewed game") for p in self.puzzles})
        self.source_combo = self._add_combo(
            form, "Puzzle source",
            [("All sources", "All")] + [(name, name) for name in sources],
        )
        self.count_combo = self._add_combo(
            form, "Puzzles in this session",
            [("5 puzzles", 5), ("10 puzzles", 10), ("20 puzzles", 20),
             ("50 puzzles", 50), ("All matching puzzles", 0)],
        )
        self.count_combo.setCurrentIndex(1)
        self.order_combo = self._add_combo(
            form, "Puzzle order",
            [("Shuffle (recommended)", "shuffle"), ("Easiest first", "easy"),
             ("Most challenging first", "hard"), ("Most serious mistakes first", "severity"),
             ("Original order", "original")],
        )
        difficulty_note = QLabel(
            "Game-derived puzzles exist only for the currently analysed game and are not saved. Imported FEN, PGN and "
            "Lichess puzzles persist in custom_training_puzzles.json. The old training_puzzles.json file is ignored "
            "and left untouched."
        )
        difficulty_note.setObjectName("muted"); difficulty_note.setWordWrap(True)
        panel_layout.addWidget(difficulty_note)
        self.preview_label = QLabel("")
        self.preview_label.setStyleSheet(
            "background:#202020;border:1px solid #414141;border-radius:7px;padding:10px;color:#c9f0a7;font-weight:700;"
        )
        self.preview_label.setWordWrap(True)
        panel_layout.addWidget(self.preview_label)

        footer = QHBoxLayout(); footer.addStretch(1)
        self.cancel_button = QPushButton("Close")
        self.cancel_button.clicked.connect(self._cancel_or_close)
        footer.addWidget(self.cancel_button)
        self.start_button = QPushButton("Start custom training  ▶")
        self.start_button.setObjectName("primary")
        self.start_button.clicked.connect(self._accept_selection)
        footer.addWidget(self.start_button)
        root.addLayout(footer)

    def _set_import_running(self, running: bool, message: str):
        for button in (self.fen_button, self.pgn_button, self.lichess_button, self.lichess_web_button):
            button.setEnabled(not running)
        self.cancel_button.setText("Cancel import" if running else "Close")
        self.cancel_button.setEnabled(True)
        self.import_status.setText(message)
        if running:
            self.start_button.setEnabled(False)

    def _cancel_or_close(self):
        worker = self._active_worker
        if worker is None:
            self.reject()
        elif not self._worker_result_handled and not self._cancel_requested:
            self._cancel_requested = True
            self.cancel_button.setEnabled(False)
            self.import_status.setText("Stopping import…")
            worker.requestInterruption()

    def _start_worker(self, worker, description: str):
        if self._active_worker is not None:
            QMessageBox.information(self, "Import running", "Please let the current import finish before starting another one.")
            return
        self._active_worker = worker
        self._cancel_requested = False
        self._pending_import_description = description
        self._set_import_running(True, description)
        self._worker_result_handled = False
        worker.progress.connect(self._worker_progress)
        worker.completed.connect(self._worker_completed)
        worker.failed.connect(self._worker_failed)
        worker.finished.connect(self._worker_finished)
        worker.start()

    def _worker_progress(self, message: str):
        if self._cancel_requested or self._active_worker is None or self.sender() is not self._active_worker:
            return
        self.import_status.setText(message)

    def _worker_completed(self, records):
        if self._cancel_requested or self._active_worker is None or self.sender() is not self._active_worker:
            return
        self._worker_result_handled = True
        self.cancel_button.setEnabled(False)
        self.import_status.setText(f"{self._pending_import_description} completed.")
        self._append_imported(records)

    def _worker_failed(self, message):
        if self._cancel_requested or self._active_worker is None or self.sender() is not self._active_worker:
            return
        self._worker_result_handled = True
        self.cancel_button.setEnabled(False)
        self.import_status.setText("Import failed. Review the message below.")
        QMessageBox.warning(self, "Puzzle import failed", message)

    def _worker_finished(self):
        worker = self.sender()
        if worker is None or worker is not self._active_worker:
            return
        self._active_worker = None
        message = self.import_status.text() if self._worker_result_handled else "Import stopped."
        self._set_import_running(False, message)
        worker.deleteLater()
        self._update_preview()

    def _import_fen(self):
        fen, ok = QInputDialog.getMultiLineText(
            self, "Add a FEN position", "Paste a full FEN position (six fields):", chess.STARTING_FEN
        )
        if not ok or not fen.strip():
            return
        worker = _ImportWorker("fen", self.project_dir, fen=fen.strip(), depth=12, parent=self)
        self._start_worker(worker, "Stockfish is analysing your FEN position…")

    def _import_pgn(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Import PGN games", "", "Chess PGN files (*.pgn *.txt);;All files (*)"
        )
        if not path:
            return
        maximum, ok = QInputDialog.getInt(
            self, "PGN import size", "Maximum candidate puzzles to extract:", 30, 1, 200, 1
        )
        if not ok:
            return
        worker = _ImportWorker(
            "pgn", self.project_dir, pgn_path=path, max_puzzles=maximum, depth=10, parent=self
        )
        self._start_worker(worker, f"Stockfish is scanning {Path(path).name} for candidate positions…")

    def _import_lichess(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Select the Lichess puzzle database", "",
            "Lichess puzzle database (*.csv *.zst *.csv.zst);;CSV files (*.csv);;All files (*)"
        )
        if not path:
            return
        options = LichessImportOptionsDialog(self)
        if options.exec() != QDialog.DialogCode.Accepted:
            return
        values = options.values()
        if values is None:
            return
        worker = _LichessDatabaseWorker(path, **values, parent=self)
        self._start_worker(worker, f"Reading {Path(path).name}; the database is scanned in the background…")

    def _filtered_puzzles(self):
        theme = self.theme_combo.currentData()
        difficulty = self.difficulty_combo.currentData()
        puzzle_type = self.error_combo.currentData()
        side = self.side_combo.currentData()
        source = self.source_combo.currentData()
        collection = self.collection_combo.currentData()
        result = []
        for puzzle in self.puzzles:
            source_kind = puzzle.get("source_kind", "review")
            if collection == "review" and source_kind != "review":
                continue
            if collection == "imported" and source_kind == "review":
                continue
            if theme != "All" and theme not in puzzle.get("_training_themes", []):
                continue
            if difficulty != "All" and puzzle.get("_training_difficulty") != difficulty:
                continue
            if puzzle_type != "All" and puzzle.get("classification") != puzzle_type:
                continue
            if side != "All":
                try:
                    puzzle_side = chess.Board(puzzle["fen"]).turn
                except (KeyError, TypeError, ValueError):
                    continue
                wanted = chess.WHITE if side == "White" else chess.BLACK
                if puzzle_side != wanted:
                    continue
            if source != "All" and puzzle.get("source_game", "Previously reviewed game") != source:
                continue
            result.append(puzzle)
        return result

    def _update_preview(self, *_):
        if not hasattr(self, "preview_label") or not hasattr(self, "start_button"):
            return
        matches = self._filtered_puzzles()
        count_choice = self.count_combo.currentData()
        session_count = len(matches) if count_choice == 0 else min(len(matches), int(count_choice))
        if matches:
            self.preview_label.setText(
                f"{len(matches):,} puzzles match your filters. This session will contain {session_count} puzzle(s)."
            )
        else:
            self.preview_label.setText(
                f"No puzzles match this collection and the selected filters. Imported puzzles remain saved; "
                f"game puzzles appear only after you load and analyse a game."
            )
        self.start_button.setEnabled(bool(matches) and self._active_worker is None)

    def _accept_selection(self):
        selected = self._filtered_puzzles()
        if not selected:
            return
        order = self.order_combo.currentData()
        if order == "shuffle":
            random.SystemRandom().shuffle(selected)
        elif order == "easy":
            selected.sort(key=lambda p: DIFFICULTY_ORDER.get(p.get("_training_difficulty"), 1))
        elif order == "hard":
            selected.sort(key=lambda p: DIFFICULTY_ORDER.get(p.get("_training_difficulty"), 1), reverse=True)
        elif order == "severity":
            selected.sort(key=lambda p: ERROR_SEVERITY.get(p.get("classification"), 0), reverse=True)
        count_choice = self.count_combo.currentData()
        if count_choice:
            selected = selected[:int(count_choice)]
        self._selected_puzzles = selected
        self.accept()

    def selected_puzzles(self):
        return [dict(puzzle) for puzzle in self._selected_puzzles]

    def done(self, result):
        # Apply the existing import guard to Escape, Reject and Accept too.
        if self._active_worker is not None:
            QMessageBox.information(
                self, "Import still running",
                "Wait for the current import to finish or choose Cancel import before closing the generator."
            )
            return
        super().done(result)

    def closeEvent(self, event):
        super().closeEvent(event)
