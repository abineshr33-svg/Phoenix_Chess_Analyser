"""Phoenix Chess Analyzer — Opening Repertoire Lab.

Stores personal opening lines independently from game-review and Position Lab data.
"""
from __future__ import annotations

import json
import uuid
from pathlib import Path
from typing import Any

import chess
import chess.pgn
import chess.svg
from board_effects import present_effects
from PySide6.QtCore import Qt, QByteArray
from PySide6.QtGui import QPainter, QPixmap, QTextCursor
from PySide6.QtSvg import QSvgRenderer
from PySide6.QtWidgets import (
    QDialog, QVBoxLayout, QHBoxLayout, QLabel, QPushButton, QListWidget,
    QListWidgetItem, QLineEdit, QTextEdit, QComboBox, QFileDialog,
    QMessageBox, QInputDialog, QSplitter, QGroupBox, QFormLayout, QWidget, QGridLayout,
)


class OpeningRepertoireStore:
    """Atomic, dedicated JSON storage for personal opening repertoires."""
    def __init__(self, path: str | Path):
        self.path = Path(path)

    def load(self) -> dict[str, Any]:
        if not self.path.exists():
            return {"schema_version": 1, "openings": []}
        try:
            data = json.loads(self.path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            raise RuntimeError(f"Could not read {self.path.name}: {exc}") from exc
        if not isinstance(data, dict) or data.get("schema_version") != 1 or not isinstance(data.get("openings"), list):
            raise RuntimeError(f"{self.path.name} has an unsupported or invalid format. It was not overwritten.")
        data["openings"] = [x for x in data["openings"] if isinstance(x, dict) and x.get("id")]
        return data

    def save(self, data: dict[str, Any]) -> None:
        if not isinstance(data, dict) or not isinstance(data.get("openings"), list):
            raise ValueError("Invalid repertoire data; refusing to save.")
        self.path.parent.mkdir(parents=True, exist_ok=True)
        temp = self.path.with_suffix(self.path.suffix + ".tmp")
        temp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        temp.replace(self.path)


def _line_from_san(text: str, start_fen: str = chess.STARTING_FEN) -> list[str]:
    board = chess.Board(start_fen)
    moves: list[str] = []
    # Accept normal SAN with move numbers and common PGN punctuation/comments.
    cleaned = text.replace("\n", " ")
    tokens = []
    for token in cleaned.split():
        token = token.strip()
        if not token or token.startswith("{") or token.startswith(";") or token.startswith("$"):
            continue
        # Accept both spaced (1. e4) and compact (1.e4 / 1...e5) PGN move numbers.
        import re
        token = re.sub(r"^\d+\.(?:\.\.)?", "", token)
        if not token or token in {"1-0", "0-1", "1/2-1/2", "*"}:
            continue
        token = token.replace("!", "").replace("?", "")
        if token.startswith("$"):
            continue
        tokens.append(token)
    for token in tokens:
        move = board.parse_san(token)
        moves.append(move.uci())
        board.push(move)
    if not moves:
        raise ValueError("Enter at least one legal chess move in SAN notation.")
    return moves


def _san_line(moves: list[str]) -> str:
    board = chess.Board()
    out = []
    for raw in moves:
        move = chess.Move.from_uci(raw)
        if move not in board.legal_moves:
            raise ValueError("Saved line contains an illegal move.")
        prefix = f"{board.fullmove_number}." if board.turn == chess.WHITE else f"{board.fullmove_number}..."
        out.append(f"{prefix} {board.san(move)}")
        board.push(move)
    return " ".join(out)


class RepertoirePracticeDialog(QDialog):
    """Practise one saved line from the selected player's perspective."""

    def __init__(self, opening: dict[str, Any], line: dict[str, Any], parent=None):
        super().__init__(parent)
        self.opening = opening
        self.line = line
        self.board = chess.Board()
        self.index = 0
        self._line_valid = True
        side_name = str(opening.get("side", "White")).strip().casefold()
        self.side = chess.WHITE if side_name == "white" else chess.BLACK
        self.moves = list(line.get("moves", []))
        self.played_moves: list[tuple[int, bool, str]] = []
        self._last_feedback = (
            "Enter your next repertoire move in SAN (for example, Nf3). "
            "Phoenix will automatically play the opponent's saved reply."
        )

        self.setWindowTitle(f"Practice — {opening.get('name', 'Opening')}")
        self.resize(950, 500)
        outer = QHBoxLayout(self)
        self.board_panel = QWidget(self)
        grid = QGridLayout(self.board_panel)
        grid.setContentsMargins(4, 4, 4, 4)
        grid.setSpacing(2)
        self.squares = []
        self._piece_cache = {}
        files = "abcdefgh" if self.side == chess.WHITE else "hgfedcba"
        ranks = range(8, 0, -1) if self.side == chess.WHITE else range(1, 9)
        for row, rank in enumerate(ranks):
            rank_label = QLabel(str(rank))
            rank_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            grid.addWidget(rank_label, row, 0)
            squares_row = []
            for col, file_name in enumerate(files):
                square = QLabel()
                square.square_name = f"{file_name}{rank}"
                square.setFixedSize(48, 48)
                square.setAlignment(Qt.AlignmentFlag.AlignCenter)
                square.setStyleSheet(
                    "background:" + ("#f0d9b5" if (row+col)%2 == 0 else "#769656") +
                    ";border:0;border-radius:3px;padding:0;"
                )
                grid.addWidget(square, row, col + 1)
                squares_row.append(square)
            self.squares.append(squares_row)
        for col, file_name in enumerate(files):
            label = QLabel(file_name)
            label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            grid.addWidget(label, 8, col + 1)
        outer.addWidget(self.board_panel, 0, Qt.AlignmentFlag.AlignVCenter)
        right = QWidget(self)
        root = QVBoxLayout(right)
        outer.addWidget(right, 1)
        self.heading = QLabel(
            f"Practise as {opening.get('side', 'White')} · {line.get('name', 'Line')}"
        )
        self.heading.setStyleSheet("font-size:18px;font-weight:700;")
        root.addWidget(self.heading)

        self.position = QLabel()
        self.position.setWordWrap(True)
        root.addWidget(self.position)

        history_heading = QLabel("Moves played")
        history_heading.setStyleSheet("font-weight:700;")
        root.addWidget(history_heading)
        self.move_history = QTextEdit()
        self.move_history.setReadOnly(True)
        self.move_history.setPlaceholderText(
            "Your moves and Phoenix's replies will appear here as you play."
        )
        self.move_history.setMinimumHeight(110)
        self.move_history.setMaximumHeight(180)
        root.addWidget(self.move_history)

        self.status = QLabel(self._last_feedback)
        self.status.setWordWrap(True)
        root.addWidget(self.status)

        row = QHBoxLayout()
        self.move_input = QLineEdit()
        self.move_input.setPlaceholderText("Your move (SAN)")
        self.play_button = QPushButton("Play move")
        self.play_button.setObjectName("primary")
        self.play_button.clicked.connect(self._play)
        self.move_input.returnPressed.connect(self._play)
        row.addWidget(self.move_input, 1)
        row.addWidget(self.play_button)
        root.addLayout(row)

        close_button = QPushButton("Close")
        close_button.clicked.connect(self.accept)
        root.addWidget(close_button)

        # A repertoire line is stored as UCI moves from the initial position.
        # Validate it up front so malformed saved data cannot silently desync
        # the practice board and move counter.
        try:
            self._validate_saved_line()
        except Exception as exc:
            self._line_valid = False
            self._last_feedback = f"This saved line cannot be practised: {exc}"
            self.status.setText(self._last_feedback)
            self.move_input.setEnabled(False)
            self.play_button.setEnabled(False)
            self._refresh()
            return

        self._render_practice_board()
        self._refresh()

    def showEvent(self, event):
        super().showEvent(event)
        if self._line_valid and self.index == 0 and self.board.turn != self.side:
            if self._play_opponent_reply_if_needed():
                self._refresh()
                if self.index >= len(self.moves):
                    self.status.setText("Practice complete! You reached the end of this saved line.")

    def _piece_pixmap(self, piece):
        key = piece.symbol()
        if key not in self._piece_cache:
            renderer = QSvgRenderer(QByteArray(chess.svg.piece(piece, size=44).encode("utf-8")))
            pixmap = QPixmap(44, 44)
            pixmap.fill(Qt.GlobalColor.transparent)
            painter = QPainter(pixmap)
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            renderer.render(painter)
            painter.end()
            self._piece_cache[key] = pixmap
        return self._piece_cache[key]

    def _render_practice_board(self):
        for row in self.squares:
            for square in row:
                piece = self.board.piece_at(chess.parse_square(square.square_name))
                square.setPixmap(self._piece_pixmap(piece) if piece else QPixmap())
        present_effects(self, self.board_panel, self.squares, self._piece_pixmap,
                        self.board, self.side, max_steps=2)

    def _validate_saved_line(self):
        if not self.moves:
            raise ValueError("the line contains no moves")
        check_board = chess.Board()
        for number, raw in enumerate(self.moves, 1):
            try:
                move = chess.Move.from_uci(str(raw))
            except Exception as exc:
                raise ValueError(f"move {number} is not valid UCI data ({raw!r})") from exc
            if move not in check_board.legal_moves:
                raise ValueError(
                    f"move {number} ({raw!r}) is illegal in the position reached"
                )
            check_board.push(move)

    def _append_move(self, move: chess.Move):
        move_number = self.board.fullmove_number
        is_white = self.board.turn == chess.WHITE
        san = self.board.san(move)
        self.board.push(move)
        self.played_moves.append((move_number, is_white, san))
        self.index += 1
        self._render_move_history()

    def _play_opponent_reply_if_needed(self) -> bool:
        """Play the next saved move only when it belongs to the opponent."""
        if self.index >= len(self.moves):
            return False
        if self.board.turn == self.side:
            return False

        raw = self.moves[self.index]
        move = chess.Move.from_uci(str(raw))
        if move not in self.board.legal_moves:
            self._last_feedback = (
                f"Saved opponent reply {raw!r} is illegal at this position. "
                "The saved line may be damaged."
            )
            self.status.setText(self._last_feedback)
            self.play_button.setEnabled(False)
            self.move_input.setEnabled(False)
            return False

        self._append_move(move)
        return True

    def _render_move_history(self):
        parts = []
        for move_number, is_white, san in self.played_moves:
            marker = f"{move_number}." if is_white else f"{move_number}..."
            parts.append(f"{marker} {san}")
        self.move_history.setPlainText("  ".join(parts))
        cursor = self.move_history.textCursor()
        cursor.movePosition(QTextCursor.MoveOperation.End)
        self.move_history.setTextCursor(cursor)

    def _refresh(self):
        self._render_practice_board()
        if self.index >= len(self.moves):
            self.position.setText(f"Practice complete · {len(self.moves)} saved moves played")
            self.move_input.setEnabled(False)
            self.play_button.setEnabled(False)
        else:
            move_number = self.board.fullmove_number
            side_to_move = "White" if self.board.turn == chess.WHITE else "Black"
            self.position.setText(
                f"Move {move_number} · {side_to_move} to move "
                f"({self.index} of {len(self.moves)} saved plies completed)"
            )
            can_play = self._line_valid and self.board.turn == self.side
            self.move_input.setEnabled(can_play)
            self.play_button.setEnabled(can_play)

    def _play(self):
        if not self._line_valid or self.index >= len(self.moves):
            return
        if self.board.turn != self.side:
            self._last_feedback = (
                "Please wait: Phoenix must play the opponent's saved reply first."
            )
            self.status.setText(self._last_feedback)
            return

        raw = self.move_input.text().strip()
        if not raw:
            return

        try:
            expected = chess.Move.from_uci(str(self.moves[self.index]))
            attempted = self.board.parse_san(raw)
        except (ValueError, chess.InvalidMoveError, chess.IllegalMoveError,
                chess.AmbiguousMoveError) as exc:
            self._last_feedback = f"That is not a legal move here: {exc}"
            self.status.setText(self._last_feedback)
            return

        if attempted != expected:
            expected_san = self.board.san(expected)
            self._last_feedback = (
                f"Not the saved repertoire move. Try again. "
                f"(The saved move here is {expected_san}.)"
            )
            self.status.setText(self._last_feedback)
            return

        # Record the player's move, then immediately record the opponent's
        # saved response. The UI refresh happens only after both are processed.
        self._append_move(attempted)
        opponent_played = self._play_opponent_reply_if_needed()
        self.move_input.clear()

        if self.index >= len(self.moves):
            self._last_feedback = (
                "Practice complete! You reached the end of this saved line."
            )
        elif opponent_played:
            self._last_feedback = "Correct! Phoenix played the opponent's saved reply."
        elif self.board.turn == self.side:
            self._last_feedback = "Correct move. It is your turn again."
        else:
            self._last_feedback = (
                "Your move was recorded, but the opponent's reply could not be played."
            )

        self.status.setText(self._last_feedback)
        self._refresh()
        if self.index < len(self.moves) and self.board.turn == self.side:
            self.move_input.setFocus()


class OpeningRepertoireDialog(QDialog):
    def __init__(self, store: OpeningRepertoireStore, parent=None):
        super().__init__(parent)
        self.store = store
        self.data = self.store.load()
        self.current_opening_id: str | None = None
        self.current_line_id: str | None = None
        self._loading_comment = False
        self.setWindowTitle("Phoenix — Opening Repertoire Lab")
        self.resize(1120, 760)
        self.setMinimumSize(900, 620)
        self.setStyleSheet("""
            QDialog, QWidget { background:#202020; color:#f1f1f1; font-family:'Segoe UI',Arial; font-size:13px; }
            QGroupBox { border:1px solid #414141; border-radius:8px; margin-top:10px; padding:10px; font-weight:700; }
            QGroupBox::title { subcontrol-origin:margin; left:10px; padding:0 5px; }
            QLabel#muted { color:#b7b7b7; }
            QPushButton { background:#414141; color:white; border:0; border-radius:6px; padding:8px 12px; }
            QPushButton:hover { background:#515151; }
            QPushButton#primary { background:#81b64c; font-weight:700; }
            QListWidget, QLineEdit, QTextEdit, QComboBox { background:#292929; border:1px solid #414141; border-radius:5px; padding:6px; color:#f1f1f1; }
        """)
        root = QVBoxLayout(self)
        intro = QLabel("Create and organize your own White and Black opening lines. Changes are saved locally and separately from your game reviews.")
        intro.setWordWrap(True)
        intro.setObjectName("muted")
        root.addWidget(intro)
        split = QSplitter(Qt.Orientation.Horizontal)
        root.addWidget(split, 1)

        left = QWidget(); left_layout = QVBoxLayout(left)
        opening_group = QGroupBox("My openings"); og = QVBoxLayout(opening_group)
        self.side_filter = QComboBox(); self.side_filter.addItems(["All sides", "White", "Black"])
        self.side_filter.currentIndexChanged.connect(self._refresh_openings)
        og.addWidget(self.side_filter)
        self.openings_list = QListWidget(); self.openings_list.currentItemChanged.connect(self._opening_selected)
        og.addWidget(self.openings_list, 1)
        add_opening = QPushButton("＋ Add opening"); add_opening.setObjectName("primary"); add_opening.clicked.connect(self._add_opening)
        rename_opening = QPushButton("Rename opening"); rename_opening.clicked.connect(self._rename_opening)
        delete_opening = QPushButton("Delete opening"); delete_opening.clicked.connect(self._delete_opening)
        for b in (add_opening, rename_opening, delete_opening): og.addWidget(b)
        left_layout.addWidget(opening_group)
        split.addWidget(left)

        right = QWidget(); right_layout = QVBoxLayout(right)
        line_group = QGroupBox("Lines and variations"); lg = QVBoxLayout(line_group)
        self.opening_title = QLabel("Select or add an opening")
        self.opening_title.setStyleSheet("font-size:17px;font-weight:700;")
        lg.addWidget(self.opening_title)
        self.lines_list = QListWidget(); self.lines_list.currentItemChanged.connect(self._line_selected)
        lg.addWidget(self.lines_list, 1)
        line_buttons = QHBoxLayout()
        self.add_line_button = QPushButton("＋ Add line"); self.add_line_button.clicked.connect(self._add_line)
        self.branch_button = QPushButton("Add branch from selected line"); self.branch_button.clicked.connect(self._add_branch)
        self.import_button = QPushButton("Import PGN"); self.import_button.clicked.connect(self._import_pgn)
        for b in (self.add_line_button, self.branch_button, self.import_button): line_buttons.addWidget(b)
        lg.addLayout(line_buttons)
        edit_buttons = QHBoxLayout()
        rename_line = QPushButton("Rename line"); rename_line.clicked.connect(self._rename_line)
        delete_line = QPushButton("Delete line"); delete_line.clicked.connect(self._delete_line)
        self.practice_button = QPushButton("▶ Practise line"); self.practice_button.setObjectName("primary"); self.practice_button.clicked.connect(self._practice)
        for b in (rename_line, delete_line, self.practice_button): edit_buttons.addWidget(b)
        lg.addLayout(edit_buttons)
        right_layout.addWidget(line_group, 3)

        comment_group = QGroupBox("Move comments"); cg = QVBoxLayout(comment_group)
        form = QFormLayout()
        self.comment_move = QComboBox(); self.comment_move.currentIndexChanged.connect(self._comment_move_changed)
        form.addRow("Move / position", self.comment_move)
        cg.addLayout(form)
        self.comment_text = QTextEdit(); self.comment_text.setPlaceholderText("Write your note about this move or position…")
        self.comment_text.setMaximumHeight(100)
        cg.addWidget(self.comment_text)
        save_comment = QPushButton("Save comment"); save_comment.clicked.connect(self._save_comment)
        cg.addWidget(save_comment)
        right_layout.addWidget(comment_group, 1)
        split.addWidget(right); split.setSizes([300, 760])
        footer = QHBoxLayout(); footer.addStretch(1)
        close = QPushButton("Close"); close.clicked.connect(self.accept); footer.addWidget(close)
        root.addLayout(footer)
        self._refresh_openings()

    def _opening(self):
        return next((x for x in self.data["openings"] if x.get("id") == self.current_opening_id), None)

    def _line(self):
        opening = self._opening()
        if not opening: return None
        return next((x for x in opening.get("lines", []) if x.get("id") == self.current_line_id), None)

    def _save(self):
        try:
            self.store.save(self.data)
        except Exception as exc:
            QMessageBox.critical(self, "Could not save repertoire", str(exc))
            return False
        return True

    def _refresh_openings(self, *_):
        current = self.current_opening_id
        self.openings_list.blockSignals(True); self.openings_list.clear()
        wanted = self.side_filter.currentText()
        for opening in self.data["openings"]:
            if wanted != "All sides" and opening.get("side") != wanted: continue
            item = QListWidgetItem(f"{opening.get('name', 'Opening')}  ·  {opening.get('side', 'White')}")
            item.setData(Qt.ItemDataRole.UserRole, opening["id"])
            self.openings_list.addItem(item)
            if opening["id"] == current: self.openings_list.setCurrentItem(item)
        self.openings_list.blockSignals(False)
        if self.openings_list.currentItem(): self._opening_selected(self.openings_list.currentItem(), None)
        else:
            self.current_opening_id = None; self.current_line_id = None
            self.lines_list.clear(); self.opening_title.setText("Select or add an opening")
            self._refresh_comment_controls()

    def _opening_selected(self, current, _previous):
        self.current_opening_id = current.data(Qt.ItemDataRole.UserRole) if current else None
        self.current_line_id = None
        opening = self._opening()
        self.opening_title.setText(f"{opening.get('name')} · {opening.get('side')}") if opening else self.opening_title.setText("Select or add an opening")
        self._refresh_lines()

    def _refresh_lines(self):
        opening = self._opening(); self.lines_list.blockSignals(True); self.lines_list.clear()
        if opening:
            for line in opening.get("lines", []):
                try: san = _san_line(line.get("moves", []))
                except Exception: san = "Invalid saved line"
                parent = line.get("parent_line_id")
                label = ("↳ " if parent else "") + f"{line.get('name', 'Line')}  ·  {san}"
                item = QListWidgetItem(label); item.setData(Qt.ItemDataRole.UserRole, line.get("id")); self.lines_list.addItem(item)
        self.lines_list.blockSignals(False)
        self._refresh_comment_controls()

    def _line_selected(self, current, _previous):
        self.current_line_id = current.data(Qt.ItemDataRole.UserRole) if current else None
        self._refresh_comment_controls()

    def _refresh_comment_controls(self):
        line = self._line()
        self.comment_move.blockSignals(True); self.comment_move.clear()
        if line:
            board = chess.Board()
            self.comment_move.addItem("Starting position", 0)
            for i, raw in enumerate(line.get("moves", []), 1):
                move = chess.Move.from_uci(raw)
                san = board.san(move); board.push(move)
                self.comment_move.addItem(f"After {i}. {san}", i)
        self.comment_move.blockSignals(False)
        self.comment_text.clear()
        self.comment_text.setEnabled(bool(line))
        if line: self._comment_move_changed()
        self.practice_button.setEnabled(bool(line))
        self.branch_button.setEnabled(bool(line))

    def _comment_move_changed(self, *_):
        line = self._line()
        if not line: return
        key = str(self.comment_move.currentData() or 0)
        self.comment_text.setPlainText(str(line.get("comments", {}).get(key, "")))

    def _add_opening(self):
        name, ok = QInputDialog.getText(self, "Add opening", "Opening name:")
        if not ok or not name.strip(): return
        side, accepted = QInputDialog.getItem(self, "Repertoire side", "Which colour will you play?", ["White", "Black"], 0, False)
        if not accepted: return
        opening = {"id": uuid.uuid4().hex, "name": name.strip(), "side": side, "lines": []}
        self.data["openings"].append(opening)
        if self._save(): self._refresh_openings();
        for i in range(self.openings_list.count()):
            if self.openings_list.item(i).data(Qt.ItemDataRole.UserRole) == opening["id"]: self.openings_list.setCurrentRow(i); break

    def _rename_opening(self):
        opening = self._opening()
        if not opening: return
        name, ok = QInputDialog.getText(self, "Rename opening", "Name:", text=opening.get("name", ""))
        if ok and name.strip(): opening["name"] = name.strip(); self._save(); self._refresh_openings()

    def _delete_opening(self):
        opening = self._opening()
        if not opening: return
        if QMessageBox.question(self, "Delete opening", f"Delete '{opening.get('name')}' and all its lines?") != QMessageBox.StandardButton.Yes: return
        self.data["openings"] = [x for x in self.data["openings"] if x.get("id") != opening["id"]]
        self.current_opening_id = None; self.current_line_id = None
        if self._save(): self._refresh_openings()

    def _ask_line(self, title, prompt, initial="", start_fen=chess.STARTING_FEN):
        text, ok = QInputDialog.getMultiLineText(self, title, prompt, initial)
        if not ok: return None
        try: return _line_from_san(text, start_fen=start_fen)
        except Exception as exc:
            QMessageBox.warning(self, "Invalid move line", f"Phoenix could not read that line:\n{exc}")
            return None

    def _add_line(self):
        opening = self._opening()
        if not opening: QMessageBox.information(self, "Select opening", "Add or select an opening first."); return
        moves = self._ask_line("Add repertoire line", "Enter legal moves in SAN (example: 1. e4 e5 2. Nf3 Nc6):")
        if not moves: return
        name, ok = QInputDialog.getText(self, "Name line", "Line name:", text=f"Line {len(opening['lines']) + 1}")
        if not ok or not name.strip(): return
        opening["lines"].append({"id": uuid.uuid4().hex, "name": name.strip(), "moves": moves, "comments": {}, "parent_line_id": None, "branch_from_ply": 0})
        if self._save(): self._refresh_lines()

    def _add_branch(self):
        opening = self._opening(); parent = self._line()
        if not opening or not parent: return
        # Present branch points in familiar chess notation. The internal
        # half-move index is kept hidden to avoid off-by-one confusion.
        branch_options = [("Starting position", 0)]
        label_board = chess.Board()
        for index, raw in enumerate(parent.get("moves", []), 1):
            try:
                move = chess.Move.from_uci(raw)
                san = label_board.san(move)
                if label_board.turn == chess.WHITE:
                    move_label = f"After {label_board.fullmove_number}. {san}"
                else:
                    move_label = f"After {label_board.fullmove_number}... {san}"
                branch_options.append((move_label, index))
                label_board.push(move)
            except Exception as exc:
                QMessageBox.warning(self, "Invalid saved line", str(exc))
                return

        labels = [label for label, _ in branch_options]
        selected_label, ok = QInputDialog.getItem(
            self,
            "Branch point",
            "Choose the position after which the variation begins:",
            labels,
            0,
            False,
        )
        if not ok:
            return
        ply = dict(branch_options)[selected_label]
        branch_board = chess.Board()
        try:
            for raw in parent["moves"][:ply]: branch_board.push_uci(raw)
        except Exception as exc:
            QMessageBox.warning(self, "Invalid saved line", str(exc)); return
        moves = self._ask_line(
            "Add variation",
            "Enter the alternative continuation from the selected branch point in SAN:",
            start_fen=branch_board.fen(),
        )
        if not moves: return
        name, accepted = QInputDialog.getText(self, "Name variation", "Variation name:", text=f"Variation {len(opening['lines']) + 1}")
        if not accepted or not name.strip(): return
        # Validate branch moves from the actual selected parent position.
        board = chess.Board()
        try:
            for raw in parent["moves"][:ply]: board.push_uci(raw)
            for raw in moves:
                move = chess.Move.from_uci(raw)
                if move not in board.legal_moves: raise ValueError("The alternative line is illegal from this branch point.")
                board.push(move)
        except Exception as exc:
            QMessageBox.warning(self, "Invalid variation", str(exc)); return
        opening["lines"].append({"id": uuid.uuid4().hex, "name": name.strip(), "moves": parent["moves"][:ply] + moves, "comments": {}, "parent_line_id": parent["id"], "branch_from_ply": ply})
        if self._save(): self._refresh_lines()

    def _import_pgn(self):
        opening = self._opening()
        if not opening:
            QMessageBox.information(self, "Select opening", "Select an opening before importing PGN.")
            return
        path, _ = QFileDialog.getOpenFileName(
            self, "Import opening PGN", "", "PGN files (*.pgn);;All files (*.*)"
        )
        if not path:
            return

        imported = []
        fallback_name = Path(path).stem.replace("_", " ").strip() or "Imported opening"
        try:
            with open(path, "r", encoding="utf-8-sig", errors="replace") as handle:
                while game := chess.pgn.read_game(handle):
                    if game.errors:
                        continue
                    # Prefer the PGN Event tag; use the file name when it is absent.
                    game_name = (game.headers.get("Event", "").strip()
                                 or game.headers.get("Opening", "").strip()
                                 or fallback_name)

                    # Preserve each distinct branch in the PGN tree as its own saved line.
                    def walk(node, prefix):
                        if not node.variations:
                            if prefix:
                                imported.append((prefix, game_name))
                            return
                        for child in node.variations:
                            walk(child, prefix + [child.move.uci()])

                    walk(game, [])
                    if not game.variations and game.end().board().move_stack:
                        imported.append((
                            [m.uci() for m in game.end().board().move_stack],
                            game_name,
                        ))
        except (OSError, ValueError) as exc:
            QMessageBox.warning(self, "PGN import failed", str(exc))
            return

        unique = []
        seen = set()
        for moves, suggested_name in imported:
            key = tuple(moves)
            if key not in seen:
                seen.add(key)
                unique.append((moves, suggested_name))

        if not unique:
            QMessageBox.information(
                self, "No lines imported",
                "No valid move lines were found in that PGN file."
            )
            return

        # Ask for a meaningful name for every imported line before saving anything.
        named_lines = []
        for index, (moves, suggested_name) in enumerate(unique, 1):
            default_name = suggested_name if len(unique) == 1 else f"{suggested_name} - Variation {index}"
            name, accepted = QInputDialog.getText(
                self,
                "Name imported repertoire line",
                f"Enter a name for imported line {index}:",
                text=default_name,
            )
            if not accepted:
                QMessageBox.information(
                    self, "PGN import cancelled",
                    "Import was cancelled. No lines from this PGN file were added."
                )
                return
            if not name.strip():
                QMessageBox.warning(
                    self, "Line name required",
                    "Please enter a name for every imported line."
                )
                return
            named_lines.append((moves, name.strip()))

        for moves, name in named_lines:
            opening["lines"].append({
                "id": uuid.uuid4().hex,
                "name": name,
                "moves": moves,
                "comments": {},
                "parent_line_id": None,
                "branch_from_ply": 0,
            })

        if self._save():
            self._refresh_lines()
            QMessageBox.information(
                self, "PGN imported",
                f"Imported {len(named_lines)} named line(s)."
            )

    def _rename_line(self):
        line = self._line()
        if not line: return
        name, ok = QInputDialog.getText(self, "Rename line", "Name:", text=line.get("name", ""))
        if ok and name.strip(): line["name"] = name.strip(); self._save(); self._refresh_lines()

    def _delete_line(self):
        opening = self._opening(); line = self._line()
        if not opening or not line: return
        if QMessageBox.question(self, "Delete line", f"Delete '{line.get('name')}'?") != QMessageBox.StandardButton.Yes: return
        removed = {line["id"]}; changed = True
        while changed:
            changed = False
            for item in opening["lines"]:
                if item.get("parent_line_id") in removed and item["id"] not in removed: removed.add(item["id"]); changed = True
        opening["lines"] = [x for x in opening["lines"] if x["id"] not in removed]
        self.current_line_id = None
        if self._save(): self._refresh_lines()

    def _save_comment(self):
        line = self._line()
        if not line: return
        key = str(self.comment_move.currentData() or 0)
        comments = line.setdefault("comments", {})
        value = self.comment_text.toPlainText().strip()
        if value: comments[key] = value
        else: comments.pop(key, None)
        self._save()

    def _practice(self):
        opening = self._opening(); line = self._line()
        if opening and line:
            dialog = RepertoirePracticeDialog(opening, line, self)
            dialog.exec()
