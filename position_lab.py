"""Phoenix Position Lab: an isolated, interactive variation-analysis workspace."""
from __future__ import annotations

import json
import math
from pathlib import Path

import chess
import chess.engine
import chess.svg

from PySide6.QtCore import Qt, QByteArray, QThread, Signal, QPointF, QRectF, QUrl
from PySide6.QtGui import QFont, QPixmap, QPainter, QColor, QPen, QBrush, QDrag, QPainterPath, QPolygonF, QDesktopServices
from PySide6.QtSvg import QSvgRenderer
from PySide6.QtCore import QMimeData, QSaveFile, QIODevice
from PySide6.QtWidgets import (
    QDialog, QWidget, QVBoxLayout, QHBoxLayout, QGridLayout, QLabel,
    QPushButton, QListWidget, QListWidgetItem, QMessageBox, QFrame,
    QSplitter, QInputDialog, QSizePolicy, QAbstractItemView,
    QTableWidget, QTableWidgetItem, QHeaderView, QProgressBar, QPlainTextEdit, QLayout
)

from stockfish_manager import EngineWorkerMixin, StockfishSession, retire_worker


BOARD_SIZE = 66
PIECE_SIZE = 60
LIGHT_SQUARE = "#f0d9b5"
DARK_SQUARE = "#769656"
SELECTED_SQUARE = "#f6e56d"
LAST_MOVE_SQUARE = "#d5c75b"
LEGAL_TARGET = "#6eaa65"
BEST_FROM = "#8a642b"
BEST_TO = "#39794f"


class PositionLabWorker(EngineWorkerMixin, QThread):
    """Run a short MultiPV analysis without blocking the Qt interface."""
    completed = Signal(int, str, object)
    failed = Signal(int, str, str)

    def __init__(self, fen: str, token: int, depth: int = 11, parent=None):
        super().__init__(parent)
        self.fen = fen
        self.token = token
        self.depth = depth

    @staticmethod
    def _score_text(info: dict) -> str:
        score = info.get("score")
        if score is None:
            return "Eval unavailable"
        white_score = score.white()
        if white_score.is_mate():
            mate = white_score.mate()
            if mate is None:
                return "Mate"
            return f"M{abs(mate)} {'White' if mate > 0 else 'Black'}"
        cp = white_score.score()
        if cp is None:
            return "Eval unavailable"
        return f"{cp / 100:+.2f}"

    def run(self):
        session = None
        try:
            board = chess.Board(self.fen)

            # A line where both sides repeatedly choose the engine's top move
            # can legitimately reach checkmate. That is a terminal chess
            # position, not a Stockfish crash or analysis failure.
            if not any(board.legal_moves):
                if board.is_checkmate():
                    winner = "White" if board.turn == chess.BLACK else "Black"
                    message = f"Checkmate — {winner} wins. No legal moves remain."
                    evaluation = f"Checkmate · {winner} wins"
                else:
                    message = "Draw — stalemate. No legal moves remain."
                    evaluation = "Draw · Stalemate"
                payload = {
                    "depth": self.depth,
                    "evaluation": evaluation,
                    "candidates": [],
                    "terminal": True,
                    "terminal_message": message,
                }
                self.completed.emit(self.token, self.fen, payload)
                return

            session = self.bind_session(StockfishSession())
            engine = session.start(show_wdl=True)
            infos = engine.analyse(
                board,
                chess.engine.Limit(depth=self.depth),
                multipv=3,
            )
            if self.isInterruptionRequested():
                return
            if isinstance(infos, dict):
                infos = [infos]

            candidates = []
            for rank, info in enumerate(infos, start=1):
                pv = list(info.get("pv") or [])
                if not pv or pv[0] not in board.legal_moves:
                    continue

                line_board = board.copy(stack=False)
                line_san = []
                valid_pv = []
                for move in pv[:10]:
                    if move not in line_board.legal_moves:
                        break
                    line_san.append(line_board.san(move))
                    valid_pv.append(move.uci())
                    line_board.push(move)

                first = pv[0]
                candidates.append({
                    "rank": rank,
                    "uci": first.uci(),
                    "san": board.san(first),
                    "score": self._score_text(info),
                    "line": " ".join(line_san),
                    "line_uci": valid_pv,
                })

            if not candidates:
                raise RuntimeError("Stockfish returned no legal candidate moves for this position.")

            payload = {
                "depth": self.depth,
                "evaluation": candidates[0]["score"],
                "candidates": candidates,
            }
            self.completed.emit(self.token, self.fen, payload)
        except Exception as exc:
            if not self.isInterruptionRequested():
                self.failed.emit(self.token, self.fen, str(exc))
        finally:
            if session is not None:
                session.close()


class LabBoardSquare(QLabel):
    """Board square supporting click-to-move and drag-and-drop."""
    def __init__(self, square_name: str, click_callback, drop_callback, parent=None):
        super().__init__(parent)
        self.square_name = square_name
        self.click_callback = click_callback
        self.drop_callback = drop_callback
        self.drag_origin = None
        self.drag_started = False
        self.setAcceptDrops(True)
        self.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.drag_origin = event.position().toPoint()
            self.drag_started = False
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if (event.buttons() & Qt.MouseButton.LeftButton
                and self.drag_origin is not None
                and not self.drag_started
                and (event.position().toPoint() - self.drag_origin).manhattanLength() >= 8):
            self.drag_started = True
            drag = QDrag(self)
            mime = QMimeData()
            mime.setText(self.square_name)
            drag.setMimeData(mime)
            drag.exec(Qt.DropAction.MoveAction)
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if (event.button() == Qt.MouseButton.LeftButton
                and self.drag_origin is not None
                and not self.drag_started):
            self.click_callback(self.square_name)
        self.drag_origin = None
        self.drag_started = False
        super().mouseReleaseEvent(event)

    def dragEnterEvent(self, event):
        if event.mimeData().hasText():
            event.acceptProposedAction()

    def dragMoveEvent(self, event):
        if event.mimeData().hasText():
            event.acceptProposedAction()

    def dropEvent(self, event):
        if event.mimeData().hasText():
            self.drop_callback(event.mimeData().text(), self.square_name)
            event.acceptProposedAction()


class LabBoardShell(QWidget):
    """Board container that keeps its transparent arrow overlay board-sized."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.arrow_overlay = None

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if self.arrow_overlay is not None:
            self.arrow_overlay.setGeometry(self.rect())
            self.arrow_overlay.raise_()


class LabArrowOverlay(QWidget):
    """Cyan engine arrow using the same square geometry as the main board."""
    def __init__(self, parent=None, cell_size=BOARD_SIZE + 2, offset=59):
        super().__init__(parent)
        self.from_square = None
        self.to_square = None
        self.white_at_bottom = True
        self.cell_size = cell_size
        self.offset = offset
        self.square_widgets = []
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def set_orientation(self, white_at_bottom):
        self.white_at_bottom = bool(white_at_bottom)
        self.update()

    def set_square_widgets(self, square_widgets):
        """Use the actual rendered square widgets instead of guessed offsets."""
        self.square_widgets = [list(row) for row in square_widgets]
        self.update()

    def set_move(self, from_square=None, to_square=None):
        self.from_square = from_square
        self.to_square = to_square
        self.update()

    def _square_center(self, square_name):
        """Return a square centre in overlay coordinates, matching the main board.

        Every square is a direct child of the board shell, and the overlay fills
        that same shell at (0, 0).  Using each square's parent-relative geometry
        avoids mapTo() coordinate drift when the dialog/splitter is resized.
        The row/column-to-chess-square mapping also follows the displayed board
        orientation, rather than relying on stale square labels.
        """
        target = chess.parse_square(square_name)
        for row, widget_row in enumerate(self.square_widgets):
            for col, square_widget in enumerate(widget_row):
                displayed_square = (
                    chess.square(col, 7 - row)
                    if self.white_at_bottom
                    else chess.square(7 - col, row)
                )
                if displayed_square == target:
                    geometry = square_widget.geometry()
                    return QPointF(
                        geometry.x() + geometry.width() / 2.0,
                        geometry.y() + geometry.height() / 2.0,
                    )
        return None

    def paintEvent(self, event):
        if self.from_square is None or self.to_square is None:
            return

        start = self._square_center(self.from_square)
        end = self._square_center(self.to_square)
        if start is None or end is None:
            return

        dx = end.x() - start.x()
        dy = end.y() - start.y()
        distance = math.hypot(dx, dy)
        if distance < 1:
            return

        from_sq = chess.parse_square(self.from_square)
        to_sq = chess.parse_square(self.to_square)
        file_delta = chess.square_file(to_sq) - chess.square_file(from_sq)
        rank_delta = chess.square_rank(to_sq) - chess.square_rank(from_sq)
        is_knight = (
            abs(file_delta) == 1 and abs(rank_delta) == 2
        ) or (
            abs(file_delta) == 2 and abs(rank_delta) == 1
        )

        # Match the approved main-board geometry: the arrowhead tip sits just
        # inside the destination square, and the shaft stops at its base.
        tip_inset = 12.0
        head_length = 32.0
        head_width = 29.0
        if is_knight and abs(file_delta) == 1:
            # One file, two ranks: make the final leg horizontal.
            final_ux = 1.0 if dx > 0 else -1.0
            final_uy = 0.0
            tip = QPointF(end.x() - final_ux * tip_inset, end.y())
            elbow = QPointF(start.x(), tip.y())
        elif is_knight:
            # Two files, one rank: make the final leg vertical.
            final_ux = 0.0
            final_uy = 1.0 if dy > 0 else -1.0
            tip = QPointF(end.x(), end.y() - final_uy * tip_inset)
            elbow = QPointF(tip.x(), start.y())
        else:
            final_ux = dx / distance
            final_uy = dy / distance
            tip = QPointF(
                end.x() - final_ux * tip_inset,
                end.y() - final_uy * tip_inset,
            )
            elbow = None

        head_base = QPointF(
            tip.x() - final_ux * head_length,
            tip.y() - final_uy * head_length,
        )
        shaft = QPainterPath(start)
        if elbow is not None:
            shaft.lineTo(elbow)
        shaft.lineTo(head_base)

        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setClipRect(self.rect())
        painter.setPen(QPen(
            QColor(45, 174, 225, 85), 16,
            Qt.PenStyle.SolidLine,
            Qt.PenCapStyle.RoundCap,
            Qt.PenJoinStyle.RoundJoin,
        ))
        painter.drawPath(shaft)
        painter.setPen(QPen(
            QColor(45, 174, 225, 165), 8,
            Qt.PenStyle.SolidLine,
            Qt.PenCapStyle.RoundCap,
            Qt.PenJoinStyle.RoundJoin,
        ))
        painter.drawPath(shaft)

        # Aim the triangle along the final leg, not the diagonal displacement.
        perp_x = -final_uy
        perp_y = final_ux
        arrowhead = QPolygonF([
            tip,
            QPointF(
                head_base.x() + perp_x * head_width / 2.0,
                head_base.y() + perp_y * head_width / 2.0,
            ),
            QPointF(
                head_base.x() - perp_x * head_width / 2.0,
                head_base.y() - perp_y * head_width / 2.0,
            ),
        ])
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(QColor(49, 183, 232, 225))
        painter.drawPolygon(arrowhead)
        painter.end()


class VariationComparisonWorker(EngineWorkerMixin, QThread):
    """Evaluate every final variation position and report scores for both players."""
    progress = Signal(int, int, str)
    completed = Signal(object)

    def __init__(self, jobs, depth=12, user_color=chess.WHITE, parent=None):
        super().__init__(parent)
        self.jobs = list(jobs)
        self.depth = depth
        self.user_color = user_color

    @staticmethod
    def _evaluation_for(score, color, side_label):
        if score is None:
            return "Unavailable"
        pov = score.pov(color)
        if pov.is_mate():
            mate = pov.mate()
            if mate is None:
                return f"{side_label}: forced mate"
            if mate > 0:
                return f"{side_label} can force checkmate in {mate} moves"
            if mate < 0:
                return f"{side_label} is getting checkmated in {abs(mate)} moves"
            return f"{side_label} is checkmated"

        centipawns = pov.score()
        if centipawns is None:
            return "Unavailable"
        pawns = centipawns / 100.0
        return f"{pawns:+.2f} pawn-points"

    @staticmethod
    def _advantage_explanation(score, user_color):
        if score is None:
            return "Stockfish evaluation unavailable"
        user_pov = score.pov(user_color)
        if user_pov.is_mate():
            mate = user_pov.mate()
            if mate is not None and mate > 0:
                return f"You can force checkmate in {mate} moves"
            if mate is not None and mate < 0:
                return f"Your opponent can force checkmate in {abs(mate)} moves"
            return "The position is checkmate"
        centipawns = user_pov.score()
        if centipawns is None:
            return "Stockfish evaluation unavailable"
        pawn_points = centipawns / 100.0
        if pawn_points >= 0.25:
            return f"You are ahead by about {pawn_points:.2f} pawn-points"
        if pawn_points <= -0.25:
            return f"Your opponent is ahead by about {abs(pawn_points):.2f} pawn-points"
        return "The position is roughly equal"

    @staticmethod
    def _expected_score(info, color):
        wdl = info.get("wdl") if info else None
        if wdl is None:
            return "Not supplied by engine"
        try:
            percent = wdl.pov(color).expectation() * 100.0
            return f"{percent:.1f}% expected score"
        except (AttributeError, TypeError, ValueError):
            return "Unavailable"

    def run(self):
        results = {}
        session = None
        engine = None
        engine_error = None
        active_jobs = [job for job in self.jobs if not job.get("terminal") and not job.get("invalid")]

        if active_jobs:
            try:
                session = self.bind_session(StockfishSession())
                engine = session.start(show_wdl=True)
            except Exception as exc:
                engine_error = str(exc)

        try:
            total = len(self.jobs)
            for position, job in enumerate(self.jobs, start=1):
                if self.isInterruptionRequested():
                    return

                result = {
                    "your_evaluation": "—",
                    "opponent_evaluation": "—",
                    "advantage": "—",
                    "your_expected": "—",
                    "opponent_expected": "—",
                    "depth": "—",
                }

                opponent_color = not self.user_color
                if job.get("invalid"):
                    for key in ("your_evaluation", "opponent_evaluation", "advantage"):
                        result[key] = "Invalid move sequence"
                    result["your_expected"] = result["opponent_expected"] = "—"
                elif job.get("terminal"):
                    terminal_board = chess.Board(job["final_fen"])
                    terminal = job.get("terminal_message", "Game over")
                    if terminal_board.is_checkmate():
                        winner_color = not terminal_board.turn
                        you_won = winner_color == self.user_color
                        result["your_evaluation"] = "You win by checkmate" if you_won else "You are checkmated"
                        result["opponent_evaluation"] = "Your opponent is checkmated" if you_won else "Your opponent wins by checkmate"
                        result["advantage"] = "You win by checkmate" if you_won else "Your opponent wins by checkmate"
                    else:
                        result["your_evaluation"] = result["opponent_evaluation"] = "Drawn position"
                        result["advantage"] = terminal
                    result["your_expected"] = result["opponent_expected"] = "Not available for finished position"
                elif engine_error:
                    message = f"Unavailable: {engine_error}"
                    result["your_evaluation"] = result["opponent_evaluation"] = message
                    result["advantage"] = "Stockfish could not evaluate this line"
                    result["your_expected"] = result["opponent_expected"] = "Unavailable"
                else:
                    try:
                        board = chess.Board(job["final_fen"])
                        info = engine.analyse(board, chess.engine.Limit(depth=self.depth))
                        score = info.get("score")
                        result["your_evaluation"] = self._evaluation_for(score, self.user_color, "You")
                        result["opponent_evaluation"] = self._evaluation_for(score, opponent_color, "Your opponent")
                        result["advantage"] = self._advantage_explanation(score, self.user_color)
                        result["your_expected"] = self._expected_score(info, self.user_color)
                        result["opponent_expected"] = self._expected_score(info, opponent_color)
                        result["depth"] = str(info.get("depth", self.depth))
                    except Exception as exc:
                        message = f"Unavailable: {exc}"
                        result["your_evaluation"] = result["opponent_evaluation"] = message
                        result["advantage"] = "Stockfish could not evaluate this line"
                        result["your_expected"] = result["opponent_expected"] = "Unavailable"

                if self.isInterruptionRequested():
                    return
                results[job["index"]] = result
                self.progress.emit(position, total, f"Checked {position} of {total} variations")

            self.completed.emit(results)
        finally:
            if session is not None:
                session.close()


class VariationComparisonDialog(QDialog):
    """Beginner-friendly side-by-side comparison from the user's perspective."""
    SUMMARY_FIELDS = [
        ("source", "Where this line came from", "Saved branch or Stockfish suggestion."),
        ("moves", "How many moves were played", "Each move by either player counts once. White and Black move counts are shown too."),
        ("your_evaluation", "Stockfish score — YOU (+) / OPPONENT (−)", "+ means YOUR position is better. − means your OPPONENT'S position is better. 0 means roughly equal. Pawn-points are an engine measuring scale, not a count of extra pawns."),
        ("advantage", "In simple words: who is better?", "A plain-language summary from your side's point of view."),
        ("your_expected", "Expected score — you", "Expected game points from your side: win = 1, draw = 0.5, loss = 0. This is NOT a win probability."),
        ("opponent_expected", "Expected score — your opponent", "The opponent's expected game points. The two percentages should add up to about 100%."),
        ("depth", "How deeply Stockfish checked", "Search depth used for the final position. Higher depth generally means a deeper search, but not a guarantee."),
        ("position", "How the line ends", "Shows whether the position is still being played, checkmate, stalemate, or another draw."),
        ("your_material", "Material — your side", "Counts actual pieces: pawn = 1, knight/bishop = 3, rook = 5, queen = 9. Positive means you have more material."),
        ("opponent_material", "Material — your opponent", "Counts the opponent's actual piece values. Positive means the opponent has more material."),
    ]

    def __init__(self, start_board, variations, user_color=chess.WHITE, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Phoenix — Variation Comparison")
        self.setMinimumSize(1080, 700)
        self.resize(1450, 880)
        self.start_board = start_board.copy(stack=True)
        self.variations = list(variations)
        self.root_color = self.start_board.turn
        self.user_color = chess.WHITE if user_color == chess.WHITE else chess.BLACK
        self.opponent_color = not self.user_color
        self.worker = None
        self.jobs = []
        self._prepare_jobs()
        self._build_ui()
        self._populate_table()
        self._start_analysis()

    @staticmethod
    def _material_balance(board, color):
        values = {
            chess.PAWN: 1.0, chess.KNIGHT: 3.0, chess.BISHOP: 3.0,
            chess.ROOK: 5.0, chess.QUEEN: 9.0, chess.KING: 0.0,
        }
        total = 0.0
        for piece_type, value in values.items():
            total += len(board.pieces(piece_type, color)) * value
            total -= len(board.pieces(piece_type, not color)) * value
        return total

    @staticmethod
    def _material_text(balance, side):
        if balance is None:
            return "Unavailable"
        if abs(balance) < 0.05:
            return "Material is equal (0.0 points)"
        if balance > 0:
            return f"{side} has {balance:.1f} more material points"
        return f"{side} is down {abs(balance):.1f} material points"

    @staticmethod
    def _terminal_message(board):
        if board.is_checkmate():
            winner = "White" if board.turn == chess.BLACK else "Black"
            return f"Checkmate — {winner} wins"
        if board.is_stalemate():
            return "Draw — stalemate"
        if board.is_insufficient_material():
            return "Draw — not enough material to checkmate"
        if board.is_game_over(claim_draw=True):
            return f"Draw or game finished — {board.result(claim_draw=True)}"
        if board.is_check():
            side_in_check = "White" if board.turn == chess.WHITE else "Black"
            return f"Ongoing — {side_in_check} is in check"
        return "Ongoing — no checkmate or draw yet"

    def _prepare_jobs(self):
        self.max_plies = 0
        self.move_row_labels = []
        for index, variation in enumerate(self.variations):
            board = self.start_board.copy(stack=True)
            move_cells = []
            white_moves = 0
            black_moves = 0
            invalid_reason = ""
            raw_moves = variation.get("moves", [])
            if not isinstance(raw_moves, list):
                raw_moves = []
                invalid_reason = "Move list is not valid"

            for ply, uci in enumerate(raw_moves):
                try:
                    move = chess.Move.from_uci(str(uci))
                except (ValueError, TypeError):
                    invalid_reason = f"Invalid UCI move: {uci}"
                    break
                if move not in board.legal_moves:
                    invalid_reason = f"Illegal move in this line: {uci}"
                    break

                side_name = "White" if board.turn == chess.WHITE else "Black"
                move_number = board.fullmove_number
                row_label = f"Move {move_number} — {side_name}"
                if ply >= len(self.move_row_labels):
                    self.move_row_labels.append(row_label)
                move_cells.append(board.san(move))
                if board.turn == chess.WHITE:
                    white_moves += 1
                else:
                    black_moves += 1
                board.push(move)

            terminal = (not invalid_reason) and board.is_game_over(claim_draw=True)
            terminal_message = self._terminal_message(board) if not invalid_reason else "Invalid line"
            white_material = self._material_balance(board, chess.WHITE) if not invalid_reason else None
            black_material = -white_material if white_material is not None else None
            white_terminal_eval = "—"
            black_terminal_eval = "—"
            terminal_advantage = terminal_message
            if not invalid_reason and board.is_checkmate():
                winner = "White" if board.turn == chess.BLACK else "Black"
                loser = "Black" if winner == "White" else "White"
                white_terminal_eval = "White wins by checkmate" if winner == "White" else "White is checkmated"
                black_terminal_eval = "Black wins by checkmate" if winner == "Black" else "Black is checkmated"
                terminal_advantage = f"{winner} wins by checkmate"
            elif terminal:
                white_terminal_eval = black_terminal_eval = "Drawn position"
                terminal_advantage = "The position is drawn"

            self.max_plies = max(self.max_plies, len(move_cells))
            self.jobs.append({
                "index": index,
                "name": variation.get("name", f"Variation {index + 1}"),
                "source": variation.get("source", "Saved variation"),
                "move_cells": move_cells,
                "plies": len(move_cells),
                "white_moves": white_moves,
                "black_moves": black_moves,
                "final_fen": board.fen(),
                "terminal": terminal,
                "terminal_message": terminal_message,
                "white_terminal_eval": white_terminal_eval,
                "black_terminal_eval": black_terminal_eval,
                "terminal_advantage": terminal_advantage,
                "invalid": bool(invalid_reason),
                "invalid_reason": invalid_reason,
                "white_material": white_material,
                "black_material": black_material,
            })

    def _build_ui(self):
        self.setStyleSheet("""
            QDialog, QWidget { background:#202020; color:#f1f1f1; font-family:'Segoe UI',Arial; font-size:13px; }
            QLabel#compareTitle { font-size:22px; font-weight:800; letter-spacing:1px; }
            QLabel#muted { color:#c2c2c2; }
            QLabel#howToRead { background:#2c3827; border:1px solid #526c42; border-radius:8px; padding:10px; color:#e8f4df; }
            QTableWidget { background:#252525; alternate-background-color:#2b2b2b; gridline-color:#414141; border:1px solid #414141; selection-background-color:#3d6542; }
            QTableWidget::item { padding:8px; }
            QHeaderView::section { background:#303030; color:#f1f1f1; padding:10px; border:1px solid #414141; font-weight:700; }
            QPushButton { background:#414141; color:white; border:0; border-radius:6px; padding:9px 14px; }
            QPushButton#primary { background:#81b64c; color:#fff; font-weight:700; }
        """)
        layout = QVBoxLayout(self)
        layout.setContentsMargins(16, 14, 16, 14)
        layout.setSpacing(10)

        title = QLabel("♟  VARIATION COMPARISON")
        title.setObjectName("compareTitle")
        layout.addWidget(title)

        side_to_move = "White" if self.root_color == chess.WHITE else "Black"
        intro = QLabel(
            f"You are comparing {len(self.jobs)} possible lines from the SAME starting position. "
            f"At the start, {side_to_move} is to move. Each column is one possible line. "
            "Positive Stockfish scores now always mean your position is better, regardless of colour."
        )
        intro.setObjectName("muted")
        intro.setWordWrap(True)
        layout.addWidget(intro)

        user_side = "White" if self.user_color == chess.WHITE else "Black"
        guide = QLabel(
            f"YOUR SIDE: {user_side}\n"
            "HOW TO READ THE SCORES\n"
            "• Stockfish score: + means YOU are better; − means your OPPONENT is better; 0 means roughly equal. "
            "Example: +1.00 means Stockfish thinks your position is about one pawn-point better. "
            "This does NOT mean you have an extra pawn.\n"
            "• Expected score is NOT the chance of winning. It is expected game points: win = 1, draw = 0.5, loss = 0. "
            "Your and your opponent's percentages add up to about 100%.\n"
            "• Material counts actual pieces only: pawn 1, knight/bishop 3, rook 5, queen 9. "
            "Move rows still identify White and Black."
        )
        guide.setObjectName("howToRead")
        guide.setWordWrap(True)
        layout.addWidget(guide)

        self.table = QTableWidget()
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.table.setAlternatingRowColors(True)
        self.table.setWordWrap(True)
        self.table.setHorizontalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.table.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.table.verticalHeader().setVisible(False)
        layout.addWidget(self.table, 1)

        progress_row = QHBoxLayout()
        self.progress_label = QLabel("Preparing comparison…")
        self.progress_label.setObjectName("muted")
        progress_row.addWidget(self.progress_label, 1)
        self.progress_bar = QProgressBar()
        self.progress_bar.setFixedWidth(190)
        self.progress_bar.setRange(0, max(1, len(self.jobs)))
        self.progress_bar.setValue(0)
        progress_row.addWidget(self.progress_bar)
        layout.addLayout(progress_row)

        footer = QHBoxLayout()
        footer.addStretch()
        close_button = QPushButton("Close comparison")
        close_button.setObjectName("primary")
        close_button.clicked.connect(self.accept)
        footer.addWidget(close_button)
        layout.addLayout(footer)

    def _populate_table(self):
        field_keys = [entry[0] for entry in self.SUMMARY_FIELDS]
        labels = [entry[1] for entry in self.SUMMARY_FIELDS]
        self.summary_row_count = len(labels)
        headers = ["What this means"] + [job["name"] for job in self.jobs]
        self.table.setColumnCount(len(headers))
        self.table.setHorizontalHeaderLabels(headers)
        self.table.setRowCount(self.summary_row_count + self.max_plies)

        for row, (key, label, tooltip) in enumerate(self.SUMMARY_FIELDS):
            item = QTableWidgetItem(label)
            item.setFlags(Qt.ItemFlag.ItemIsEnabled)
            item.setToolTip(tooltip)
            self.table.setItem(row, 0, item)

        for job in self.jobs:
            col = job["index"] + 1
            total_moves = (
                f"{job['plies']} individual moves "
                f"(White: {job['white_moves']} · Black: {job['black_moves']})"
            )
            if job["invalid"]:
                your_terminal_eval = opponent_terminal_eval = "Invalid move sequence"
                terminal_advantage_user = "Invalid move sequence"
            elif job["terminal"]:
                final_board = chess.Board(job["final_fen"])
                if final_board.is_checkmate():
                    winner_color = not final_board.turn
                    you_won = winner_color == self.user_color
                    your_terminal_eval = "You win by checkmate" if you_won else "You are checkmated"
                    opponent_terminal_eval = "Your opponent is checkmated" if you_won else "Your opponent wins by checkmate"
                    terminal_advantage_user = "You win by checkmate" if you_won else "Your opponent wins by checkmate"
                else:
                    your_terminal_eval = opponent_terminal_eval = "Drawn position"
                    terminal_advantage_user = job.get("terminal_message", "Drawn position")
            else:
                your_terminal_eval = opponent_terminal_eval = "Checking Stockfish…"
                terminal_advantage_user = "Checking Stockfish…"

            your_material = job["white_material"] if self.user_color == chess.WHITE else job["black_material"]
            opponent_material = job["black_material"] if self.user_color == chess.WHITE else job["white_material"]
            values = {
                "source": job["source"],
                "moves": total_moves,
                "your_evaluation": your_terminal_eval,
                "advantage": terminal_advantage_user,
                "your_expected": "Checking Stockfish…" if not job["invalid"] and not job["terminal"] else "Not available for finished/invalid position",
                "opponent_expected": "Checking Stockfish…" if not job["invalid"] and not job["terminal"] else "Not available for finished/invalid position",
                "depth": "Checking Stockfish…" if not job["invalid"] and not job["terminal"] else "—",
                "position": job.get("invalid_reason") or job["terminal_message"],
                "your_material": self._material_text(your_material, "You"),
                "opponent_material": self._material_text(opponent_material, "Your opponent"),
            }
            for row, key in enumerate(field_keys):
                item = QTableWidgetItem(str(values[key]))
                item.setFlags(Qt.ItemFlag.ItemIsEnabled)
                self.table.setItem(row, col, item)

            for ply in range(self.max_plies):
                value = job["move_cells"][ply] if ply < len(job["move_cells"]) else "—"
                item = QTableWidgetItem(value)
                item.setFlags(Qt.ItemFlag.ItemIsEnabled)
                self.table.setItem(self.summary_row_count + ply, col, item)

        for ply in range(self.max_plies):
            if ply < len(self.move_row_labels):
                row_label = self.move_row_labels[ply]
            else:
                row_label = f"Move {ply + 1}"
            item = QTableWidgetItem(row_label)
            item.setFlags(Qt.ItemFlag.ItemIsEnabled)
            self.table.setItem(self.summary_row_count + ply, 0, item)

        header = self.table.horizontalHeader()
        header.setStretchLastSection(False)
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        if len(self.jobs) <= 3:
            for col in range(1, self.table.columnCount()):
                header.setSectionResizeMode(col, QHeaderView.ResizeMode.Stretch)
        else:
            for col in range(1, self.table.columnCount()):
                header.setSectionResizeMode(col, QHeaderView.ResizeMode.Interactive)
                self.table.setColumnWidth(col, 285)
        self.table.resizeRowsToContents()

    def _start_analysis(self):
        active = [job for job in self.jobs if not job["invalid"] and not job["terminal"]]
        if not active:
            self.progress_label.setText("All selected lines end in finished/invalid positions; no engine search was needed.")
            self.progress_bar.setValue(self.progress_bar.maximum())
            return
        self.worker = VariationComparisonWorker(
            self.jobs, depth=12, user_color=self.user_color, parent=self
        )
        self.worker.progress.connect(self._analysis_progress)
        self.worker.completed.connect(self._analysis_completed)
        self.worker.finished.connect(self._worker_finished)
        self.progress_label.setText("Stockfish is checking the final position of each line at depth 12…")
        self.worker.start()

    def _analysis_progress(self, current, total, message):
        if self.worker is None or self.sender() is not self.worker:
            return
        self.progress_bar.setRange(0, max(1, total))
        self.progress_bar.setValue(current)
        self.progress_label.setText(message)

    def _analysis_completed(self, results):
        if self.worker is None or self.sender() is not self.worker:
            return
        row_for_key = {entry[0]: row for row, entry in enumerate(self.SUMMARY_FIELDS)}
        for index, result in results.items():
            col = index + 1
            fields = {
                "your_evaluation": result.get("your_evaluation", "Unavailable"),
                "advantage": result.get("advantage", "Unavailable"),
                "your_expected": result.get("your_expected", "Unavailable"),
                "opponent_expected": result.get("opponent_expected", "Unavailable"),
                "depth": result.get("depth", "—"),
            }
            for key, value in fields.items():
                item = QTableWidgetItem(str(value))
                item.setFlags(Qt.ItemFlag.ItemIsEnabled)
                self.table.setItem(row_for_key[key], col, item)
        self.progress_bar.setValue(self.progress_bar.maximum())
        self.progress_label.setText("Comparison complete. Each line was checked with Stockfish at depth 12.")
        self.table.resizeRowsToContents()

    def _worker_finished(self):
        worker = self.sender()
        if worker is None or worker is not self.worker:
            return
        self.worker = None
        worker.deleteLater()

    def done(self, result):
        worker, self.worker = self.worker, None
        retire_worker(worker)
        super().done(result)

    def closeEvent(self, event):
        super().closeEvent(event)  # QDialog routes title-bar close through reject/done.


class PositionLabDialog(QDialog):
    """Explore legal variations from a copied game position without mutating the game."""
    def __init__(self, start_board: chess.Board, original_move=None,
                 white_at_bottom=True, source_label="Loaded game", parent=None,
                 variation_store_path=None):
        super().__init__(parent)
        self.setWindowTitle("Phoenix Position Lab")
        self.setMinimumSize(1120, 820)
        self.resize(1300, 900)

        self.start_board = start_board.copy(stack=True)
        self.start_fen = self.start_board.fen()
        self.board = self.start_board.copy(stack=True)
        self.lab_moves = []
        self.original_move = (
            original_move
            if original_move is not None and original_move in self.board.legal_moves
            else None
        )
        self.original_sequence = self._get_original_sequence(parent)
        self.original_san = self.board.san(self.original_move) if self.original_move else "Unavailable"
        self.white_at_bottom = bool(white_at_bottom)
        self.source_label = source_label
        self.variation_store_path = Path(variation_store_path) if variation_store_path else None
        self.selected_square = None
        self.legal_targets = set()
        self.last_lab_move = None
        self.piece_cache = {}
        self.analysis_worker = None
        self._analysis_closed = False
        self.analysis_generation = 0
        self.pending_analysis = None
        self.analysis_data = None
        load_error = None
        try:
            self.saved_variations = self._load_saved_variations()
        except (OSError, ValueError, RecursionError) as exc:
            self.saved_variations = []
            load_error = str(exc)

        self._build_ui()
        if load_error is not None:
            self.save_branch_button.setEnabled(False)
            QMessageBox.warning(self, "Saved variations unavailable",
                                f"Saving is disabled for this session. The original file was left intact.\n"
                                f"{self._variation_store_path()}\n{load_error}")
        self._render_board()
        self._refresh_branch_ui()
        self._request_analysis()

    def _get_original_sequence(self, parent):
        """Copy the reviewed continuation only when its root matches this lab."""
        fallback = (self.original_move.uci(),) if self.original_move else ()
        self.original_sequence_complete = False
        self.original_root_index = None
        if parent is None:
            return fallback
        try:
            game = parent.game
            moves = tuple(parent.moves)
            index = parent.move_index
            if game is None or not isinstance(index, int) or not 0 <= index <= len(moves):
                return fallback
            root = game.board()
            for move in moves[:index]:
                if move not in root.legal_moves:
                    return fallback
                root.push(move)
            if root.fen() != self.start_fen or root.move_stack != self.start_board.move_stack:
                return fallback
            remaining = moves[index:]
            if (remaining[0] if remaining else None) != self.original_move:
                return fallback
            sequence = tuple(move.uci() for move in remaining)
            self.original_sequence_complete = True
            self.original_root_index = index
            return sequence
        except (AttributeError, TypeError, ValueError, IndexError):
            return fallback

    def _refresh_original_move(self):
        """Only follow the actual game while the explored prefix matches it."""
        count = len(self.lab_moves)
        self.original_move = None
        if tuple(self.lab_moves) != self.original_sequence[:count]:
            message = "Alternative variation — Undo or Reset to follow the original game."
        elif count >= len(self.original_sequence):
            message = ("Original game: final position" if self.original_sequence_complete
                       else "No further original game moves available.")
        else:
            move = chess.Move.from_uci(self.original_sequence[count])
            if move in self.board.legal_moves:
                self.original_move = move
                prefix = f"{self.board.fullmove_number}." if self.board.turn else f"{self.board.fullmove_number}..."
                message = f"Original game move: {prefix}{self.board.san(move)}"
            else:
                message = "Original game move unavailable in this position."
        self.original_san = self.board.san(self.original_move) if self.original_move else "Unavailable"
        self.original_label.setText(message)
        self.play_original_button.setEnabled(self.original_move is not None)

    def _build_ui(self):
        self.setStyleSheet("""
            QDialog, QWidget { background:#202020; color:#f1f1f1; font-family:'Segoe UI',Arial; font-size:13px; }
            QLabel#labTitle { font-size:22px; font-weight:800; letter-spacing:1px; }
            QLabel#muted { color:#b7b7b7; }
            QLabel#metric { background:#303b2c; color:#c9f0a7; border-radius:8px; padding:11px; font-size:19px; font-weight:800; }
            QLabel#coordinate { background:#262626; color:#b7b7b7; border:1px solid #414141; border-radius:7px; font-weight:700; }
            QWidget#labBoardShell { background:#292929; border:1px solid #414141; border-radius:10px; }
            QFrame#labCard { background:#292929; border:1px solid #414141; border-radius:9px; }
            QPushButton { background:#414141; color:white; border:0; border-radius:6px; padding:9px 13px; }
            QPushButton:hover { background:#515151; }
            QPushButton#primary { background:#81b64c; color:#fff; font-weight:700; }
            QPushButton:disabled { background:#343434; color:#777; }
            QListWidget { background:#252525; border:1px solid #414141; border-radius:6px; padding:5px; }
            QListWidget::item { padding:8px; }
            QListWidget::item:selected { background:#3d6542; border-left:3px solid #81b64c; }
        """)

        root = QVBoxLayout(self)
        root.setContentsMargins(18, 16, 18, 16)
        root.setSpacing(12)

        header = QHBoxLayout()
        title = QLabel("♟  PHOENIX POSITION LAB")
        title.setObjectName("labTitle")
        header.addWidget(title)
        header.addStretch()
        self.source_label_widget = QLabel("Starting position: " + self.source_label)
        self.source_label_widget.setObjectName("muted")
        header.addWidget(self.source_label_widget)
        root.addLayout(header)

        split = QSplitter(Qt.Orientation.Horizontal)
        split.setChildrenCollapsible(False)
        root.addWidget(split, 1)

        left = QWidget()
        left_layout = QVBoxLayout(left)
        left_layout.setContentsMargins(0, 0, 0, 0)
        left_layout.setSpacing(10)

        board_shell = LabBoardShell()
        board_shell.setObjectName("labBoardShell")
        grid = QGridLayout(board_shell)
        grid.setContentsMargins(6, 6, 6, 6)
        grid.setSpacing(2)
        self.squares = []
        self.top_file_labels = []
        self.bottom_file_labels = []
        self.left_rank_labels = []
        self.right_rank_labels = []
        files = "abcdefgh"

        for col in range(8):
            label = QLabel(files[col])
            label.setObjectName("coordinate")
            label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            label.setFixedSize(BOARD_SIZE, 18)
            self.top_file_labels.append(label)
            grid.addWidget(label, 0, col + 1)

        for row in range(8):
            row_items = []
            rank_label = QLabel(str(8 - row))
            rank_label.setObjectName("coordinate")
            rank_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            rank_label.setFixedSize(18, BOARD_SIZE)
            self.left_rank_labels.append(rank_label)
            grid.addWidget(rank_label, row + 1, 0)
            for col in range(8):
                square_name = f"{files[col]}{8-row}"
                square = LabBoardSquare(
                    square_name, self.handle_square_click, self.handle_square_drop
                )
                square.setFixedSize(BOARD_SIZE, BOARD_SIZE)
                square.setStyleSheet("padding:0;margin:0;border:0;border-radius:9px;")
                grid.addWidget(square, row + 1, col + 1)
                row_items.append(square)
            rank_right = QLabel(str(8 - row))
            rank_right.setObjectName("coordinate")
            rank_right.setAlignment(Qt.AlignmentFlag.AlignCenter)
            rank_right.setFixedSize(18, BOARD_SIZE)
            self.right_rank_labels.append(rank_right)
            grid.addWidget(rank_right, row + 1, 9)
            self.squares.append(row_items)

        for col in range(8):
            label = QLabel(files[col])
            label.setObjectName("coordinate")
            label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            label.setFixedSize(BOARD_SIZE, 18)
            self.bottom_file_labels.append(label)
            grid.addWidget(label, 9, col + 1)

        self._update_coordinates()
        board_step = BOARD_SIZE + 2
        center_offset = 6 + 18 + 2 + (BOARD_SIZE / 2)
        self.arrow_overlay = LabArrowOverlay(board_shell, board_step, center_offset)
        self.arrow_overlay.set_orientation(self.white_at_bottom)
        self.arrow_overlay.set_square_widgets(self.squares)
        self.arrow_overlay.setGeometry(board_shell.rect())
        board_shell.arrow_overlay = self.arrow_overlay
        self.arrow_overlay.raise_()
        self.board_shell = board_shell
        # Prevent the surrounding layout from compressing the fixed-size grid.
        grid.setSizeConstraint(QLayout.SizeConstraint.SetFixedSize)
        board_shell.setSizePolicy(QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Fixed)
        left_layout.addWidget(board_shell, 0, Qt.AlignmentFlag.AlignHCenter)

        self.turn_label = QLabel()
        self.turn_label.setObjectName("muted")
        left_layout.addWidget(self.turn_label)
        self.line_label = QPlainTextEdit("Variation: (starting position)")
        self.line_label.setReadOnly(True)
        self.line_label.setFixedHeight(76)
        self.line_label.setMinimumWidth(0)
        self.line_label.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Fixed)
        self.line_label.setLineWrapMode(QPlainTextEdit.LineWrapMode.WidgetWidth)
        self.line_label.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.line_label.setStyleSheet("QPlainTextEdit { background:#252525; color:#b7b7b7; border:1px solid #414141; border-radius:6px; padding:4px; }")
        self.line_label.setToolTip("Scroll to read the complete variation history.")
        left_layout.addWidget(self.line_label)

        board_controls = QHBoxLayout()
        self.undo_button = QPushButton("↶ Undo")
        self.reset_button = QPushButton("Reset to game position")
        self.undo_button.clicked.connect(self.undo_move)
        self.reset_button.clicked.connect(self.reset_position)
        board_controls.addWidget(self.undo_button)
        board_controls.addWidget(self.reset_button)
        left_layout.addLayout(board_controls)

        left_layout.addStretch(1)
        split.addWidget(left)

        right = QWidget()
        right_layout = QVBoxLayout(right)
        right_layout.setContentsMargins(0, 0, 0, 0)
        right_layout.setSpacing(10)

        compare_card = QFrame()
        compare_card.setObjectName("labCard")
        compare_layout = QVBoxLayout(compare_card)
        compare_layout.setContentsMargins(14, 10, 14, 10)
        compare_layout.setSpacing(7)
        compare_layout.addWidget(QLabel("COMPARE WITH THE ORIGINAL GAME"))
        self.original_label = QLabel(f"Original game move: {self.original_san}")
        self.original_label.setObjectName("muted")
        self.original_label.setWordWrap(True)
        compare_layout.addWidget(self.original_label)
        compare_buttons = QHBoxLayout()
        self.play_original_button = QPushButton("Play original game move")
        self.play_original_button.clicked.connect(self.play_original_move)
        self.play_original_button.setEnabled(self.original_move is not None)
        self.save_branch_button = QPushButton("＋ Save variation")
        self.save_branch_button.clicked.connect(self.save_variation)
        compare_buttons.addWidget(self.play_original_button)
        compare_buttons.addWidget(self.save_branch_button)
        compare_layout.addLayout(compare_buttons)
        right_layout.addWidget(compare_card)

        analysis_card = QFrame()
        analysis_card.setObjectName("labCard")
        ac = QVBoxLayout(analysis_card)
        ac.setContentsMargins(14, 12, 14, 12)
        ac.setSpacing(8)
        ac.addWidget(QLabel("STOCKFISH POSITION ANALYSIS"))
        self.evaluation_label = QLabel("Analysing position…")
        self.evaluation_label.setObjectName("metric")
        ac.addWidget(self.evaluation_label)
        self.analysis_status = QLabel("Starting Stockfish in the background…")
        self.analysis_status.setObjectName("muted")
        ac.addWidget(self.analysis_status)
        ac.addWidget(QLabel("Top candidate lines — double-click to explore · Ctrl-click to compare"))
        self.candidate_list = QListWidget()
        self.candidate_list.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.candidate_list.setToolTip("Ctrl-click or Shift-click to select multiple Stockfish lines for comparison.")
        self.candidate_list.itemDoubleClicked.connect(self.play_selected_candidate)
        ac.addWidget(self.candidate_list, 1)
        candidate_buttons = QHBoxLayout()
        self.play_candidate_button = QPushButton("Play selected line")
        self.play_candidate_button.setToolTip(
            "Play the complete selected Stockfish principal variation (up to 10 plies)."
        )
        self.play_best_button = QPushButton("Play best move")
        self.play_best_button.setToolTip(
            "Play only Stockfish's top move, then analyse the resulting position."
        )
        self.play_candidate_button.clicked.connect(self.play_selected_candidate)
        self.play_best_button.setObjectName("primary")
        self.play_best_button.clicked.connect(self.play_best_move)
        candidate_buttons.addWidget(self.play_candidate_button)
        candidate_buttons.addWidget(self.play_best_button)
        ac.addLayout(candidate_buttons)
        self.compare_candidates_button = QPushButton("Compare selected lines")
        self.compare_candidates_button.setToolTip(
            "Compare two or more selected Stockfish candidates side by side. "
            "You can also select saved branches and compare both types together."
        )
        self.compare_candidates_button.clicked.connect(self.compare_selected_variations)
        ac.addWidget(self.compare_candidates_button)
        right_layout.addWidget(analysis_card, 2)

        variations_card = QFrame()
        variations_card.setObjectName("labCard")
        vc = QVBoxLayout(variations_card)
        vc.setContentsMargins(14, 12, 14, 12)
        vc.setSpacing(8)
        vc.addWidget(QLabel("SAVED VARIATIONS — Ctrl-click to compare"))
        self.variations_list = QListWidget()
        self.variations_list.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.variations_list.setToolTip("Ctrl-click or Shift-click to select multiple saved branches for comparison.")
        self.variations_list.itemDoubleClicked.connect(self.load_selected_variation)
        vc.addWidget(self.variations_list, 1)
        branch_buttons = QHBoxLayout()
        self.compare_saved_button = QPushButton("Compare selected")
        self.compare_saved_button.setToolTip(
            "Compare two or more saved branches. You can also include selected Stockfish candidates."
        )
        self.compare_saved_button.clicked.connect(self.compare_selected_variations)
        self.load_variation_button = QPushButton("Load selected")
        self.load_variation_button.clicked.connect(self.load_selected_variation)
        branch_buttons.addWidget(self.compare_saved_button)
        branch_buttons.addWidget(self.load_variation_button)
        vc.addLayout(branch_buttons)
        self.storage_hint = QLabel(
            "Saved in position_lab_variations.json beside position_lab.py. "
            "Reopen this same starting position to see its saved branches here."
        )
        self.storage_hint.setObjectName("muted")
        self.storage_hint.setWordWrap(True)
        vc.addWidget(self.storage_hint)
        self.open_variations_folder_button = QPushButton("Open save folder")
        self.open_variations_folder_button.clicked.connect(self.open_variations_folder)
        vc.addWidget(self.open_variations_folder_button)
        right_layout.addWidget(variations_card, 1)
        split.addWidget(right)
        split.setSizes([660, 560])

        footer = QHBoxLayout()
        self.status_label = QLabel("Click a piece and then a highlighted destination, or drag a piece.")
        self.status_label.setObjectName("muted")
        self.status_label.setWordWrap(True)
        footer.addWidget(self.status_label, 1)
        self.close_button = QPushButton("Return to game")
        self.close_button.clicked.connect(self.accept)
        footer.addWidget(self.close_button)
        root.addLayout(footer)

        self.play_candidate_button.setEnabled(False)
        self.play_best_button.setEnabled(False)

    def _update_coordinates(self):
        files = "abcdefgh" if self.white_at_bottom else "hgfedcba"
        ranks = list(range(8, 0, -1)) if self.white_at_bottom else list(range(1, 9))
        for labels in (self.top_file_labels, self.bottom_file_labels):
            for index, label in enumerate(labels):
                label.setText(files[index])
        for index, label in enumerate(self.left_rank_labels):
            label.setText(str(ranks[index]))
        for index, label in enumerate(self.right_rank_labels):
            label.setText(str(ranks[index]))

    def _piece_pixmap(self, piece):
        key = piece.symbol()
        if key not in self.piece_cache:
            svg_data = chess.svg.piece(piece, size=PIECE_SIZE)
            renderer = QSvgRenderer(QByteArray(svg_data.encode("utf-8")))
            pixmap = QPixmap(PIECE_SIZE, PIECE_SIZE)
            pixmap.fill(Qt.GlobalColor.transparent)
            painter = QPainter(pixmap)
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            renderer.render(painter)
            painter.end()
            self.piece_cache[key] = pixmap
        return self.piece_cache[key]

    def _display_square(self, row, col):
        if self.white_at_bottom:
            return chess.square_name(chess.square(col, 7 - row))
        return chess.square_name(chess.square(7 - col, row))

    def _render_board(self):
        self.arrow_overlay.setGeometry(self.board_shell.rect())
        for row in range(8):
            for col in range(8):
                name = self._display_square(row, col)
                square_index = chess.parse_square(name)
                piece = self.board.piece_at(square_index)
                widget = self.squares[row][col]
                widget.square_name = name
                if piece:
                    widget.setPixmap(self._piece_pixmap(piece))
                else:
                    widget.clear()

                is_dark_square = (
                    chess.square_file(square_index) + chess.square_rank(square_index)
                ) % 2 == 0
                background = DARK_SQUARE if is_dark_square else LIGHT_SQUARE
                if self.last_lab_move and square_index in (
                        self.last_lab_move.from_square, self.last_lab_move.to_square):
                    background = LAST_MOVE_SQUARE
                if square_index == self.selected_square:
                    background = SELECTED_SQUARE
                elif square_index in self.legal_targets:
                    background = LEGAL_TARGET
                widget.setStyleSheet(
                    f"background-color:{background};padding:0;margin:0;"
                    "border:0;border-radius:9px;"
                )

        if self.analysis_data and self.analysis_data.get("candidates"):
            best = self.analysis_data["candidates"][0]
            best_move = chess.Move.from_uci(best["uci"])
            self.arrow_overlay.set_move(
                chess.square_name(best_move.from_square),
                chess.square_name(best_move.to_square),
            )
        else:
            self.arrow_overlay.set_move()
        self.arrow_overlay.raise_()
        self.turn_label.setText(
            f"{'White' if self.board.turn else 'Black'} to move"
            + ("  •  Check" if self.board.is_check() else "")
        )
        self._update_line_label()
        self.undo_button.setEnabled(bool(self.lab_moves))
        self._refresh_original_move()

    def _update_line_label(self):
        replay = self.start_board.copy(stack=False)
        tokens = []
        for uci in self.lab_moves:
            move = chess.Move.from_uci(uci)
            if move not in replay.legal_moves:
                break
            prefix = f"{replay.fullmove_number}." if replay.turn == chess.WHITE else f"{replay.fullmove_number}..."
            tokens.append(f"{prefix} {replay.san(move)}")
            replay.push(move)
        line_text = " ".join(tokens) if tokens else "(starting position)"
        text = "Variation: " + line_text
        if self.line_label.toPlainText() != text:
            self.line_label.setPlainText(text)
            bar = self.line_label.verticalScrollBar()
            bar.setValue(bar.maximum())

    def handle_square_click(self, square_name):
        square = chess.parse_square(square_name)
        piece = self.board.piece_at(square)
        if self.selected_square is None:
            if piece and piece.color == self.board.turn:
                self._select_square(square)
            return

        if square == self.selected_square:
            self.selected_square = None
            self.legal_targets.clear()
            self._render_board()
            return

        if piece and piece.color == self.board.turn:
            self._select_square(square)
            return

        if square in self.legal_targets:
            self._try_user_move(self.selected_square, square)
        else:
            self.selected_square = None
            self.legal_targets.clear()
            self.status_label.setText("That is not a legal destination. Select a highlighted square.")
            self._render_board()

    def _select_square(self, square):
        self.selected_square = square
        self.legal_targets = {
            move.to_square for move in self.board.legal_moves
            if move.from_square == square
        }
        piece = self.board.piece_at(square)
        self.status_label.setText(
            f"Selected {chess.square_name(square)} ({piece.symbol().upper() if piece else 'piece'}). "
            "Choose a highlighted square or drag the piece."
        )
        self._render_board()

    def handle_square_drop(self, from_name, to_name):
        try:
            from_square = chess.parse_square(from_name)
            to_square = chess.parse_square(to_name)
        except ValueError:
            self.status_label.setText("The drag did not identify valid board squares.")
            return
        self._try_user_move(from_square, to_square)

    def _try_user_move(self, from_square, to_square):
        candidates = [
            move for move in self.board.legal_moves
            if move.from_square == from_square and move.to_square == to_square
        ]
        if not candidates:
            self.status_label.setText("Illegal move. Try one of the highlighted legal squares.")
            return

        move = candidates[0]
        if len(candidates) > 1:
            promotion_names = {
                chess.QUEEN: "Queen", chess.ROOK: "Rook",
                chess.BISHOP: "Bishop", chess.KNIGHT: "Knight",
            }
            options = [promotion_names[item.promotion] for item in candidates]
            selected, accepted = QInputDialog.getItem(
                self, "Promote pawn", "Choose your promotion:", options, 0, False
            )
            if not accepted:
                return
            selected_type = {name: piece_type for piece_type, name in promotion_names.items()}[selected]
            move = next(candidate for candidate in candidates if candidate.promotion == selected_type)

        self._play_move(move)

    def _play_move(self, move: chess.Move):
        if move not in self.board.legal_moves:
            self.status_label.setText("That move is no longer legal in this branch.")
            return
        san = self.board.san(move)
        self.board.push(move)
        self.lab_moves.append(move.uci())
        self.last_lab_move = move
        self.selected_square = None
        self.legal_targets.clear()
        self.analysis_data = None
        self.candidate_list.clear()
        self.evaluation_label.setText("Analysing new position…")
        self.play_candidate_button.setEnabled(False)
        self.play_best_button.setEnabled(False)
        self.status_label.setText(f"Played {san}. Stockfish is analysing this variation.")
        self._render_board()
        self._request_analysis()

    def undo_move(self):
        if not self.lab_moves:
            return
        self.lab_moves.pop()
        self._rebuild_current_board()
        self.status_label.setText("Last variation move undone.")
        self._request_analysis()

    def reset_position(self):
        self.lab_moves = []
        self._rebuild_current_board()
        self.status_label.setText("Returned to the exact position selected in the main game.")
        self._request_analysis()

    def _rebuild_current_board(self):
        self.board = self.start_board.copy(stack=True)
        for uci in self.lab_moves:
            move = chess.Move.from_uci(uci)
            if move not in self.board.legal_moves:
                raise ValueError(f"Saved variation contains an illegal move: {uci}")
            self.board.push(move)
        self.last_lab_move = self.board.peek() if self.lab_moves else None
        self.selected_square = None
        self.legal_targets.clear()
        self.analysis_data = None
        self.candidate_list.clear()
        self.evaluation_label.setText("Analysing position…")
        self._render_board()

    def play_best_move(self):
        """Play only Stockfish's highest-ranked first move."""
        if not self.analysis_data or not self.analysis_data.get("candidates"):
            return
        self._play_candidate(self.analysis_data["candidates"][0])

    def play_selected_candidate(self, item=None):
        """Play the complete PV belonging to the selected candidate row."""
        selected = self.candidate_list.currentItem()
        if selected is None:
            self.status_label.setText("Select an engine candidate line first.")
            return
        candidate = selected.data(Qt.ItemDataRole.UserRole)
        if not candidate:
            self.status_label.setText("The selected candidate line is unavailable.")
            return

        raw_line = list(candidate.get("line_uci") or [])
        first_uci = candidate.get("uci")
        if first_uci and (not raw_line or raw_line[0] != first_uci):
            raw_line = [first_uci] + [uci for uci in raw_line if uci != first_uci]
        if not raw_line and first_uci:
            raw_line = [first_uci]

        working = self.board.copy(stack=True)
        applied = []
        san_moves = []
        for uci in raw_line[:10]:
            try:
                move = chess.Move.from_uci(uci)
            except (ValueError, TypeError):
                break
            if move not in working.legal_moves:
                break
            san_moves.append(working.san(move))
            working.push(move)
            applied.append(move)
            if not any(working.legal_moves):
                break

        if not applied:
            self.status_label.setText("The selected line has no legal moves from this position.")
            self._request_analysis()
            return

        self.board = working
        self.lab_moves.extend(move.uci() for move in applied)
        self.last_lab_move = applied[-1]
        self.selected_square = None
        self.legal_targets.clear()
        self.analysis_data = None
        self.candidate_list.clear()
        self.evaluation_label.setText("Analysing end of selected line…")
        self.analysis_status.setText("Selected Stockfish line played; checking final position…")
        self.play_candidate_button.setEnabled(False)
        self.play_best_button.setEnabled(False)
        self._render_board()
        self.status_label.setText(
            f"Played selected line ({len(applied)} plies): {' '.join(san_moves)}"
        )
        self._request_analysis()

    def _play_candidate(self, candidate):
        try:
            move = chess.Move.from_uci(candidate["uci"])
        except (ValueError, KeyError):
            self.status_label.setText("That candidate move could not be read.")
            return
        if move not in self.board.legal_moves:
            self.status_label.setText("That candidate no longer applies to this position.")
            self._request_analysis()
            return
        self._play_move(move)

    def play_original_move(self):
        self._refresh_original_move()
        if self.original_move is None:
            return
        if self.original_move not in self.board.legal_moves:
            self.status_label.setText("The original game move is not legal in this position.")
            return
        self._play_move(self.original_move)

    def _request_analysis(self):
        if self._analysis_closed:
            return
        self.analysis_generation += 1
        token = self.analysis_generation
        self.pending_analysis = (token, self.board.fen())
        self.analysis_status.setText("Position changed — Stockfish analysis queued…")
        # Even a stopped thread owns the slot until its queued finished handler.
        if self.analysis_worker is None:
            self._launch_pending_analysis()

    def _launch_pending_analysis(self):
        if self._analysis_closed or self.analysis_worker is not None or not self.pending_analysis:
            return
        token, fen = self.pending_analysis
        self.pending_analysis = None
        worker = PositionLabWorker(fen, token, depth=11, parent=self)
        self.analysis_worker = worker
        worker.completed.connect(self._analysis_completed)
        worker.failed.connect(self._analysis_failed)
        worker.finished.connect(self._analysis_worker_finished)
        self.analysis_status.setText("Stockfish is analysing at depth 11…")
        worker.start()

    def _analysis_completed(self, token, fen, payload):
        if (self._analysis_closed or self.sender() is not self.analysis_worker
                or token != self.analysis_generation or fen != self.board.fen()):
            return
        self.analysis_data = payload
        self.evaluation_label.setText(payload.get("evaluation", "Eval unavailable"))
        self.candidate_list.clear()

        if payload.get("terminal"):
            self.analysis_status.setText("Terminal position · no candidate moves")
            self.play_candidate_button.setEnabled(False)
            self.play_best_button.setEnabled(False)
            self._render_board()
            self.status_label.setText(payload.get("terminal_message", "The game has ended."))
            return

        self.analysis_status.setText(f"Depth {payload.get('depth', 11)} · {len(payload['candidates'])} candidate lines")
        for candidate in payload["candidates"]:
            item = QListWidgetItem(
                f"{candidate['rank']}. {candidate['san']}    {candidate['score']}\n{candidate['line']}"
            )
            item.setData(Qt.ItemDataRole.UserRole, candidate)
            self.candidate_list.addItem(item)
        if self.candidate_list.count():
            self.candidate_list.setCurrentRow(0)
        self.play_candidate_button.setEnabled(bool(payload["candidates"]))
        self.play_best_button.setEnabled(bool(payload["candidates"]))
        self._render_board()
        self.status_label.setText("Explore freely. Each legal move creates a branch from this starting position.")

    def _analysis_failed(self, token, fen, message):
        if (self._analysis_closed or self.sender() is not self.analysis_worker
                or token != self.analysis_generation or fen != self.board.fen()):
            return
        self.analysis_data = None
        self.candidate_list.clear()
        self.play_candidate_button.setEnabled(False)
        self.play_best_button.setEnabled(False)
        self.analysis_status.setText("Stockfish analysis failed · see diagnostic below")
        self.evaluation_label.setText("Unavailable")
        self.status_label.setText(f"Stockfish error: {message}")

    def _analysis_worker_finished(self):
        worker = self.sender()
        if worker is None or worker is not self.analysis_worker:
            return
        self.analysis_worker = None
        worker.deleteLater()
        if self.pending_analysis and not self._analysis_closed:
            self._launch_pending_analysis()

    def _variation_store_path(self):
        return self.variation_store_path or (Path(__file__).resolve().parent / "position_lab_variations.json")

    def open_variations_folder(self):
        """Open the project folder where Position Lab stores its JSON file."""
        folder = self._variation_store_path().parent
        try:
            folder.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            QMessageBox.warning(self, "Cannot open save folder", str(exc))
            return
        opened = QDesktopServices.openUrl(QUrl.fromLocalFile(str(folder)))
        if not opened:
            self.status_label.setText(f"Saved variations folder: {folder}")
        else:
            self.status_label.setText(
                f"Position Lab saves branches in {self._variation_store_path().name} inside this folder."
            )

    def _read_variation_store(self):
        """Validate every branch before replacing this multi-position file."""
        path = self._variation_store_path()
        try:
            payload = json.loads(path.read_text(encoding="utf-8"))
        except FileNotFoundError:
            return {"version": 1, "positions": []}
        if (not isinstance(payload, dict) or type(payload.get("version")) is not int
                or payload["version"] != 1 or not isinstance(payload.get("positions"), list)):
            raise ValueError("Invalid or unsupported variation file format.")
        for position in payload["positions"]:
            if (not isinstance(position, dict) or not isinstance(position.get("root_fen"), str)
                    or not position["root_fen"].strip() or not isinstance(position.get("variations"), list)):
                raise ValueError("Invalid position in saved variations.")
            for branch in position["variations"]:
                if (not isinstance(branch, dict) or not isinstance(branch.get("moves"), list)
                        or not all(isinstance(m, str) and m.strip() for m in branch["moves"])):
                    raise ValueError("Invalid branch in saved variations.")
        return payload

    def _load_saved_variations(self):
        payload = self._read_variation_store()
        return next((p["variations"] for p in payload["positions"] if p["root_fen"] == self.start_fen), [])

    def _write_saved_variations(self, proposed):
        path = self._variation_store_path()
        payload = self._read_variation_store()
        position = next((p for p in payload["positions"] if p["root_fen"] == self.start_fen), None)
        if position is None:
            position = {"root_fen": self.start_fen, "source": self.source_label, "variations": []}
            payload["positions"].append(position)
        if position["variations"] != self.saved_variations:
            raise ValueError("Saved lines changed on disk. Reopen Position Lab before saving.")
        position["variations"] = proposed
        data = json.dumps(payload, indent=2, allow_nan=False).encode("utf-8")
        path.parent.mkdir(parents=True, exist_ok=True)
        # Qt creates a unique adjacent temporary file. Never fall back to truncation.
        target = QSaveFile(str(path))
        target.setDirectWriteFallback(False)
        if not target.open(QIODevice.OpenModeFlag.WriteOnly):
            raise OSError(target.errorString())
        if target.write(data) != len(data):
            message = target.errorString()
            target.cancelWriting()
            raise OSError(message)
        if not target.commit():
            raise OSError(target.errorString())

    def save_variation(self):
        if not self.lab_moves:
            QMessageBox.information(self, "Empty variation", "Play at least one move before saving a variation.")
            return
        line = self._current_line_san()
        default_name = f"Variation {len(self.saved_variations) + 1}"
        name, accepted = QInputDialog.getText(self, "Save variation", "Variation name:", text=default_name)
        if not accepted or not name.strip():
            return
        moves = list(self.lab_moves)
        proposed = [dict(branch) for branch in self.saved_variations]
        existing = next((v for v in proposed if v.get("moves") == moves), None)
        if existing is not None:
            existing["name"] = name.strip()
        else:
            proposed.append({"name": name.strip(), "moves": moves, "san_line": line})
        try:
            self._write_saved_variations(proposed)
        except (OSError, ValueError, RecursionError) as exc:
            QMessageBox.warning(self, "Could not save variation", str(exc))
            return
        self.saved_variations = proposed
        self._refresh_branch_ui()
        self.status_label.setText(f"Saved {name.strip()} locally. Your original game remains unchanged.")

    def _current_line_san(self):
        replay = self.start_board.copy(stack=False)
        tokens = []
        for uci in self.lab_moves:
            move = chess.Move.from_uci(uci)
            if move not in replay.legal_moves:
                break
            tokens.append(replay.san(move))
            replay.push(move)
        return " ".join(tokens)

    def _refresh_branch_ui(self):
        self.variations_list.clear()
        for index, variation in enumerate(self.saved_variations):
            line = variation.get("san_line") or " ".join(variation.get("moves", []))
            item = QListWidgetItem(f"{variation.get('name', f'Variation {index+1}')}  ·  {line}")
            item.setData(Qt.ItemDataRole.UserRole, index)
            self.variations_list.addItem(item)
        self.load_variation_button.setEnabled(bool(self.saved_variations))

    def compare_selected_variations(self):
        """Compare selected saved branches and/or Stockfish candidates from this root position."""
        selected_lines = []

        # Saved variations are always stored from the original Position Lab root.
        for item in self.variations_list.selectedItems():
            index = item.data(Qt.ItemDataRole.UserRole)
            if not isinstance(index, int) or not (0 <= index < len(self.saved_variations)):
                continue
            variation = self.saved_variations[index]
            selected_lines.append({
                "name": variation.get("name", f"Saved variation {index + 1}"),
                "source": "Saved variation",
                "moves": list(variation.get("moves", [])),
            })

        # Candidate lines begin at the currently explored branch. Prefix the
        # already-played lab moves so every line can be replayed from start_board.
        for item in self.candidate_list.selectedItems():
            candidate = item.data(Qt.ItemDataRole.UserRole) or {}
            raw_line = list(candidate.get("line_uci") or [])
            first_uci = candidate.get("uci")
            if first_uci and (not raw_line or raw_line[0] != first_uci):
                raw_line = [first_uci] + [uci for uci in raw_line if uci != first_uci]
            if not raw_line and first_uci:
                raw_line = [first_uci]
            if not raw_line:
                continue
            rank = candidate.get("rank", "?")
            san = candidate.get("san", "candidate")
            selected_lines.append({
                "name": f"Stockfish #{rank}: {san}",
                "source": "Stockfish candidate from current branch",
                "moves": list(self.lab_moves) + raw_line[:10],
            })

        # Avoid accidental duplicate entries when the same source item is
        # selected through both lists; keep differently named lines visible.
        if len(selected_lines) < 2:
            QMessageBox.information(
                self,
                "Select at least two lines",
                "Select at least two saved variations and/or Stockfish candidate lines. "
                "Use Ctrl-click or Shift-click to select multiple rows.",
            )
            return

        user_color = chess.WHITE if self.white_at_bottom else chess.BLACK
        dialog = VariationComparisonDialog(
            self.start_board, selected_lines, user_color=user_color, parent=self
        )
        try:
            dialog.exec()
        finally:
            dialog.deleteLater()

    def load_selected_variation(self, item=None):
        selected = self.variations_list.currentItem()
        if selected is None:
            chosen = self.variations_list.selectedItems()
            selected = chosen[0] if chosen else None
        if selected is None:
            self.status_label.setText("Select a saved variation first.")
            return
        index = selected.data(Qt.ItemDataRole.UserRole)
        if not isinstance(index, int) or not (0 <= index < len(self.saved_variations)):
            return
        self.lab_moves = list(self.saved_variations[index].get("moves", []))
        try:
            self._rebuild_current_board()
        except ValueError as exc:
            QMessageBox.warning(self, "Invalid saved variation", str(exc))
            self.lab_moves = []
            self._rebuild_current_board()
            return
        self.status_label.setText(f"Loaded variation: {self.saved_variations[index].get('name', 'Variation')}")
        self._request_analysis()

    def done(self, result):
        # All exits, including accept and Escape, invalidate the current result.
        self._analysis_closed = True
        self.pending_analysis = None
        worker, self.analysis_worker = self.analysis_worker, None
        retire_worker(worker)
        super().done(result)

    def closeEvent(self, event):
        super().closeEvent(event)
