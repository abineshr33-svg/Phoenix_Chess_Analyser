"""Phoenix board presentation only. Never changes the application's chess board."""
from __future__ import annotations

import math
import time

import chess
from PySide6.QtCore import QEvent, QRectF, QSettings, Qt, QTimer
from PySide6.QtGui import QPainter, QPixmap
from PySide6.QtWidgets import QWidget

def enabled(name):
    return QSettings("Phoenix", "ChessAnalyzer").value(
        "board_effects/" + name, True, type=bool
    )


def install_menu(window):
    menu = window.menuBar().addMenu("Board effects")
    action = menu.addAction("Playful piece animation")
    action.setCheckable(True)
    action.setChecked(enabled("animation"))
    action.toggled.connect(
        lambda checked: QSettings("Phoenix", "ChessAnalyzer").setValue(
            "board_effects/animation", bool(checked)
        )
    )


def position_path(previous, target, limit=1):
    """Return genuine adjacent positions from recorded legal move stacks.

    Arbitrary position loads, repeated redraws and distant jumps do not animate.
    """
    if previous is None or previous.fen() == target.fen():
        return []
    for origin, destination, reverse in ((previous, target, False), (target, previous, True)):
        cursor = destination.copy(stack=True)
        path = []
        for _ in range(limit):
            if not cursor.move_stack:
                break
            after = cursor.copy(stack=False)
            move = cursor.pop()
            before = cursor.copy(stack=False)
            path.append((before, after, move, reverse))
            if cursor.fen() == origin.fen():
                return path if reverse else list(reversed(path))
    return []


def moving_pieces(before, after, move, reverse=False):
    """(source, destination, sprite) for standard chess, including castling."""
    moves = [(move.from_square, move.to_square,
              before.piece_at(move.from_square))]
    if before.is_castling(move):
        rank = chess.square_rank(move.from_square)
        kingside = before.is_kingside_castling(move)
        rook_from = chess.square(7 if kingside else 0, rank)
        rook_to = chess.square(5 if kingside else 3, rank)
        moves.append((rook_from, rook_to, before.piece_at(rook_from)))
    if reverse:
        moves = [(dst, src, after.piece_at(dst)) for src, dst, _ in moves]
    return [(src, dst, piece) for src, dst, piece in moves if piece is not None]


class BoardEffects(QWidget):
    """Transparent sprite layer over existing square labels.

    The logical board is already committed by the caller; only pixmaps change.
    """
    def __init__(self, panel, rows, render_piece):
        super().__init__(panel)
        self.panel = panel
        self.widgets = [widget for row in rows for widget in row]
        self.render_piece = render_piece
        self.previous = None
        self.context = None
        self.queue = []
        self.final_pixmaps = {}
        self.sprites = []
        self.started = 0.0
        self.duration = 0.175
        self.active = False
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.setAttribute(Qt.WidgetAttribute.WA_NoSystemBackground)
        self.timer = QTimer(self)
        self.timer.setInterval(16)
        self.timer.timeout.connect(self._tick)
        for widget in self.widgets:
            widget.installEventFilter(self)
        self.hide()

    def eventFilter(self, watched, event):
        # Only mouse presses can interrupt a transition. Never access a board
        # from the destruction/layout event stream.
        if event.type() == QEvent.Type.MouseButtonPress and getattr(self, "active", False):
            self.finish()
        return False

    def reset(self):
        self.finish()
        self.previous = None
        self.context = None

    def finish(self, restore=True):
        self.timer.stop()
        if restore and self.active:
            for widget, pixmap in self.final_pixmaps.items():
                widget.setPixmap(pixmap)
        self.active = False
        self.queue = []
        self.sprites = []
        self.final_pixmaps = {}
        self.hide()

    def present(self, board, context, max_steps=1):
        """Call after the normal renderer paints its committed position."""
        same_context = self.context == context
        if (same_context and self.active and self.previous is not None
                and self.previous.fen() == board.fen()):
            # Stockfish/status updates may redraw the same board during a slide.
            # Refresh the final pixmaps, then reapply only the current frame.
            self.final_pixmaps = {w: QPixmap(w.pixmap()) if w.pixmap() is not None else QPixmap()
                                  for w in self.widgets}
            self._paint_static_source()
            self.raise_()
            self.update()
            return
        path = position_path(self.previous, board, max_steps) if same_context else []
        self.previous = board.copy(stack=True)
        self.context = context
        # A refresh has already restored the latest static board. Cancel old
        # sprites without restoring pixmaps from an earlier position.
        self.finish(restore=False)
        if not path or not self.panel.isVisible():
            return
        if not enabled("animation"):
            return
        self.square_map = {chess.parse_square(w.square_name): w for w in self.widgets}
        if len(self.square_map) != 64:
            return
        self.final_pixmaps = {w: QPixmap(w.pixmap()) if w.pixmap() is not None else QPixmap()
                              for w in self.widgets}
        self.queue = path
        self.active = True
        self._next_step()
        self.timer.start()

    def _set_piece(self, square, piece):
        widget = self.square_map[square]
        widget.setPixmap(self.render_piece(piece) if piece else QPixmap())

    def _next_step(self):
        if not self.queue:
            self.finish()
            return
        before, after, move, reverse = self.queue.pop(0)
        self.started = time.monotonic()
        paths = moving_pieces(before, after, move, reverse)
        self.duration = 0.19 if len(paths) > 1 else 0.16
        if paths:
            distance = max(max(abs(chess.square_file(a)-chess.square_file(b)),
                               abs(chess.square_rank(a)-chess.square_rank(b))) for a,b,_ in paths)
            self.duration = max(self.duration, min(0.23, 0.13 + 0.015 * distance))
        self.source = after if reverse else before
        self.sprites = [(src, dst, self.render_piece(piece), piece.piece_type)
                        for src, dst, piece in paths]
        self._paint_static_source()
        self.setGeometry(self.panel.rect())
        self.raise_()
        self.show()
        self.update()

    def _paint_static_source(self):
        # Show the exact intermediate board until the next ply starts.
        for sq in self.square_map:
            self._set_piece(sq, self.source.piece_at(sq))
        for src, _, _, _ in self.sprites:
            self._set_piece(src, None)

    def _tick(self):
        if not self.panel.isVisible():
            self.finish()
            return
        if not enabled("animation"):
            self.finish()
            return
        if time.monotonic() - self.started >= self.duration:
            self._next_step()
        else:
            self.setGeometry(self.panel.rect())
            self.update()

    def _center(self, square):
        widget = self.square_map[square]
        point = widget.mapTo(self.panel, widget.rect().center())
        return float(point.x()), float(point.y())

    def paintEvent(self, event):
        if not getattr(self, "active", False) or not self.sprites:
            return
        t = max(0.0, min(1.0, (time.monotonic() - self.started) / self.duration))
        # Smooth acceleration/deceleration, with a subtle knight hop and
        # landing bounce. Endpoints are exact square centers.
        progress = t*t*(3-2*t)
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        for src, dst, pixmap, piece_type in self.sprites:
            x0, y0 = self._center(src)
            x1, y1 = self._center(dst)
            x, y = x0 + (x1-x0)*progress, y0 + (y1-y0)*progress
            if piece_type == chess.KNIGHT:
                y -= 7 * math.sin(math.pi*t)
            scale = 1 + 0.055 * math.sin(math.pi*t)
            ratio = pixmap.devicePixelRatio()
            width, height = pixmap.width()/ratio*scale, pixmap.height()/ratio*scale
            p.drawPixmap(QRectF(x-width/2, y-height/2, width, height), pixmap, QRectF(pixmap.rect()))
        p.end()


def present_effects(owner, panel, rows, render_piece, board, context, max_steps=1):
    controller = getattr(owner, "_board_effects", None)
    if controller is None:
        controller = BoardEffects(panel, rows, render_piece)
        owner._board_effects = controller
    controller.present(board, context, max_steps)
