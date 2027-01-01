import sys
import os
import re
import io
import math
import json
import hashlib
import shutil
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import time
from datetime import datetime, timezone
import requests
import chess
import chess.pgn
import chess.svg
import chess.engine
import chess.polyglot

from board_effects import install_menu, present_effects
from stockfish_manager import EngineWorkerMixin, StockfishSession, retire_worker
from chesscom_sync import (
    BASELINE_LIMIT, SYNC_VERSION, POLL_MS, FOCUS_MIN_SECONDS,
    fetch_game_by_url, parse_game_url, fetch_recent_games, sync_copied_history, time_class as chesscom_time_class,
    game_key as archive_game_key, plan_coach_cycle, metadata as archive_metadata, sort_games,
)
from position_lab import PositionLabDialog
from training_generator import TrainingGeneratorDialog
from tactical_detector import TacticalPatternDialog, scan_game_tactics
from opening_performance import (
    OpeningPerformanceDialog, OpeningPerformanceStore, build_opening_record, profile_opening_records,
    ACCURACY_MODEL, accuracy_summary, review_side_metrics, phase_for_board, rating_estimate, finite_number,
)
from opening_repertoire import OpeningRepertoireDialog, OpeningRepertoireStore
from personalized_coach import (
    PlayerPerformanceStore, PlayerProfileSnapshotStore,
    build_game_record, build_player_profile, PersonalizedCoachDialog,
    _atomic_write as _write_json_atomically,
)

from pathlib import Path as FilePath
from PySide6.QtCore import Qt, QByteArray, QThread, Signal, QPointF, QRectF, QTimer, QObject, QEvent
from PySide6.QtGui import QFont, QPixmap, QPainter, QColor, QPen, QBrush, QDrag, QIcon, QPainterPath
from PySide6.QtSvg import QSvgRenderer
from shiboken6 import isValid
from PySide6.QtCore import QMimeData
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QGridLayout, QLabel, QPushButton, QLineEdit, QListWidget,
    QListWidgetItem, QMessageBox, QFrame, QSplitter, QTabWidget,
    QProgressBar, QTableWidget, QTableWidgetItem, QHeaderView,
    QAbstractItemView, QSizePolicy, QInputDialog, QDialog, QComboBox,
    QScrollArea, QLayout
)

# Optional, explicitly configured owner of old single-player data.
LEGACY_OWNER = os.environ.get("PHOENIX_LEGACY_OWNER", "").strip()
HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json"
}
SQUARE_SIZE = 66
PIECE_SIZE = 60
ANALYSIS_DEPTH = 18
COACH_ANALYSIS_DEPTH = 16
ANALYSIS_QUALITY_VERSION = "same-root-v2"
MAX_TRAINING_LINE_PLIES = 12
LIGHT_SQUARE = "#f0d9b5"
DARK_SQUARE = "#769656"
LIGHT_HIGHLIGHT = "#f6f669"
DARK_HIGHLIGHT = "#baca44"

COLORS = {
    "bg": "#202020",
    "panel": "#292929",
    "panel2": "#323232",
    "border": "#414141",
    "text": "#f1f1f1",
    "muted": "#b7b7b7",
    "green": "#81b64c",
    "green_dark": "#3d6542",
    "red": "#e05252",
    "orange": "#e5a43b",
    "blue": "#6fa8dc"
}


# The complete set of move classifications currently used by Phoenix.
# The circular icon treatment mirrors Chess.com's Game Review visual language.
CLASSIFICATION_ICON_STYLES = {
    "Brilliant": ("#10b8a5", "!!"),
    "Great": ("#69a7d8", "!"),
    "Tricky": ("#8c6bc5", "?!"),
    "Best": ("#62ae43", "star"),
    "Excellent": ("#83b76c", "thumb"),
    "Good": ("#8daf68", "check"),
    "Book": ("#c49a70", "book"),
    "Inaccuracy": ("#e7c33f", "?!"),
    "Mistake": ("#ed984a", "?"),
    "Miss": ("#ef665b", "x"),
    "Blunder": ("#dc4037", "??"),
}


def paint_classification_icon(painter, rect, classification, draw_border=True):
    """Draw a compact Chess.com-style classification marker with vector shapes."""
    style = CLASSIFICATION_ICON_STYLES.get(classification)
    if style is None:
        return
    color, symbol = style
    painter.save()
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    painter.setPen(QPen(QColor(255, 255, 255, 225), 1.0) if draw_border else Qt.PenStyle.NoPen)
    painter.setBrush(QColor(color))
    painter.drawEllipse(rect)

    cx, cy = rect.center().x(), rect.center().y()
    white = QColor("#ffffff")
    painter.setPen(QPen(white, max(1.3, rect.width() * 0.075),
                        Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap,
                        Qt.PenJoinStyle.RoundJoin))
    inner = rect.adjusted(rect.width() * 0.12, rect.height() * 0.12,
                          -rect.width() * 0.12, -rect.height() * 0.12)

    if symbol == "star":
        from PySide6.QtGui import QPolygonF
        import math as _math
        points = []
        radius = rect.width() * 0.30
        for n in range(10):
            angle = -_math.pi / 2 + n * _math.pi / 5
            r = radius if n % 2 == 0 else radius * 0.45
            points.append(QPointF(cx + _math.cos(angle) * r, cy + _math.sin(angle) * r))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(white)
        painter.drawPolygon(QPolygonF(points))
    elif symbol == "check":
        painter.drawLine(QPointF(cx - rect.width() * 0.22, cy),
                         QPointF(cx - rect.width() * 0.04, cy + rect.height() * 0.18))
        painter.drawLine(QPointF(cx - rect.width() * 0.04, cy + rect.height() * 0.18),
                         QPointF(cx + rect.width() * 0.25, cy - rect.height() * 0.20))
    elif symbol == "book":
        # Two open pages, with a center fold and page baselines.
        left_page = QPainterPath()
        left_page.moveTo(cx, cy - rect.height() * 0.22)
        left_page.quadTo(cx - rect.width() * 0.20, cy - rect.height() * 0.32,
                         cx - rect.width() * 0.30, cy - rect.height() * 0.20)
        left_page.lineTo(cx - rect.width() * 0.30, cy + rect.height() * 0.23)
        left_page.quadTo(cx - rect.width() * 0.13, cy + rect.height() * 0.12, cx, cy + rect.height() * 0.25)
        left_page.closeSubpath()
        right_page = QPainterPath()
        right_page.moveTo(cx, cy - rect.height() * 0.22)
        right_page.quadTo(cx + rect.width() * 0.20, cy - rect.height() * 0.32,
                          cx + rect.width() * 0.30, cy - rect.height() * 0.20)
        right_page.lineTo(cx + rect.width() * 0.30, cy + rect.height() * 0.23)
        right_page.quadTo(cx + rect.width() * 0.13, cy + rect.height() * 0.12, cx, cy + rect.height() * 0.25)
        right_page.closeSubpath()
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawPath(left_page)
        painter.drawPath(right_page)
        painter.drawLine(QPointF(cx, cy - rect.height() * 0.22),
                         QPointF(cx, cy + rect.height() * 0.25))
    elif symbol == "thumb":
        # Simple white thumbs-up silhouette built from a clean path.
        path = QPainterPath()
        path.moveTo(cx - rect.width() * 0.25, cy + rect.height() * 0.04)
        path.lineTo(cx - rect.width() * 0.10, cy + rect.height() * 0.04)
        path.lineTo(cx + rect.width() * 0.02, cy - rect.height() * 0.08)
        path.lineTo(cx + rect.width() * 0.07, cy - rect.height() * 0.27)
        path.quadTo(cx + rect.width() * 0.10, cy - rect.height() * 0.34,
                    cx + rect.width() * 0.19, cy - rect.height() * 0.27)
        path.lineTo(cx + rect.width() * 0.16, cy - rect.height() * 0.08)
        path.lineTo(cx + rect.width() * 0.28, cy - rect.height() * 0.08)
        path.quadTo(cx + rect.width() * 0.36, cy - rect.height() * 0.05,
                    cx + rect.width() * 0.31, cy + rect.height() * 0.08)
        path.lineTo(cx + rect.width() * 0.25, cy + rect.height() * 0.26)
        path.quadTo(cx + rect.width() * 0.22, cy + rect.height() * 0.31,
                    cx + rect.width() * 0.14, cy + rect.height() * 0.31)
        path.lineTo(cx - rect.width() * 0.25, cy + rect.height() * 0.25)
        path.closeSubpath()
        painter.setPen(QPen(white, 0.8))
        painter.setBrush(white)
        painter.drawPath(path)
    else:
        font_size = max(8, int(rect.width() * (0.43 if len(symbol) == 1 else 0.31)))
        painter.setFont(QFont("Segoe UI", font_size, QFont.Weight.Bold))
        painter.setPen(white)
        painter.drawText(inner, Qt.AlignmentFlag.AlignCenter, symbol)
    painter.restore()


def classification_icon_pixmap(classification, size=24):
    pixmap = QPixmap(size, size)
    pixmap.fill(Qt.GlobalColor.transparent)
    painter = QPainter(pixmap)
    paint_classification_icon(painter, QRectF(1, 1, size - 2, size - 2), classification)
    painter.end()
    return pixmap


def get_game_id(url):
    """Accept a Chess.com game link or analysis link."""
    return parse_game_url(url)[1]


def fetch_game(game_url, username=None, interrupted=None, cache_path=None):
    return fetch_game_by_url(game_url, username,
                             interrupted=interrupted, cache_path=cache_path)


def expected_score(info, color):
    """Expected score from Stockfish WDL: win + half draw."""
    wdl = info.get("wdl")
    if wdl is not None:
        return wdl.pov(color).expectation()
    cp = info["score"].pov(color).score(mate_score=1000)
    cp = max(-1000, min(1000, cp))
    return 1.0 / (1.0 + math.exp(-cp / 180.0))


PIECE_VALUES = {
    chess.PAWN: 1.0,
    chess.KNIGHT: 3.0,
    chess.BISHOP: 3.0,
    chess.ROOK: 5.0,
    chess.QUEEN: 9.0,
    chess.KING: 0.0,
}


def material_balance(board, color):
    """Material balance from one player's perspective, in pawn units."""
    score = 0.0
    for piece_type, value in PIECE_VALUES.items():
        score += len(board.pieces(piece_type, color)) * value
        score -= len(board.pieces(piece_type, not color)) * value
    return score


def material_lost_in_best_reply(board_after_move, pv, mover):
    """
    Replay a short Stockfish principal variation and detect a net material
    loss by the player who just moved. This is a practical approximation.
    """
    position = board_after_move.copy()
    initial = material_balance(position, mover)
    for reply in (pv or [])[:6]:
        if reply not in position.legal_moves:
            break
        position.push(reply)
    return initial - material_balance(position, mover) >= 2.5


def classify_move(
    expected_points_lost, played_is_best, before_expected, after_expected,
    lost_material=False, allowed_mate=False, missed_win=False,
    brilliant=False, great=False, book=False, tricky=False
):
    """Apply Chess.com's published move categories as closely as public rules allow.

    Important: the expected-points input is a Stockfish-WDL estimate, not
    Chess.com's private rating-calibrated Expected Points implementation.
    """
    loss = max(0.0, min(1.0, float(expected_points_lost)))

    # Book is determined only by a real opening-book match, not by move number.
    if book:
        return "Book", "This move is present in the configured Polyglot opening book."

    # Special labels take precedence over the ordinary loss bands.
    if missed_win:
        return "Miss", "The opponent's previous move offered a winning opportunity, but this move missed it."
    if brilliant:
        return "Brilliant", "A sound, engine-approved piece sacrifice that keeps the position favourable or playable."
    if great:
        return "Great", "A near-best move at a critical turning point, or the only move that preserves the position."
    if tricky:
        return "Tricky", "A sound move that creates a difficult tactical threat for the opponent."

    # Published Expected Points loss bands. A zero-loss engine top choice is Best.
    if played_is_best:
        return "Best", "This is Stockfish's top move in the analysed position."
    if loss < 0.02:
        return "Excellent", "The move is very close to the engine's top choice."
    if loss < 0.05:
        return "Good", "A reasonable move, but a stronger continuation was available."
    if loss < 0.10:
        return "Inaccuracy", "This move gives up a noticeable amount of expected points."
    if loss < 0.20:
        return "Mistake", "This move significantly worsens the expected result."

    # Chess.com's newer public explanation says a Blunder must also lose
    # material or allow checkmate; a large evaluation drop alone is not enough.
    if lost_material or allowed_mate:
        reason = "loses material" if lost_material else "allows forced checkmate"
        return "Blunder", f"This move causes a major drop in the position and {reason}."
    return "Mistake", "This is a major evaluation drop, but the engine line did not confirm material loss or forced mate."


def is_polyglot_book_move(board, move, book_path):
    """Only mark Book when an optional local Polyglot book confirms the move."""
    if not book_path.exists():
        return False
    try:
        with chess.polyglot.open_reader(str(book_path)) as reader:
            return any(entry.move == move for entry in reader.find_all(board))
    except (OSError, ValueError):
        return False


def creates_fork_threat(board_after_move, attacker_color):
    """Detect a fork by the piece that just moved (rather than any old attack)."""
    if not board_after_move.move_stack:
        return False
    moved_square = board_after_move.peek().to_square
    moved_piece = board_after_move.piece_at(moved_square)
    if moved_piece is None or moved_piece.color != attacker_color:
        return False

    targets = []
    for square, piece in board_after_move.piece_map().items():
        if piece.color == attacker_color or piece.piece_type in (chess.PAWN, chess.KING):
            continue
        if moved_square in board_after_move.attackers(attacker_color, square):
            targets.append(piece.piece_type)
    return len(targets) >= 2 and any(
        piece_type in (chess.QUEEN, chess.ROOK) for piece_type in targets
    )


def is_critical_swing(before_expected, after_expected, loss, played_is_best, only_good_move=False):
    """Publicly described Great motifs: decisive swing or only good move."""
    losing_to_equal = before_expected <= 0.40 and after_expected >= 0.50
    equal_to_winning = 0.40 <= before_expected <= 0.60 and after_expected >= 0.65
    return (played_is_best or loss <= 0.02) and (
        losing_to_equal or equal_to_winning or only_good_move
    )


def is_missed_win(previous_opponent_loss, best_expected, played_expected):
    """Detect a missed winning chance after the opponent's preceding serious error."""
    return (
        previous_opponent_loss is not None
        and previous_opponent_loss >= 0.10
        and best_expected >= 0.75
        and played_expected < 0.65
    )


def phoenix_score_retention(losses):
    """Return average expected-score retention (0–100), or None if no moves.

    For every move, Stockfish WDL expected-score loss is measured from the
    mover's perspective. The game indicator is:

        100 × (1 − mean(expected-score loss per move))

    This is an app-defined score-retention indicator, not a standard move
    accuracy model and not Chess.com's proprietary CAPS2 rating.
    """
    valid_losses = []
    for value in losses:
        try:
            loss = float(value)
        except (TypeError, ValueError):
            continue
        if not math.isfinite(loss):
            continue
        valid_losses.append(max(0.0, min(1.0, loss)))

    if not valid_losses:
        return None

    average_loss = math.fsum(valid_losses) / len(valid_losses)
    return max(0.0, min(100.0, 100.0 * (1.0 - average_loss)))


def average_expected_score_loss(losses):
    """Average per-move expected-score loss in percentage points, or None."""
    retention = phoenix_score_retention(losses)
    return None if retention is None else 100.0 - retention


def engine_score_cp(info, color):
    """Return a Stockfish score in centipawns from color's point of view.

    Mate scores are mapped to a bounded centipawn-like scale so they can be
    compared without producing unbounded values.
    """
    score = info.get("score") if info else None
    if score is None:
        return None
    value = score.pov(color).score(mate_score=10000)
    return None if value is None else float(value)


def move_centipawn_loss(before_info, after_info, color, played_is_best=False):
    """Compare same-root engine scores; keeping a forced mate is not a CPL loss."""
    if played_is_best:
        return 0.0
    before_cp = engine_score_cp(before_info, color)
    after_cp = engine_score_cp(after_info, color)
    if before_cp is None or after_cp is None:
        return None
    before_score = before_info["score"].pov(color)
    after_score = after_info["score"].pov(color)
    if before_score.is_mate() and after_score.is_mate() and (before_cp > 0) == (after_cp > 0):
        return 0.0
    return max(0.0, min(2000.0, before_cp - after_cp))


def review_root_search(engine, board, depth, seconds, root_moves=None):
    """Single-PV search from the unchanged game position, optionally restricted."""
    kwargs = {} if root_moves is None else {"root_moves": list(root_moves)}
    info = engine.analyse(board, chess.engine.Limit(depth=depth, time=seconds), **kwargs)
    pv = info.get("pv") or []
    if not pv or pv[0] not in board.legal_moves or info.get("score") is None:
        raise RuntimeError("Stockfish returned an incomplete or illegal review line.")
    if root_moves is not None and pv[0] not in root_moves:
        raise RuntimeError("Stockfish returned a move outside the requested candidates.")
    return info


def review_root_pair(engine, board, played, background=False, interrupted=lambda: False):
    """Compare the actual move with the strongest candidate at the same root.

    Depth targets and time caps keep background training and application shutdown
    bounded. Recheck ambiguous or consequential candidates at a higher depth.
    """
    depth = COACH_ANALYSIS_DEPTH if background else ANALYSIS_DEPTH
    seconds = 1.0 if background else 2.0
    legal = list(board.legal_moves)
    if played not in legal:
        raise ValueError("The PGN contains an illegal move.")
    best = review_root_search(engine, board, depth, seconds)
    if interrupted():
        return None
    if len(legal) == 1:
        return best, best, None
    first_best = best["pv"][0]
    candidates = [m for m in legal if m != first_best] if played == first_best else [played]
    comparison_depth = max(1, min(depth, int(best.get("depth", depth))))
    alternative = review_root_search(engine, board, comparison_depth, seconds, candidates)
    if interrupted():
        return None
    delta = engine_score_cp(best, board.turn) - engine_score_cp(alternative, board.turn)
    # Verify large swings, near ties between different candidates, and mate lines.
    critical = (
        delta >= 70 or delta < 0 or (played != first_best and delta <= 20)
        or best["score"].pov(board.turn).is_mate()
        or alternative["score"].pov(board.turn).is_mate()
    )
    if critical:
        deep = depth + 2
        extra_seconds = seconds * 1.5
        deeper_best = review_root_search(engine, board, deep, extra_seconds)
        if interrupted():
            return None
        if int(deeper_best.get("depth", deep)) >= int(best.get("depth", depth)):
            best = deeper_best
            candidate = best["pv"][0]
            candidates = [m for m in legal if m != candidate] if played == candidate else [played]
            matched_depth = max(1, min(deep, int(best.get("depth", deep))))
            alternative = review_root_search(engine, board, matched_depth, extra_seconds, candidates)
            if interrupted():
                return None

    # The restricted search can find a stronger candidate than the unrestricted
    # search. Use the stronger evaluated move, rather than charging a negative loss.
    if engine_score_cp(alternative, board.turn) > engine_score_cp(best, board.turn):
        best, alternative = alternative, best
    actual = best if best["pv"][0] == played else alternative
    if actual["pv"][0] != played:
        raise RuntimeError("Stockfish did not return the actual PGN move.")
    return best, actual, alternative


def review_after_info(played_info, board_after, mover):
    """Convert a root line into its actual post-move position for graph/PV display."""
    after = dict(played_info)
    after["pv"] = list(played_info.get("pv", []))[1:]
    # Terminal positions have an exact score even if the search was cut short.
    outcome = board_after.outcome(claim_draw=False)
    if outcome is not None:
        score = chess.engine.Cp(0) if outcome.winner is None else (
            chess.engine.MateGiven if outcome.winner == mover else chess.engine.Mate(0))
        after["score"] = chess.engine.PovScore(score, mover)
    else:
        score = played_info["score"].pov(mover)
        if score.is_mate() and score.score(mate_score=10000) > 0:
            # A winning move consumes one move of the mating side.
            remaining = max(0, score.mate() - 1)
            after["score"] = chess.engine.PovScore(
                chess.engine.Mate(remaining) if remaining else chess.engine.MateGiven, mover)
    return after


def published_accuracy(metadata, side):
    """Optional reference only; never substitute it for Phoenix's own score."""
    values = metadata.get("accuracies") if isinstance(metadata, dict) else None
    if not isinstance(values, dict):
        return None
    try:
        value = float(values.get(side.lower()))
    except (TypeError, ValueError, OverflowError):
        return None
    return value if math.isfinite(value) and 0 <= value <= 100 else None


def phoenix_centipawn_accuracy(centipawn_losses):
    """Phoenix's transparent CPL-based accuracy estimate (0–100).

    Each move receives 100 * exp(-CPL / 100). The game estimate is the
    arithmetic mean of those per-move scores. This is Phoenix's own scale;
    Chess.com's exact CAPS2 calculation is not publicly specified.
    """
    scores = []
    for value in centipawn_losses:
        try:
            cpl = float(value)
        except (TypeError, ValueError):
            continue
        if not math.isfinite(cpl):
            continue
        cpl = max(0.0, min(2000.0, cpl))
        scores.append(100.0 * math.exp(-cpl / 100.0))
    if not scores:
        return None
    return max(0.0, min(100.0, math.fsum(scores) / len(scores)))


def average_centipawn_loss(centipawn_losses):
    """Mean centipawn loss, excluding unavailable mate/evaluation entries."""
    values = []
    for value in centipawn_losses:
        try:
            cpl = float(value)
        except (TypeError, ValueError):
            continue
        if math.isfinite(cpl):
            values.append(max(0.0, cpl))
    return None if not values else math.fsum(values) / len(values)


def format_centipawns(value):
    return f"{value:.0f} cp" if value is not None else "N/A — no evaluable moves"


def format_percentage(value):
    """Format a percentage while preserving the no-data state."""
    return f"{value:.1f}%" if value is not None else "N/A"


def format_percentage_points(value):
    """Format percentage-point loss while preserving the no-data state."""
    return f"{value:.1f} pp" if value is not None else "N/A — no moves played"


def white_evaluation(info):
    """Return a bounded graph value and the full Stockfish White-POV score."""
    score = info["score"].white()
    if score.is_mate():
        mate_in = score.mate()
        # Mate(0) and MateGiven both have a distance of zero. The signed
        # engine score still identifies the winning side unambiguously.
        white_wins = score.score(mate_score=10000) > 0
        return (
            8.0 if white_wins else -8.0,
            f"Mate in {abs(mate_in)} for {'White' if white_wins else 'Black'}",
        )
    value = score.score() / 100.0
    return max(-8.0, min(8.0, value)), f"{value:+.2f}"


def review_position_evaluation(results, played_plies):
    """Use the score of the actual displayed position, not the next move."""
    if not results or not 0 <= played_plies <= len(results):
        return None, None
    if played_plies == 0:
        return results[0].get("evaluation_before"), results[0].get("evaluation_before_text")
    item = results[played_plies - 1]
    return item.get("evaluation"), item.get("evaluation_text")


class EvaluationBar(QWidget):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedWidth(54)
        self.setMinimumHeight(300)
        self.white_at_bottom = True
        self.white_score = None
        self.score_text = "—"
        self.is_mate = False
        self.set_evaluation(None)

    def set_orientation(self, white_at_bottom=True):
        white_at_bottom = bool(white_at_bottom)
        if self.white_at_bottom != white_at_bottom:
            self.white_at_bottom = white_at_bottom
            self.update()

    def set_evaluation(self, score, evaluation_text=None):
        self.white_score = None if score is None else max(-8.0, min(8.0, float(score)))
        self.is_mate = False
        self.score_text = "—"
        if self.white_score is not None:
            mate = re.fullmatch(r"Mate in (\d+) for (White|Black)", evaluation_text or "")
            if mate:
                self.is_mate = True
                self.score_text = ("+" if mate[2] == "White" else "-") + "M" + mate[1]
            else:
                try:
                    value = float(evaluation_text) if evaluation_text is not None else float(score)
                except (ValueError, TypeError):
                    value = float(score)
                self.score_text = f"{value:+.2f}".replace("-0.00", "+0.00")
        self.setToolTip(
            (f"Stockfish: {evaluation_text or self.score_text} (White perspective). "
             "Positive favors White; negative favors Black."
             if self.white_score is not None else
             "No engine evaluation available for this position.")
        )
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = self.rect()
        width, height = rect.width(), rect.height()
        if self.white_score is None:
            painter.fillRect(rect, QColor("#454545"))
            text_y = (height - 24) // 2
            text_color = "#eeeeee"
        else:
            # The sign always uses White's POV. Only the geometry is flipped.
            # Keep the two color segments on the corresponding player's side.
            white_share = (1.0 if self.white_score > 0 else 0.0) if self.is_mate else (
                1.0 / (1.0 + math.exp(-self.white_score / 1.6))
            )
            white_height = round(height * white_share)
            black_height = height - white_height
            white_y = black_height if self.white_at_bottom else 0
            black_y = 0 if self.white_at_bottom else white_height
            painter.fillRect(0, black_y, width, black_height, QColor("#343434"))
            painter.fillRect(0, white_y, width, white_height, QColor("#eeeeee"))
            # Put the score at the winning player's end of the board.
            white_advantage = self.white_score >= 0
            winning_at_bottom = self.white_at_bottom == white_advantage
            text_y = max(0, height - 25) if winning_at_bottom else 1
            text_color = "#202020" if white_advantage else "#ffffff"
        painter.setPen(QPen(QColor("#111111"), 1))
        painter.drawRect(rect.adjusted(0, 0, -1, -1))
        font = QFont("Segoe UI", 9, QFont.Weight.Bold)
        painter.setFont(font)
        while painter.fontMetrics().horizontalAdvance(self.score_text) > width - 4 and font.pointSize() > 6:
            font.setPointSize(font.pointSize() - 1)
            painter.setFont(font)
        painter.setPen(QColor(text_color))
        painter.drawText(1, text_y, max(1, width - 2), 24,
                         Qt.AlignmentFlag.AlignCenter, self.score_text)


class EvaluationGraph(QWidget):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.values = []
        self.setMinimumHeight(150)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)

    def set_values(self, values):
        self.values = list(values)
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        r = self.rect().adjusted(30, 12, -12, -24)
        painter.fillRect(self.rect(), QColor(COLORS["panel"]))
        painter.setPen(QPen(QColor("#555555"), 1, Qt.PenStyle.DashLine))
        zero_y = r.top() + r.height() / 2
        painter.drawLine(r.left(), int(zero_y), r.right(), int(zero_y))
        painter.setPen(QColor(COLORS["muted"]))
        painter.drawText(4, int(zero_y) + 4, "0")
        if len(self.values) < 2:
            painter.drawText(r, Qt.AlignmentFlag.AlignCenter, "Run game analysis to see the evaluation graph")
            return
        points = []
        for i, value in enumerate(self.values):
            x = r.left() + (r.width() * i / max(1, len(self.values) - 1))
            clipped = max(-6.0, min(6.0, value))
            y = r.top() + (6.0 - clipped) / 12.0 * r.height()
            points.append(QPointF(x, y))
        painter.setPen(QPen(QColor(COLORS["green"]), 2.5))
        for a, b in zip(points, points[1:]):
            painter.drawLine(a, b)
        painter.setBrush(QBrush(QColor(COLORS["green"])))
        painter.setPen(Qt.PenStyle.NoPen)
        for point in points[::max(1, len(points)//30)]:
            painter.drawEllipse(point, 3, 3)


class GameFetchWorker(QThread):
    """Fetch Chess.com game data without blocking the application window."""
    completed = Signal(object)
    failed = Signal(str)

    def __init__(self, mode, value, username="", parent=None, limit=None, since_end_time=0, cache_path=None):
        super().__init__(parent)
        self.mode = mode
        self.value = value
        self.username = username
        self.limit = limit
        self.since_end_time = since_end_time
        self.cache_path = cache_path

    def run(self):
        try:
            if self.mode in ("recent", "coach_sync"):
                limit = self.limit if self.mode == "coach_sync" else (self.limit if self.limit is not None else 50)
                result = fetch_recent_games(
                    self.value, limit, since_end_time=self.since_end_time, cache_path=self.cache_path,
                    interrupted=self.isInterruptionRequested,
                    allow_cached_on_error=self.mode == "recent",
                )
            elif self.mode == "history":
                try:
                    result = sync_copied_history(
                        self.username, *self.value, cache_path=self.cache_path,
                        interrupted=self.isInterruptionRequested,
                    )
                finally:
                    self.value = None
            elif self.mode == "url":
                result = fetch_game(self.value, self.username, self.isInterruptionRequested, self.cache_path)
            else:
                raise ValueError("Unknown game-fetch operation.")
            if not self.isInterruptionRequested():
                self.completed.emit(result)
        except Exception as exc:
            if not self.isInterruptionRequested():
                self.failed.emit(str(exc))


def review_clock_times(game):
    """Move durations from consecutive same-side PGN clocks in a simple time control."""
    control = str(game.headers.get("TimeControl", ""))
    m = re.fullmatch(r"(\d+)(?:\+(\d+))?", control)
    if not m:
        return {}
    base, increment = int(m[1]), int(m[2] or 0)
    previous = {chess.WHITE: None, chess.BLACK: None}
    initial = game.board()
    if initial.fullmove_number == 1 and initial.turn == chess.WHITE and initial.fen() == chess.Board().fen():
        previous = {chess.WHITE: float(base), chess.BLACK: float(base)}
    times = {}
    for index, node in enumerate(game.mainline(), start=1):
        mover = node.parent.turn()
        try:
            clock = finite_number(node.clock())
        except (AttributeError, ValueError, TypeError):
            clock = None
        if clock is not None and clock >= 0 and previous[mover] is not None:
            elapsed = previous[mover] + increment - clock
            # Reject inconsistent annotations (clock goes up by more than increment).
            if elapsed >= -0.05:
                times[index] = max(0.0, elapsed)
        previous[mover] = clock if clock is not None and clock >= 0 else None
    return times


def review_rating(headers, metadata, side):
    row = metadata.get(side.lower()) if isinstance(metadata, dict) else None
    value = finite_number(row.get("rating")) if isinstance(row, dict) else None
    if value is None:
        value = finite_number(headers.get(side + "Elo"))
    return value if value is not None and 0 < value <= 4000 else None


def review_summary_rows(results, headers, metadata):
    """Three-column summary values, computed from real analysed moves."""
    w = review_side_metrics(results, "White")
    b = review_side_metrics(results, "Black")
    def pct(v):
        return format_percentage(v)
    wa, ba = w["accuracy"]["score"], b["accuracy"]["score"]
    result = {"1-0":1.0,"0-1":0.0,"1/2-1/2":.5}.get(headers.get("Result"))
    wr = rating_estimate(wa, ba, review_rating(headers,metadata,"Black"), result, min(w["moves"],b["moves"]))
    br = rating_estimate(ba, wa, review_rating(headers,metadata,"White"), None if result is None else 1-result, min(w["moves"],b["moves"]))
    rows = [
        ("Accuracy estimate", pct(wa), pct(ba)),
        ("Moves reviewed", str(w["moves"]), str(b["moves"])),
        ("Game rating (experimental)", str(wr) if wr is not None else "—", str(br) if br is not None else "—"),
    ]
    for label in CLASSIFICATION_ICON_STYLES:
        rows.append((label, str(w["counts"][label]), str(b["counts"][label])))
    unknown = [sum(n for label,n in v["counts"].items() if label not in CLASSIFICATION_ICON_STYLES) for v in (w,b)]
    if any(unknown):
        rows.append(("Unclassified", *map(str, unknown)))
    for phase in ("Opening","Middlegame","Endgame"):
        rows.append((phase + " accuracy", *(f"{pct(v['phases'][phase]['score'])} ({v['phases'][phase]['count']} moves)" if v["phases"][phase]["count"] else "—" for v in (w,b))))
    for label,key in (("Tactics accuracy","tactics"),("Strategy accuracy (proxy)","strategy")):
        rows.append((label, *(f"{pct(v[key]['score'])} ({v[key]['count']} moves)" if v[key]["count"] else "—" for v in (w,b))))
    rows.append(("Average move time", *(f"{v['average_seconds']:.1f} s ({v['time_count']} clocks)" if v["time_count"] else "—" for v in (w,b))))
    return rows


class AnalysisWorker(EngineWorkerMixin, QThread):
    progress = Signal(int, int, str)
    completed = Signal(list)
    failed = Signal(str)

    def __init__(self, pgn_text, parent=None, *, background=False):
        super().__init__(parent)
        self.pgn_text = pgn_text
        self.background = background

    def run(self):
        engine = None
        engine_session = None
        try:
            game = chess.pgn.read_game(io.StringIO(self.pgn_text))
            if game is None:
                raise ValueError("The PGN could not be read.")
            moves = list(game.mainline_moves())
            if not moves:
                raise ValueError("The PGN contains no moves.")

            engine_session = self.bind_session(StockfishSession())
            engine = engine_session.start(show_wdl=True)
            # Use full engine strength even if the installation has a lower
            # playing-skill default. Only set options supported by this engine.
            options = getattr(engine, "options", {})
            settings = {}
            if "Skill Level" in options:
                settings["Skill Level"] = 20
            if "UCI_LimitStrength" in options:
                settings["UCI_LimitStrength"] = False
            if "Hash" in options:
                opt = options["Hash"]
                settings["Hash"] = max(opt.min or 1, min(128, opt.max or 128))
            if settings:
                engine.configure(settings)
            board = game.board()
            results = []
            total = len(moves)
            try:
                clock_times = review_clock_times(game)
            except (AttributeError, ValueError, TypeError, KeyError, OverflowError):
                clock_times = {}
            book_path = FilePath(__file__).parent / "engine" / "opening_book.bin"
            previous_opponent_loss = None

            for index, move in enumerate(moves, start=1):
                if self.isInterruptionRequested():
                    return

                mover = board.turn
                player = "White" if mover == chess.WHITE else "Black"
                move_number = board.fullmove_number
                played_san = board.san(move)

                pair = review_root_pair(
                    engine, board, move, self.background, self.isInterruptionRequested
                )
                if pair is None or self.isInterruptionRequested():
                    return
                before, played_info, alternative = pair
                # Keep the same validated principal-variation prefix in both
                # SAN and UCI form. Full Line Training can use up to 12 plies
                # (six moves for the puzzle side and up to six replies).
                best_line_board = board.copy()
                best_line_moves = []
                best_line_san = []
                for pv_move in before.get("pv", [])[:MAX_TRAINING_LINE_PLIES]:
                    if pv_move not in best_line_board.legal_moves:
                        break
                    best_line_moves.append(pv_move)
                    best_line_san.append(best_line_board.san(pv_move))
                    best_line_board.push(pv_move)
                if not best_line_moves:
                    raise RuntimeError(f"Stockfish returned no legal continuation at ply {index}.")
                best_move = best_line_moves[0]
                best_san = best_line_san[0]
                best_line_text = " ".join(best_line_san)
                best_move_from = chess.square_name(best_move.from_square)
                best_move_to = chess.square_name(best_move.to_square)
                before_expected = expected_score(before, mover)
                played_is_best = move == best_move
                book_move = is_polyglot_book_move(board, move, book_path)

                # A forced/only-good move is one where the best line is sound
                # but the second engine choice drops the side's expected score
                # by at least 0.10. This is a heuristic, not Chess.com's private test.
                only_good_move = (
                    played_is_best and alternative is not None
                    and before_expected - expected_score(alternative, mover) >= 0.10
                )

                played_expected = expected_score(played_info, mover)
                if played_is_best:
                    played_expected = before_expected
                expected_points_lost = max(0.0, min(1.0, before_expected - played_expected))
                cpl = move_centipawn_loss(before, played_info, mover, played_is_best)
                phase = phase_for_board(board)
                tactical_opportunity = bool(board.is_capture(best_move) or board.gives_check(best_move) or only_good_move)
                board.push(move)
                after = review_after_info(played_info, board, mover)

                lost_material = material_lost_in_best_reply(board, after.get("pv", []), mover)
                mover_score_after = after["score"].pov(mover)
                allowed_mate = mover_score_after.is_mate() and (mover_score_after.mate() or 0) < 0

                # A sacrifice is only considered brilliant when it is objectively
                # sound (best/nearly best), leaves no bad position, and the player
                # was not already completely winning before it.
                brilliant = (
                    lost_material
                    and (played_is_best or expected_points_lost < 0.02)
                    and played_expected >= 0.50
                    and before_expected <= 0.85
                )
                great = (
                    not brilliant
                    and is_critical_swing(
                        before_expected, played_expected, expected_points_lost,
                        played_is_best, only_good_move
                    )
                )
                missed_win = (
                    not brilliant and not great
                    and is_missed_win(previous_opponent_loss, before_expected, played_expected)
                )
                tricky = (
                    not brilliant and not great and not missed_win
                    and expected_points_lost < 0.10
                    and creates_fork_threat(board, mover)
                )

                # Save actual post-move and pre-move scores for board navigation.
                evaluation_graph, evaluation_text = white_evaluation(after)
                evaluation_before, evaluation_before_text = white_evaluation(before)

                label, explanation = classify_move(
                    expected_points_lost, played_is_best, before_expected, played_expected,
                    lost_material, allowed_mate, missed_win, brilliant, great, book_move, tricky
                )
                results.append({
                    "ply": index,
                    "move_number": move_number,
                    "player": player,
                    "played_move": played_san,
                    "best_move": best_san,
                    "best_line": best_line_text,
                    "best_move_uci": best_move.uci(),
                    "best_line_uci": [m.uci() for m in best_line_moves],
                    "best_line_plies": len(best_line_moves),
                    "played_move_uci": move.uci(),
                    "best_from": best_move_from,
                    "best_to": best_move_to,
                    "evaluation": evaluation_graph,
                    "evaluation_before": evaluation_before,
                    "evaluation_before_text": evaluation_before_text,
                    "evaluation_text": evaluation_text,
                    "expected_points_before": before_expected,
                    "expected_points_after": played_expected,
                    "expected_points_lost": expected_points_lost,
                    "centipawn_loss": cpl,
                    "analysis_quality_version": ANALYSIS_QUALITY_VERSION,
                    "best_score_cp": engine_score_cp(before, mover),
                    "played_score_cp": engine_score_cp(played_info, mover),
                    "phase": phase,
                    "tactical_opportunity": tactical_opportunity or missed_win,
                    "move_seconds": clock_times.get(index),
                    "best_search_depth": before.get("depth"),
                    "played_search_depth": played_info.get("depth"),
                    "played_is_best": played_is_best,
                    "lost_material": lost_material,
                    "allowed_mate": allowed_mate,
                    "book_move": book_move,
                    "brilliant_candidate": brilliant,
                    "great_candidate": great,
                    "missed_win": missed_win,
                    "tricky_candidate": tricky,
                    "classification": label,
                    "explanation": explanation
                })
                previous_opponent_loss = expected_points_lost
                self.progress.emit(index, total, f"Reviewing move {index} of {total}")

            if not self.isInterruptionRequested():
                self.completed.emit(results)
        except Exception as exc:
            if not self.isInterruptionRequested():
                self.failed.emit(str(exc))
        finally:
            if engine_session is not None:
                engine_session.close()


class ExplainWorker(EngineWorkerMixin, QThread):
    """Build an illustrative continuation for the selected best move."""
    completed = Signal(list, str)
    failed = Signal(str)

    def __init__(self, fen, first_move_uci, explainer_color, opponent_score_retention, response_mode="automatic", parent=None):
        super().__init__(parent)
        self.fen = fen
        self.first_move_uci = first_move_uci
        self.explainer_color = explainer_color
        self.opponent_score_retention = (
            None if opponent_score_retention is None
            else max(0.0, min(100.0, float(opponent_score_retention)))
        )
        self.response_mode = response_mode

    def run(self):
        engine = None
        engine_session = None
        try:
            board = chess.Board(self.fen)
            first_move = chess.Move.from_uci(self.first_move_uci)
            if first_move not in board.legal_moves:
                raise ValueError("The suggested move is no longer legal in this position.")

            start_material = material_balance(board, self.explainer_color)
            sequence = []
            first_san = board.san(first_move)
            board.push(first_move)
            sequence.append({"uci": first_move.uci(), "san": first_san, "side": "you",
                             "fen": board.fen()})

            if self.response_mode == "manual":
                # The review already supplied this move. Only later replies need a search.
                if not self.isInterruptionRequested():
                    self.completed.emit(sequence, "Manual response mode: choose the opponent replies yourself.")
                return

            engine_session = self.bind_session(StockfishSession())
            engine = engine_session.start()
            # Use score retention only as a rough response-strength proxy.
            # It is not a player rating and is not calibrated to engine Elo.
            # If the opponent made no moves, use a neutral Stockfish skill.
            if self.opponent_score_retention is None:
                opponent_skill = 10
            else:
                opponent_skill = int(round(self.opponent_score_retention * 20 / 100))
                opponent_skill = max(0, min(20, opponent_skill))
            max_plies = 24
            purpose = "The continuation reached its demonstration limit."

            for _ in range(max_plies - 1):
                if self.isInterruptionRequested():
                    return
                if board.is_game_over(claim_draw=True):
                    purpose = ("Checkmate." if board.is_checkmate()
                               else "The position ended: " + board.result(claim_draw=True))
                    break

                moving_color = board.turn
                if moving_color != self.explainer_color:
                    engine.configure({"Skill Level": opponent_skill})
                else:
                    engine.configure({"Skill Level": 20})

                info = engine.analyse(board, chess.engine.Limit(depth=11))
                pv = info.get("pv") or []
                move = next((m for m in pv if m in board.legal_moves), None)
                if move is None:
                    break
                san = board.san(move)
                who = "opponent" if moving_color != self.explainer_color else "you"
                board.push(move)
                sequence.append({"uci": move.uci(), "san": san, "side": who, "fen": board.fen()})

                material_gain = material_balance(board, self.explainer_color) - start_material
                if material_gain >= 1.5:
                    purpose = f"The continuation demonstrates a material gain of about {material_gain:.1f} points."
                    break
                if board.is_checkmate():
                    purpose = "The continuation demonstrates checkmate."
                    break

            if not self.isInterruptionRequested():
                self.completed.emit(sequence, purpose)
        except Exception as exc:
            if not self.isInterruptionRequested():
                self.failed.emit(str(exc))
        finally:
            if engine_session is not None:
                engine_session.close()


class ManualReplyWorker(EngineWorkerMixin, QThread):
    """Search a private copy with its move stack intact. Consume on finished."""
    def __init__(self, board, context, parent):
        super().__init__(parent)
        self.board = board.copy(stack=True)
        self.context = context
        self.move = None
        self.error = None

    def run(self):
        session = None
        try:
            session = self.bind_session(StockfishSession())
            engine = session.start(skill_level=20)
            if not self.isInterruptionRequested():
                info = engine.analyse(self.board, chess.engine.Limit(depth=11))
                self.move = (info.get("pv") or [None])[0]
        except Exception as exc:
            self.error = str(exc) or type(exc).__name__
        finally:
            if session is not None:
                session.close()


class BestMoveArrowOverlay(QWidget):
    """Transparent overlay drawing a Stockfish arrow anchored to real squares."""
    def __init__(self, parent=None, cell_size=SQUARE_SIZE, x_offset=54, y_offset=54):
        super().__init__(parent)
        self.from_square = None
        self.to_square = None
        self.white_at_bottom = True
        self.cell_size = cell_size
        self.x_offset = x_offset
        self.y_offset = y_offset
        self.square_widgets = []
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def set_orientation(self, white_at_bottom=True):
        self.white_at_bottom = bool(white_at_bottom)
        self.update()

    def set_square_widgets(self, square_widgets):
        """Keep the actual board-square widgets for DPI-safe coordinate lookup."""
        self.square_widgets = [list(row) for row in square_widgets]
        self.update()

    def set_move(self, from_square=None, to_square=None):
        self.from_square = from_square
        self.to_square = to_square
        self.update()

    def paintEvent(self, event):
        if self.from_square is None or self.to_square is None:
            return

        # All square widgets and this overlay are children of board_shell.
        # QWidget.geometry() therefore gives their centres in the same parent
        # coordinate system as this overlay; no guessed offsets are required.
        def square_center(square_name):
            target = chess.parse_square(square_name)
            for row, widget_row in enumerate(self.square_widgets):
                for col, square_widget in enumerate(widget_row):
                    mapped = (
                        chess.square(col, 7 - row)
                        if self.white_at_bottom
                        else chess.square(7 - col, row)
                    )
                    if mapped == target:
                        geometry = square_widget.geometry()
                        return QPointF(
                            geometry.x() + geometry.width() / 2.0,
                            geometry.y() + geometry.height() / 2.0,
                        )
            return None

        start = square_center(self.from_square)
        end = square_center(self.to_square)
        if start is None or end is None:
            return

        dx = end.x() - start.x()
        dy = end.y() - start.y()
        distance = math.hypot(dx, dy)
        if distance < 1:
            return

        from PySide6.QtGui import QPainterPath, QPolygonF

        from_sq = chess.parse_square(self.from_square)
        to_sq = chess.parse_square(self.to_square)
        file_delta = chess.square_file(to_sq) - chess.square_file(from_sq)
        rank_delta = chess.square_rank(to_sq) - chess.square_rank(from_sq)
        is_knight = abs(file_delta) == 1 and abs(rank_delta) == 2 or (
            abs(file_delta) == 2 and abs(rank_delta) == 1
        )

        # The triangle tip sits just inside the destination square. For knight
        # moves, the final leg follows the L-shaped route (horizontal for a
        # 1-file/2-rank move, vertical for a 2-file/1-rank move).
        tip_inset = 12.0
        head_length = 32.0
        head_width = 29.0
        if is_knight and abs(file_delta) == 1:
            final_ux = 1.0 if dx > 0 else -1.0
            final_uy = 0.0
            tip = QPointF(end.x() - final_ux * tip_inset, end.y())
            elbow = QPointF(start.x(), tip.y())
        elif is_knight:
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

        # Stop the shaft at the triangle's BASE. The filled triangle is the
        # arrow's actual endpoint; this prevents a rounded line cap extending
        # through or beyond the arrowhead and making the tip look detached.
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

        # Soft glow and narrow cyan core, both ending exactly at the triangle base.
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

        # Filled arrowhead: apex is the destination-facing tip; its base is
        # shared with the shaft endpoint, so there is no gap or overshoot.
        perp_x = -final_uy
        perp_y = final_ux
        triangle = QPolygonF([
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
        painter.drawPolygon(triangle)
        painter.end()


def render_chess_piece(piece, cache):
    """Render the same high-contrast SVG pieces in every Phoenix training window."""
    key = piece.symbol()
    if key not in cache:
        renderer = QSvgRenderer(QByteArray(chess.svg.piece(piece, size=PIECE_SIZE).encode("utf-8")))
        pixmap = QPixmap(PIECE_SIZE, PIECE_SIZE)
        pixmap.fill(Qt.GlobalColor.transparent)
        painter = QPainter(pixmap)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        renderer.render(painter)
        painter.end()
        cache[key] = pixmap
    return cache[key]


class TacticalArrowOverlay(QWidget):
    """Single-colour Chess.com-style arrows and square marks for Tactical Exploration."""

    ARROW_COLOR = QColor(226, 48, 48, 225)
    SQUARE_COLOR = QColor(226, 48, 48, 92)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.square_widgets = []
        self.arrows = []       # (from_square_name, to_square_name, piece_type_or_none)
        self.square_marks = [] # square names highlighted by right-click-without-drag
        self.white_at_bottom = True
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def set_square_widgets(self, square_widgets):
        self.square_widgets = [list(row) for row in square_widgets]
        self.update()

    def set_orientation(self, white_at_bottom=True):
        self.white_at_bottom = bool(white_at_bottom)
        self.update()

    def set_annotations(self, arrows=None, square_marks=None):
        self.arrows = list(arrows or [])
        self.square_marks = list(square_marks or [])
        self.update()

    def set_arrows(self, arrows):
        """Compatibility helper; callers that only update arrows keep square marks."""
        self.arrows = list(arrows or [])
        self.update()

    def _square_widget(self, square_name):
        for row in self.square_widgets:
            for square_widget in row:
                if getattr(square_widget, "square_name", None) == square_name:
                    return square_widget
        return None

    def _square_center(self, square_name):
        widget = self._square_widget(square_name)
        if widget is None:
            return None
        geometry = widget.geometry()
        return QPointF(
            geometry.x() + geometry.width() / 2.0,
            geometry.y() + geometry.height() / 2.0,
        )

    def paintEvent(self, event):
        if not self.arrows and not self.square_marks:
            return

        from PySide6.QtGui import QPolygonF

        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setClipRect(self.rect())

        # Chess.com-style right-click square marks are translucent red fills.
        for square_name in self.square_marks:
            widget = self._square_widget(square_name)
            if widget is None:
                continue
            geometry = widget.geometry().adjusted(4, 4, -4, -4)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(self.SQUARE_COLOR)
            painter.drawRoundedRect(geometry, 8, 8)

        # Every annotation arrow uses the same red. Knight-shaped displacements
        # use a single L-shaped path with ONE arrowhead at the destination.
        for from_name, to_name, piece_type in self.arrows:
            start = self._square_center(from_name)
            end = self._square_center(to_name)
            if start is None or end is None:
                continue

            dx = end.x() - start.x()
            dy = end.y() - start.y()
            if math.hypot(dx, dy) < 1:
                continue

            from_sq = chess.parse_square(from_name)
            to_sq = chess.parse_square(to_name)
            file_delta = abs(chess.square_file(to_sq) - chess.square_file(from_sq))
            rank_delta = abs(chess.square_rank(to_sq) - chess.square_rank(from_sq))
            knight_displacement = (file_delta, rank_delta) in {(1, 2), (2, 1)}
            # If the source is a known piece, only a Knight gets an L route.
            # An empty source square is also allowed for chained annotations;
            # a 1x2/2x1 square displacement still gets the familiar L shape.
            use_knight_route = knight_displacement and (
                piece_type == chess.KNIGHT or piece_type is None
            )

            elbow = None
            if use_knight_route:
                if file_delta == 1 and rank_delta == 2:
                    # Travel vertically first, then horizontally to the target.
                    elbow = QPointF(start.x(), end.y())
                    final_dx, final_dy = dx, 0.0
                else:
                    # Travel horizontally first, then vertically to the target.
                    elbow = QPointF(end.x(), start.y())
                    final_dx, final_dy = 0.0, dy
            else:
                final_dx, final_dy = dx, dy

            final_length = math.hypot(final_dx, final_dy)
            if final_length < 1:
                continue
            ux, uy = final_dx / final_length, final_dy / final_length

            # Keep the tip just inside the destination square. The shaft stops
            # exactly at the head base, preventing a second-looking arrowhead
            # or a detached triangular tip on short Knight legs.
            tip_inset = 10.0
            head_length = min(22.0, max(12.0, final_length * 0.34))
            head_width = min(20.0, max(14.0, final_length * 0.30))
            tip = QPointF(end.x() - ux * tip_inset, end.y() - uy * tip_inset)
            head_base = QPointF(
                tip.x() - ux * head_length,
                tip.y() - uy * head_length,
            )

            shaft = QPainterPath(start)
            if elbow is not None:
                shaft.lineTo(elbow)
            shaft.lineTo(head_base)

            glow = QColor(self.ARROW_COLOR)
            glow.setAlpha(72)
            painter.setPen(QPen(
                glow, 14, Qt.PenStyle.SolidLine,
                Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin,
            ))
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.drawPath(shaft)

            core = QColor(self.ARROW_COLOR)
            core.setAlpha(230)
            painter.setPen(QPen(
                core, 6, Qt.PenStyle.SolidLine,
                Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin,
            ))
            painter.drawPath(shaft)

            perp_x, perp_y = -uy, ux
            triangle = QPolygonF([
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
            painter.setBrush(core)
            painter.drawPolygon(triangle)

        painter.end()


class ManualBoardAnnotations(QObject):
    """Independent red markup on an interactive board. Never plays chess moves."""

    def __init__(self, panel, squares):
        super().__init__(panel)
        self.panel = panel
        self.squares = [list(row) for row in squares]
        # Keep a chess position snapshot, not a callback closing over the
        # dialog. Qt can deliver events while Python is destroying the owner.
        self.board = None
        self.disposed = False
        self.overlay = TacticalArrowOverlay(panel)
        self.overlay.set_square_widgets(self.squares)
        self.arrows = []
        self.marks = []
        self.start = None
        self.position_key = None
        panel.installEventFilter(self)
        for row in self.squares:
            for square in row:
                square.installEventFilter(self)
        self.overlay.hide()

    def dispose(self, *_):
        """Detach before the dialog's widgets or Python owner are destroyed."""
        if self.disposed:
            return
        self.disposed = True
        self.board = None
        self.start = None
        self.arrows.clear()
        self.marks.clear()
        for widget in [self.panel] + [square for row in self.squares for square in row]:
            if isValid(widget):
                widget.removeEventFilter(self)
        if isValid(self.overlay):
            self.overlay.hide()

    def clear(self):
        if self.disposed:
            return
        self.arrows.clear()
        self.marks.clear()
        self.start = None
        self._paint()

    def sync_position(self, board, enabled=True):
        if self.disposed or not isValid(self.panel) or not isValid(self.overlay):
            return
        key = (
            board.fen(),
            tuple(square.square_name for row in self.squares for square in row),
        ) if board is not None and enabled else None
        if key != self.position_key:
            self.position_key = key
            self.board = board.copy(stack=False) if key is not None else None
            self.clear()
        self.overlay.setGeometry(self.panel.rect())
        self.overlay.update()
        if self.arrows or self.marks:
            self.overlay.raise_()

    def _target(self, global_point):
        for row in self.squares:
            for square in row:
                if isValid(square) and square.rect().contains(square.mapFromGlobal(global_point)):
                    return square.square_name
        return None

    def _arrow(self, source, target):
        piece = self.board.piece_at(chess.parse_square(source)) if self.board is not None else None
        return (source, target, piece.piece_type if piece is not None else None)

    def _paint(self, preview=None):
        if self.disposed or not isValid(self.panel) or not isValid(self.overlay):
            return
        arrows = list(self.arrows)
        if preview is not None and not any(a[:2] == preview[:2] for a in arrows):
            arrows.append(preview)
        self.overlay.setGeometry(self.panel.rect())
        self.overlay.set_annotations(arrows, self.marks)
        if arrows or self.marks:
            self.overlay.show()
            self.overlay.raise_()
        else:
            self.overlay.hide()

    def eventFilter(self, watched, event):
        # Ignore lifecycle, child-removal, paint and other unrelated events
        # before accessing any board or widget state.
        kind = event.type()
        if kind not in (QEvent.Type.Resize, QEvent.Type.Hide,
                        QEvent.Type.UngrabMouse, QEvent.Type.MouseButtonPress,
                        QEvent.Type.MouseMove, QEvent.Type.MouseButtonRelease):
            return False
        panel = getattr(self, "panel", None)
        overlay = getattr(self, "overlay", None)
        if (getattr(self, "disposed", True) or panel is None or overlay is None
                or not isValid(panel) or not isValid(overlay)):
            return False
        if watched is panel:
            if kind == QEvent.Type.Resize:
                self.overlay.setGeometry(self.panel.rect())
                self.overlay.update()
            elif kind == QEvent.Type.Hide:
                self.start = None
                self._paint()
            return False
        if kind in (QEvent.Type.Resize, QEvent.Type.Hide):
            return False
        if kind == QEvent.Type.UngrabMouse:
            if self.start is not None:
                self.start = None
                self._paint()
            return False
        if self.board is None or not isValid(watched) or not self.panel.isVisible():
            return False
        if kind == QEvent.Type.MouseButtonPress:
            if event.button() == Qt.MouseButton.RightButton:
                self.start = watched.square_name
                event.accept()
                return True
            if event.button() == Qt.MouseButton.LeftButton:
                # Do not consume the left click: normal piece selection and
                # dragging must still work even if annotations were present.
                self.clear()
        elif kind == QEvent.Type.MouseMove and self.start is not None:
            if event.buttons() & Qt.MouseButton.RightButton:
                target = self._target(event.globalPosition().toPoint())
                self._paint(self._arrow(self.start, target) if target and target != self.start else None)
                event.accept()
                return True
        elif kind == QEvent.Type.MouseButtonRelease and event.button() == Qt.MouseButton.RightButton:
            if self.start is not None:
                source = self.start
                self.start = None
                target = self._target(event.globalPosition().toPoint())
                if target == source:
                    if target in self.marks:
                        self.marks.remove(target)
                    else:
                        self.marks.append(target)
                elif target is not None:
                    existing = next((a for a in self.arrows if a[:2] == (source, target)), None)
                    if existing is not None:
                        self.arrows.remove(existing)
                    else:
                        self.arrows.append(self._arrow(source, target))
                self._paint()
            event.accept()
            return True
        return False


class AnnotatedPositionLabDialog(PositionLabDialog):
    """Add manual annotations without modifying the Position Lab engine or files."""

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.manual_annotations = ManualBoardAnnotations(self.board_shell, self.squares)
        self.manual_annotations.sync_position(self.board)
        self.finished.connect(self.manual_annotations.dispose)

    def _render_board(self):
        super()._render_board()
        present_effects(self, self.board_shell, self.squares, self._piece_pixmap,
                        self.board, self.white_at_bottom, max_steps=10)
        annotations = getattr(self, "manual_annotations", None)
        if annotations is not None:
            annotations.sync_position(self.board)


class MoveClassificationOverlay(QWidget):
    """Draw the move-rating badge using the destination square's real geometry."""
    def __init__(self, parent=None, cell_size=SQUARE_SIZE + 2, x_offset=59, y_offset=59):
        super().__init__(parent)
        self.classification = None
        self.square_name = None
        self.white_at_bottom = True
        # Retain the legacy parameters for compatibility with existing setup,
        # but never use guessed offsets for badge placement.
        self.cell_size = cell_size
        self.x_offset = x_offset
        self.y_offset = y_offset
        self.square_widgets = []
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def set_orientation(self, white_at_bottom=True):
        self.white_at_bottom = bool(white_at_bottom)
        self.update()

    def set_square_widgets(self, square_widgets):
        """Use the exact displayed square widgets, including after orientation changes."""
        self.square_widgets = [list(row) for row in square_widgets]
        self.update()

    def set_badge(self, classification=None, square_name=None):
        self.classification = classification if classification in CLASSIFICATION_ICON_STYLES else None
        self.square_name = square_name if self.classification and square_name else None
        self.update()

    def _destination_square(self):
        if not self.square_name:
            return None
        for row in self.square_widgets:
            for square_widget in row:
                if getattr(square_widget, "square_name", None) == self.square_name:
                    return square_widget
        return None

    def paintEvent(self, event):
        if not self.classification or not self.square_name:
            return
        square_widget = self._destination_square()
        if square_widget is None:
            return

        # The overlay and square widgets are siblings under board_shell, so
        # QWidget.geometry() is already expressed in the overlay's coordinate
        # system. It remains accurate after restore/maximize and layout changes.
        square_geometry = square_widget.geometry()
        cell_size = min(square_geometry.width(), square_geometry.height())
        if cell_size <= 0:
            return
        badge_size = max(14, min(28, int(round(cell_size * 0.36))))
        margin = max(1, int(round(cell_size * 0.03)))
        badge_rect = QRectF(
            square_geometry.x() + square_geometry.width() - margin - badge_size,
            square_geometry.y() + margin,
            badge_size,
            badge_size,
        )
        painter = QPainter(self)
        paint_classification_icon(painter, badge_rect, self.classification)
        painter.end()


class BoardSquare(QLabel):
    """Board square supporting legal moves and right-drag tactical annotations."""
    def __init__(self, square_name, drop_callback, click_callback=None,
                 annotation_callback=None, annotation_active_callback=None,
                 annotation_clear_callback=None, parent=None):
        super().__init__(parent)
        self.square_name = square_name
        self.drop_callback = drop_callback
        self.click_callback = click_callback
        self.annotation_callback = annotation_callback
        self.annotation_active_callback = annotation_active_callback
        self.annotation_clear_callback = annotation_clear_callback
        self.drag_start = None
        self.drag_started = False
        self.annotation_drag_start = None
        self.annotation_drag_started = False
        self.setAcceptDrops(True)
        self.setAlignment(Qt.AlignmentFlag.AlignCenter)

    def mousePressEvent(self, event):
        if (event.button() == Qt.MouseButton.RightButton
                and self.annotation_callback is not None
                and self.annotation_active_callback is not None
                and self.annotation_active_callback()):
            self.annotation_drag_start = self.square_name
            self.annotation_drag_started = False
            event.accept()
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self.drag_start = event.position().toPoint()
            self.drag_started = False
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if (event.buttons() & Qt.MouseButton.RightButton
                and self.annotation_drag_start is not None):
            self.annotation_drag_started = True
            event.accept()
            return
        if (event.buttons() & Qt.MouseButton.LeftButton and self.drag_start is not None
                and not self.drag_started
                and (event.position().toPoint() - self.drag_start).manhattanLength() >= 8):
            self.drag_started = True
            drag = QDrag(self)
            mime = QMimeData()
            mime.setText(self.square_name)
            drag.setMimeData(mime)
            drag.exec(Qt.DropAction.MoveAction)
            return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if (event.button() == Qt.MouseButton.RightButton
                and self.annotation_drag_start is not None):
            start_square = self.annotation_drag_start
            end_point = event.globalPosition().toPoint()
            if self.annotation_callback is not None:
                # A right-click without a drag marks this square; a right-drag
                # draws an arrow to the square under the release point.
                self.annotation_callback(start_square, end_point)
            self.annotation_drag_start = None
            self.annotation_drag_started = False
            event.accept()
            return
        if (event.button() == Qt.MouseButton.LeftButton and self.drag_start is not None
                and not self.drag_started):
            if (self.annotation_active_callback is not None
                    and self.annotation_active_callback()
                    and self.annotation_clear_callback is not None):
                # Match Chess.com: left-click anywhere on the board clears all
                # arrows and square marks. No eraser mode/tool is required.
                self.annotation_clear_callback()
                event.accept()
                self.drag_start = None
                self.drag_started = False
                return
            if self.click_callback is not None:
                self.click_callback(self.square_name)
        self.drag_start = None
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


class TrainingSquare(QLabel):
    """Clickable board square used by Phoenix Training Mode."""
    def __init__(self, square_name, click_callback, parent=None):
        super().__init__(parent)
        self.square_name = square_name
        self.click_callback = click_callback
        self.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.setFixedSize(66, 66)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.click_callback(self.square_name)
        super().mousePressEvent(event)


class TrainingDialog(QDialog):
    """Interactive tactics practice built from the reviewed game's mistakes."""
    PIECE_GLYPHS = {
        "K": "♔", "Q": "♕", "R": "♖", "B": "♗", "N": "♘", "P": "♙",
        "k": "♚", "q": "♛", "r": "♜", "b": "♝", "n": "♞", "p": "♟︎",
    }
    PUZZLE_COLORS = {
        "Inaccuracy": "#e5b45b",
        "Mistake": "#e58b45",
        "Blunder": "#e05252",
        "Miss": "#e05252",
    }

    def __init__(self, puzzles, user_color, parent=None, training_mode="guided"):
        super().__init__(parent)
        self.setWindowTitle("Phoenix Training Mode")
        self.setMinimumSize(860, 690)
        self.resize(980, 760)
        self.puzzles = list(puzzles)
        self.user_color = user_color
        self.training_mode = training_mode if training_mode in {"guided", "full_line"} else "guided"
        self.full_line_player_color = None
        self.full_line_states = []
        self.full_line_cursor = 0
        self.full_line_highlight_move = None
        # When Reveal plays both sides' moves, retain the user's revealed move
        # separately so it remains visible after Phoenix's reply is played.
        self.full_line_revealed_move = None
        self.current_index = 0
        self.board = None
        self.selected_square = None
        self.legal_targets = set()
        self.attempts = 0
        self.total_attempts = 0
        self.solved_count = 0
        self.solved_current = False
        self.revealed_current = False
        self.hint_active = False
        self.solution_active = False
        self.solution_moves = []
        self.solution_san = []
        self.solution_step = 0
        self.solution_current_move = None
        self.square_widgets = {}
        self.piece_cache = {}
        self.training_arrow_overlay = None
        self.manual_annotations = None
        self.file_labels_top = []
        self.file_labels_bottom = []
        self.rank_labels_left = []
        self.rank_labels_right = []
        self._build_ui()
        self._load_puzzle(0)

    def _build_ui(self):
        root = QVBoxLayout(self)
        root.setContentsMargins(18, 16, 18, 16)
        root.setSpacing(12)

        heading = QLabel("♟  PHOENIX TRAINING MODE")
        heading.setStyleSheet("font-size:22px;font-weight:700;color:#f1f1f1;")
        root.addWidget(heading)

        self.progress_label = QLabel("")
        self.progress_label.setStyleSheet("font-size:13px;color:#b7b7b7;")
        root.addWidget(self.progress_label)

        content = QHBoxLayout()
        content.setSpacing(18)
        root.addLayout(content, 1)

        board_panel = QFrame()
        board_panel.setStyleSheet("QFrame{background:#292929;border:1px solid #414141;border-radius:8px;}")
        board_panel_layout = QVBoxLayout(board_panel)
        board_panel_layout.setContentsMargins(12, 12, 12, 12)
        board_panel_layout.setSpacing(4)
        self.board_grid = QGridLayout()
        self.board_grid.setSpacing(0)
        self.board_grid.setContentsMargins(0, 0, 0, 0)
        board_panel_layout.addLayout(self.board_grid)
        content.addWidget(board_panel, 0, Qt.AlignmentFlag.AlignTop)

        side_panel = QFrame()
        side_panel.setStyleSheet("QFrame{background:#292929;border:1px solid #414141;border-radius:8px;}")
        side_layout = QVBoxLayout(side_panel)
        side_layout.setContentsMargins(16, 16, 16, 16)
        side_layout.setSpacing(10)
        content.addWidget(side_panel, 1)

        self.category_label = QLabel("PUZZLE")
        self.category_label.setStyleSheet("font-size:12px;font-weight:700;letter-spacing:1px;color:#81b64c;")
        side_layout.addWidget(self.category_label)

        self.instruction_label = QLabel("Find the strongest move for the side to move.")
        self.instruction_label.setWordWrap(True)
        self.instruction_label.setStyleSheet("font-size:17px;font-weight:600;color:#f1f1f1;")
        side_layout.addWidget(self.instruction_label)

        self.game_context_label = QLabel("")
        self.game_context_label.setWordWrap(True)
        self.game_context_label.setStyleSheet("color:#b7b7b7;")
        side_layout.addWidget(self.game_context_label)

        self.feedback_label = QLabel("Select a piece, then select its destination square.")
        self.feedback_label.setWordWrap(True)
        self.feedback_label.setMinimumHeight(90)
        self.feedback_label.setStyleSheet("background:#202020;border:1px solid #414141;border-radius:6px;padding:12px;color:#f1f1f1;")
        side_layout.addWidget(self.feedback_label)

        self.solution_label = QLabel("")
        self.solution_label.setWordWrap(True)
        self.solution_label.setStyleSheet("color:#c8e6a3;padding:6px;")
        side_layout.addWidget(self.solution_label)

        self.solution_controls = QWidget()
        solution_nav = QHBoxLayout(self.solution_controls)
        solution_nav.setContentsMargins(0, 0, 0, 0)
        self.solution_prev_button = QPushButton("◀ Previous")
        self.solution_next_button = QPushButton("Next ▶")
        self.solution_prev_button.clicked.connect(self._previous_solution_step)
        self.solution_next_button.clicked.connect(self._next_solution_step)
        self.solution_prev_button.setToolTip("Go back exactly one chess move (one ply) in the line you have reached.")
        self.solution_next_button.setToolTip("Go forward exactly one already-reached chess move (one ply). This never plays an unplayed move.")
        solution_nav.addWidget(self.solution_prev_button)
        solution_nav.addWidget(self.solution_next_button)
        self.solution_controls.hide()
        side_layout.addWidget(self.solution_controls)
        side_layout.addStretch(1)

        self.hint_button = QPushButton("Hint")
        self.hint_button.clicked.connect(self._show_hint)
        side_layout.addWidget(self.hint_button)
        self.reveal_button = QPushButton("Reveal solution")
        self.reveal_button.clicked.connect(self._reveal_solution)
        side_layout.addWidget(self.reveal_button)

        footer = QHBoxLayout()
        self.restart_button = QPushButton("Restart training")
        self.restart_button.clicked.connect(self._restart_training)
        footer.addWidget(self.restart_button)
        footer.addStretch(1)
        self.next_button = QPushButton("Next puzzle  ▶")
        self.next_button.setObjectName("primary")
        self.next_button.setEnabled(False)
        self.next_button.clicked.connect(self._next_puzzle)
        footer.addWidget(self.next_button)
        close_button = QPushButton("Close")
        close_button.clicked.connect(self.accept)
        footer.addWidget(close_button)
        root.addLayout(footer)

        self.setStyleSheet("""
            QDialog { background:#202020; color:#f1f1f1; font-family:'Segoe UI',Arial; }
            QPushButton { background:#414141; color:#f1f1f1; border:1px solid #555; border-radius:5px; padding:9px 14px; }
            QPushButton:hover { background:#505050; }
            QPushButton:disabled { color:#777; background:#303030; }
            QPushButton#primary { background:#81b64c; color:#15200f; font-weight:700; }
        """)

        # Create the 8×8 board once; square coordinates are updated per puzzle.
        for col in range(8):
            top = QLabel("abcdefgh"[col])
            top.setFixedSize(66, 18)
            top.setAlignment(Qt.AlignmentFlag.AlignCenter)
            top.setStyleSheet("color:#b7b7b7;font-size:11px;")
            self.file_labels_top.append(top)
            self.board_grid.addWidget(top, 0, col + 1)

        for row in range(8):
            left_rank = QLabel(str(8 - row))
            left_rank.setFixedSize(18, 66)
            left_rank.setAlignment(Qt.AlignmentFlag.AlignCenter)
            left_rank.setStyleSheet("color:#b7b7b7;font-size:11px;")
            self.rank_labels_left.append(left_rank)
            self.board_grid.addWidget(left_rank, row + 1, 0)

            right_rank = QLabel(str(8 - row))
            right_rank.setFixedSize(18, 66)
            right_rank.setAlignment(Qt.AlignmentFlag.AlignCenter)
            right_rank.setStyleSheet("color:#b7b7b7;font-size:11px;")
            self.rank_labels_right.append(right_rank)
            self.board_grid.addWidget(right_rank, row + 1, 9)

            for col in range(8):
                sq_label = BoardSquare("a1", self._square_dropped, self._square_clicked)
                sq_label.setFixedSize(66, 66)
                sq_label.setCursor(Qt.CursorShape.PointingHandCursor)
                sq_label.setToolTip("Left-click or drag to move. Right-drag to draw a red arrow.")
                sq_label.setStyleSheet("padding:0;margin:0;border:0;")
                self.board_grid.addWidget(sq_label, row + 1, col + 1)
                self.square_widgets[(row, col)] = sq_label

        for col in range(8):
            bottom = QLabel("abcdefgh"[col])
            bottom.setFixedSize(66, 18)
            bottom.setAlignment(Qt.AlignmentFlag.AlignCenter)
            bottom.setStyleSheet("color:#b7b7b7;font-size:11px;")
            self.file_labels_bottom.append(bottom)
            self.board_grid.addWidget(bottom, 9, col + 1)

        self.training_arrow_overlay = BestMoveArrowOverlay(
            board_panel, cell_size=66, x_offset=64, y_offset=64
        )
        self.training_arrow_overlay.setGeometry(board_panel.rect())
        self.training_arrow_overlay.raise_()
        self.board_panel = board_panel
        rows = [[self.square_widgets[(r, c)] for c in range(8)] for r in range(8)]
        self.training_arrow_overlay.set_square_widgets(rows)
        self.manual_annotations = ManualBoardAnnotations(board_panel, rows)
        self.finished.connect(self.manual_annotations.dispose)

    def _load_puzzle(self, index):
        effects = getattr(self, "_board_effects", None)
        if effects is not None:
            effects.reset()
        if self.manual_annotations is not None:
            self.manual_annotations.clear()
        self.current_index = index
        puzzle = self.puzzles[index]
        self.board = chess.Board(puzzle["fen"])
        self.selected_square = None
        self.legal_targets = set()
        self.attempts = 0
        self.solved_current = False
        self.revealed_current = False
        self.hint_active = False
        self.solution_active = False
        self.solution_moves = []
        self.solution_san = []
        self.solution_step = 0
        self.solution_current_move = None
        self.full_line_player_color = self.board.turn
        self.full_line_states = []
        self.full_line_cursor = 0
        self.full_line_highlight_move = None
        self.full_line_revealed_move = None
        self.solution_label.setText("")
        self.solution_controls.hide()
        self.solution_prev_button.setEnabled(False)
        self.solution_next_button.setEnabled(False)
        self.next_button.setEnabled(False)
        self.reveal_button.setEnabled(True)
        self.hint_button.setEnabled(True)

        side_name = "White" if self.board.turn == chess.WHITE else "Black"
        if self.training_mode == "full_line":
            self.instruction_label.setText(
                f"Play the strongest move for {side_name}. Phoenix will play the opponent's reply; "
                "then you must find your next move. Hint and reveal are available on every turn."
            )
            self.reveal_button.setText("Reveal this move")
            self.solution_prev_button.setText("◀ Previous")
            self.solution_next_button.setText("Next ▶")
            self.solution_controls.show()
            try:
                self.solution_moves = self._get_solution_moves()
                line_board = chess.Board(puzzle["fen"])
                for line_move in self.solution_moves:
                    self.solution_san.append(line_board.san(line_move))
                    line_board.push(line_move)
                self.full_line_states = [{
                    "board": self.board.copy(stack=True),
                    "pv_ply": 0,
                    "your_move": "",
                    "phoenix_reply": "",
                    "last_move_uci": None,
                    "last_move_san": "",
                    "last_move_side": "",
                }]
            except Exception as exc:
                self.feedback_label.setText(f"Full Line Training is unavailable for this puzzle: {exc}")
                self.solved_current = True
                self.next_button.setEnabled(True)
                self.hint_button.setEnabled(False)
                self.reveal_button.setEnabled(False)
        else:
            self.instruction_label.setText(f"Find the strongest move for {side_name}.")
            self.reveal_button.setText("Reveal solution")

        self.category_label.setText(puzzle["classification"].upper())
        self.category_label.setStyleSheet(
            f"font-size:12px;font-weight:700;letter-spacing:1px;color:{self.PUZZLE_COLORS.get(puzzle['classification'], '#81b64c')};"
        )
        source_game = puzzle.get("source_game", "your reviewed game")
        theme_text = ", ".join(puzzle.get("_training_themes", [])) or "Not classified"
        difficulty_text = puzzle.get("_training_difficulty", "Not rated")
        source_kind = puzzle.get("source_kind", "review")
        if source_kind == "review":
            source_detail = (
                f"{source_game} · Move {puzzle['move_number']} ({puzzle['player']}). "
                f"Your original move was {puzzle['played_move']}. Find a stronger continuation."
            )
        elif source_kind == "pgn":
            source_detail = (
                f"{source_game} · Move {puzzle['move_number']} ({puzzle['player']}). "
                f"The PGN played {puzzle['played_move']}; find Stockfish's strongest continuation."
            )
        elif source_kind == "lichess":
            source_detail = (
                f"{source_game} · Move {puzzle['move_number']} ({puzzle['player']}). "
                "The source database's setup move has already been played; find the puzzle solution."
            )
        else:
            source_detail = (
                f"{source_game} · Move {puzzle['move_number']} ({puzzle['player']}). "
                "Find the strongest continuation from this imported position."
            )
        self.game_context_label.setText(
            f"Theme: {theme_text}  ·  Estimated difficulty: {difficulty_text}\n{source_detail}"
        )
        if self.training_mode == "full_line" and self.full_line_states:
            self.feedback_label.setText(
                "Your turn. Play the strongest move. Phoenix will automatically reply for the other side. "
                "You can request a hint or reveal this move whenever you need help."
            )
            line_plies = len(self.solution_moves)
            user_turns = (line_plies + 1) // 2
            self.solution_label.setText(
                f"Stored Stockfish line: {line_plies}/{MAX_TRAINING_LINE_PLIES} plies "
                f"(up to {user_turns} of your moves). Previous / Next move one ply at a time "
                "through positions already reached; each step highlights the moved piece's "
                "starting and destination squares."
            )
            self._update_full_line_navigation()
        elif self.training_mode == "guided":
            self.feedback_label.setText(
                "Select one of your pieces, then click a highlighted legal destination. You can also drag a piece."
            )
        self._update_training_progress()
        self._render_board()

    def _update_training_progress(self):
        base = (
            f"Puzzle {self.current_index + 1} of {len(self.puzzles)}     •     "
            f"Solved without reveal: {self.solved_count}/{len(self.puzzles)}     •     Total attempts: {self.total_attempts}"
        )
        if self.training_mode == "full_line" and self.full_line_states:
            current_ply = self.full_line_states[self.full_line_cursor]["pv_ply"]
            total_plies = len(self.solution_moves)
            total_user_turns = (total_plies + 1) // 2
            user_turns_reached = min((current_ply + 1) // 2, total_user_turns)
            base += (
                f"     •     Plies: {current_ply}/{total_plies}"
                f"     •     Your turns: {user_turns_reached}/{total_user_turns}"
            )
        self.progress_label.setText(base)

    def _update_full_line_navigation(self):
        if self.training_mode != "full_line" or not self.full_line_states:
            return
        self.solution_prev_button.setEnabled(self.full_line_cursor > 0)
        self.solution_next_button.setEnabled(self.full_line_cursor < len(self.full_line_states) - 1)
        self.solution_controls.show()

    def _current_full_line_move(self):
        if self.training_mode != "full_line" or not self.full_line_states:
            return None
        if self.board.turn != self.full_line_player_color:
            return None
        pv_ply = self.full_line_states[self.full_line_cursor]["pv_ply"]
        if 0 <= pv_ply < len(self.solution_moves):
            move = self.solution_moves[pv_ply]
            return move if move in self.board.legal_moves else None
        return None

    def _restore_full_line_state(self, cursor):
        """Restore one reached ply, highlighting the exact move that produced it."""
        if not (0 <= cursor < len(self.full_line_states)):
            return
        self.full_line_cursor = cursor
        snapshot = self.full_line_states[cursor]
        self.board = snapshot["board"].copy(stack=True)
        self.selected_square = None
        self.legal_targets = set()
        self.hint_active = False
        self.solution_active = False

        last_move_uci = snapshot.get("last_move_uci")
        try:
            self.full_line_highlight_move = (
                chess.Move.from_uci(last_move_uci) if last_move_uci else None
            )
        except (ValueError, TypeError):
            self.full_line_highlight_move = None

        revealed_move_uci = snapshot.get("revealed_move_uci")
        try:
            self.full_line_revealed_move = (
                chess.Move.from_uci(revealed_move_uci) if revealed_move_uci else None
            )
        except (ValueError, TypeError):
            self.full_line_revealed_move = None

        if self.full_line_revealed_move and snapshot.get("revealed_move_san"):
            last_move_text = (
                f"Revealed move: {snapshot.get('revealed_move_side', 'You')} — "
                f"{snapshot['revealed_move_san']}\n"
                f"Phoenix reply: {snapshot.get('last_move_side', 'Phoenix')} — "
                f"{snapshot.get('last_move_san', '')}"
            )
        elif snapshot.get("last_move_san"):
            last_move_text = (
                f"Last move: {snapshot.get('last_move_side', 'Player')} — "
                f"{snapshot['last_move_san']}"
            )
        else:
            last_move_text = "Starting position — no moves played yet."

        side_to_move = "White" if self.board.turn == chess.WHITE else "Black"
        self.solution_label.setText(
            f"{last_move_text}\n{side_to_move} to move."
        )
        if self.board.turn == self.full_line_player_color:
            self.feedback_label.setText(
                "Move-by-move review. The last move's starting and destination squares are highlighted. "
                "Use Previous / Next to move one ply at a time, or continue by finding your next move."
            )
        else:
            phoenix_side = "White" if self.board.turn == chess.WHITE else "Black"
            self.feedback_label.setText(
                f"{phoenix_side} to move — this is Phoenix's reply position. "
                "Use Next to view the reply that was already played."
            )

        # At a historical position where Phoenix is to move, the user must not
        # be offered Hint/Reveal for the opponent's automatic reply.
        user_to_move = self.board.turn == self.full_line_player_color
        can_practise = user_to_move and not self.solved_current
        self.hint_button.setEnabled(can_practise)
        self.reveal_button.setEnabled(can_practise)
        self._update_full_line_navigation()
        self._update_training_progress()
        self._render_board()

    def _finish_full_line(self, message):
        if not self.solved_current:
            self.solved_current = True
            if not self.revealed_current:
                self.solved_count += 1
        self.feedback_label.setText(message)
        if (
            self.training_mode == "full_line"
            and self.full_line_revealed_move is not None
            and self.full_line_states
        ):
            final_state = self.full_line_states[self.full_line_cursor]
            self.solution_label.setText(
                f"Revealed move: {final_state.get('revealed_move_side', 'You')} — "
                f"{final_state.get('revealed_move_san', '')}\n"
                f"Phoenix reply: {final_state.get('last_move_side', 'Phoenix')} — "
                f"{final_state.get('last_move_san', '')}\n\n"
                "The revealed move remains highlighted in purple; Phoenix's reply "
                "is highlighted in bronze and green."
            )
        else:
            self.solution_label.setText(
                "You reached the end of the stored Stockfish continuation. This is an analysed line, "
                "not necessarily a forced sequence or the end of the actual game."
            )
        self.next_button.setEnabled(True)
        self.hint_button.setEnabled(False)
        self.reveal_button.setEnabled(False)
        self.hint_active = False
        self._update_full_line_navigation()
        self._update_training_progress()
        self._render_board()

    def _play_full_line_move(self, move, revealed=False):
        """Play the user's expected move and Phoenix's reply, recording each ply separately."""
        if self.solved_current or not self.full_line_states:
            return
        if self.board.turn != self.full_line_player_color:
            self.feedback_label.setText(
                "It is Phoenix's reply position. Use Next to view the opponent's move before continuing."
            )
            return

        snapshot = self.full_line_states[self.full_line_cursor]
        pv_ply = snapshot["pv_ply"]
        if pv_ply >= len(self.solution_moves):
            self._finish_full_line("The saved Stockfish continuation has no further moves.")
            return

        expected = self.solution_moves[pv_ply]
        if expected not in self.board.legal_moves:
            self._finish_full_line(
                "The stored continuation no longer matches this position, so this puzzle line has ended."
            )
            return
        if move.uci() != expected.uci():
            self.attempts += 1
            self.total_attempts += 1
            self.selected_square = None
            self.legal_targets = set()
            self.hint_active = False
            self.feedback_label.setText(
                f"{self.board.san(move)} is legal, but it is not the move in Stockfish's best continuation. "
                "Try another move, use Hint, or reveal this move."
            )
            self._update_training_progress()
            self._render_board()
            return

        # If the user rewinds and makes a new move, discard only the later
        # reached plies. The previous snapshots remain available for review.
        if self.full_line_cursor < len(self.full_line_states) - 1:
            del self.full_line_states[self.full_line_cursor + 1:]

        self.revealed_current = self.revealed_current or revealed
        # A new accepted user move starts a new highlight pair. If this move is
        # revealed, its highlight is restored below after Phoenix's reply.
        self.full_line_revealed_move = None
        self.hint_active = False
        self.solution_active = False
        self.selected_square = None
        self.legal_targets = set()

        your_san = self.board.san(expected)
        user_side_name = "White" if self.board.turn == chess.WHITE else "Black"
        self.board.push(expected)
        next_ply = pv_ply + 1
        self.full_line_highlight_move = expected

        # Save the user's move as its own checkpoint before Phoenix replies.
        self.full_line_states.append({
            "board": self.board.copy(stack=True),
            "pv_ply": next_ply,
            "your_move": your_san,
            "phoenix_reply": "",
            "last_move_uci": expected.uci(),
            "last_move_san": your_san,
            "last_move_side": user_side_name,
        })
        self.full_line_cursor = len(self.full_line_states) - 1

        if revealed:
            message = f"Solution revealed: you should play {your_san}."
        else:
            self.attempts += 1
            self.total_attempts += 1
            message = f"Correct! You played {your_san}."

        line_end_message = ""
        phoenix_san = ""
        if self.board.is_game_over(claim_draw=True):
            line_end_message = (
                "Checkmate — the continuation ends with checkmate."
                if self.board.is_checkmate()
                else f"The position has ended: {self.board.result(claim_draw=True)}."
            )
        elif next_ply < len(self.solution_moves):
            reply = self.solution_moves[next_ply]
            if reply not in self.board.legal_moves or self.board.turn == self.full_line_player_color:
                line_end_message = (
                    "The stored Stockfish line has no valid opponent reply. The available line has ended."
                )
            else:
                phoenix_san = self.board.san(reply)
                phoenix_side_name = "White" if self.board.turn == chess.WHITE else "Black"
                self.board.push(reply)
                next_ply += 1
                self.full_line_highlight_move = reply

                # Save Phoenix's reply as a separate checkpoint as well.
                reply_checkpoint = {
                    "board": self.board.copy(stack=True),
                    "pv_ply": next_ply,
                    "your_move": your_san,
                    "phoenix_reply": phoenix_san,
                    "last_move_uci": reply.uci(),
                    "last_move_san": phoenix_san,
                    "last_move_side": phoenix_side_name,
                    # Store the revealed user move on the post-reply checkpoint.
                    # This lets Previous/Next restore both highlighted moves.
                    "revealed_move_uci": expected.uci() if revealed else None,
                    "revealed_move_san": your_san if revealed else None,
                    "revealed_move_side": user_side_name if revealed else None,
                }
                self.full_line_states.append(reply_checkpoint)
                self.full_line_cursor = len(self.full_line_states) - 1
                if revealed:
                    self.full_line_revealed_move = expected

                if self.board.is_game_over(claim_draw=True):
                    line_end_message = (
                        "Checkmate — Phoenix's reply ends the line with checkmate."
                        if self.board.is_checkmate()
                        else f"The position has ended after Phoenix's reply: {self.board.result(claim_draw=True)}."
                    )
        else:
            line_end_message = "You played the final move in the saved Stockfish continuation."

        # An even-length PV ends with Phoenix's reply. Detect completion as soon
        # as the final stored ply is reached; never wait for an extra user move.
        if not line_end_message and next_ply >= len(self.solution_moves):
            line_end_message = "You and Phoenix reached the end of the saved Stockfish continuation."

        if phoenix_san:
            message += f" Phoenix replies with {phoenix_san}."

        if line_end_message:
            self._finish_full_line(message + " " + line_end_message)
        else:
            message += " Your turn again — find the next strongest move."
            self.feedback_label.setText(message)
            if revealed and phoenix_san:
                self.solution_label.setText(
                    f"Revealed move: {user_side_name} — {your_san}\n"
                    f"Phoenix reply: {phoenix_side_name} — {phoenix_san}\n\n"
                    "The revealed move stays highlighted in purple; Phoenix's reply "
                    "stays highlighted in bronze and green."
                )
                self.feedback_label.setText(
                    message + " Your revealed move remains highlighted after Phoenix's reply."
                )
            else:
                self.solution_label.setText(
                    f"Your move: {your_san}. Phoenix reply: {phoenix_san}. "
                    "Use Previous / Next to review one move at a time."
                )
            self.hint_button.setEnabled(True)
            self.reveal_button.setEnabled(True)
            self.next_button.setEnabled(False)
            self._update_full_line_navigation()
            self._update_training_progress()
            self._render_board()

    def _square_dropped(self, source_name, target_name):
        if self.board is None or source_name == target_name:
            return
        if self.solved_current or (self.revealed_current and self.training_mode != "full_line"):
            return
        source = chess.parse_square(source_name)
        piece = self.board.piece_at(source)
        if piece is None or piece.color != self.board.turn:
            return
        self.selected_square = None
        self.legal_targets = set()
        self._square_clicked(source_name)
        self._square_clicked(target_name)

    def _square_clicked(self, square_name):
        if self.board is None:
            return
        if self.solved_current or (self.revealed_current and self.training_mode != "full_line"):
            return
        if self.training_mode == "full_line" and self.board.turn != self.full_line_player_color:
            self.feedback_label.setText("Phoenix is replying. Your next turn will appear after its move.")
            return
        square = chess.parse_square(square_name)
        piece = self.board.piece_at(square)

        if self.selected_square is None:
            if piece and piece.color == self.board.turn:
                self.selected_square = square
                self.legal_targets = {
                    move.to_square for move in self.board.legal_moves
                    if move.from_square == square
                }
            else:
                self.feedback_label.setText("Select one of your own pieces first.")
            self._render_board()
            return

        if square == self.selected_square:
            self.selected_square = None
            self.legal_targets = set()
            self._render_board()
            return

        if piece and piece.color == self.board.turn:
            self.selected_square = square
            self.legal_targets = {
                move.to_square for move in self.board.legal_moves
                if move.from_square == square
            }
            self._render_board()
            return

        candidates = [
            move for move in self.board.legal_moves
            if move.from_square == self.selected_square and move.to_square == square
        ]
        if not candidates:
            self.selected_square = None
            self.legal_targets = set()
            self.feedback_label.setText("That is not a legal move. Select a highlighted destination.")
            self._render_board()
            return

        move = candidates[0]
        if len(candidates) > 1:
            choices = ["Queen", "Rook", "Bishop", "Knight"]
            choice, accepted = QInputDialog.getItem(self, "Promote pawn", "Choose a promotion:", choices, 0, False)
            if not accepted:
                return
            promotion_map = {"Queen": chess.QUEEN, "Rook": chess.ROOK,
                             "Bishop": chess.BISHOP, "Knight": chess.KNIGHT}
            move = next(m for m in candidates if m.promotion == promotion_map[choice])

        self._try_move(move)

    def _try_move(self, move):
        if self.training_mode == "full_line":
            self._play_full_line_move(move, revealed=False)
            return
        self.total_attempts += 1
        self.attempts += 1
        expected_uci = self.puzzles[self.current_index]["best_move_uci"]
        played_san = self.board.san(move)
        self.hint_active = False
        if self.training_arrow_overlay:
            self.training_arrow_overlay.set_move()
        if move.uci() == expected_uci:
            self.solved_current = True
            self.solved_count += 1
            self.feedback_label.setText(
                f"Correct! {played_san} is Stockfish's top move. Follow the continuation to understand the idea."
            )
            self.next_button.setEnabled(True)
            self.reveal_button.setEnabled(False)
            self.hint_button.setEnabled(False)
            self._begin_solution(start_step=1)
        else:
            self.feedback_label.setText(
                f"{played_san} is not Stockfish's top choice. That doesn't automatically mean it is losing. "
                "Try another move, or reveal the engine's line."
            )
            self.selected_square = None
            self.legal_targets = set()
            self._render_board()
        self.progress_label.setText(
            f"Puzzle {self.current_index + 1} of {len(self.puzzles)}     •     "
            f"Solved without reveal: {self.solved_count}/{len(self.puzzles)}     •     Total attempts: {self.total_attempts}"
        )

    def _get_solution_moves(self):
        """Return the legal principal-variation prefix saved with this puzzle."""
        puzzle = self.puzzles[self.current_index]
        start = chess.Board(puzzle["fen"])
        raw_line = puzzle.get("best_line_uci")
        moves = []
        if raw_line:
            if raw_line[0] != puzzle["best_move_uci"]:
                raw_line = [puzzle["best_move_uci"]] + [u for u in raw_line if u != puzzle["best_move_uci"]]
            for uci in raw_line[:MAX_TRAINING_LINE_PLIES]:
                try:
                    move = chess.Move.from_uci(uci)
                except (ValueError, TypeError):
                    break
                if move not in start.legal_moves:
                    break
                moves.append(move)
                start.push(move)
        else:
            # Older locally saved puzzles contain the SAN continuation but not
            # its UCI list. Parse that existing line so they also get step-by-step
            # solution playback without forcing the user to re-review the game.
            for san_token in (puzzle.get("best_line") or "").split()[:MAX_TRAINING_LINE_PLIES]:
                try:
                    move = start.parse_san(san_token)
                except (ValueError, TypeError):
                    break
                if move not in start.legal_moves:
                    break
                moves.append(move)
                start.push(move)
            if not moves:
                start = chess.Board(puzzle["fen"])
                move = chess.Move.from_uci(puzzle["best_move_uci"])
                if move in start.legal_moves:
                    moves.append(move)
                    start.push(move)
        if not moves:
            raise ValueError("No legal Stockfish continuation is stored for this puzzle.")
        return moves

    def _begin_solution(self, start_step=0):
        puzzle = self.puzzles[self.current_index]
        self.solution_moves = self._get_solution_moves()
        base = chess.Board(puzzle["fen"])
        self.solution_san = []
        for move in self.solution_moves:
            self.solution_san.append(base.san(move))
            base.push(move)
        self.solution_active = True
        self.solution_step = max(0, min(start_step, len(self.solution_moves)))
        self.solution_controls.show()
        self.solution_label.setText("")
        self._render_solution_step()

    def _render_solution_step(self):
        puzzle = self.puzzles[self.current_index]
        board = chess.Board(puzzle["fen"])
        for move in self.solution_moves[:self.solution_step]:
            board.push(move)
        self.board = board
        self.selected_square = None
        self.legal_targets = set()
        if self.solution_step < len(self.solution_moves):
            move = self.solution_moves[self.solution_step]
            self.solution_current_move = move
            moving_piece = board.piece_at(move.from_square)
            piece_name = chess.piece_name(moving_piece.piece_type).title() if moving_piece else "Piece"
            moving_side = "White" if moving_piece and moving_piece.color == chess.WHITE else "Black"
            step_text = (
                f"Solution step {self.solution_step + 1}/{len(self.solution_moves)}: "
                f"{moving_side} {piece_name} plays {self.solution_san[self.solution_step]} "
                f"({chess.square_name(move.from_square)} → {chess.square_name(move.to_square)})"
            )
            self.feedback_label.setText(step_text)
            idea = self._describe_training_move(board, move)
            self.solution_label.setText("Idea: " + idea)
        else:
            self.solution_current_move = self.solution_moves[-1]
            self.feedback_label.setText(
                f"Continuation complete: {len(self.solution_moves)} moves replayed. "
                f"Last move: {self.solution_san[-1]}."
            )
            self.solution_label.setText(
                "You have reached the end of the saved Stockfish principal variation. "
                "This is an analysed line, not necessarily a forced sequence."
            )
        self.solution_prev_button.setEnabled(self.solution_step > 0)
        self.solution_next_button.setEnabled(self.solution_step < len(self.solution_moves))
        self._render_board()

    def _next_solution_step(self):
        if self.training_mode == "full_line":
            if self.full_line_cursor < len(self.full_line_states) - 1:
                self._restore_full_line_state(self.full_line_cursor + 1)
            return
        if self.solution_active and self.solution_step < len(self.solution_moves):
            self.solution_step += 1
            self._render_solution_step()

    def _previous_solution_step(self):
        if self.training_mode == "full_line":
            if self.full_line_cursor > 0:
                self._restore_full_line_state(self.full_line_cursor - 1)
            return
        if self.solution_active and self.solution_step > 0:
            self.solution_step -= 1
            self._render_solution_step()

    @staticmethod
    def _describe_training_move(board, move):
        """Describe only concrete effects visible in the position after the move."""
        piece = board.piece_at(move.from_square)
        if piece is None:
            return "The engine selected this move after evaluating the position."
        mover = board.turn
        san = board.san(move)
        reasons = []
        if board.is_checkmate() is False and board.gives_check(move):
            after_check = board.copy()
            after_check.push(move)
            reasons.append("it gives check" + (" and checkmates" if after_check.is_checkmate() else ", forcing the king to respond"))
        if board.is_capture(move):
            captured = board.piece_at(move.to_square)
            if captured is None and board.is_en_passant(move):
                captured = chess.Piece(chess.PAWN, not mover)
            if captured:
                reasons.append(f"it captures an enemy {chess.piece_name(captured.piece_type)}")
        if move.promotion:
            reasons.append(f"it promotes the pawn to a {chess.piece_name(move.promotion)}")
        if piece.piece_type == chess.KING and abs(chess.square_file(move.to_square) - chess.square_file(move.from_square)) == 2:
            reasons.append("it castles, improving king safety and rook activity")
        after = board.copy()
        after.push(move)
        attacked_major = []
        for target_square, target_piece in after.piece_map().items():
            if target_piece.color == mover or target_piece.piece_type not in (chess.QUEEN, chess.ROOK):
                continue
            if move.to_square in after.attackers(mover, target_square):
                attacked_major.append((target_piece, target_square))
        if len(attacked_major) >= 2:
            targets = " and ".join(
                f"the {chess.piece_name(p.piece_type)} on {chess.square_name(sq)}"
                for p, sq in attacked_major[:2]
            )
            reasons.append(f"it creates a fork against {targets}")
        elif attacked_major:
            target_piece, target_square = attacked_major[0]
            reasons.append(
                f"the moved piece directly attacks the enemy {chess.piece_name(target_piece.piece_type)} "
                f"on {chess.square_name(target_square)}"
            )
        if not reasons:
            reasons.append(
                "it improves the piece's activity; notice the new squares it controls and how it supports the position"
            )
        return f"{san}: " + "; ".join(reasons) + "."

    def _show_hint(self):
        if self.solved_current or (self.revealed_current and self.training_mode != "full_line"):
            return
        if self.training_mode == "full_line" and self.board.turn != self.full_line_player_color:
            self.feedback_label.setText("This checkpoint shows Phoenix's reply. Use Next to view that move.")
            return
        puzzle = self.puzzles[self.current_index]
        try:
            move = (
                self._current_full_line_move()
                if self.training_mode == "full_line"
                else chess.Move.from_uci(puzzle["best_move_uci"])
            )
            if move is None:
                raise ValueError("There is no further move in the saved Stockfish continuation.")
            if move not in self.board.legal_moves:
                raise ValueError("The saved engine move is not legal in this position.")
            self.hint_active = True
            self.selected_square = None
            self.legal_targets = set()
            idea = self._describe_training_move(self.board, move)
            moving_piece = self.board.piece_at(move.from_square)
            piece_name = chess.piece_name(moving_piece.piece_type).title() if moving_piece else "Piece"
            moving_side = "White" if moving_piece and moving_piece.color == chess.WHITE else "Black"
            self.feedback_label.setText(
                f"Hint: The cyan arrow shows the {moving_side} {piece_name} moving "
                f"from {chess.square_name(move.from_square)} to {chess.square_name(move.to_square)}."
            )
            self.solution_label.setText("Idea: " + idea)
            self._render_board()
        except Exception as exc:
            QMessageBox.warning(self, "Hint unavailable", str(exc))

    def _reveal_solution(self):
        if self.solved_current or (self.revealed_current and self.training_mode != "full_line"):
            return
        if self.training_mode == "full_line" and self.board.turn != self.full_line_player_color:
            self.feedback_label.setText("This checkpoint shows Phoenix's reply. Use Next to view that move.")
            return
        if self.training_mode == "full_line":
            move = self._current_full_line_move()
            if move is None:
                self._finish_full_line("There are no more moves in the saved Stockfish continuation.")
                return
            self._play_full_line_move(move, revealed=True)
            return

        self.revealed_current = True
        self.next_button.setEnabled(True)
        self.reveal_button.setEnabled(False)
        self.hint_button.setEnabled(False)
        self.hint_active = False
        try:
            self._begin_solution(start_step=0)
        except Exception as exc:
            QMessageBox.warning(self, "Could not reveal solution", str(exc))

    def _next_puzzle(self):
        next_index = self.current_index + 1
        if next_index < len(self.puzzles):
            self._load_puzzle(next_index)
            return
        self._show_completion()

    def _show_completion(self):
        self.board = None
        if self.manual_annotations is not None:
            self.manual_annotations.sync_position(self.board)
        self.instruction_label.setText("Training set complete!")
        self.category_label.setText("SESSION COMPLETE")
        self.game_context_label.setText(
            f"You completed {self.solved_count} of {len(self.puzzles)} puzzles without revealing a move. "
            f"Total attempts: {self.total_attempts}. Restart to practise these positions again."
        )
        self.feedback_label.setText("Great work. Revisit the positions you found difficult and explain the engine's ideas to yourself.")
        self.solution_label.setText("")
        self.solution_controls.hide()
        if self.training_arrow_overlay:
            self.training_arrow_overlay.set_move()
        self.progress_label.setText(f"Completed {len(self.puzzles)} puzzles")
        self.next_button.setEnabled(False)
        self.hint_button.setEnabled(False)
        self.reveal_button.setEnabled(False)
        for widget in self.square_widgets.values():
            widget.setPixmap(QPixmap())
            widget.setText("")
            widget.setStyleSheet("background:#292929;border:0;")

    def _restart_training(self):
        self.solved_count = 0
        self.total_attempts = 0
        self._load_puzzle(0)

    def _render_board(self):
        if self.board is None:
            return
        puzzle = self.puzzles[self.current_index]
        white_at_bottom = puzzle.get("orientation", self.user_color) == chess.WHITE
        files = "abcdefgh" if white_at_bottom else "hgfedcba"
        ranks = list(range(8, 0, -1)) if white_at_bottom else list(range(1, 9))
        if self.training_arrow_overlay:
            self.training_arrow_overlay.setGeometry(self.board_panel.rect())
            self.training_arrow_overlay.set_orientation(white_at_bottom)
        for col, label in enumerate(self.file_labels_top):
            label.setText(files[col])
            self.file_labels_bottom[col].setText(files[col])
        for row, rank in enumerate(ranks):
            self.rank_labels_left[row].setText(str(rank))
            self.rank_labels_right[row].setText(str(rank))
            for col in range(8):
                if white_at_bottom:
                    square_index = chess.square(col, 7 - row)
                else:
                    square_index = chess.square(7 - col, row)
                square_name = chess.square_name(square_index)
                widget = self.square_widgets[(row, col)]
                piece = self.board.piece_at(square_index)
                if piece:
                    widget.setText("")
                    widget.setPixmap(render_chess_piece(piece, self.piece_cache))
                else:
                    widget.setPixmap(QPixmap())
                    widget.setText("")
                background = "#f0d9b5" if (row + col) % 2 == 0 else "#769656"
                if square_index == self.selected_square:
                    background = "#f6f669"
                elif square_index in self.legal_targets:
                    background = "#baca44"

                current_move = None
                if self.solution_active:
                    current_move = self.solution_current_move
                elif self.hint_active:
                    try:
                        current_move = (
                            self._current_full_line_move()
                            if self.training_mode == "full_line"
                            else chess.Move.from_uci(puzzle["best_move_uci"])
                        )
                    except (ValueError, TypeError):
                        current_move = None
                elif self.training_mode == "full_line":
                    current_move = self.full_line_highlight_move

                # Keep the currently displayed move (normally Phoenix's reply)
                # in the original bronze/green colours.
                if current_move and square_index == current_move.from_square:
                    background = "#b88936"
                elif current_move and square_index == current_move.to_square:
                    background = "#398653"

                # Reveal plays your move and then Phoenix's reply immediately.
                # Keep the revealed move visible alongside the reply. Purple fill
                # marks its two squares; a purple outline is retained if either
                # square is also used by Phoenix's reply, so neither move vanishes.
                revealed_move = (
                    self.full_line_revealed_move
                    if self.training_mode == "full_line"
                    else None
                )
                border_style = "border:0;"
                if revealed_move and square_index in (
                    revealed_move.from_square, revealed_move.to_square
                ):
                    is_revealed_source = square_index == revealed_move.from_square
                    is_current_move_square = bool(
                        current_move
                        and square_index in (current_move.from_square, current_move.to_square)
                    )
                    if not is_current_move_square:
                        background = "#a78bda" if is_revealed_source else "#7153ad"
                    border_color = "#d8c5fa" if is_revealed_source else "#b99ae9"
                    border_style = f"border:4px solid {border_color};border-radius:6px;"

                widget.square_name = square_name
                widget.setStyleSheet(
                    f"background:{background};padding:0;margin:0;{border_style}"
                )
        if self.training_arrow_overlay:
            current_move = None
            if self.solution_active:
                current_move = self.solution_current_move
            elif self.hint_active:
                try:
                    current_move = (
                        self._current_full_line_move()
                        if self.training_mode == "full_line"
                        else chess.Move.from_uci(puzzle["best_move_uci"])
                    )
                except (ValueError, TypeError):
                    current_move = None
            if current_move:
                self.training_arrow_overlay.set_move(
                    chess.square_name(current_move.from_square),
                    chess.square_name(current_move.to_square)
                )
            else:
                self.training_arrow_overlay.set_move()
            self.training_arrow_overlay.raise_()
        if self.manual_annotations is not None:
            self.manual_annotations.sync_position(self.board)
        rows = [[self.square_widgets[(r, c)] for c in range(8)] for r in range(8)]
        present_effects(self, self.board_panel, rows,
                        lambda piece: render_chess_piece(piece, self.piece_cache),
                        self.board, (self.current_index, white_at_bottom), max_steps=2)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if getattr(self, "training_arrow_overlay", None) is not None and hasattr(self, "board_panel"):
            self.training_arrow_overlay.setGeometry(self.board_panel.rect())
            self.training_arrow_overlay.raise_()
        if getattr(self, "manual_annotations", None) is not None:
            self.manual_annotations.sync_position(self.board)



def _store_review(store, snapshots, username, pgn, results, metadata, *,
                  opening=None, **progress):
    """Called in submission order. Inputs are owned copies, never live widgets."""
    count, warning, error, opening_error = 0, "", "", ""
    try:
        record = build_game_record(pgn, results, username, metadata=metadata)
        count, warning = store.commit_review(username, record, snapshots, **progress)
    except Exception as exc:
        if opening is None:
            raise
        error = str(exc)
    if opening is not None:
        opening_store, headers, side = opening
        try:
            book = FilePath(__file__).resolve().parent / "engine" / "opening_book.bin"
            opening_store.add(build_opening_record(
                headers, results, side, pgn, metadata=metadata,
                book_tracking_available=book.is_file(), username=username))
        except Exception as exc:
            opening_error = str(exc)
    return count, warning, error, opening_error


class ChessAnalyzer(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Phoenix Chess Analyzer")
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
        self.resize(1480, 940)
        self.game = None
        self.moves = []
        self.move_index = 0
        self.pgn_text = None
        self.analysis_results = []
        self._tactical_scan = None
        self.selected_review_row = -1
        self.current_game_metadata = {}
        self.project_dir = FilePath(__file__).resolve().parent
        self.player_data_root = self.project_dir / "player_data"
        self.active_player_username = ""
        # Stores are rebound to a username-specific folder as soon as an account
        # is selected. No feature reads another player's history by default.
        self.opening_performance_store = None
        self.opening_repertoire_store = None
        self.player_performance_store = None
        self.player_snapshot_store = None
        # A single ordered queue keeps manual reviews, training and snapshots
        # serialized even when switching away and immediately back to a user.
        self._profile_pool = ThreadPoolExecutor(max_workers=1, thread_name_prefix="PhoenixProfile")
        self._profile_jobs = {}
        self._profile_generation = 0
        self._profile_request = 0
        self._waiting_archive = None
        self._profile_poll = QTimer(self)
        self._profile_poll.setInterval(10)
        self._profile_poll.timeout.connect(self._poll_profile_jobs)
        self._snapshot_warning = ""
        self._cycle_saved = False
        # Reviewed-game puzzles exist only for the currently loaded and analysed game.
        # They are never persisted to disk. Imported puzzles live in the generator's separate custom_training_puzzles.json bank.
        self.current_game_training_puzzles = []
        self.worker = None
        self.fetch_worker = None
        self.fetch_mode = None
        self.fetch_username = ""
        self.coach_sync_fetch_worker = None
        self.coach_sync_analysis_worker = None
        self.coach_sync_queue = []
        self.coach_sync_total = 0
        self.coach_sync_completed = 0
        self.coach_sync_failed = []
        self.coach_sync_active_username = ""
        self.coach_sync_cycle_id = ""
        self.coach_sync_cycle_started_at = None
        self._coach_sync_all_pending_keys = []
        self._coach_sync_scheduled = False
        self._coach_cycle_running = False
        self._closing = False
        self._shutdown_ready = False
        self._manual_reply_worker = None
        self._last_coach_check = 0.0
        self._last_coach_checked_text = ""
        self._archive_delay = ""
        self._recent_dialog_refresh = None
        self._recent_dialog_update = None
        self._coach_plan = {}
        self.explain_worker = None
        self.explain_active = False
        self.explain_sequence = []
        self.explain_index = 0
        self.explain_start_fen = None
        self.manual_waiting_for_drop = False
        self.explain_selected_square = None
        self.explain_legal_targets = set()
        self.explain_base_move_index = 0
        self.piece_cache = {}
        self.chess_username = ""
        self.user_color = chess.WHITE
        self.file_coordinate_labels = []
        self.top_file_coordinate_labels = []
        self.rank_coordinate_labels = []
        self.rank_coordinate_labels_right = []
        self._saved_variation_marker_square = None
        self._saved_variation_marker_count = 0

        # Tactical Pattern Detector exploration is deliberately isolated from
        # the loaded PGN: moves are applied only to this temporary board copy.
        self.tactical_exploration = False
        self.tactical_explore_board = None
        self.tactical_candidate_move = None
        self.tactical_candidate_pending = False
        self.tactical_candidate_selected = False
        self.tactical_candidate_label = ""
        self.tactical_exploration_last_move = None
        self.tactical_exploration_arrows = []
        self.tactical_exploration_square_marks = []
        self.tactical_annotation_history = []
        self.tactical_previous_view = None
        self.tactical_exploration_source = ""
        self._displayed_annotation_board = None
        self.setup_ui()
        install_menu(self)
        self.manual_annotations = ManualBoardAnnotations(self.board_shell, self.squares)
        self.manual_annotations.sync_position(
            self._displayed_annotation_board,
            enabled=not self.tactical_annotation_arrows_enabled(),
        )
        self.refresh_training_button()
        self._coach_poll_timer = QTimer(self)
        self._coach_poll_timer.setInterval(POLL_MS)
        self._coach_poll_timer.timeout.connect(self.schedule_coach_sync)
        self._coach_poll_timer.start()
        QApplication.instance().applicationStateChanged.connect(self._on_application_state_changed)

    def resizeEvent(self, event):
        """Re-anchor all main-board overlays after restore/maximize/resize."""
        super().resizeEvent(event)
        if hasattr(self, "board_shell"):
            # Let Qt finish laying out the splitter/grid first; then read the
            # final destination-square geometry rather than stale coordinates.
            QTimer.singleShot(0, self._sync_main_board_overlays)

    def _sync_main_board_overlays(self):
        """Keep rating and Position Lab badges anchored to opposite square corners."""
        if not hasattr(self, "board_shell") or not hasattr(self, "squares"):
            return
        board_rect = self.board_shell.rect()
        best_move_overlay = getattr(self, "best_move_overlay", None)
        classification_overlay = getattr(self, "classification_overlay", None)
        if best_move_overlay is not None:
            best_move_overlay.setGeometry(board_rect)
            best_move_overlay.update()
            best_move_overlay.raise_()
        if classification_overlay is not None:
            classification_overlay.setGeometry(board_rect)
            classification_overlay.update()
            classification_overlay.raise_()

        tactical_overlay = getattr(self, "tactical_arrow_overlay", None)
        if tactical_overlay is not None:
            tactical_overlay.setGeometry(board_rect)
            tactical_overlay.update()

        marker = getattr(self, "saved_variation_marker", None)
        if marker is not None:
            target_name = self._saved_variation_marker_square
            target_widget = None
            if target_name:
                target_widget = next(
                    (
                        square_widget
                        for square_row in self.squares
                        for square_widget in square_row
                        if getattr(square_widget, "square_name", None) == target_name
                    ),
                    None,
                )

            if target_widget is None:
                marker.hide()
            else:
                square_geometry = target_widget.geometry()
                cell_width = square_geometry.width()
                cell_height = square_geometry.height()
                cell_size = min(cell_width, cell_height)
                if cell_size <= 0:
                    marker.hide()
                else:
                    badge_size = max(14, min(28, int(round(cell_size * 0.36))))
                    margin = max(1, int(round(cell_size * 0.03)))
                    gap = max(1, int(round(cell_width * 0.03)))
                    count = max(1, int(self._saved_variation_marker_count or 1))
                    available_marker_width = max(1, cell_width - badge_size - 2 * margin - gap)
                    desired_marker_width = badge_size if count == 1 else min(
                        int(round(cell_width * 0.53)), max(badge_size, 35)
                    )
                    marker_width = min(desired_marker_width, available_marker_width)
                    marker.setFixedSize(marker_width, badge_size)
                    marker.move(square_geometry.x() + margin, square_geometry.y() + margin)
                    font_size = max(8, min(11, int(round(badge_size * 0.42))))
                    marker.setStyleSheet(
                        "QPushButton { background:rgba(28,28,28,225); color:#ffffff; "
                        "border:1px solid rgba(255,255,255,190); border-radius:7px; "
                        f"padding:0px; font-family:'Segoe UI Emoji'; font-size:{font_size}px; }}"
                        "QPushButton:hover { background:#3d6542; border:1px solid #c9f0a7; }"
                    )
                    marker.show()
                    marker.raise_()

        annotations = getattr(self, "manual_annotations", None)
        if annotations is not None:
            annotations.sync_position(
                self._displayed_annotation_board,
                enabled=not self.tactical_annotation_arrows_enabled(),
            )
        if self.tactical_exploration and tactical_overlay is not None:
            tactical_overlay.setGeometry(board_rect)
            tactical_overlay.show()
            if self.tactical_candidate_pending:
                # While the candidate is waiting to be played, keep the cyan
                # Stockfish arrow above the empty annotation layer.
                if best_move_overlay is not None:
                    best_move_overlay.raise_()
            else:
                tactical_overlay.raise_()

    def render_piece(self, piece):
        return render_chess_piece(piece, self.piece_cache)

    def card(self, title=None):
        frame = QFrame()
        frame.setObjectName("card")
        layout = QVBoxLayout(frame)
        layout.setContentsMargins(14, 12, 14, 12)
        layout.setSpacing(8)
        if title:
            label = QLabel(title)
            label.setObjectName("sectionTitle")
            layout.addWidget(label)
        return frame, layout

    def _scroll_panel(self, content):
        """Keep the content's minimum layout size inside a resizable viewport."""
        scroll = QScrollArea()
        scroll.setFrameShape(QFrame.Shape.NoFrame)
        scroll.setWidgetResizable(True)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        scroll.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        if content.layout() is not None:
            content.layout().setSizeConstraint(QLayout.SizeConstraint.SetMinimumSize)
        scroll.setWidget(content)
        return scroll

    def _status_view(self, label, height=64):
        """Bound a long, wrapped mode message without compressing action buttons."""
        content = QWidget()
        layout = QVBoxLayout(content)
        layout.setContentsMargins(0, 0, 4, 0)
        layout.setSpacing(0)
        label.setAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignTop)
        label.setSizePolicy(QSizePolicy.Policy.Preferred, QSizePolicy.Policy.Minimum)
        layout.addWidget(label)
        layout.addStretch(1)
        scroll = self._scroll_panel(content)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        scroll.setFixedHeight(height)
        return scroll

    def setup_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        root = QVBoxLayout(central)
        root.setContentsMargins(18, 14, 18, 14)
        root.setSpacing(12)

        header = QHBoxLayout()
        brand = QLabel("♟  PHOENIX CHESS ANALYZER")
        brand.setObjectName("brand")
        header.addWidget(brand)
        header.addStretch()
        self.game_status = QLabel("GAME REVIEW")
        self.game_status.setObjectName("eyebrow")
        header.addWidget(self.game_status)
        root.addLayout(header)

        account_row = QHBoxLayout()
        self.username_input = QLineEdit()
        self.username_input.setPlaceholderText("Enter your Chess.com username")
        self.username_input.setClearButtonEnabled(True)
        self.profile_switcher = QComboBox()
        self.profile_switcher.setMinimumWidth(170)
        self.profile_switcher.setToolTip("Switch between Chess.com profiles saved on this computer")
        self.profile_switcher.currentIndexChanged.connect(self._profile_switcher_changed)
        self.add_profile_button = QPushButton("Add / Switch Profile")
        self.add_profile_button.clicked.connect(self.add_or_switch_profile)
        self.fetch_games_button = QPushButton("Fetch last 50 games")
        self.fetch_games_button.setObjectName("primary")
        self.fetch_games_button.clicked.connect(self.fetch_and_show_games)
        account_row.addWidget(self.username_input, 1)
        account_row.addWidget(self.profile_switcher)
        account_row.addWidget(self.add_profile_button)
        account_row.addWidget(self.fetch_games_button)
        root.addLayout(account_row)

        url_row = QHBoxLayout()
        self.url_input = QLineEdit()
        self.url_input.setPlaceholderText("Or paste a Chess.com game URL directly")
        self.url_input.setClearButtonEnabled(True)
        self.load_button = QPushButton("Load Game")
        self.load_button.clicked.connect(self.load_game)
        self.analyze_button = QPushButton("Review game")
        self.analyze_button.setObjectName("primary")
        self.analyze_button.setEnabled(False)
        self.analyze_button.clicked.connect(self.start_analysis)
        url_row.addWidget(self.url_input, 1)
        url_row.addWidget(self.load_button)
        url_row.addWidget(self.analyze_button)
        root.addLayout(url_row)

        self.players_label = QLabel("Load a completed game to begin your review.")
        self.players_label.setObjectName("players")
        root.addWidget(self.players_label)

        self.progress = QProgressBar()
        self.progress.setRange(0, 100)
        self.progress.setValue(0)
        self.progress.setTextVisible(True)
        self.progress.setFormat("Ready")
        self.progress.setFixedHeight(9)
        root.addWidget(self.progress)

        splitter = QSplitter(Qt.Orientation.Horizontal)
        splitter.setChildrenCollapsible(False)
        splitter.splitterMoved.connect(
            lambda *_: QTimer.singleShot(0, self._sync_main_board_overlays)
        )

        # LEFT: a scrollable board/navigation region and a pinned tactical
        # action panel. Expanding a mode must never enlarge the main window.
        left_pane = QWidget()
        left_pane_layout = QVBoxLayout(left_pane)
        left_pane_layout.setContentsMargins(0, 0, 0, 0)
        left_pane_layout.setSpacing(8)
        left = QWidget()
        left_layout = QVBoxLayout(left)
        left_layout.setContentsMargins(0, 0, 0, 0)
        left_layout.setSpacing(10)

        board_row = QHBoxLayout()
        self.eval_bar = EvaluationBar()
        board_row.addWidget(self.eval_bar)

        board_shell = QWidget()
        board_shell.setObjectName("mainBoardShell")
        self.board_shell = board_shell
        board_grid = QGridLayout(board_shell)
        # Match Training Mode: narrow dark coordinate gutters, small gaps,
        # and a framed board panel around rounded squares.
        board_grid.setSpacing(2)
        board_grid.setContentsMargins(6, 6, 6, 6)
        self.squares = []
        files = "abcdefgh"

        for col in range(8):
            label = QLabel(files[col])
            label.setFixedSize(SQUARE_SIZE, 18)
            label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            label.setObjectName("coordinate")
            self.top_file_coordinate_labels.append(label)
            board_grid.addWidget(label, 0, col + 1)

        for row in range(8):
            row_items = []
            rank = QLabel(str(8-row))
            rank.setFixedSize(18, SQUARE_SIZE)
            rank.setAlignment(Qt.AlignmentFlag.AlignCenter)
            rank.setObjectName("coordinate")
            self.rank_coordinate_labels.append(rank)
            board_grid.addWidget(rank, row+1, 0)
            for col in range(8):
                square_name = f"{files[col]}{8-row}"
                square = BoardSquare(
                    square_name, self.handle_explain_board_drop,
                    self.handle_explain_board_click,
                    annotation_callback=self.handle_tactical_arrow_drag,
                    annotation_active_callback=self.tactical_annotation_arrows_enabled,
                    annotation_clear_callback=self.clear_tactical_arrows,
                )
                square.setFixedSize(SQUARE_SIZE, SQUARE_SIZE)
                square.setToolTip("Right-drag to draw red arrows; right-click to mark a square.")
                square.setAlignment(Qt.AlignmentFlag.AlignCenter)
                square.setStyleSheet(
                    "padding:0;margin:0;border:0;border-radius:9px;"
                )
                board_grid.addWidget(square, row+1, col+1)
                row_items.append(square)
            rank_right = QLabel(str(8-row))
            rank_right.setFixedSize(18, SQUARE_SIZE)
            rank_right.setAlignment(Qt.AlignmentFlag.AlignCenter)
            rank_right.setObjectName("coordinate")
            self.rank_coordinate_labels_right.append(rank_right)
            board_grid.addWidget(rank_right, row+1, 9)
            self.squares.append(row_items)

        for col in range(8):
            label = QLabel(files[col])
            label.setFixedSize(SQUARE_SIZE, 18)
            label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            label.setObjectName("coordinate")
            self.file_coordinate_labels.append(label)
            board_grid.addWidget(label, 9, col+1)

        board_square_step = SQUARE_SIZE + 2
        board_square_center = 6 + 18 + 2 + (SQUARE_SIZE / 2)
        self.best_move_overlay = BestMoveArrowOverlay(
            board_shell,
            cell_size=board_square_step,
            x_offset=board_square_center,
            y_offset=board_square_center,
        )
        self.best_move_overlay.set_square_widgets(self.squares)
        self.classification_overlay = MoveClassificationOverlay(
            board_shell,
            cell_size=board_square_step,
            x_offset=board_square_center,
            y_offset=board_square_center,
        )
        self.classification_overlay.set_square_widgets(self.squares)
        self.tactical_arrow_overlay = TacticalArrowOverlay(board_shell)
        self.tactical_arrow_overlay.set_square_widgets(self.squares)
        self.tactical_arrow_overlay.set_orientation(self.user_color == chess.WHITE)
        self.tactical_arrow_overlay.setGeometry(board_shell.rect())
        self.tactical_arrow_overlay.hide()
        # One clickable marker sits above the board as a sibling of the
        # transparent arrow/classification overlays, so it stays clickable.
        self.saved_variation_marker = QPushButton("🥸", board_shell)
        self.saved_variation_marker.setObjectName("savedVariationMarker")
        self.saved_variation_marker.setFixedSize(30, 24)
        self.saved_variation_marker.setCursor(Qt.CursorShape.PointingHandCursor)
        self.saved_variation_marker.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.saved_variation_marker.setToolTip("Open saved Position Lab variations for this position")
        self.saved_variation_marker.setStyleSheet(
            "QPushButton { background:rgba(28,28,28,225); color:#ffffff; "
            "border:1px solid rgba(255,255,255,190); border-radius:8px; "
            "padding:0px; font-family:'Segoe UI Emoji'; font-size:11px; }"
            "QPushButton:hover { background:#3d6542; border:1px solid #c9f0a7; }"
        )
        self.saved_variation_marker.clicked.connect(self.open_position_lab)
        self.saved_variation_marker.hide()
        self.best_move_overlay.set_orientation(self.user_color == chess.WHITE)
        self.classification_overlay.set_orientation(self.user_color == chess.WHITE)
        self.best_move_overlay.setGeometry(board_shell.rect())
        self.classification_overlay.setGeometry(board_shell.rect())
        self.best_move_overlay.raise_()
        self.classification_overlay.raise_()
        board_row.addWidget(board_shell)
        left_layout.addLayout(board_row)

        nav = QHBoxLayout()
        self.first_button = QPushButton("|◀")
        self.prev_button = QPushButton("◀ Previous")
        self.next_button = QPushButton("Next ▶")
        self.last_button = QPushButton("▶|")
        self.first_button.clicked.connect(self.go_first)
        self.prev_button.clicked.connect(self.previous_move)
        self.next_button.clicked.connect(self.next_move)
        self.last_button.clicked.connect(self.go_last)
        for button in (self.first_button, self.prev_button, self.next_button, self.last_button):
            nav.addWidget(button)
        left_layout.addLayout(nav)

        lab_row = QHBoxLayout()
        self.position_lab_button = QPushButton("🧪  Open Position Lab")
        self.position_lab_button.setObjectName("primary")
        self.position_lab_button.setEnabled(False)
        self.position_lab_button.setToolTip(
            "Experiment with legal variations from the currently displayed game position. "
            "Position Lab never changes the original game."
        )
        self.position_lab_button.clicked.connect(self.open_position_lab)
        lab_row.addWidget(self.position_lab_button)
        left_layout.addLayout(lab_row)

        self.position_label = QLabel("Starting position")
        self.position_label.setObjectName("muted")
        self.position_label.setWordWrap(True)
        left_layout.addWidget(self.position_label)
        left_layout.addStretch(1)

        self.board_scroll = self._scroll_panel(left)
        left_pane_layout.addWidget(self.board_scroll, 1)

        self.tactical_explore_panel = QFrame()
        self.tactical_explore_panel.setObjectName("panel")
        tactical_panel_layout = QVBoxLayout(self.tactical_explore_panel)
        tactical_panel_layout.setContentsMargins(10, 8, 10, 8)
        tactical_panel_layout.setSpacing(6)
        self.tactical_explore_status = QLabel("")
        self.tactical_explore_status.setWordWrap(True)
        self.tactical_explore_status.setObjectName("muted")
        self.tactical_status_scroll = self._status_view(self.tactical_explore_status, 70)
        tactical_panel_layout.addWidget(self.tactical_status_scroll)
        tactical_buttons = QHBoxLayout()
        self.tactical_play_candidate_button = QPushButton("Play highlighted candidate")
        self.tactical_play_candidate_button.setObjectName("primary")
        self.tactical_play_candidate_button.clicked.connect(self.play_tactical_candidate)
        tactical_buttons.addWidget(self.tactical_play_candidate_button)
        self.tactical_clear_arrows_button = QPushButton("Clear all marks")
        self.tactical_clear_arrows_button.setToolTip(
            "Remove every red arrow and square highlight. You can also left-click anywhere on the board."
        )
        self.tactical_clear_arrows_button.clicked.connect(self.clear_tactical_arrows)
        tactical_buttons.addWidget(self.tactical_clear_arrows_button)
        self.tactical_exit_button = QPushButton("Exit exploration")
        self.tactical_exit_button.clicked.connect(self.exit_tactical_exploration)
        tactical_buttons.addWidget(self.tactical_exit_button)
        tactical_panel_layout.addLayout(tactical_buttons)
        left_pane_layout.addWidget(self.tactical_explore_panel, 0)
        self.tactical_explore_panel.hide()

        splitter.addWidget(left_pane)

        # RIGHT: review tabs
        right = QWidget()
        right_layout = QVBoxLayout(right)
        right_layout.setContentsMargins(0, 0, 0, 0)
        right_layout.setSpacing(8)

        self.tabs = QTabWidget()
        right_layout.addWidget(self.tabs)

        # Overview uses a scroll viewport for variable-length review text.
        # Explain/Stop and its navigation stay outside the viewport.
        review_tab = QWidget()
        overview_layout = QVBoxLayout(review_tab)
        overview_layout.setContentsMargins(0, 0, 0, 0)
        overview_layout.setSpacing(6)
        review_content = QWidget()
        review_layout = QVBoxLayout(review_content)
        review_layout.setContentsMargins(10, 12, 10, 10)
        review_layout.setSpacing(10)

        self.result_banner = QLabel("GAME REVIEW")
        self.result_banner.setObjectName("reviewBanner")
        review_layout.addWidget(self.result_banner)

        self.accuracy_row = QHBoxLayout()
        self.white_accuracy = self.metric_card("White accuracy estimate", "—")
        self.black_accuracy = self.metric_card("Black accuracy estimate", "—")
        accuracy_tip = (
            "Phoenix position-sensitive v2 estimate: compares winning chances before/after "
            "a move, with larger errors weighted more heavily. Not Chess.com CAPS2."
        )
        self.white_accuracy.setToolTip(accuracy_tip)
        self.black_accuracy.setToolTip(accuracy_tip)
        self.accuracy_row.addWidget(self.white_accuracy)
        self.accuracy_row.addWidget(self.black_accuracy)
        review_layout.addLayout(self.accuracy_row)

        self.training_button = QPushButton("♟  Custom Training Generator")
        self.training_button.setObjectName("primary")
        self.training_button.setEnabled(False)
        self.training_button.setToolTip(
            "Choose between puzzles from your currently loaded and analysed game (temporary only) and your permanently saved imported FEN, PGN, and Lichess puzzles."
        )
        self.training_button.clicked.connect(self.open_training_mode)
        review_layout.addWidget(self.training_button)

        self.tactics_button = QPushButton("♞  Tactical Pattern Detector")
        self.tactics_button.setObjectName("primary")
        self.tactics_button.setEnabled(False)
        self.tactics_button.setToolTip(
            "Scan the reviewed game for forks, pins, skewers, discovered attacks, checks, "
            "checkmates and newly attacked undefended pieces."
        )
        self.tactics_button.clicked.connect(self.open_tactical_pattern_detector)
        review_layout.addWidget(self.tactics_button)

        self.opening_stats_button = QPushButton("♜  Opening Performance Lab · Advanced Stats")
        self.opening_stats_button.setObjectName("primary")
        self.opening_stats_button.setEnabled(True)
        self.opening_stats_button.setToolTip(
            "Diamond-style Advanced Stats for your opening play: accuracy estimate, average CPL, "
            "opening error rate, game score and local opening-book matches, built from games "
            "you have completed reviewing in Phoenix."
        )
        self.opening_stats_button.clicked.connect(self.open_opening_performance_lab)
        review_layout.addWidget(self.opening_stats_button)

        self.opening_repertoire_button = QPushButton("♜  Opening Repertoire Lab")
        self.opening_repertoire_button.setObjectName("primary")
        self.opening_repertoire_button.setToolTip(
            "Build, organize, import, annotate and practise your personal White and Black opening lines."
        )
        self.opening_repertoire_button.clicked.connect(self.open_opening_repertoire_lab)
        review_layout.addWidget(self.opening_repertoire_button)

        self.personalized_coach_button = QPushButton("♟  Personalized Chess Coach")
        self.personalized_coach_button.setObjectName("primary")
        self.personalized_coach_button.setToolTip(
            "Build a profile from completed Phoenix reviews and receive evidence-based training recommendations."
        )
        self.personalized_coach_button.clicked.connect(self.open_personalized_coach)
        review_layout.addWidget(self.personalized_coach_button)

        coach_sync_row = QHBoxLayout()
        self.coach_training_indicator = QPushButton("● Coach training: checking")
        self.coach_training_indicator.setEnabled(True)
        self.coach_training_indicator.setStyleSheet("QPushButton { text-align:left; color:#c9f0a7; background:#303b2a; border:1px solid #587a42; padding:7px 10px; border-radius:6px; }")
        self.coach_training_info_button = QPushButton("ⓘ")
        self.coach_training_info_button.setFixedWidth(42)
        self.coach_training_info_button.setToolTip("View automatic Coach training progress")
        self.coach_training_info_button.clicked.connect(self.show_coach_training_info)
        coach_sync_row.addWidget(self.coach_training_indicator, 1)
        coach_sync_row.addWidget(self.coach_training_info_button)
        review_layout.addLayout(coach_sync_row)

        graph_frame, graph_layout = self.card("GAME EVALUATION")
        self.graph = EvaluationGraph()
        graph_layout.addWidget(self.graph)
        review_layout.addWidget(graph_frame, 1)

        self.move_detail_frame, self.move_detail_layout = self.card("SELECT A MOVE")
        self.move_detail = QLabel(
            "After reviewing the game, select a move to see what happened, "
            "the engine's suggestion, and a plain-language explanation."
        )
        self.move_detail.setWordWrap(True)
        self.move_detail.setSizePolicy(QSizePolicy.Policy.Preferred, QSizePolicy.Policy.Minimum)
        self.move_detail.setObjectName("bodyText")
        self.move_detail_frame.findChild(QLabel, "sectionTitle").setWordWrap(True)
        self.move_detail_layout.addWidget(self.move_detail)
        review_layout.addWidget(self.move_detail_frame)

        self.overview_scroll = self._scroll_panel(review_content)
        overview_layout.addWidget(self.overview_scroll, 1)

        # Fixed action footer: no long move explanation or graph can squeeze
        # these buttons below their normal height, even after resizing.
        explain_footer = QFrame()
        explain_footer.setObjectName("card")
        footer_layout = QVBoxLayout(explain_footer)
        footer_layout.setContentsMargins(10, 8, 10, 8)
        footer_layout.setSpacing(6)

        self.explain_button = QPushButton("Explain")
        self.explain_button.setObjectName("primary")
        self.explain_button.setEnabled(False)
        self.explain_button.clicked.connect(self.toggle_explain)
        self.explain_controls = QWidget()
        explain_nav = QHBoxLayout(self.explain_controls)
        explain_nav.setContentsMargins(0, 0, 0, 0)
        self.explain_prev_button = QPushButton("◀ Previous")
        self.explain_next_button = QPushButton("Next ▶")
        self.explain_prev_button.clicked.connect(self.explain_previous)
        self.explain_next_button.clicked.connect(self.explain_next)
        explain_nav.addWidget(self.explain_prev_button)
        explain_nav.addWidget(self.explain_next_button)
        self.explain_controls.hide()
        footer_layout.addWidget(self.explain_button)
        footer_layout.addWidget(self.explain_controls)
        self.explain_status = QLabel("")
        self.explain_status.setWordWrap(True)
        self.explain_status.setObjectName("muted")
        self.explain_status_scroll = self._status_view(self.explain_status)
        self.explain_status_scroll.hide()
        footer_layout.addWidget(self.explain_status_scroll)
        overview_layout.addWidget(explain_footer, 0)

        self.tabs.addTab(review_tab, "Overview")

        # Moves tab
        moves_tab = QWidget()
        moves_layout = QVBoxLayout(moves_tab)
        moves_layout.setContentsMargins(10, 12, 10, 10)
        self.moves_table = QTableWidget(0, 5)
        self.moves_table.setHorizontalHeaderLabels(
            ["Move", "Player", "Played", "Review", "CPL"]
        )
        self.moves_table.horizontalHeader().setSectionResizeMode(
            QHeaderView.ResizeMode.Stretch
        )
        self.moves_table.verticalHeader().setVisible(False)
        self.moves_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.moves_table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.moves_table.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        self.moves_table.cellClicked.connect(self.select_table_move)
        moves_layout.addWidget(self.moves_table)
        self.tabs.addTab(moves_tab, "Moves")

        # Summary tab
        summary_tab = QWidget()
        summary_layout = QVBoxLayout(summary_tab)
        summary_layout.setContentsMargins(14, 14, 14, 14)
        self.review_stats_table = QTableWidget(0, 3)
        self.review_stats_table.setHorizontalHeaderLabels(["Review metric", "White", "Black"])
        self.review_stats_table.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.review_stats_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        self.review_stats_table.verticalHeader().setVisible(False)
        self.review_stats_table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.review_stats_table.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.review_stats_table.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.review_stats_table.hide()
        summary_layout.addWidget(self.review_stats_table)
        self.summary_text = QLabel(
            "Your game summary will appear here after the review."
        )
        self.summary_text.setWordWrap(True)
        self.summary_text.setAlignment(Qt.AlignmentFlag.AlignTop)
        self.summary_text.setObjectName("bodyText")
        summary_layout.addWidget(self.summary_text)
        summary_layout.addStretch()
        self.summary_scroll = self._scroll_panel(summary_tab)
        self.tabs.addTab(self.summary_scroll, "Summary")

        splitter.addWidget(right)
        splitter.setSizes([650, 760])
        root.addWidget(splitter, 1)

        self.setStyleSheet(f"""
            QMainWindow, QWidget {{
                background: {COLORS['bg']};
                color: {COLORS['text']};
                font-family: Segoe UI, Arial;
                font-size: 13px;
            }}
            QLabel#brand {{
                font-size: 23px;
                font-weight: 800;
                letter-spacing: 1px;
            }}
            QLabel#eyebrow {{
                color: {COLORS['green']};
                font-size: 11px;
                font-weight: 800;
                letter-spacing: 2px;
            }}
            QLabel#players {{
                color: #e7e7e7;
                font-size: 14px;
                font-weight: 600;
                padding: 4px 0;
            }}
            QLabel#coordinate {{
                color: {COLORS['muted']};
                background: #262626;
                border: 1px solid {COLORS['border']};
                border-radius: 8px;
                font-weight: 600;
                font-size: 11px;
            }}
            QWidget#mainBoardShell {{
                background: {COLORS['panel']};
                border: 1px solid {COLORS['border']};
                border-radius: 9px;
            }}
            QLabel#sectionTitle {{
                font-size: 13px;
                font-weight: 800;
                color: #dddddd;
                letter-spacing: 1px;
            }}
            QLabel#muted {{
                color: {COLORS['muted']};
            }}
            QLabel#bodyText {{
                color: #e5e5e5;
                font-size: 13px;
                line-height: 1.4;
            }}
            QLabel#reviewBanner {{
                background: #303b2c;
                color: #c9f0a7;
                padding: 12px;
                border-radius: 7px;
                font-size: 15px;
                font-weight: 800;
            }}
            QFrame#card {{
                background: {COLORS['panel']};
                border: 1px solid {COLORS['border']};
                border-radius: 8px;
            }}
            QLineEdit {{
                background: {COLORS['panel2']};
                border: 1px solid #555;
                border-radius: 6px;
                padding: 11px;
                color: white;
                font-size: 14px;
            }}
            QPushButton {{
                background: #414141;
                color: white;
                border: 0;
                border-radius: 6px;
                padding: 10px 14px;
                font-weight: 700;
            }}
            QPushButton:hover {{ background: #555; }}
            QPushButton:disabled {{ background: #333; color: #777; }}
            QPushButton#primary {{
                background: {COLORS['green']};
                color: #101010;
            }}
            QPushButton#primary:hover {{ background: #94c65e; }}
            QTabWidget::pane {{
                border: 1px solid {COLORS['border']};
                border-radius: 8px;
                background: {COLORS['panel']};
            }}
            QTabBar::tab {{
                background: #303030;
                color: #bbb;
                padding: 10px 20px;
                margin-right: 3px;
                border-top-left-radius: 6px;
                border-top-right-radius: 6px;
            }}
            QTabBar::tab:selected {{
                background: {COLORS['panel']};
                color: white;
                border-bottom: 2px solid {COLORS['green']};
            }}
            QTableWidget {{
                background: {COLORS['panel']};
                alternate-background-color: #303030;
                gridline-color: #444;
                border: 0;
                selection-background-color: #3d6542;
            }}
            QHeaderView::section {{
                background: #353535;
                color: #ddd;
                padding: 8px;
                border: 0;
                font-weight: 700;
            }}
            QProgressBar {{
                background: #333;
                border: 0;
                border-radius: 4px;
                text-align: center;
            }}
            QProgressBar::chunk {{
                background: {COLORS['green']};
                border-radius: 4px;
            }}
            QScrollArea {{ border: none; }}
            QScrollBar:vertical {{
                background: #242424; width: 10px; margin: 0;
            }}
            QScrollBar:horizontal {{
                background: #242424; height: 10px; margin: 0;
            }}
            QScrollBar::handle {{ background: #555; border-radius: 4px; min-height: 24px; min-width: 24px; }}
            QScrollBar::handle:hover {{ background: #777; }}
            QScrollBar::add-line, QScrollBar::sub-line {{ width: 0; height: 0; }}
            QScrollBar::add-page, QScrollBar::sub-page {{ background: none; }}
            QSplitter::handle {{ background: #444; width: 3px; }}
        """)

        self.show_position()

    def metric_card(self, title, value):
        frame = QFrame()
        frame.setObjectName("card")
        layout = QVBoxLayout(frame)
        layout.setContentsMargins(12, 10, 12, 10)
        label = QLabel(title)
        label.setStyleSheet("color:#bdbdbd;font-size:11px;")
        number = QLabel(value)
        number.setStyleSheet("font-size:25px;font-weight:800;color:#c9f0a7;")
        layout.addWidget(label)
        layout.addWidget(number)
        frame.value_label = number
        return frame

    def _profile_registry_path(self):
        return self.project_dir / "player_profiles.json"

    def _load_profile_registry(self):
        path = self._profile_registry_path()
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except FileNotFoundError:
            return {"version": 1, "usernames": [], "last_username": ""}
        except (OSError, ValueError, RecursionError) as exc:
            raise RuntimeError(f"Cannot read {path.name}. It was left untouched. {exc}") from exc
        if (not isinstance(data, dict) or type(data.get("version")) is not int
                or data["version"] != 1 or not isinstance(data.get("usernames"), list)
                or not all(isinstance(n, str) and n.strip() for n in data["usernames"])
                or not isinstance(data.get("last_username"), str)):
            raise RuntimeError(f"Invalid or unsupported {path.name}. Restore a valid backup before saving.")
        data["usernames"] = list(dict.fromkeys(n.strip() for n in data["usernames"]))
        data["last_username"] = data["last_username"].strip()
        return data

    def _save_profile_registry(self, usernames=None, last_username=None):
        current = self._load_profile_registry()
        names = list(usernames if usernames is not None else current["usernames"])
        if last_username and not any(n.casefold() == last_username.casefold() for n in names):
            names.append(last_username)
        payload = dict(current, usernames=names,
                       last_username=last_username if last_username is not None else current["last_username"])
        if payload != current:
            _write_json_atomically(self._profile_registry_path(), payload)
        return payload

    def select_startup_profile(self):
        try:
            registry = self._load_profile_registry()
        except RuntimeError as exc:
            QMessageBox.warning(self, "Cannot open saved profiles", str(exc))
            return False
        names = registry["usernames"]
        last = registry["last_username"]
        if last and any(n.casefold() == last.casefold() for n in names):
            default_index = next(i for i, n in enumerate(names) if n.casefold() == last.casefold())
        else:
            default_index = 0
        choices = list(names) + ["+ Add another Chess.com username"]
        if choices:
            choice, ok = QInputDialog.getItem(self, "Choose Chess.com profile",
                "Select a saved profile or add a new username:", choices,
                default_index if names else len(choices)-1, False)
            if not ok:
                if names:
                    choice = names[default_index]
                else:
                    return False
            if choice == "+ Add another Chess.com username":
                return self.add_or_switch_profile(startup=True)
            return self._switch_to_profile(choice, startup=True)
        return self.add_or_switch_profile(startup=True)

    def _refresh_profile_switcher(self, registry=None):
        if not hasattr(self, "profile_switcher"):
            return
        if registry is None:
            # Cancel or failure: retain the last successfully loaded list.
            names = [self.profile_switcher.itemText(i) for i in range(self.profile_switcher.count())]
        else:
            names = registry["usernames"]
        self.profile_switcher.blockSignals(True)
        self.profile_switcher.clear()
        self.profile_switcher.addItems(names)
        idx = next((i for i, n in enumerate(names)
                    if n.casefold() == self.active_player_username.casefold()), -1)
        if idx >= 0:
            self.profile_switcher.setCurrentIndex(idx)
        self.profile_switcher.blockSignals(False)

    def _profile_switcher_changed(self, index):
        if index < 0:
            return
        username = self.profile_switcher.itemText(index).strip()
        if username and username.casefold() != self.active_player_username.casefold():
            self._switch_to_profile(username)

    def add_or_switch_profile(self, startup=False):
        username, ok = QInputDialog.getText(self, "Add / Switch Chess.com profile",
            "Enter a Chess.com username:", text=self.username_input.text().strip())
        if not ok or not username.strip():
            return False
        return self._switch_to_profile(username.strip(), startup=startup)

    def _switch_to_profile(self, username, startup=False):
        username = username.strip()
        paused = False
        try:
            if self.active_player_username and username.casefold() == self.active_player_username.casefold():
                self.username_input.setText(self.active_player_username)
                return True
            if self.active_player_username:
                if self._review_busy():
                    raise RuntimeError("Wait for the current game analysis to finish before switching profiles.")
                if self.fetch_worker is not None:
                    raise RuntimeError("Wait for the current game download before switching profiles.")
                answer = QMessageBox.question(self, "Switch player profile",
                    f"Switch from {self.active_player_username} to {username}?\n\n"
                    "Current Coach training will pause and resume when you return to this profile. Saved games remain intact.",
                    QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
                    QMessageBox.StandardButton.Yes)
                if answer != QMessageBox.StandardButton.Yes:
                    self.username_input.setText(self.active_player_username)
                    self._refresh_profile_switcher()
                    return False
                self._player_storage_dir(username)  # Validate before pausing any work.
                self._pause_coach_for_profile_switch()
                paused = True
            self._activate_player_profile(username)
            self.username_input.setText(username)
            if paused:
                self._clear_current_game_for_profile_switch()
            return True
        except Exception as exc:
            self.username_input.setText(self.active_player_username)
            self._refresh_profile_switcher()
            if paused:
                self.schedule_coach_sync()
            QMessageBox.warning(self, "Profile switch failed", str(exc))
            return False

    def _submit_profile(self, kind, task, callback, *args, **kwargs):
        if self._closing or kind in self._profile_jobs:
            return
        self._profile_request += 1
        token = (self._profile_generation, self.active_player_username.casefold(), self._profile_request)
        future = self._profile_pool.submit(task, *args, **kwargs)
        self._profile_jobs[kind] = (token, future, callback)
        self._profile_poll.start()

    def _poll_profile_jobs(self):
        for kind, (token, future, callback) in list(self._profile_jobs.items()):
            if self._closing or not future.done():
                continue
            if self._profile_jobs.get(kind, (None,))[0] != token:
                continue
            del self._profile_jobs[kind]
            if token[:2] != (self._profile_generation, self.active_player_username.casefold()):
                continue
            try:
                value = future.result()
            except Exception as exc:
                callback(None, str(exc) or type(exc).__name__)
            else:
                callback(value, "")
        if not self._profile_jobs:
            self._profile_poll.stop()

    def _review_busy(self):
        return self.worker is not None or "review" in self._profile_jobs

    def _detach_profile_jobs(self):
        # Never cancel an accepted game save. A pause is ordered after it,
        # reads its durable counters, and ignores an already completed cycle.
        self._profile_generation += 1
        self._waiting_archive = None
        self._profile_poll.stop()
        for kind, (_, future, _) in self._profile_jobs.items():
            if kind in ("settings", "plan", "info"):
                future.cancel()
        if (self._coach_cycle_running or "plan" in self._profile_jobs) and self.coach_sync_cycle_id:
            self._profile_pool.submit(self.player_performance_store.finish_cycle,
                                      self.active_player_username, self.coach_sync_cycle_id,
                                      len(self.coach_sync_failed), paused=True)
        self._profile_jobs.clear()

    def _pause_coach_for_profile_switch(self):
        # Save the queue before cancelling the in-flight game. Completed records
        # are never deleted. Old queued signals cannot update the new profile.
        self._detach_profile_jobs()
        self._coach_cycle_running = False
        self._coach_sync_scheduled = False
        for attr in ("coach_sync_fetch_worker", "coach_sync_analysis_worker"):
            worker = getattr(self, attr)
            if worker is None:
                continue
            setattr(self, attr, None)
            retire_worker(worker)
        self.coach_sync_queue = []
        self._coach_sync_current_item = None

    def _clear_current_game_for_profile_switch(self):
        if self.explain_active:
            self.stop_explain()
        if self.tactical_exploration:
            self.exit_tactical_exploration()
        effects = getattr(self, "_board_effects", None)
        if effects is not None:
            effects.reset()
        self.game = None
        self.moves = []
        self.move_index = 0
        self.pgn_text = None
        self._manual_review_context = None
        self.analysis_results = []
        self._tactical_scan = None
        self.current_game_metadata = {}
        self.current_game_training_puzzles = []
        self.chess_username = ""
        self.selected_review_row = -1
        self.user_color = chess.WHITE
        self.set_board_orientation()
        self.eval_bar.set_evaluation(None)
        self.moves_table.setRowCount(0)
        self.graph.set_values([])
        self.white_accuracy.value_label.setText("—")
        self.black_accuracy.value_label.setText("—")
        self.result_banner.setText("GAME REVIEW")
        self.move_detail_frame.findChild(QLabel, "sectionTitle").setText("SELECT A MOVE")
        self.move_detail.setText("Load a game for this profile to begin review.")
        if hasattr(self, "review_stats_table"):
            self.review_stats_table.setRowCount(0)
            self.review_stats_table.hide()
        self.summary_text.setText("No game loaded for this profile.")
        self.explain_button.setEnabled(False)
        self.position_lab_button.setEnabled(False)
        if hasattr(self, "analyze_button"):
            self.analyze_button.setEnabled(False)
        if hasattr(self, "tactics_button"):
            self.tactics_button.setEnabled(False)
        if hasattr(self, "opening_stats_button"):
            self.opening_stats_button.setEnabled(True)
        self.players_label.setText("Profile switched. Load a game for this player to begin review.")
        self.progress.setValue(0)
        self.progress.setFormat("No game loaded")
        self.refresh_training_button()
        self.show_position()

    def _player_storage_dir(self, username):
        clean = (username or "").strip()
        if not clean:
            raise ValueError("Enter a Chess.com username before using player-specific features.")
        # Keep the original spelling for display, but use a case-insensitive stable folder.
        normalized = clean.casefold()
        slug = re.sub(r"[^a-z0-9_-]+", "_", normalized).strip("_")
        if not slug:
            raise ValueError("That Chess.com username cannot be used as a profile name.")
        # Include a stable digest so punctuation-normalized usernames cannot collide.
        suffix = hashlib.sha256(normalized.encode("utf-8")).hexdigest()[:8]
        return self.player_data_root / f"{slug}_{suffix}"

    def _activate_player_profile(self, username, migrate_legacy=True):
        username = (username or "").strip()
        if not username:
            raise ValueError("Enter a Chess.com username first.")
        if self.active_player_username.casefold() == username.casefold():
            return False
        if self._review_busy():
            raise RuntimeError("Wait for the current game analysis to finish before switching accounts.")
        if self._coach_cycle_running or self.coach_sync_fetch_worker is not None or self._profile_jobs:
            raise RuntimeError("Wait for the current Coach check or training cycle before switching accounts.")
        folder = self._player_storage_dir(username)
        folder.mkdir(parents=True, exist_ok=True)

        # One-time, non-destructive migration of legacy single-player files for
        # the historical default account. Source files are copied, never moved/deleted.
        if migrate_legacy and LEGACY_OWNER and username.casefold() == LEGACY_OWNER.casefold():
            legacy = {
                "opening_performance_history.json": "opening_performance_history.json",
                "opening_repertoire.json": "opening_repertoire.json",
                "player_performance.json": "player_performance.json",
                "player_profile_snapshots.json": "player_profile_snapshots.json",
                "position_lab_variations.json": "position_lab_variations.json",
                "custom_training_puzzles.json": "custom_training_puzzles.json",
            }
            for source_name, target_name in legacy.items():
                source, target = self.project_dir / source_name, folder / target_name
                if source.is_file() and not target.exists():
                    if source_name == "player_performance.json":
                        try:
                            payload = json.loads(source.read_text(encoding="utf-8"))
                            rows = [row for row in payload.get("games", [])
                                    if str(row.get("username", "")).casefold() == username.casefold()]
                            if rows:
                                payload["games"] = rows
                                payload["username"] = username
                                # Keep only baseline keys that belong to the migrated rows.
                                keys = {str(row.get("game_key")) for row in rows}
                                base = payload.get("baseline", {})
                                base["game_keys"] = [key for key in base.get("game_keys", []) if key in keys]
                                base["completed_games"] = len(base["game_keys"])
                                payload["baseline"] = base
                                target.write_text(json.dumps(payload, indent=2), encoding="utf-8")
                        except Exception:
                            # Never overwrite a questionable legacy database.
                            pass
                    else:
                        shutil.copy2(source, target)

        # Commit the selection before changing any live account or game references.
        openings = OpeningPerformanceStore(folder / "opening_performance_history.json")
        repertoire = OpeningRepertoireStore(folder / "opening_repertoire.json")
        performance = PlayerPerformanceStore(folder / "player_performance.json")
        snapshots = PlayerProfileSnapshotStore(folder / "player_profile_snapshots.json")
        registry = self._save_profile_registry(last_username=username)
        self.opening_performance_store = openings
        self.opening_repertoire_store = repertoire
        self.player_performance_store = performance
        self.player_snapshot_store = snapshots
        self._profile_generation += 1
        self._snapshot_warning = ""
        self._cycle_saved = False
        self.active_player_username = username
        self._last_coach_check = 0.0
        self._last_coach_checked_text = ""
        self._archive_delay = ""
        self.coach_sync_total = 0
        self.coach_sync_completed = 0
        self.coach_sync_failed = []
        self.coach_sync_cycle_id = ""
        self._coach_plan = {}
        if hasattr(self, "opening_stats_button"):
            self.opening_stats_button.setEnabled(True)
            self.opening_stats_button.setToolTip(f"Opening statistics for {username}: manual reviews and Coach training.")
        if hasattr(self, "opening_repertoire_button"):
            self.opening_repertoire_button.setToolTip(f"Saved opening repertoire for {username}.")
        if hasattr(self, "game_status"):
            self.game_status.setText(f"GAME REVIEW · {username.upper()}")
        self._refresh_profile_switcher(registry)
        self.schedule_coach_sync()
        return True

    def activate_entered_player(self):
        username = self.username_input.text().strip()
        if not username:
            return
        if username.casefold() != self.active_player_username.casefold():
            self._switch_to_profile(username)

    def fetch_and_show_games(self):
        username = self.username_input.text().strip()
        if not username:
            QMessageBox.warning(self, "Chess.com username", "Enter your Chess.com username first.")
            return
        if username.casefold() != self.active_player_username.casefold():
            if not self._switch_to_profile(username):
                return
        else:
            self._activate_player_profile(username)
        if self.fetch_worker and self.fetch_worker.isRunning():
            return
        if self._review_busy():
            QMessageBox.information(self, "Analysis running", "Wait for the current review to finish.")
            return

        self.fetch_mode = "recent"
        self.fetch_username = username
        self.fetch_games_button.setEnabled(False)
        self.load_button.setEnabled(False)
        self.progress.setValue(0)
        self.progress.setFormat("Fetching latest Chess.com games… temporary failures retry automatically")
        self.fetch_worker = GameFetchWorker(
            "recent", username, parent=self,
            cache_path=self._player_storage_dir(username) / "recent_games.json",
        )
        self.fetch_worker.completed.connect(self.recent_games_fetched)
        self.fetch_worker.failed.connect(self.game_fetch_failed)
        self.fetch_worker.finished.connect(self.game_fetch_thread_finished)
        self.fetch_worker.start()

    def recent_games_fetched(self, games):
        if self._closing or (self.sender() is not None and self.sender() is not self.fetch_worker):
            return
        username = self.fetch_username
        dialog = QDialog(self)
        dialog.setWindowTitle(f"Latest games — {username}")
        dialog.resize(910, 580)
        layout = QVBoxLayout(dialog)
        if re.fullmatch(r"[a-zA-Z0-9_-]{2,30}", username):
            profile_link = QLabel(
                f'<a style="color:#b4db80" href="https://www.chess.com/member/{username.lower()}">'
                f'Open {username} on Chess.com</a>'
            )
            profile_link.setOpenExternalLinks(True)
            layout.addWidget(profile_link)
        summary = QLabel()
        layout.addWidget(summary)
        notice = QLabel()
        summary.setWordWrap(True)
        notice.setWordWrap(True)
        layout.addWidget(notice)
        game_list = QListWidget()
        layout.addWidget(game_list, 1)
        buttons = QHBoxLayout()
        review_btn = QPushButton("Review selected game")
        review_btn.setObjectName("primary")
        refresh_btn = QPushButton("Refresh")
        history_btn = QPushButton("Sync copied history")
        history_btn.setToolTip(
            "Open this player's Chess.com profile in a browser and press Ctrl+A, Ctrl+C. "
            "Click here to check up to five games against opponents' public archives. "
            "Only player names are used in requests. The copied page stays on this device."
        )
        close_btn = QPushButton("Close")
        buttons.addWidget(review_btn)
        buttons.addWidget(refresh_btn)
        buttons.addWidget(history_btn)
        buttons.addWidget(close_btn)
        layout.addLayout(buttons)
        refresh_worker = None
        dialog_done = False
        last_refresh = 0.0
        current_games = []
        populated = False
        last_result_cached = False
        try:
            trained_until = max((int(g.get("end_time") or 0)
                                 for g in self.player_performance_store.games()
                                 if isinstance(g, dict)), default=0)
        except (ValueError, RuntimeError, OSError, TypeError, AttributeError):
            trained_until = 0

        def populate(rows, from_coach=False):
            nonlocal current_games, last_refresh, populated, last_result_cached
            if dialog_done:
                return
            last_result_cached = bool(getattr(rows, "cached_only", False))
            status = getattr(rows, "status", "")
            previous_keys = {archive_game_key(g) for g in current_games}
            # Coach may return only the months in scope for training.
            rows = sort_games(list(rows[:50]) + list(current_games))[:50]
            additions = sum(archive_game_key(g) not in previous_keys for g in rows)
            message = ("Auto-check every 2 minutes. Missing a game? On the Chess.com profile page, "
                       "press Ctrl+A then Ctrl+C and choose Sync copied history.")
            new_on_refresh = populated and additions > 0
            if trained_until > (int(rows[0].get("end_time") or 0) if rows else 0):
                extra = "Coach has a newer result. Waiting for Chess.com to return the moves."
                status = " ".join(filter(None, (status, extra)))
            if new_on_refresh:
                message = f"{additions} added to this list. " + message
            populated = True
            notice.setText((status.rstrip(".") + ". " if status else "") + message)
            current_games = rows
            last_refresh = time.monotonic()
            current = game_list.currentItem()
            selected_key = current.data(int(Qt.ItemDataRole.UserRole) + 2) if current else None
            game_list.clear()
            for item in rows:
                white = item.get("white", {}).get("username", "White")
                black = item.get("black", {}).get("username", "Black")
                time_class = chesscom_time_class(item).replace("_", " ").title()
                end = item.get("end_time")
                date_text = datetime.fromtimestamp(int(end)).strftime("%d %b %Y %H:%M:%S") if end else "Date unknown"
                wr = item.get("white", {}).get("result", "")
                br = item.get("black", {}).get("result", "")
                result = "1-0" if wr == "win" else "0-1" if br == "win" else "½-½" if wr in ("agreed", "repetition", "stalemate", "insufficient", "timevsinsufficient", "50move") or br in ("agreed", "repetition", "stalemate", "insufficient", "timevsinsufficient", "50move") else "*"
                row = QListWidgetItem(f"{date_text}  |  {time_class}  |  {white} vs {black}  |  {result}")
                row.setData(Qt.ItemDataRole.UserRole, item.get("pgn", ""))
                row.setData(int(Qt.ItemDataRole.UserRole) + 1, archive_metadata(item))
                key = archive_game_key(item)
                row.setData(int(Qt.ItemDataRole.UserRole) + 2, key)
                game_list.addItem(row)
                if key == selected_key:
                    game_list.setCurrentItem(row)
            if new_on_refresh:
                game_list.scrollToTop()
            latest = datetime.fromtimestamp(int(rows[0].get("end_time") or 0)).strftime("%d %b %H:%M:%S") if rows and rows[0].get("end_time") else "none"
            if last_result_cached:
                summary.setText(f"{len(rows)} saved games · newest game: {latest} · live refresh unsuccessful")
            else:
                summary.setText(f"{len(rows)} available games · newest game: {latest} · checked {datetime.now().strftime('%H:%M:%S')}")
            review_btn.setEnabled(bool(rows))
            if (not last_result_cached and not from_coach and
                    (new_on_refresh or time.monotonic() - self._last_coach_check >= FOCUS_MIN_SECONDS)):
                self.schedule_coach_sync()

        def refresh_failed(message):
            nonlocal last_result_cached
            if dialog_done:
                return
            last_result_cached = True
            summary.setText("Showing the last successful result")
            notice.setText(f"Could not sync. {message}")

        def refresh_finished():
            nonlocal refresh_worker
            if dialog_done:
                return
            old = refresh_worker
            refresh_worker = None
            refresh_btn.setEnabled(True)
            history_btn.setEnabled(True)
            if old is not None:
                old.deleteLater()

        def copy_clicked():
            # Read once, on explicit click, on the GUI thread. Never monitor the clipboard.
            mime = QApplication.clipboard().mimeData()
            if mime is None or not (mime.hasHtml() or mime.hasText()):
                notice.setText("Copy the Game History section of this profile first.")
                return
            refresh(True, (mime.html(), mime.text()))

        def refresh(force=False, copied=None):
            nonlocal refresh_worker
            if dialog_done or self._closing or refresh_worker is not None:
                return
            if not force and time.monotonic() - last_refresh < FOCUS_MIN_SECONDS:
                return
            refresh_btn.setEnabled(False)
            history_btn.setEnabled(False)
            summary.setText("Checking the copied games against public archives…" if copied
                            else "Checking Chess.com for newly published games…")
            refresh_worker = GameFetchWorker(
                "history" if copied else "recent", copied or username, username=username, parent=dialog,
                cache_path=self._player_storage_dir(username) / "recent_games.json",
            )
            refresh_worker.completed.connect(populate, Qt.ConnectionType.QueuedConnection)
            refresh_worker.failed.connect(refresh_failed, Qt.ConnectionType.QueuedConnection)
            refresh_worker.finished.connect(refresh_finished, Qt.ConnectionType.QueuedConnection)
            refresh_worker.start()

        def review_selected():
            current = game_list.currentItem()
            if current is None:
                QMessageBox.information(dialog, "Select a game", "Choose a game first.")
                return
            if self._coach_cycle_running:
                QMessageBox.information(dialog, "Coach training", "Wait for the current Coach training cycle to finish before starting a manual review.")
                return
            dialog.selected_pgn = current.data(Qt.ItemDataRole.UserRole)
            dialog.selected_metadata = current.data(int(Qt.ItemDataRole.UserRole) + 1) or {}
            dialog.accept()

        populate(games)
        review_btn.clicked.connect(review_selected)
        game_list.itemDoubleClicked.connect(lambda _item: review_selected())
        close_btn.clicked.connect(dialog.reject)
        refresh_btn.clicked.connect(lambda: refresh(True))
        history_btn.clicked.connect(copy_clicked)
        timer = QTimer(dialog)
        timer.setInterval(POLL_MS)
        timer.timeout.connect(refresh)
        timer.start()
        self._recent_dialog_refresh = refresh
        self._recent_dialog_update = lambda rows: populate(rows, from_coach=True)
        try:
            accepted = dialog.exec() == QDialog.DialogCode.Accepted
        finally:
            dialog_done = True
            timer.stop()
            self._recent_dialog_refresh = None
            self._recent_dialog_update = None
            retire_worker(refresh_worker)
            dialog.deleteLater()
        if accepted and not self._closing:
            try:
                self.load_pgn_text(dialog.selected_pgn, username, metadata=dialog.selected_metadata)
                self.start_analysis()
            except Exception as exc:
                QMessageBox.critical(self, "Could not load game", str(exc))
        if not self._review_busy():
            self.progress.setFormat(f"Showing {len(current_games)} saved games · refresh unsuccessful" if last_result_cached
                                    else f"Fetched {len(current_games)} published games")

    def load_game(self):
        if self._review_busy():
            QMessageBox.information(self, "Analysis running", "Wait for the current review to finish.")
            return
        if self.fetch_worker and self.fetch_worker.isRunning():
            return
        url = self.url_input.text().strip()
        if not url:
            QMessageBox.warning(self, "Missing URL", "Enter a Chess.com username above, or paste a game URL here.")
            return

        username = self.username_input.text().strip()
        if not username:
            QMessageBox.warning(self, "Chess.com username", "Enter the username whose profile should own this game.")
            return
        if username.casefold() != self.active_player_username.casefold():
            if not self._switch_to_profile(username):
                return
        else:
            self._activate_player_profile(username)
        self.fetch_mode = "url"
        self.fetch_username = username
        self.load_button.setEnabled(False)
        self.fetch_games_button.setEnabled(False)
        self.progress.setValue(0)
        self.progress.setFormat("Downloading game in the background...")
        self.fetch_worker = GameFetchWorker(
            "url", url, username, parent=self,
            cache_path=self._player_storage_dir(username) / "recent_games.json",
        )
        self.fetch_worker.completed.connect(self.url_game_fetched)
        self.fetch_worker.failed.connect(self.game_fetch_failed)
        self.fetch_worker.finished.connect(self.game_fetch_thread_finished)
        self.fetch_worker.start()

    def url_game_fetched(self, item):
        if self._closing or (self.sender() is not None and self.sender() is not self.fetch_worker):
            return
        try:
            self.load_pgn_text(item["pgn"], self.fetch_username, metadata=archive_metadata(item))
        except Exception as exc:
            self.progress.setFormat("Game loading failed")
            QMessageBox.critical(self, "Could not load game", str(exc))

    def game_fetch_failed(self, message):
        if self._closing or (self.sender() is not None and self.sender() is not self.fetch_worker):
            return
        self.progress.setFormat("Game fetch failed")
        QMessageBox.critical(self, "Could not fetch games", message)

    def game_fetch_thread_finished(self):
        worker = self.sender()
        if worker is not None:
            worker.deleteLater()
            if worker is not self.fetch_worker:
                return
        analysis_running = self._review_busy()
        self.fetch_games_button.setEnabled(True)
        self.load_button.setEnabled(not analysis_running)
        self.fetch_worker = None
        self.fetch_mode = None
    def load_pgn_text(self, pgn_text, username="", metadata=None):
        game = chess.pgn.read_game(io.StringIO(pgn_text))
        if game is None:
            raise ValueError("Could not parse the selected game's PGN.")
        moves = list(game.mainline_moves())
        if not moves:
            raise ValueError("This game has no moves.")
        requested_username = (username or self.username_input.text()).strip()
        if not requested_username:
            raise ValueError("Enter the Chess.com username whose profile should receive this game.")
        if requested_username.casefold() != self.active_player_username.casefold():
            if self.active_player_username:
                raise RuntimeError("This game belongs to a different profile. Select that profile and load it again.")
            self._activate_player_profile(requested_username)
        effects = getattr(self, "_board_effects", None)
        if effects is not None:
            effects.reset()
        self.pgn_text, self.game, self.moves = pgn_text, game, moves
        self.current_game_metadata = metadata if isinstance(metadata, dict) else {}
        self.move_index = 0
        self.analysis_results = []
        self._tactical_scan = None
        self.current_game_training_puzzles = []
        self.selected_review_row = -1
        self.chess_username = self.active_player_username
        white = game.headers.get("White", "White")
        black = game.headers.get("Black", "Black")
        if self.chess_username and white.casefold() == self.chess_username.casefold():
            self.user_color = chess.WHITE
        elif self.chess_username and black.casefold() == self.chess_username.casefold():
            self.user_color = chess.BLACK
        else:
            self.user_color = chess.WHITE
        self.set_board_orientation()
        if self.explain_active:
            self.stop_explain()
        self.explain_button.setEnabled(False)
        if hasattr(self, "tactics_button"):
            self.tactics_button.setEnabled(False)
        if hasattr(self, "opening_stats_button"):
            self.opening_stats_button.setEnabled(True)
        self.refresh_training_button()
        result = game.headers.get("Result", "Unknown")
        self.players_label.setText(f"White: {white}    •    Black: {black}    •    Result: {result}    •    Your side: {'White' if self.user_color else 'Black'}")
        self.result_banner.setText("GAME LOADED  ·  Ready for review")
        self.analyze_button.setEnabled(True)
        self.position_lab_button.setEnabled(True)
        self.moves_table.setRowCount(0)
        self.graph.set_values([])
        self.white_accuracy.value_label.setText("—")
        self.black_accuracy.value_label.setText("—")
        self.move_detail.setText("Click Review game to start Stockfish. Then select any move for an explanation.")
        if hasattr(self, "review_stats_table"):
            self.review_stats_table.setRowCount(0)
            self.review_stats_table.hide()
        self.summary_text.setText(f"Loaded {len(moves)} half-moves. Start the review to see move quality, evaluation changes, and recommendations.")
        self.progress.setValue(0)
        self.progress.setFormat(f"{len(moves)} half-moves loaded")
        self.show_position()

    def _saved_variations_for_fen(self, fen):
        """Return valid saved branches for an exact Position Lab root FEN."""
        if not self.active_player_username:
            return []
        store_path = self._player_storage_dir(self.active_player_username) / "position_lab_variations.json"
        if not store_path.is_file():
            return []
        try:
            payload = json.loads(store_path.read_text(encoding="utf-8"))
        except (OSError, ValueError, RecursionError):
            return []
        if not isinstance(payload, dict) or not isinstance(payload.get("positions"), list):
            return []
        for position in payload["positions"]:
            if isinstance(position, dict) and position.get("root_fen") == fen:
                variations = position.get("variations", [])
                if not isinstance(variations, list):
                    return []
                return [
                    variation for variation in variations
                    if isinstance(variation, dict)
                    and isinstance(variation.get("moves"), list)
                ]
        return []

    def open_position_lab(self):
        """Open an isolated variation workspace from the currently displayed game position."""
        if self.game is None:
            QMessageBox.information(
                self, "Load a game first",
                "Load a Chess.com game before opening Position Lab."
            )
            return
        if self.explain_active:
            QMessageBox.information(
                self, "Stop Explain first",
                "Stop Explain Mode before opening Position Lab so the starting position "
                "comes from the original game, not an explanation variation."
            )
            return

        board = self.game.board()
        for move in self.moves[:self.move_index]:
            board.push(move)

        original_move = self.moves[self.move_index] if self.move_index < len(self.moves) else None
        white_name = self.game.headers.get("White", "White")
        black_name = self.game.headers.get("Black", "Black")
        move_context = (
            f"Position {self.move_index} / {len(self.moves)}"
            + (f" · Next game move: {board.san(original_move)}" if original_move else " · Final position")
        )
        source_label = f"{white_name} vs {black_name}  |  {move_context}"
        dialog = AnnotatedPositionLabDialog(
            board,
            original_move=original_move,
            white_at_bottom=(self.user_color == chess.WHITE),
            source_label=source_label,
            parent=self,
            variation_store_path=self._player_storage_dir(self.active_player_username) / "position_lab_variations.json",
        )
        try:
            dialog.exec()
        finally:
            dialog.deleteLater()
        # Saving a branch happens inside the dialog. Refresh the same game
        # position immediately so its 🥸 marker appears without reloading the game.
        self.show_position()

    def set_board_orientation(self):
        self.eval_bar.set_orientation(self.user_color == chess.WHITE)
        files = "abcdefgh" if self.user_color == chess.WHITE else "hgfedcba"
        ranks = list(range(8, 0, -1)) if self.user_color == chess.WHITE else list(range(1, 9))
        for labels in (self.top_file_coordinate_labels, self.file_coordinate_labels):
            for i, label in enumerate(labels):
                label.setText(files[i])
        if hasattr(self, "best_move_overlay"):
            self.best_move_overlay.set_orientation(self.user_color == chess.WHITE)
        if hasattr(self, "classification_overlay"):
            self.classification_overlay.set_orientation(self.user_color == chess.WHITE)
        for i, label in enumerate(self.rank_coordinate_labels):
            label.setText(str(ranks[i]))
        for i, label in enumerate(self.rank_coordinate_labels_right):
            label.setText(str(ranks[i]))

    def start_analysis(self):
        if self._coach_cycle_running or "plan" in self._profile_jobs:
            QMessageBox.information(self, "Coach training in progress", "Wait for automatic Coach training to finish before starting a manual Stockfish review.")
            return
        if not self.pgn_text:
            QMessageBox.warning(self, "No game", "Load a game first.")
            return
        if self._review_busy():
            return
        if self.explain_active:
            self.stop_explain()
        self.analyze_button.setEnabled(False)
        self.load_button.setEnabled(False)
        self.analysis_results = []
        self._tactical_scan = None
        self.eval_bar.set_evaluation(None)
        self.current_game_training_puzzles = []
        if hasattr(self, "tactics_button"):
            self.tactics_button.setEnabled(False)
        self.refresh_training_button()
        self.progress.setValue(0)
        if hasattr(self, "review_stats_table"):
            self.review_stats_table.setRowCount(0)
            self.review_stats_table.hide()
        self.summary_text.setText("Review in progress…")
        self.white_accuracy.value_label.setText("—")
        self.black_accuracy.value_label.setText("—")
        self.progress.setFormat("Starting Stockfish review...")
        self.worker = AnalysisWorker(self.pgn_text, self)
        self._manual_review_context = (self.active_player_username.casefold(), self.pgn_text)
        self.worker.progress.connect(self.update_progress)
        self.worker.completed.connect(self.analysis_finished)
        self.worker.failed.connect(self.analysis_failed)
        self.worker.finished.connect(self._study_worker_finished)
        self.worker.start()

    def _study_worker_finished(self):
        """Release only the completed task, even if another has already started."""
        finished = self.sender()
        if finished is None:
            return
        if finished is self.worker:
            self.worker = None
        elif finished is self.explain_worker:
            self.explain_worker = None
        finished.deleteLater()

    def update_progress(self, current, total, message):
        if self._closing or (self.sender() is not None and self.sender() is not self.worker):
            return
        self.progress.setValue(int(current * 100 / max(1, total)))
        self.progress.setFormat(f"{message}  ·  {current}/{total}")

    def analysis_finished(self, results):
        if self._closing or (self.sender() is not None and self.sender() is not self.worker):
            return
        if getattr(self, "_manual_review_context", None) != (self.active_player_username.casefold(), self.pgn_text):
            return
        if results and self.game is not None and self.player_performance_store is not None:
            self.progress.setFormat("Saving game review…")
            self._submit_profile(
                "review", _store_review, self._review_saved,
                self.player_performance_store, self.player_snapshot_store, self.active_player_username,
                self.pgn_text or "", deepcopy(results), deepcopy(self.current_game_metadata),
                opening=(self.opening_performance_store, dict(self.game.headers),
                         "White" if self.user_color == chess.WHITE else "Black"))
            self._pending_review = results
            return
        self._display_analysis(results)

    def _review_saved(self, outcome, error):
        results, self._pending_review = self._pending_review, None
        if self._manual_review_context != (self.active_player_username.casefold(), self.pgn_text):
            return
        count, warning, error, opening_error = outcome or (0, "", error, error)
        if not error:
            self._snapshot_warning = warning
            self.personalized_coach_button.setToolTip(
                f"Coach profile updated: {count} reviewed games saved for {self.active_player_username}.")
        self.opening_stats_button.setEnabled(True)
        self.opening_stats_button.setToolTip(
            f"Could not save opening metrics for this review: {opening_error}" if opening_error else
            "Opening Performance Lab updated with this completed review. "
            "Open to filter your reviewed games by opening, time control and side.")
        self._display_analysis(results)
        if error:
            QMessageBox.warning(self, "Personalized Coach could not save this review",
                                f"The review completed, but the Coach profile was not updated.\n\n{error}")
        elif warning:
            QMessageBox.warning(self, "Coach snapshot unavailable",
                                f"Game saved. Snapshot history could not be updated.\n\n{warning}")

    def _display_analysis(self, results):
        self.analysis_results = results
        self._tactical_scan = None
        if hasattr(self, "tactics_button"):
            self.tactics_button.setEnabled(bool(results))
        self.analyze_button.setEnabled(True)
        self.load_button.setEnabled(True)
        self.progress.setValue(100)
        self.progress.setFormat(f"Review complete · {len(results)} plies analyzed")
        white_losses = [x["expected_points_lost"] for x in results if x["player"] == "White"]
        black_losses = [x["expected_points_lost"] for x in results if x["player"] == "Black"]
        white_cpl = [x.get("centipawn_loss") for x in results if x["player"] == "White"]
        black_cpl = [x.get("centipawn_loss") for x in results if x["player"] == "Black"]
        wa = accuracy_summary(x for x in results if x["player"] == "White")["score"]
        ba = accuracy_summary(x for x in results if x["player"] == "Black")["score"]
        self.white_accuracy.value_label.setText(format_percentage(wa))
        self.black_accuracy.value_label.setText(format_percentage(ba))

        icons = {}
        self.moves_table.setRowCount(len(results))
        for row, item in enumerate(results):
            values = [
                str(item["move_number"]) + ("." if item["player"] == "White" else "..."),
                item["player"],
                item["played_move"],
                item["classification"],
                format_centipawns(item.get("centipawn_loss"))
            ]
            for col, value in enumerate(values):
                cell = QTableWidgetItem(value)
                cell.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
                if col == 3:
                    color = {
                        "Best": "#8cc66a",
                        "Excellent": "#a8cf7a",
                        "Good": "#d4d47b",
                        "Inaccuracy": "#e5b45b",
                        "Mistake": "#e58b45",
                        "Blunder": "#e05252",
                        "Brilliant": "#36c9a0",
                        "Great": "#64b5f6",
                        "Miss": "#e05252",
                        "Book": "#9b8be8",
                        "Tricky": "#d6a6ff"
                    }.get(item["classification"], "#dddddd")
                    cell.setForeground(QColor(color))
                    cell.setFont(QFont("Segoe UI", 9, QFont.Weight.Bold))
                    if value not in icons:
                        icons[value] = QIcon(classification_icon_pixmap(value, 22))
                    cell.setIcon(icons[value])
                self.moves_table.setItem(row, col, cell)

        self.graph.set_values([0.0] + [x["evaluation"] for x in results])
        self.result_banner.setText("REVIEW COMPLETE  ·  Select a move to explore the game")
        white_average_loss = average_expected_score_loss(white_losses)
        black_average_loss = average_expected_score_loss(black_losses)
        white_average_cpl = average_centipawn_loss(white_cpl)
        black_average_cpl = average_centipawn_loss(black_cpl)
        published_white = published_accuracy(self.current_game_metadata, "white")
        published_black = published_accuracy(self.current_game_metadata, "black")
        reference_text = ""
        if published_white is not None or published_black is not None:
            reference_text = (
                f"Chess.com published reference — White: {format_percentage(published_white)} · "
                f"Black: {format_percentage(published_black)}\n"
            )
            if wa is not None and published_white is not None:
                reference_text += f"White estimate difference: {abs(wa - published_white):.1f} percentage points\n"
            if ba is not None and published_black is not None:
                reference_text += f"Black estimate difference: {abs(ba - published_black):.1f} percentage points\n"
            reference_text += "\n"
        if published_white is not None and wa is not None:
            old = phoenix_centipawn_accuracy(white_cpl)
            if old is not None:
                reference_text += f"White previous-formula error: {abs(old-published_white):.1f} pp; v2 error: {abs(wa-published_white):.1f} pp\n"
        if published_black is not None and ba is not None:
            old = phoenix_centipawn_accuracy(black_cpl)
            if old is not None:
                reference_text += f"Black previous-formula error: {abs(old-published_black):.1f} pp; v2 error: {abs(ba-published_black):.1f} pp\n"
        if not reference_text:
            reference_text = "Chess.com published reference unavailable for this game.\n"
        if hasattr(self, "review_stats_table"):
            headers = dict(self.game.headers) if self.game is not None else {}
            stats = review_summary_rows(results, headers, self.current_game_metadata)
            table = self.review_stats_table
            table.setHorizontalHeaderLabels(["Review metric", str(headers.get("White","White")), str(headers.get("Black","Black"))])
            table.setRowCount(len(stats))
            for ri, row_values in enumerate(stats):
                for ci, value in enumerate(row_values):
                    cell = QTableWidgetItem(str(value))
                    if ci > 0:
                        cell.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
                    if row_values[0] in CLASSIFICATION_ICON_STYLES:
                        cell.setForeground(QColor(CLASSIFICATION_ICON_STYLES[row_values[0]][0]))
                        if ci == 0:
                            cell.setIcon(QIcon(classification_icon_pixmap(row_values[0], 19)))
                    table.setItem(ri,ci,cell)
            table.resizeRowsToContents()
            table.setFixedHeight(table.horizontalHeader().height() + sum(table.rowHeight(i) for i in range(len(stats))) + 8)
            table.show()
        self.summary_text.setText(
            "YOUR GAME AT A GLANCE\n\n"
            f"White Phoenix accuracy estimate: {format_percentage(wa)}\n"
            f"Black Phoenix accuracy estimate: {format_percentage(ba)}\n\n"
            f"{reference_text}"
            f"White average centipawn loss: {format_centipawns(white_average_cpl)}\n"
            f"Black average centipawn loss: {format_centipawns(black_average_cpl)}\n\n"
            f"White average expected-score loss per move: {format_percentage_points(white_average_loss)}\n"
            f"Black average expected-score loss per move: {format_percentage_points(black_average_loss)}\n\n"
            "HOW TO READ THIS REVIEW\n"
            "• CPL (centipawn loss) compares the best move and the played move from the same starting position.\n"
            "• Lower average CPL means your moves gave up less engine evaluation.\n"
            "• Best / Excellent / Good / Inaccuracy / Mistake / Blunder labels continue to use the expected-points model shown in each move detail.\n\n"
            "PHOENIX POSITION-SENSITIVE ACCURACY V2\n"
            "Move quality uses a public win-chance curve and same-position engine scores. "
            "The game estimate blends mean move quality with a root-mean-square loss score to give larger mistakes more weight.\n\n"
            "ADVANCED STATISTICS\n"
            "Opening: first 10 full moves. Endgame: queens off and low non-pawn material. "
            "Tactical opportunities: engine-preferred captures, checks, only-good moves, or missed wins. "
            "Strategy: quiet middlegame decisions (a proxy, not a full strategic assessment). "
            "Time: measured PGN clocks only. Game rating: experimental opponent-anchored estimate using relative accuracy and the result; not a validated Elo rating.\n\n"
            "IMPORTANT LIMITATION\n"
            "Phoenix targets depth 18 for manual reviews and depth 16 for automatic Coach training, with deeper checks at critical positions and bounded search times. Actual depth may be lower when the time limit is reached. Chess.com does not publish the exact CAPS2 calculation, so numerical agreement cannot be guaranteed. Coach recomputes v2 from available saved move data. Legacy opening summaries without move data remain labelled separately."
        )
        self.tabs.setCurrentIndex(0)
        if results:
            self.show_move_detail(0)
        self.refresh_current_game_training_puzzles()
        self.refresh_training_button()


    def build_training_puzzles(self):
        """Build temporary puzzles from the currently analysed game's mistakes."""
        if self.game is None or not self.moves or not self.analysis_results:
            return []
        eligible = {"Inaccuracy", "Mistake", "Blunder", "Miss"}
        puzzles = []
        board = self.game.board()
        game_key = hashlib.sha256((self.pgn_text or "").encode("utf-8")).hexdigest()
        white_name = self.game.headers.get("White", "White")
        black_name = self.game.headers.get("Black", "Black")
        game_date = self.game.headers.get("Date", "Unknown date")
        source_game = f"{white_name} vs {black_name} ({game_date})"

        for move, item in zip(self.moves, self.analysis_results):
            # Build puzzles from mistakes by BOTH players. These puzzles belong
            # only to the currently analysed game and are never written to disk.
            mover = board.turn
            if (item.get("classification") in eligible
                    and not item.get("played_is_best")
                    and item.get("best_move_uci")):
                try:
                    best = chess.Move.from_uci(item["best_move_uci"])
                    if best in board.legal_moves:
                        puzzles.append({
                            "puzzle_id": f"{game_key}:{item.get('ply', len(puzzles) + 1)}",
                            "game_key": game_key,
                            "source_kind": "review",
                            "source_game": source_game,
                            "fen": board.fen(),
                            "orientation": mover,
                            "best_move_uci": best.uci(),
                            "best_move": item.get("best_move", board.san(best)),
                            "best_line": item.get("best_line", item.get("best_move", board.san(best))),
                            "best_line_uci": item.get("best_line_uci", [best.uci()]),
                            "best_line_plies": item.get(
                                "best_line_plies", len(item.get("best_line_uci") or [best.uci()])
                            ),
                            "played_move": item.get("played_move", board.san(move)),
                            "classification": item.get("classification", "Mistake"),
                            "move_number": item.get("move_number", board.fullmove_number),
                            "player": item.get("player", "White" if mover else "Black"),
                            "centipawn_loss": item.get("centipawn_loss"),
                            "why": self.explain_best_move(item),
                        })
                except (ValueError, TypeError):
                    pass
            board.push(move)
        return puzzles

    def refresh_current_game_training_puzzles(self):
        """Refresh the in-memory puzzle collection for the current analysed game."""
        self.current_game_training_puzzles = self.build_training_puzzles()
        return list(self.current_game_training_puzzles)

    def get_training_puzzles(self):
        """Return only the in-memory puzzles built for the current analysed game."""
        if self.game is None or not self.moves or not self.analysis_results:
            return []
        return list(self.current_game_training_puzzles)

    def refresh_training_button(self):
        if not hasattr(self, "training_button"):
            return
        game_count = len(self.get_training_puzzles())
        # Imported puzzles are loaded by TrainingGeneratorDialog from its own
        # persistent bank. The main window only knows about current-game puzzles.
        self.training_button.setEnabled(True)
        if game_count:
            self.training_button.setText(
                f"♟  Custom Training Generator ({game_count} current-game puzzles)"
            )
        else:
            self.training_button.setText("♟  Custom Training Generator")

    def open_training_mode(self):
        if not self._ensure_active_lab_profile():
            return
        username = self.active_player_username
        puzzles = self.get_training_puzzles()
        generator = TrainingGeneratorDialog(
            puzzles, self.user_color, self,
            custom_bank_path=self._player_storage_dir(username) / "custom_training_puzzles.json",
        )
        try:
            if generator.exec() != QDialog.DialogCode.Accepted:
                return
            selected_puzzles = generator.selected_puzzles()
        finally:
            generator.deleteLater()
        if not selected_puzzles:
            return

        training_modes = [
            "Standard — solve the first move, then review Stockfish's line",
            "Full Line — you play every move; Phoenix plays the opponent's replies",
        ]
        selected_mode, accepted = QInputDialog.getItem(
            self,
            "Choose Training Mode",
            "How would you like to practise this session?",
            training_modes,
            0,
            False,
        )
        if not accepted:
            return
        training_mode = "full_line" if selected_mode.startswith("Full Line") else "guided"
        training_dialog = TrainingDialog(
            selected_puzzles, self.user_color, self, training_mode=training_mode
        )
        training_dialog.exec()

    def _ensure_active_lab_profile(self):
        """Use the same full switch procedure as the profile dropdown."""
        username = self.username_input.text().strip() or self.active_player_username
        if not username:
            QMessageBox.warning(self, "Chess.com username", "Enter a username first.")
            return False
        if username.casefold() != self.active_player_username.casefold():
            return self._switch_to_profile(username)
        return True

    def open_opening_repertoire_lab(self):
        """Open only the currently selected account's saved repertoire."""
        try:
            if not self._ensure_active_lab_profile():
                return
            username = self.active_player_username
            expected = self._player_storage_dir(username) / "opening_repertoire.json"
            if self.opening_repertoire_store is None or self.opening_repertoire_store.path != expected:
                raise RuntimeError("The active repertoire store does not match this profile.")
            dialog = OpeningRepertoireDialog(self.opening_repertoire_store, self)
            dialog.setWindowTitle(f"Phoenix — Opening Repertoire Lab · {username}")
            dialog.exec()
        except Exception as exc:
            QMessageBox.critical(
                self, "Opening Repertoire Lab could not open",
                f"Phoenix could not safely open your repertoire:\n{exc}\n\n"
                "Your existing game reviews and training data have not been changed."
            )

    def _set_coach_training_status(self, text, active=False, tooltip=None):
        button = getattr(self, "coach_training_indicator", None)
        if button is None:
            return
        button.setText(("● " if active else "○ ") + text)
        button.setEnabled(active)
        button.setStyleSheet("QPushButton { text-align:left; color:%s; background:%s; border:1px solid %s; padding:7px 10px; border-radius:6px; }" % ("#ffe39a" if active else "#c9f0a7", "#403923" if active else "#303b2a", "#a88739" if active else "#587a42"))
        button.setToolTip(tooltip or text)

    def _on_application_state_changed(self, state):
        if self._closing or state != Qt.ApplicationState.ApplicationActive:
            return
        if self._recent_dialog_refresh:
            self._recent_dialog_refresh()
        if time.monotonic() - self._last_coach_check >= FOCUS_MIN_SECONDS:
            self.schedule_coach_sync()

    def schedule_coach_sync(self):
        if (self._closing or not self.active_player_username or self._coach_sync_scheduled
                or self._coach_cycle_running or self.coach_sync_fetch_worker is not None
                or "settings" in self._profile_jobs or "plan" in self._profile_jobs
                or self._waiting_archive is not None):
            return
        self._coach_sync_scheduled = True
        QTimer.singleShot(1200, self.start_coach_sync)

    def start_coach_sync(self):
        self._coach_sync_scheduled = False
        username = self.active_player_username
        if self._closing or not username or self.player_performance_store is None:
            return
        if (self._coach_cycle_running or self.coach_sync_fetch_worker is not None
                or "settings" in self._profile_jobs or "plan" in self._profile_jobs
                or self._waiting_archive is not None):
            return
        if self._review_busy():
            return  # Periodic check will retry; never run two Stockfish reviews.
        self.coach_sync_active_username = username
        self._last_coach_check = time.monotonic()
        self._set_coach_training_status("Checking published games…", False, "Automatic archive check; Stockfish training has not started.")
        self._submit_profile("settings", self.player_performance_store.fetch_settings,
                             self._begin_coach_fetch, username, self.player_snapshot_store)

    def _begin_coach_fetch(self, settings, error):
        if error:
            self.coach_sync_fetch_failed(error)
            return
        fresh, floor, self._snapshot_warning = settings
        username = self.active_player_username
        self.coach_sync_fetch_worker = GameFetchWorker(
            "coach_sync", username, limit=BASELINE_LIMIT if fresh else None,
            since_end_time=floor, parent=self,
            cache_path=self._player_storage_dir(username) / "recent_games.json",
        )
        self.coach_sync_fetch_worker.completed.connect(self.coach_sync_games_fetched)
        self.coach_sync_fetch_worker.failed.connect(self._coach_sync_fetch_error)
        self.coach_sync_fetch_worker.finished.connect(self.coach_sync_fetch_finished)
        self.coach_sync_fetch_worker.start()

    def _persist_coach_sync_cycle(self, status):
        # Last successful commit normally includes the final status. Only a
        # failed or unavailable last game needs a separate progress update.
        self._submit_profile("finish", self.player_performance_store.finish_cycle,
                             self._cycle_finished, self.active_player_username,
                             self.coach_sync_cycle_id, len(self.coach_sync_failed),
                             paused=status == "partial")

    def _refresh_coach_baseline(self):
        # Explicit repair only. Normal completion stages this in commit_review.
        if self.player_performance_store:
            self._submit_profile("baseline", self.player_performance_store.refresh_baseline,
                                 self._baseline_refreshed, self.active_player_username)

    def _baseline_refreshed(self, _, error):
        if error:
            self.coach_sync_fetch_failed(error)

    def coach_sync_games_fetched(self, games):
        if self.sender() is not None and self.sender() is not self.coach_sync_fetch_worker:
            return
        if (self._closing or self._coach_cycle_running or "plan" in self._profile_jobs
                or self.coach_sync_active_username.casefold() != self.active_player_username.casefold()):
            return
        self._last_coach_checked_text = datetime.now().strftime("%d %b %H:%M:%S")
        self._archive_delay = games.status if getattr(games, "pending_publication", False) else ""
        if self._recent_dialog_update and self.fetch_username.casefold() == self.active_player_username.casefold():
            self._recent_dialog_update(games)
        # If a manual review began during the network wait, include its
        # committed result in the plan before assigning another engine job.
        self._waiting_archive = deepcopy(list(games))
        self._plan_waiting_archive()

    def _plan_waiting_archive(self):
        if self._closing or self._waiting_archive is None:
            return
        if self._review_busy():
            QTimer.singleShot(250, self._plan_waiting_archive)
            return
        games, self._waiting_archive = self._waiting_archive, None
        self.coach_sync_cycle_id = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        self.coach_sync_cycle_started_at = datetime.now(timezone.utc).isoformat(timespec="seconds")
        self._submit_profile("plan", self.player_performance_store.prepare_cycle,
                             self._cycle_prepared, self.active_player_username, games,
                             self.coach_sync_cycle_id, self.coach_sync_cycle_started_at)

    def _cycle_prepared(self, plan, error):
        if error:
            self.coach_sync_fetch_failed(error)
            return
        if plan is not None:
            self._coach_plan = plan
            self.coach_sync_queue = plan["queue"]
            self._coach_sync_all_pending_keys = plan["pending_game_keys"]
            self.coach_sync_total = len(self._coach_sync_all_pending_keys)
            self.coach_sync_completed = 0
            self.coach_sync_failed = []
            self._coach_sync_completed_keys = []
            self._cycle_saved = False
        if plan is None or not self.coach_sync_total:
            self._set_coach_training_status(
                "Waiting for game moves" if self._archive_delay else "No new published games", False,
                self._archive_delay or f"Last checked {self._last_coach_checked_text}. No Stockfish analysis was needed.")
            return
        self._coach_cycle_running = True
        self._set_coach_training_status(f"Training 0/{self.coach_sync_total}", True)
        self._start_next_coach_sync_game()

    def _coach_sync_fetch_error(self, message):
        if not self._closing and self.sender() is self.coach_sync_fetch_worker:
            self.coach_sync_fetch_failed(message)

    def coach_sync_fetch_failed(self, message):
        self._set_coach_training_status("Sync failed · auto retry", False, message)
        self._last_coach_check = time.monotonic()

    def coach_sync_fetch_finished(self):
        if self.sender() is not None and self.sender() is not self.coach_sync_fetch_worker:
            return
        worker = self.coach_sync_fetch_worker
        self.coach_sync_fetch_worker = None
        if worker is not None:
            worker.deleteLater()

    def _start_next_coach_sync_game(self):
        if (self._closing or not self._coach_cycle_running or self.coach_sync_analysis_worker is not None
                or "game" in self._profile_jobs or "finish" in self._profile_jobs):
            return
        if self.coach_sync_active_username.casefold() != self.active_player_username.casefold():
            self._coach_cycle_running = False
            return
        if self._review_busy():
            QTimer.singleShot(1500, self._start_next_coach_sync_game)
            return
        if not self.coach_sync_queue:
            self._finish_coach_sync_cycle()
            return
        item = self.coach_sync_queue.pop(0)
        self._coach_sync_current_item = item
        self._set_coach_training_status(f"Training {self.coach_sync_completed}/{self.coach_sync_total}", True)
        self.coach_sync_analysis_worker = AnalysisWorker(item["pgn"], self, background=True)
        self.coach_sync_analysis_worker.completed.connect(self.coach_sync_game_completed)
        self.coach_sync_analysis_worker.failed.connect(self.coach_sync_game_failed)
        self.coach_sync_analysis_worker.finished.connect(self.coach_sync_analysis_finished)
        self.coach_sync_analysis_worker.start()

    def coach_sync_game_completed(self, results):
        if self.sender() is not None and self.sender() is not self.coach_sync_analysis_worker:
            return
        item = getattr(self, "_coach_sync_current_item", None)
        if self._closing:
            return
        if not item or not results:
            self.coach_sync_failed.append("A fetched game returned no analysis results.")
            return
        if not self._coach_cycle_running or "game" in self._profile_jobs:
            return
        self._saving_game_key = item["key"]
        self._saving_final = not self.coach_sync_queue
        self._submit_profile(
            "game", _store_review, self._coach_game_saved, self.player_performance_store,
            self.player_snapshot_store, self.coach_sync_active_username, item["pgn"],
            deepcopy(results), deepcopy(item["metadata"]), cycle_id=self.coach_sync_cycle_id,
            key=item["key"], failed=len(self.coach_sync_failed), final=self._saving_final)

    def _coach_game_saved(self, outcome, error):
        if not self._coach_cycle_running:
            return
        if error:
            self.coach_sync_failed.append(error)
        else:
            count, self._snapshot_warning, _, _ = outcome
            self.coach_sync_completed += 1
            self._coach_sync_completed_keys.append(self._saving_game_key)
            self._cycle_saved = self._saving_final
            self.personalized_coach_button.setToolTip(f"{count} unique games trained for {self.active_player_username}.")
            self._set_coach_training_status(f"Training {self.coach_sync_completed}/{self.coach_sync_total}", True)
        if self.coach_sync_analysis_worker is None:
            QTimer.singleShot(0, self._start_next_coach_sync_game)

    def coach_sync_game_failed(self, message):
        if self.sender() is None or self.sender() is self.coach_sync_analysis_worker:
            self.coach_sync_failed.append(message)

    def coach_sync_analysis_finished(self):
        if self.sender() is not None and self.sender() is not self.coach_sync_analysis_worker:
            return
        worker = self.coach_sync_analysis_worker
        self.coach_sync_analysis_worker = None
        self._coach_sync_current_item = None
        if worker is not None:
            worker.deleteLater()
        if self._coach_cycle_running and not self._closing and "game" not in self._profile_jobs:
            QTimer.singleShot(0, self._start_next_coach_sync_game)

    def _finish_coach_sync_cycle(self):
        if self._cycle_saved:
            self._cycle_finished(None, "")
        else:
            partial = self.coach_sync_completed < self.coach_sync_total or self.coach_sync_failed
            self._persist_coach_sync_cycle("partial" if partial else "completed")

    def _cycle_finished(self, _, error):
        self._coach_cycle_running = False
        if error:
            self.coach_sync_failed.append(error)
        total, done = self.coach_sync_total, self.coach_sync_completed
        partial = done < total or bool(self.coach_sync_failed)
        self._set_coach_training_status(
            f"Pending · {done}/{total} trained" if partial else f"Training complete · {done}/{total}",
            False, "Unfinished games will be retried automatically." if partial else "All games in this cycle are saved.")

    def show_coach_training_info(self):
        if self.player_performance_store is None:
            self._show_training_info((0, None), "")
            return
        self._submit_profile("info", self.player_performance_store.training_info, self._show_training_info)

    def _show_training_info(self, data, error):
        if error:
            QMessageBox.warning(self, "Coach data unavailable", error)
            return
        username = self.active_player_username or "No profile selected"
        trained, state = data
        if self._coach_cycle_running:
            detail = f"Current cycle: {self.coach_sync_completed}/{self.coach_sync_total} trained."
        elif isinstance(state, dict) and state:
            detail = f"Last cycle: {state.get('completed', 0)}/{state.get('total', 0)} trained ({state.get('status', 'unknown')})."
        else:
            detail = "No training cycle has started."
        if self.coach_sync_fetch_worker is not None:
            detail += "\nChecking the public archive now."
        if self._last_coach_checked_text:
            detail += f"\nLast successful archive check: {self._last_coach_checked_text}"
        if self._archive_delay:
            detail += "\n" + self._archive_delay
        if self._snapshot_warning:
            detail += f"\nProfile history update failed: {self._snapshot_warning}"
        if self.coach_sync_failed:
            detail += f"\nLast training issue: {self.coach_sync_failed[-1]}"
        QMessageBox.information(self, "Coach training progress",
            f"Profile: {username}\n\nTotal unique games trained: {trained}\n\n{detail}\n\n"
            "X/Y = completed games / eligible untrained games in this cycle. "
            "The initial baseline is at most 100 completed games. Subsequent cycles include new games and unfinished backlog. "
            "Phoenix checks on launch, on return to the app, and every 2 minutes. Chess.com's public archive may publish a completed game later than its website.")

    def _open_coach_practice(self, puzzles, parent):
        modes = ["Standard — solve first move", "Full Line — solve every move for your side"]
        mode, accepted = QInputDialog.getItem(parent, "Coach practice", "Choose training mode", modes, 0, False)
        if accepted:
            practice = TrainingDialog(puzzles, self.user_color, parent,
                                      training_mode="full_line" if mode.startswith("Full Line") else "guided")
            try:
                practice.exec()
            finally:
                practice.deleteLater()

    def open_personalized_coach(self):
        if not self._ensure_active_lab_profile():
            return
        if not self.active_player_username or self.player_performance_store is None:
            QMessageBox.information(self, "Choose a profile", "Select a Chess.com profile first.")
            return
        try:
            dialog = PersonalizedCoachDialog(
                self.active_player_username, self.player_performance_store,
                self.player_snapshot_store, self, practice_callback=self._open_coach_practice,
                executor=self._profile_pool,
            )
            try:
                dialog.exec()
            finally:
                dialog.timer.stop()
                dialog.deleteLater()
        except Exception as exc:
            QMessageBox.critical(self, "Personalized Coach", str(exc))

    def open_opening_performance_lab(self):
        """Open even with no games; all sources are bound to the same username."""
        try:
            if not self._ensure_active_lab_profile():
                return
            username = self.active_player_username
            folder = self._player_storage_dir(username)
            store = self.opening_performance_store
            coach_store = self.player_performance_store
            if (store is None or store.path != folder / "opening_performance_history.json"
                    or coach_store is None or coach_store.path != folder / "player_performance.json"):
                raise RuntimeError("The active opening or coach store does not match this profile.")
            legacy = OpeningPerformanceStore(self.project_dir / "opening_performance_history.json")

            def load_records():
                return profile_opening_records(username, store, coach_store.games(),
                                               legacy_store=legacy, legacy_owner=LEGACY_OWNER)

            dialog = OpeningPerformanceDialog(load_records(), self, username=username,
                                              records_loader=load_records)
            dialog.exec()
        except Exception as exc:
            QMessageBox.critical(self, "Opening Performance Lab could not open",
                                 f"Phoenix could not safely load opening history:\n{exc}")

    def _review_tactics(self):
        """Keep one validated scan. Each dialog gets independent, editable rows."""
        # Replacements clear the entry. Also check for in-place edits to the
        # mainline, supplied moves or any input used by scan_game_tactics.
        root = self.game.board()
        fields = ("ply", "player", "move_number", "classification", "played_move_uci", "best_move_uci")
        key = (self._profile_generation, self.active_player_username.casefold(),
               type(root), root.chess960, root.fen(en_passant="fen"),
               tuple(m.uci() for m in self.game.mainline_moves()),
               tuple(m.uci() for m in self.moves),
               json.dumps([[r.get(k) for k in fields] for r in self.analysis_results],
                          ensure_ascii=False, separators=(",", ":")))
        if self._tactical_scan is not None and self._tactical_scan[0] == key:
            return json.loads(self._tactical_scan[1])
        findings = scan_game_tactics(self.game, self.moves, self.analysis_results)
        self._tactical_scan = (key, json.dumps(findings, ensure_ascii=False))
        return findings

    def open_tactical_pattern_detector(self):
        """Scan the currently reviewed game and show candidate tactical motifs."""
        if self.game is None or not self.moves or not self.analysis_results:
            QMessageBox.information(
                self,
                "Review a game first",
                "Load a completed Chess.com game and let Stockfish finish its review before scanning for tactics.",
            )
            return

        try:
            findings = self._review_tactics()
        except Exception as exc:
            QMessageBox.critical(
                self,
                "Tactical scan failed",
                f"Phoenix could not complete the tactical scan:\n{exc}",
            )
            return

        dialog = TacticalPatternDialog(findings, self)
        dialog.jump_requested.connect(self.jump_to_tactical_finding)
        dialog.exec()

    def jump_to_tactical_finding(self, finding):
        """Open and validate the exact PGN position tied to a detector finding."""
        if not isinstance(finding, dict) or self.game is None:
            return
        try:
            ply_index = int(finding.get("ply_index", -1))
            source_kind = str(finding.get("source_kind", ""))
        except (TypeError, ValueError):
            return
        if not (0 <= ply_index < len(self.moves)) or ply_index >= len(self.analysis_results):
            return
        if source_kind not in {"played", "best"}:
            return
        if self.explain_active:
            self.stop_explain()

        # Rebuild the exact pre-move position from the loaded PGN. All move
        # labels, sides and move numbers are checked against this board.
        position = self.game.board()
        try:
            for previous_move in self.moves[:ply_index]:
                if previous_move not in position.legal_moves:
                    raise ValueError("The loaded move list is not legal from the PGN start position.")
                position.push(previous_move)
            actual_move = self.moves[ply_index]
            if actual_move not in position.legal_moves:
                raise ValueError("The selected PGN move is not legal in its recorded position.")
            actual_san = position.san(actual_move)
            actual_side = "White" if position.turn == chess.WHITE else "Black"
            actual_move_number = position.fullmove_number
            actual_label = (
                f"{actual_move_number}{'.' if position.turn == chess.WHITE else '...'}{actual_san}"
            )
            candidate_uci = str(finding.get("move_uci", ""))
            candidate_move = chess.Move.from_uci(candidate_uci)
            if candidate_move not in position.legal_moves:
                raise ValueError("The detector candidate is not legal in the selected PGN position.")
            candidate_san = position.san(candidate_move)
            canonical_candidate_label = (
                f"{actual_move_number}{'.' if position.turn == chess.WHITE else '...'}{candidate_san}"
            )
            if finding.get("move_label") != canonical_candidate_label:
                raise ValueError(
                    f"The finding label says {finding.get('move_label')}, but the loaded PGN position identifies it as {canonical_candidate_label}."
                )
            if finding.get("game_move_label") != actual_label:
                raise ValueError(
                    f"The finding's actual-game label says {finding.get('game_move_label')}, but the PGN says {actual_label}."
                )
        except (ValueError, TypeError, IndexError) as exc:
            QMessageBox.warning(
                self, "Tactical finding out of sync",
                f"Phoenix did not move the board because the finding did not match the loaded PGN position.\n\n{exc}\n\nRun Game Review again and reopen the detector."
            )
            return

        # Hard validation: a 'played' finding must be the exact recorded PGN
        # move; a 'best' finding must be the engine's legal alternative for this
        # very same ply. This prevents a side/ply offset from masquerading as a
        # move that was actually played.
        if finding.get("game_move_uci") != actual_move.uci():
            QMessageBox.warning(
                self, "Tactical finding does not match game",
                f"The detector refers to {finding.get('game_move_label', 'another move')}, "
                f"but the loaded PGN has {actual_label} at this ply. Please rescan the game."
            )
            return
        if finding.get("move_number") != actual_move_number or finding.get("side") != actual_side:
            QMessageBox.warning(
                self, "Tactical move label mismatch",
                f"The finding label does not match the PGN. The PGN position says {actual_label} ({actual_side}). "
                "Phoenix stopped this jump rather than showing a potentially misleading position."
            )
            return
        if source_kind == "played":
            if candidate_move != actual_move:
                QMessageBox.warning(
                    self, "Incorrect played-move label",
                    f"The finding is marked as played, but its candidate is {finding.get('move_label', candidate_uci)} "
                    f"while the PGN actually played {actual_label}. This finding was not opened."
                )
                return
        else:
            result = self.analysis_results[ply_index]
            stored_best = result.get("best_move_uci")
            if (candidate_move == actual_move or not stored_best
                    or str(stored_best) != candidate_move.uci()):
                QMessageBox.warning(
                    self, "Stockfish alternative mismatch",
                    f"The candidate {finding.get('move_label', candidate_uci)} does not match Stockfish's "
                    f"stored best move for {actual_label}. Phoenix stopped this jump to avoid confusing it with the played move."
                )
                return

        # Preserve the user's normal review location so Exit Exploration returns
        # to exactly the same PGN position and selected move.
        self.tactical_previous_view = {
            "move_index": self.move_index,
            "selected_review_row": self.selected_review_row,
            "tab_index": self.tabs.currentIndex(),
            "control_states": {
                "username_input": self.username_input.isEnabled(),
                "fetch_games_button": self.fetch_games_button.isEnabled(),
                "url_input": self.url_input.isEnabled(),
                "load_button": self.load_button.isEnabled(),
                "analyze_button": self.analyze_button.isEnabled(),
            },
        }
        self.tabs.setCurrentIndex(0)
        self.moves_table.blockSignals(True)
        self.moves_table.selectRow(ply_index)
        self.moves_table.blockSignals(False)
        self.show_move_detail(ply_index, tactical_finding=finding)

        # Both finding types enter the SAME sandbox workflow from the exact
        # position before the candidate move. For a played finding, the
        # candidate is the actual PGN move; for a Stockfish finding it is the
        # engine alternative. The user replays either move on the temporary
        # board before the annotation tools become active.
        if source_kind == "played":
            selected_move = actual_move
            selected_label = actual_label
        else:
            selected_move = candidate_move
            selected_label = canonical_candidate_label

        self.start_tactical_exploration(
            position.copy(stack=True),
            source_kind=source_kind,
            candidate_move=selected_move,
            candidate_label=selected_label,
        )


    def start_tactical_exploration(self, board, source_kind, candidate_move,
                                   candidate_label):
        """Enter a before-move sandbox for either a played move or a Stockfish alternative."""
        self.tactical_exploration = True
        self.tactical_explore_board = board.copy(stack=True)
        self.tactical_exploration_source = source_kind
        self.tactical_candidate_move = candidate_move
        # In both source types, this is a fresh temporary board positioned
        # before the selected move. The user replays it here before annotating.
        self.tactical_candidate_pending = True
        self.tactical_candidate_selected = False
        self.tactical_candidate_label = str(candidate_label)
        self.tactical_exploration_last_move = None
        self.tactical_exploration_arrows = []
        self.tactical_exploration_square_marks = []
        self.tactical_annotation_history = []
        self.tactical_arrow_overlay.set_annotations([], [])

        # Lock normal PGN navigation while the independent study board is active.
        for button in (self.first_button, self.prev_button, self.next_button, self.last_button):
            button.setEnabled(False)
        self.moves_table.setEnabled(False)
        self.position_lab_button.setEnabled(False)
        self.explain_button.setEnabled(False)
        for control_name in (
            "username_input", "fetch_games_button", "url_input",
            "load_button", "analyze_button",
        ):
            getattr(self, control_name).setEnabled(False)

        self.tactical_explore_panel.show()
        # Both played and unplayed findings must replay the selected move on
        # this temporary board before annotations are enabled.
        self.tactical_play_candidate_button.setVisible(True)
        self.tactical_play_candidate_button.setEnabled(True)
        self.tactical_clear_arrows_button.setEnabled(False)
        self.tactical_play_candidate_button.setText(
            "Replay actual game move" if source_kind == "played" else "Play Stockfish alternative"
        )
        if source_kind == "played":
            self.tactical_explore_status.setText(
                f"{candidate_label} WAS played in your actual game. This temporary study board starts BEFORE that move "
                "so you can replay it yourself, just like a Stockfish alternative. "
                "Play the highlighted move by selecting its piece and destination, dragging it, or pressing Replay actual game move. "
                "After it is replayed, the same red-arrow and square-annotation tools available for Stockfish alternatives will activate. "
                "Your real PGN will not change."
            )
        else:
            self.tactical_explore_status.setText(
                f"Candidate {candidate_label} is a Stockfish alternative and was NOT played in the game. "
                "Play this exact move by selecting its piece then its destination, dragging the piece, or pressing Play Stockfish alternative. "
                "After it is played, the red-arrow and square-annotation tools will activate. Your real PGN will not change."
            )
        self.position_label.setText(
            f"TACTICAL EXPLORATION · BEFORE {candidate_label} · play the selected move on the sandbox board"
        )

        self.tactical_arrow_overlay.set_arrows([])
        self.render_board(
            self.tactical_explore_board,
            self.tactical_exploration_last_move,
        )
        side_to_move = "White" if self.tactical_explore_board.turn == chess.WHITE else "Black"
        self.position_label.setText(
            f"TACTICAL EXPLORATION · BEFORE {candidate_label} · {side_to_move} to move · sandbox board"
        )
        # Show the selected move for BOTH sources: actual PGN move or Stockfish
        # alternative. This cyan arrow is cleared immediately after it is played.
        self.best_move_overlay.set_move(
            chess.square_name(candidate_move.from_square),
            chess.square_name(candidate_move.to_square),
        )
        self.best_move_overlay.raise_()

    def _finish_tactical_candidate_move(self):
        """Apply only the selected detector candidate to the sandbox board."""
        if (not self.tactical_exploration or not self.tactical_candidate_pending
                or self.tactical_explore_board is None or self.tactical_candidate_move is None):
            return
        move = self.tactical_candidate_move
        board = self.tactical_explore_board
        if move not in board.legal_moves:
            self.tactical_explore_status.setText(
                "The highlighted candidate is no longer legal in this position. Exit and rescan the finding."
            )
            return
        san = board.san(move)
        board.push(move)
        self.tactical_exploration_last_move = move
        self.tactical_candidate_pending = False
        self.tactical_candidate_selected = False
        self.tactical_exploration_arrows = []
        self.tactical_exploration_square_marks = []
        self.tactical_annotation_history = []
        self.tactical_arrow_overlay.set_annotations([], [])
        self.best_move_overlay.set_move()
        self.tactical_play_candidate_button.setVisible(False)
        self.tactical_clear_arrows_button.setEnabled(True)
        side_to_move = "White" if board.turn == chess.WHITE else "Black"
        self.position_label.setText(
            f"TACTICAL EXPLORATION · AFTER {self.tactical_candidate_label} · {side_to_move} to move · sandbox board"
        )
        source_description = (
            "replayed the exact move from your actual PGN"
            if self.tactical_exploration_source == "played"
            else "played the Stockfish alternative"
        )
        self.tactical_explore_status.setText(
            f"You {source_description} ({san}) on a temporary board; your actual PGN is unchanged. "
            "All exploration tools are now active for this position: right-drag between any squares to draw red arrows, "
            "including from empty squares; Knight jumps use an L-shape and other arrows are straight. "
            "Right-click a square to mark it red. Redraw an arrow to remove it, Ctrl+Z/Backspace undoes the last mark, "
            "and left-click the board clears all marks."
        )
        self.render_board(board, move)
        self.position_label.setText(
            f"TACTICAL EXPLORATION · AFTER {self.tactical_candidate_label} · {side_to_move} to move · sandbox board"
        )
        self.best_move_overlay.set_move()
        self.tactical_arrow_overlay.set_arrows([])
        self.tactical_arrow_overlay.raise_()

    def play_tactical_candidate(self):
        self._finish_tactical_candidate_move()

    def handle_tactical_exploration_click(self, square_name):
        """Require the user to make the one exact highlighted Stockfish move."""
        if not self.tactical_candidate_pending or self.tactical_explore_board is None:
            return
        try:
            square = chess.parse_square(square_name)
        except ValueError:
            return
        move = self.tactical_candidate_move
        if square == move.from_square:
            self.tactical_candidate_selected = True
            self.tactical_explore_status.setText(
                f"Selected {chess.square_name(move.from_square)}. Now select {chess.square_name(move.to_square)} to play {self.tactical_candidate_label}."
            )
            self.render_board(self.tactical_explore_board)
            self.position_label.setText(
                f"TACTICAL EXPLORATION · BEFORE {self.tactical_candidate_label} · select destination"
            )
            self.best_move_overlay.set_move(
                chess.square_name(move.from_square), chess.square_name(move.to_square)
            )
            self.best_move_overlay.raise_()
            return
        if self.tactical_candidate_selected and square == move.to_square:
            self._finish_tactical_candidate_move()
            return
        self.tactical_explore_status.setText(
            f"Only {self.tactical_candidate_label} may be played in this step. Select "
            f"{chess.square_name(move.from_square)} then {chess.square_name(move.to_square)}, or use Play highlighted candidate."
        )

    def handle_tactical_exploration_drop(self, from_square, to_square):
        if not self.tactical_candidate_pending or self.tactical_candidate_move is None:
            return
        expected = self.tactical_candidate_move
        try:
            from_index = chess.parse_square(from_square)
            to_index = chess.parse_square(to_square)
        except ValueError:
            return
        if from_index == expected.from_square and to_index == expected.to_square:
            self._finish_tactical_candidate_move()
        else:
            self.tactical_explore_status.setText(
                f"That was not the selected candidate. Drag {chess.square_name(expected.from_square)} "
                f"to {chess.square_name(expected.to_square)} to play {self.tactical_candidate_label}."
            )

    def tactical_annotation_arrows_enabled(self):
        return bool(
            self.tactical_exploration
            and not self.tactical_candidate_pending
            and self.tactical_explore_board is not None
        )

    def handle_tactical_arrow_drag(self, from_square_name, global_position):
        """Draw/toggle a red arrow or red square mark using Chess.com-style gestures.

        Right-drag toggles a square-to-square arrow. A right-click without drag
        toggles a highlighted square. Any square may be an arrow origin, even
        an empty square, so chained arrows such as A→B then B→C are supported.
        """
        if (not self.tactical_exploration or self.tactical_candidate_pending
                or self.tactical_explore_board is None):
            return
        try:
            from_square = chess.parse_square(from_square_name)
        except ValueError:
            return

        target_name = None
        for row in self.squares:
            for square_widget in row:
                local_point = square_widget.mapFromGlobal(global_position)
                if square_widget.rect().contains(local_point):
                    target_name = square_widget.square_name
                    break
            if target_name:
                break
        if not target_name:
            return

        piece = self.tactical_explore_board.piece_at(from_square)
        if target_name == from_square_name:
            # Single right-click: toggle a red square highlight.
            if target_name in self.tactical_exploration_square_marks:
                self.tactical_exploration_square_marks.remove(target_name)
                self.tactical_annotation_history = [
                    item for item in self.tactical_annotation_history
                    if not (item[0] == "square" and item[1] == target_name)
                ]
                status = f"Removed the red highlight from {target_name}."
            else:
                self.tactical_exploration_square_marks.append(target_name)
                self.tactical_annotation_history.append(("square", target_name))
                status = f"Highlighted {target_name} in red."
        else:
            # The source can be occupied OR empty. Empty origins are necessary
            # for chained arrows from the endpoint of a previous annotation.
            piece_type = piece.piece_type if piece is not None else None
            arrow = (from_square_name, target_name, piece_type)
            existing_index = next(
                (
                    i for i, existing in enumerate(self.tactical_exploration_arrows)
                    if existing[0] == from_square_name and existing[1] == target_name
                ),
                None,
            )
            if existing_index is not None:
                self.tactical_exploration_arrows.pop(existing_index)
                self.tactical_annotation_history = [
                    item for item in self.tactical_annotation_history
                    if not (
                        item[0] == "arrow"
                        and item[1][0] == from_square_name
                        and item[1][1] == target_name
                    )
                ]
                status = f"Removed the arrow {from_square_name} → {target_name}."
            else:
                self.tactical_exploration_arrows.append(arrow)
                self.tactical_annotation_history.append(("arrow", arrow))
                if piece_type == chess.KNIGHT:
                    status = f"Added red Knight arrow {from_square_name} → {target_name}; L-shaped when it is a Knight jump."
                else:
                    status = f"Added red arrow {from_square_name} → {target_name}."

        self.tactical_arrow_overlay.set_annotations(
            self.tactical_exploration_arrows,
            self.tactical_exploration_square_marks,
        )
        self.tactical_arrow_overlay.raise_()
        self.setFocus(Qt.FocusReason.OtherFocusReason)
        self.tactical_explore_status.setText(
            status
            + " Draw from any square to continue a chain. Redraw the same arrow to remove it; "
              "left-click the board to clear everything. Ctrl+Z or Backspace undoes the latest mark."
        )

    def undo_last_tactical_annotation(self):
        """Undo only the most recent red arrow or square highlight."""
        if not self.tactical_exploration or not self.tactical_annotation_history:
            return
        kind, payload = self.tactical_annotation_history.pop()
        if kind == "arrow":
            self.tactical_exploration_arrows = [
                arrow for arrow in self.tactical_exploration_arrows
                if not (arrow[0] == payload[0] and arrow[1] == payload[1])
            ]
            status = f"Undid the last arrow {payload[0]} → {payload[1]}."
        else:
            if payload in self.tactical_exploration_square_marks:
                self.tactical_exploration_square_marks.remove(payload)
            status = f"Undid the red square highlight on {payload}."
        self.tactical_arrow_overlay.set_annotations(
            self.tactical_exploration_arrows,
            self.tactical_exploration_square_marks,
        )
        self.tactical_arrow_overlay.raise_()
        self.setFocus(Qt.FocusReason.OtherFocusReason)
        self.tactical_explore_status.setText(
            status + " Ctrl+Z/Backspace undoes another mark; left-click the board clears all marks."
        )

    def clear_tactical_arrows(self):
        """Clear every manual arrow and square highlight without an eraser mode."""
        self.tactical_exploration_arrows = []
        self.tactical_exploration_square_marks = []
        self.tactical_annotation_history = []
        self.tactical_arrow_overlay.set_annotations([], [])
        if self.tactical_exploration and not self.tactical_candidate_pending:
            self.tactical_explore_status.setText(
                "All red arrows and square highlights cleared. Right-drag to draw; "
                "right-click a square to highlight it. Left-click the board clears all marks."
            )

    def exit_tactical_exploration(self):
        """Discard the sandbox board and return to the untouched game review."""
        if not self.tactical_exploration:
            return
        previous = self.tactical_previous_view or {}
        self.tactical_exploration = False
        self.tactical_explore_board = None
        self.tactical_candidate_move = None
        self.tactical_candidate_pending = False
        self.tactical_candidate_selected = False
        self.tactical_candidate_label = ""
        self.tactical_exploration_last_move = None
        self.tactical_exploration_arrows = []
        self.tactical_exploration_square_marks = []
        self.tactical_annotation_history = []
        self.tactical_exploration_source = ""
        self.tactical_arrow_overlay.set_annotations([], [])
        self.tactical_arrow_overlay.hide()
        self.tactical_play_candidate_button.setVisible(False)
        self.tactical_explore_panel.hide()
        self.tactical_previous_view = None

        for button in (self.first_button, self.prev_button, self.next_button, self.last_button):
            button.setEnabled(True)
        self.moves_table.setEnabled(True)
        self.position_lab_button.setEnabled(self.game is not None)
        control_states = previous.get("control_states", {})
        for control_name in (
            "username_input", "fetch_games_button", "url_input",
            "load_button", "analyze_button",
        ):
            control = getattr(self, control_name)
            control.setEnabled(bool(control_states.get(control_name, True)))
        selected_row = previous.get("selected_review_row", -1)
        move_index = previous.get("move_index", self.move_index)
        self.move_index = max(0, min(int(move_index), len(self.moves)))
        self.selected_review_row = selected_row if isinstance(selected_row, int) else -1
        self.tabs.setCurrentIndex(max(0, min(int(previous.get("tab_index", 0)), self.tabs.count() - 1)))
        if 0 <= self.selected_review_row < len(self.analysis_results):
            self.moves_table.blockSignals(True)
            self.moves_table.selectRow(self.selected_review_row)
            self.moves_table.blockSignals(False)
            self.show_move_detail(
                self.selected_review_row,
                after_move=self.move_index == self.selected_review_row + 1,
            )
        else:
            self.show_position()
        self.tactical_arrow_overlay.hide()
        self.tactical_arrow_overlay.set_arrows([])


    def keyPressEvent(self, event):
        """Provide Chess.com-like quick cleanup for Tactical Exploration marks."""
        if self.tactical_exploration and not self.tactical_candidate_pending:
            key = event.key()
            modifiers = event.modifiers()
            undo_requested = (
                key in (Qt.Key.Key_Backspace, Qt.Key.Key_Delete)
                or (
                    key == Qt.Key.Key_Z
                    and bool(modifiers & Qt.KeyboardModifier.ControlModifier)
                )
            )
            if undo_requested and self.tactical_annotation_history:
                self.undo_last_tactical_annotation()
                event.accept()
                return
        super().keyPressEvent(event)

    def analysis_failed(self, message):
        if self._closing or (self.sender() is not None and self.sender() is not self.worker):
            return
        if getattr(self, "_manual_review_context", None) != (self.active_player_username.casefold(), self.pgn_text):
            return
        if hasattr(self, "tactics_button"):
            self.tactics_button.setEnabled(False)
        self.analyze_button.setEnabled(True)
        self.load_button.setEnabled(True)
        self.progress.setFormat("Review failed")
        self.summary_text.setText("Review failed. Please retry the game analysis.")
        QMessageBox.critical(self, "Stockfish review failed", message)

    def show_move_detail(self, row, tactical_context=None, tactical_finding=None, *, after_move=False):
        """Select a move and show its matching before/after context when requested."""
        if not (0 <= row < len(self.analysis_results)):
            return
        item = self.analysis_results[row]
        if after_move and row >= len(self.moves):
            return
        # Rows start at zero. The position counts moves already pushed onto the board.
        self.selected_review_row = row
        self.move_index = row + 1 if after_move else row
        if after_move:
            self.moves_table.selectRow(row)
        elif tactical_finding is None and tactical_context is None:
            self.moves_table.clearSelection()
        self.explain_button.setEnabled(True)
        if not self.explain_active:
            self.explain_status.setText("")

        label = item["classification"]
        if tactical_finding is not None:
            actual_label = tactical_finding.get("game_move_label", "PGN move")
            actual_side = tactical_finding.get("side", "Unknown")
            pattern_name = tactical_finding.get("pattern", "Tactical pattern")
            if tactical_finding.get("source_kind") == "played":
                heading = f"TACTIC · {actual_label} · {actual_side.upper()} · PLAYED · {pattern_name.upper()}"
            else:
                heading = (
                    f"TACTIC · {tactical_finding.get('move_label', 'Stockfish move')} · "
                    f"{actual_side.upper()} · STOCKFISH ALTERNATIVE · {pattern_name.upper()}"
                )
            label = tactical_finding.get("classification", label)
        else:
            heading = (
                f"MOVE {item['move_number']}{'.' if item['player']=='White' else '...'}  ·  "
                f"{item['player'].upper()}  ·  {label.upper()}"
            )
        self.move_detail_frame.findChild(QLabel, "sectionTitle").setText(heading)
        if tactical_finding is not None:
            actual_label = tactical_finding.get("game_move_label", "the PGN move")
            candidate_label = tactical_finding.get("move_label", "the candidate")
            if tactical_finding.get("source_kind") == "played":
                move_status = (
                    f"\n\nTACTICAL DETECTOR: {actual_label} was the exact move played in the PGN. "
                    "The board is positioned AFTER this move. The next player's blue recommendation arrow is hidden, "
                    "so it cannot be mistaken for the tactical move."
                )
            else:
                move_status = (
                    f"\n\nTACTICAL DETECTOR: {candidate_label} is Stockfish's alternative and was NOT played. "
                    f"The PGN actually played {actual_label}. The board is positioned BEFORE the alternative, "
                    "and the blue arrow identifies that same candidate."
                )
        elif tactical_context == "played":
            move_status = (
                f"\n\nTACTICAL DETECTOR: {item['player']} actually played "
                f"{item['played_move']}. The board will show the position AFTER that exact move. "
                "The next player's blue recommendation arrow is hidden so it cannot be confused "
                "with the selected tactical move."
            )
        elif tactical_context == "best":
            move_status = (
                f"\n\nTACTICAL DETECTOR: Stockfish's alternative is {item['best_move']}; "
                f"the game actually played {item['played_move']}. The alternative was NOT played. "
                "The board stays BEFORE this move and the blue arrow identifies Stockfish's candidate."
            )
        elif after_move:
            move_status = ""
        else:
            move_status = (
                "\n\nGREAT JOB! Your played move matches Stockfish's top engine move. "
                "The blue arrow shows that move before you advance."
                if item.get("played_is_best") else
                "\n\nThe blue arrow shows Stockfish's best move BEFORE the actual move. "
                "Press Next to play the recorded game move; its classification badge "
                "will then appear beside the moved piece on its destination square."
            )

        # A preview and a played move refer to different board positions.
        if tactical_finding is not None and tactical_finding.get("source_kind") == "played":
            previous_badge_note = (
                "TACTICAL POSITION: The board is positioned AFTER the selected move actually played in the PGN. "
                "The selected move's classification is shown below; the next player's best-move arrow is hidden."
            )
        elif tactical_finding is not None and tactical_finding.get("source_kind") == "best":
            previous_badge_note = (
                "TACTICAL POSITION: The board is positioned BEFORE Stockfish's alternative. "
                "The blue arrow is the candidate move; the actual PGN move is shown separately below."
            )
        elif after_move:
            previous_badge_note = (
                f"Position after {item['move_number']}{'.' if item['player'] == 'White' else '...'}"
                f"{item['played_move']} · {label}"
            )
            if row + 1 < len(self.analysis_results) and row + 1 < len(self.moves):
                previous_badge_note += (
                    ". The blue arrow shows the best move for the side now to move "
                    "(not the selected move's earlier recommendation)."
                )
        else:
            previous_badge_note = "BOARD KEY: the blue arrow is the best move for this position."
        if not after_move and row > 0 and tactical_context is None and tactical_finding is None:
            previous_item = self.analysis_results[row - 1]
            previous_played = previous_item.get("played_move", "the previous move")
            previous_label = previous_item.get("classification", "")
            previous_best = previous_item.get("best_move", "")
            previous_badge_note = (
                f"LAST-MOVE BADGE: {previous_label} belongs to the previous move "
                f"{previous_played}; it does NOT classify the upcoming move below. "
                "The blue arrow is the recommendation for the upcoming move."
            )
            previous_played_uci = previous_item.get("played_move_uci")
            previous_best_uci = previous_item.get("best_move_uci")
            if previous_played_uci and previous_best_uci:
                try:
                    actual_move = chess.Move.from_uci(previous_played_uci)
                    engine_move = chess.Move.from_uci(previous_best_uci)
                    if (actual_move.from_square == engine_move.from_square
                            and actual_move.to_square == engine_move.to_square
                            and actual_move.promotion != engine_move.promotion):
                        promotion_names = {
                            chess.QUEEN: "Queen", chess.ROOK: "Rook",
                            chess.BISHOP: "Bishop", chess.KNIGHT: "Knight"
                        }
                        actual_promotion = promotion_names.get(actual_move.promotion, "piece")
                        best_promotion = promotion_names.get(engine_move.promotion, "piece")
                        previous_badge_note += (
                            f" Note: both moves used the same squares, but you promoted to "
                            f"{actual_promotion} while Stockfish recommended {best_promotion}; "
                            "promotion choice is part of the move."
                        )
                except ValueError:
                    pass
            elif previous_best and previous_best != previous_played:
                previous_badge_note += f" Stockfish's previous recommendation was {previous_best}."

        if tactical_finding is not None:
            actual_game_move = tactical_finding.get("game_move_label", item.get("played_move", "Unknown"))
            candidate_label = tactical_finding.get("move_label", item.get("best_move", "Unknown"))
            source_kind = tactical_finding.get("source_kind")
            if source_kind == "played":
                provenance_text = f"ACTUAL GAME MOVE: {actual_game_move} (played)\nTACTICAL CANDIDATE: {candidate_label} (created by the played move)"
            else:
                provenance_text = f"STOCKFISH ALTERNATIVE: {candidate_label} (NOT played)\nACTUAL GAME MOVE: {actual_game_move}"
            tactical_text = (
                f"{previous_badge_note}\n\n{provenance_text}\n"
                f"SIDE TO MOVE: {tactical_finding.get('side', 'Unknown')}\n"
                f"PATTERN: {tactical_finding.get('pattern', 'Unknown')}\n"
                f"KEY SQUARES: {', '.join(chess.square_name(sq) for sq in tactical_finding.get('squares', []))}\n\n"
                f"{tactical_finding.get('description', '')}{move_status}\n\n"
            )
            if tactical_finding.get("analysis_aligned", True):
                if source_kind == "best":
                    tactical_text += (
                        f"NOTE: The game-review loss/accuracy figures below describe the actual PGN move "
                        f"{actual_game_move}, not the unplayed alternative {candidate_label}.\n"
                    )
                else:
                    tactical_text += (
                        f"NOTE: The game-review figures below describe the actual played move {actual_game_move}.\n"
                    )
                tactical_text += (
                    f"STOCKFISH BEST MOVE: {item.get('best_move', 'Unavailable')}\n"
                    f"BEST CONTINUATION: {item.get('best_line', item.get('best_move', 'Unavailable'))}\n"
                    f"EXPECTED SCORE BEFORE: {item['expected_points_before'] * 100:.1f}%\n"
                    f"EXPECTED SCORE AFTER YOUR MOVE: {item['expected_points_after'] * 100:.1f}%\n"
                    f"EXPECTED POINTS LOST: {item['expected_points_lost'] * 100:.1f} percentage points\n"
                    f"CENTIPAWN LOSS: {format_centipawns(item.get('centipawn_loss'))}\n"
                    f"WHY THE MOVE? {self.explain_best_move(item)}\n"
                )
            else:
                tactical_text += (
                    "Stockfish analysis metadata did not match this PGN ply. "
                    "Phoenix is showing only the verified played move and geometric pattern; "
                    "engine evaluation/alternative details are intentionally omitted.\n"
                )
            self.move_detail.setText(tactical_text)
            self.show_position()
            return

        self.move_detail.setText(
            f"{previous_badge_note}\n\n"
            f"{item['player'].upper()} PLAYED:  {item['played_move']}\n"
            f"BEST MOVE:  {item['best_move']}   ({item['best_from']} → {item['best_to']})\n"
            f"BEST CONTINUATION:  {item.get('best_line', item['best_move'])}"
            f"{move_status}\n\n"
            f"EXPECTED SCORE BEFORE:  {item['expected_points_before'] * 100:.1f}%\n"
            f"EXPECTED SCORE AFTER THE MOVE:  {item['expected_points_after'] * 100:.1f}%\n"
            f"EXPECTED POINTS LOST:  {item['expected_points_lost'] * 100:.1f} percentage points\n"
            f"CENTIPAWN LOSS:  {format_centipawns(item.get('centipawn_loss'))}\n"
            f"POSITION AFTER THE MOVE:  {item['evaluation_text']}\n\n"
            f"WHY THE MOVE?  {self.explain_best_move(item)}\n\n"
            f"MOVE REVIEW:  {item['explanation']}\n\n"
            "The continuation is Stockfish's principal variation, not a forced sequence. "
            "Expected score is Stockfish WDL; Chess.com's private rating model is not reproduced."
        )
        self.show_position()

    def resolve_engine_move(self, item, board):
        """Resolve Stockfish's exact UCI move, including underpromotions.

        A from/to-only lookup is ambiguous on promotion squares because the
        same pawn move creates four legal moves (queen, rook, bishop, knight).
        Always prefer the stored UCI move, then SAN, and only use coordinates
        when they identify exactly one legal move.
        """
        best_uci = item.get("best_move_uci")
        if best_uci:
            try:
                move = chess.Move.from_uci(best_uci)
                if move in board.legal_moves:
                    return move
            except (ValueError, TypeError):
                pass

        best_san = item.get("best_move")
        if best_san:
            try:
                return board.parse_san(best_san)
            except (ValueError, TypeError):
                pass

        from_name = item.get("best_from")
        to_name = item.get("best_to")
        if from_name and to_name:
            candidates = [
                move for move in board.legal_moves
                if chess.square_name(move.from_square) == from_name
                and chess.square_name(move.to_square) == to_name
            ]
            if len(candidates) == 1:
                return candidates[0]
            if len(candidates) > 1:
                raise ValueError(
                    "Stockfish's promotion choice is ambiguous. Re-run game review "
                    "so Phoenix can use the engine's full UCI move (including the "
                    "promotion piece)."
                )

        raise ValueError("Stockfish's suggested move is no longer legal in this position.")

    def explain_best_move(self, item):
        """Give a grounded, lightweight explanation based on the move's effects."""
        try:
            board = self.game.board()
            for move in self.moves[:item["ply"] - 1]:
                board.push(move)
            move = self.resolve_engine_move(item, board)
            piece = board.piece_at(move.from_square)
            san = board.san(move)
            reasons = []
            if board.gives_check(move):
                reasons.append("it gives check and forces the opponent to respond")
            if board.is_capture(move):
                reasons.append("it wins or exchanges material through a capture")
            if piece and piece.piece_type == chess.KING and abs(chess.square_file(move.to_square)-chess.square_file(move.from_square)) == 2:
                reasons.append("it castles, improving king safety and rook activity")
            if piece and piece.piece_type in (chess.KNIGHT, chess.BISHOP, chess.ROOK, chess.QUEEN):
                after = board.copy()
                after.push(move)
                if after.is_attacked_by(not piece.color, move.to_square):
                    reasons.append("it places the piece on an attacked square, so check the continuation carefully for a tactical justification")
                else:
                    reasons.append("it improves piece placement without immediately allowing a direct capture")
            if not reasons:
                reasons.append("it is Stockfish's highest-evaluated continuation in this position")
            return f"{san}: " + "; ".join(reasons) + "."
        except Exception:
            return "Stockfish ranks this move highest after searching the current position. Follow the displayed continuation to see its intended idea."


    def toggle_explain(self):
        if self.explain_active:
            self.stop_explain()
            return
        row = self.selected_review_row
        if not (0 <= row < len(self.analysis_results)):
            QMessageBox.information(self, "Select a move", "Select a reviewed move first.")
            return

        response_options = ["Automatic — opponent response strength uses score retention",
                            "Manual — I choose the opponent's replies"]
        selected, accepted = QInputDialog.getItem(
            self, "Explain response mode", "How should the other player respond?",
            response_options, 0, False
        )
        if not accepted:
            return
        self.explain_response_mode = "automatic" if selected.startswith("Automatic") else "manual"

        item = self.analysis_results[row]
        board = self.game.board()
        for move in self.moves[:row]:
            board.push(move)
        try:
            suggested = self.resolve_engine_move(item, board)
        except ValueError as exc:
            QMessageBox.warning(self, "Unavailable", str(exc))
            return

        self.explain_active = True
        self.explain_button.setText("Stop")
        self.explain_button.setObjectName("stop")
        self.explain_button.setStyleSheet("background:#c94b4b;color:white;")
        self.explain_controls.show()
        self.explain_status_scroll.show()
        self.explain_prev_button.setEnabled(False)
        self.explain_next_button.setEnabled(False)
        self.explain_status.setText("Building the continuation with Stockfish…")
        self.explain_start_fen = board.fen()
        self.explain_base_move_index = row
        self.explain_explainer_color = board.turn
        self.explain_sequence = []
        self.explain_index = 0
        self.explain_finished = False
        self.manual_waiting_for_drop = False
        self.explain_selected_square = None
        self.explain_legal_targets = set()
        # Establish the actual variation root before the first automatic or
        # manual continuation move, so that first move can animate as well.
        self.render_board(board)

        # The selected move's side is the explainer. The other player's
        # expected-score retention is only a rough response-strength proxy.
        opponent_name = "Black" if board.turn == chess.WHITE else "White"
        losses = [r["expected_points_lost"] for r in self.analysis_results
                  if r["player"] == opponent_name]
        opponent_score_retention = phoenix_score_retention(losses)
        self.explain_opponent_score_retention = opponent_score_retention
        self.explain_worker = ExplainWorker(
            board.fen(), suggested.uci(), board.turn, opponent_score_retention,
            self.explain_response_mode, self
        )
        self.explain_worker.completed.connect(self.explain_ready)
        self.explain_worker.failed.connect(self.explain_failed)
        self.explain_worker.finished.connect(self._study_worker_finished)
        self.explain_worker.start()

    def explain_ready(self, sequence, purpose):
        if self._closing or not self.explain_active or (self.sender() is not None and self.sender() is not self.explain_worker):
            return
        self.explain_sequence = sequence
        self.explain_purpose = purpose
        self.explain_index = 0
        self.explain_finished = False
        self.explain_next_button.setEnabled(bool(sequence))
        self.explain_prev_button.setEnabled(False)
        if self.explain_response_mode == "manual":
            # The first suggested move is already in the worker's sequence.
            # Show it immediately, then let the user drag the opponent's reply.
            self.explain_index = min(1, len(self.explain_sequence))
            first_board = self._current_explain_board()
            if first_board.is_game_over(claim_draw=True):
                self.finish_explain(self.explain_purpose_after_move(first_board))
                return
            self.manual_waiting_for_drop = (
                self.explain_index == len(self.explain_sequence)
                and bool(self.explain_sequence)
            )
            self.show_explain_position()
            return

        self.explain_status.setText(
            "Continuation ready. Press Next to step through the automatic line. "
            "Automatic responses use the other player's Phoenix expected-score retention as a rough strength setting, not as a player rating."
        )
        self.show_explain_position()

    def explain_failed(self, message):
        if self._closing or not self.explain_active or (self.sender() is not None and self.sender() is not self.explain_worker):
            return
        self.explain_status.setText("Could not build the explanation: " + message)
        self.stop_explain()

    def _cancel_manual_reply(self):
        worker, self._manual_reply_worker = self._manual_reply_worker, None
        retire_worker(worker)

    def stop_explain(self):
        self.explain_active = False
        self._cancel_manual_reply()
        worker, self.explain_worker = self.explain_worker, None
        retire_worker(worker)
        self.manual_waiting_for_drop = False
        self.explain_selected_square = None
        self.explain_legal_targets = set()
        self.explain_button.setText("Explain")
        self.explain_button.setObjectName("primary")
        self.explain_button.setStyleSheet("")
        self.explain_controls.hide()
        self.explain_status_scroll.hide()
        self.explain_status.setText("Explanation stopped.")
        self.show_position()

    def explain_next(self):
        if not self.explain_active or not self.explain_sequence:
            return
        # While reviewing, Next must replay the already-recorded moves even if
        # the explanation has reached its stopping condition.
        if self.explain_index < len(self.explain_sequence):
            self.explain_index += 1
            self.show_explain_position()
            return
        # Only generate another move when at the live end of an unfinished
        # manual explanation. Never append moves while reviewing history.
        if self.explain_response_mode == "manual" and not self.explain_finished:
            self.add_manual_explain_move()

    def _manual_context(self):
        return (self._profile_generation, self.pgn_text, self.explain_start_fen,
                self.explain_base_move_index, self.explain_explainer_color,
                self.explain_index, tuple(e["uci"] for e in self.explain_sequence))

    def add_manual_explain_move(self):
        if (self._closing or not self.explain_active or self.explain_finished
                or self.explain_response_mode != "manual" or self._manual_reply_worker is not None
                or self.explain_index != len(self.explain_sequence)):
            return
        board = self._current_explain_board()
        if board.is_game_over(claim_draw=True):
            self.finish_explain("The position ended: " + board.result(claim_draw=True))
            return

        # The selected player's side is always played by Stockfish. The other
        # side is played by dragging a piece to a destination square.
        if board.turn != self.explain_explainer_color:
            self.manual_waiting_for_drop = True
            self.explain_selected_square = None
            self.explain_legal_targets = set()
            self.explain_next_button.setEnabled(False)
            self.explain_status.setText(
                "Your turn: click a piece, then a highlighted legal square, or drag the piece to its destination. "
                "Stockfish will reply immediately."
            )
            self.show_explain_position()
            return

        self.manual_waiting_for_drop = False
        worker = ManualReplyWorker(board, self._manual_context(), self)
        self._manual_reply_worker = worker
        worker.finished.connect(self._manual_reply_finished)
        self.show_explain_position()
        worker.start()

    def _manual_reply_finished(self):
        worker = self.sender()
        if worker is None or worker is not self._manual_reply_worker:
            return
        self._manual_reply_worker = None
        worker.deleteLater()
        if (self._closing or not self.explain_active or self.explain_finished
                or self.explain_response_mode != "manual" or worker.context != self._manual_context()):
            return
        board = self._current_explain_board()
        if board.turn != self.explain_explainer_color or board.fen() != worker.board.fen():
            return
        if worker.error:
            self.show_explain_position()
            self.explain_status.setText(f"Stockfish could not reply. Press Next to retry. {worker.error}")
            return
        move = worker.move
        if move is None or move not in board.legal_moves:
            self.finish_explain("Stockfish found no legal continuation.")
            return

        san = board.san(move)
        board.push(move)
        self.explain_sequence.append({
            "uci": move.uci(), "san": san, "side": "explainer", "fen": board.fen()
        })
        self.explain_index += 1
        purpose = self.explain_purpose_after_move(board)
        if purpose:
            self.explain_finished = True
            self.explain_purpose = purpose
        else:
            # Stockfish has replied; the user can now drag the next response.
            self.manual_waiting_for_drop = (board.turn != self.explain_explainer_color)
        self.show_explain_position()

    def _manual_explain_input_ready(self):
        return (
            self.explain_active and not self._closing and not self.explain_finished
            and self._manual_reply_worker is None
            and self.explain_response_mode == "manual"
            and self.manual_waiting_for_drop
            and self.explain_index == len(self.explain_sequence)
        )

    def _current_explain_board(self):
        board = chess.Board(self.explain_start_fen)
        for entry in self.explain_sequence:
            board.push_uci(entry["uci"])
        return board

    def handle_explain_board_click(self, square_name):
        """Handle tactical candidate input, then manual Explain input."""
        if self.tactical_exploration:
            self.handle_tactical_exploration_click(square_name)
            return
        if not self._manual_explain_input_ready():
            return
        square = chess.parse_square(square_name)
        board = self._current_explain_board()
        piece = board.piece_at(square)

        if self.explain_selected_square is None:
            if piece and piece.color == board.turn:
                self.explain_selected_square = square
                self.explain_legal_targets = {
                    move.to_square for move in board.legal_moves
                    if move.from_square == square
                }
                self.explain_status.setText(
                    f"Selected {chess.square_name(square)}. Click one of the highlighted squares, or drag this piece."
                )
            else:
                self.explain_status.setText("Select one of the side-to-move's pieces first.")
            self.show_explain_position()
            return

        if square == self.explain_selected_square:
            self.explain_selected_square = None
            self.explain_legal_targets = set()
            self.show_explain_position()
            return

        if piece and piece.color == board.turn:
            self.explain_selected_square = square
            self.explain_legal_targets = {
                move.to_square for move in board.legal_moves
                if move.from_square == square
            }
            self.explain_status.setText(
                f"Selected {chess.square_name(square)}. Click a highlighted destination or drag this piece."
            )
            self.show_explain_position()
            return

        if square in self.explain_legal_targets:
            self.handle_explain_board_move(
                chess.square_name(self.explain_selected_square), square_name
            )
        else:
            self.explain_selected_square = None
            self.explain_legal_targets = set()
            self.explain_status.setText("That is not a legal destination. Select a highlighted square.")
            self.show_explain_position()

    def handle_explain_board_drop(self, from_square, to_square):
        """Route drag-and-drop to the active study mode."""
        if self.tactical_exploration:
            self.handle_tactical_exploration_drop(from_square, to_square)
            return
        self.handle_explain_board_move(from_square, to_square)

    def handle_explain_board_move(self, from_square, to_square):
        if not self._manual_explain_input_ready():
            return
        board = self._current_explain_board()
        try:
            from_index = chess.parse_square(from_square)
            to_index = chess.parse_square(to_square)
        except ValueError:
            self.explain_status.setText("That square selection was not recognised. Try again.")
            return

        candidates = [
            move for move in board.legal_moves
            if move.from_square == from_index and move.to_square == to_index
        ]
        if not candidates:
            self.explain_selected_square = None
            self.explain_legal_targets = set()
            self.explain_status.setText("Illegal move. Choose a highlighted legal destination square.")
            self.show_explain_position()
            return
        if board.turn == self.explain_explainer_color:
            self.explain_status.setText("It is the selected player's turn; press Next for Stockfish's move.")
            return

        move = candidates[0]
        if len(candidates) > 1:
            promotion_names = {
                chess.QUEEN: "Queen", chess.ROOK: "Rook",
                chess.BISHOP: "Bishop", chess.KNIGHT: "Knight"
            }
            choices = [promotion_names[item.promotion] for item in candidates]
            context = self._manual_context()
            selected, accepted = QInputDialog.getItem(
                self, "Promote pawn", "Choose a promotion:", choices, 0, False
            )
            if not accepted or not self._manual_explain_input_ready() or context != self._manual_context():
                return
            selected_type = {name: piece_type for piece_type, name in promotion_names.items()}[selected]
            move = next(item for item in candidates if item.promotion == selected_type)

        san = board.san(move)
        board.push(move)
        self.explain_sequence.append({
            "uci": move.uci(), "san": san, "side": "opponent", "fen": board.fen()
        })
        self.explain_index += 1
        self.manual_waiting_for_drop = False
        self.explain_selected_square = None
        self.explain_legal_targets = set()

        purpose = self.explain_purpose_after_move(board)
        if purpose:
            self.explain_finished = True
            self.explain_purpose = purpose
            self.show_explain_position()
            return

        # Respond immediately after the user's legal move, regardless of input method.
        self.add_manual_explain_move()

    def explain_purpose_after_move(self, board):
        if board.is_checkmate():
            return "The original suggested move's continuation demonstrates checkmate."
        if board.is_game_over(claim_draw=True):
            return "The continuation ended: " + board.result(claim_draw=True)
        start = chess.Board(self.explain_start_fen)
        original_material = material_balance(start, self.explain_explainer_color)
        current_material = material_balance(board, self.explain_explainer_color)
        gain = current_material - original_material
        if gain >= 1.5:
            return f"The continuation demonstrates a material gain of approximately {gain:.1f} points."
        if len(self.explain_sequence) >= 24:
            return "The continuation reached the demonstration limit; the positional purpose may require deeper analysis."
        return ""

    def finish_explain(self, purpose):
        self.explain_finished = True
        self.explain_purpose = purpose
        self.show_explain_position()

    def explain_previous(self):
        # Keep the first move of the explanation visible as the earliest
        # review position; do not return to the pre-explanation board.
        if not self.explain_active or self.explain_index <= 1:
            return
        self._cancel_manual_reply()
        self.explain_index -= 1
        self.show_explain_position()

    def show_explain_position(self):
        if not self.explain_active:
            return
        board = chess.Board(self.explain_start_fen)
        for entry in self.explain_sequence[:self.explain_index]:
            board.push_uci(entry["uci"])

        # Explain Mode uses the same move-origin/destination highlights as
        # Full Line history: orange for the source square and green for the
        # destination square. Derive the last move from the exact sequence
        # prefix being displayed so Previous/Next always highlights that ply.
        explain_last_move = None
        if self.explain_index > 0:
            try:
                explain_last_move = chess.Move.from_uci(
                    self.explain_sequence[self.explain_index - 1]["uci"]
                )
            except (IndexError, KeyError, TypeError, ValueError):
                explain_last_move = None

        self.render_board(board, explain_last_move)
        self.explain_prev_button.setEnabled(self.explain_index > 1)
        # Navigation through moves already played is always available, even
        # after the line is finished. At the live end, only an unfinished
        # manual line may request another Stockfish move.
        can_continue = (self.explain_index < len(self.explain_sequence) or
                        (not self.explain_finished and
                         self.explain_response_mode == "manual" and
                         not self.manual_waiting_for_drop))
        if self._manual_reply_worker is not None:
            self.explain_next_button.setEnabled(False)
            self.explain_status.setText("Stockfish is calculating a reply…")
            return
        self.explain_next_button.setEnabled(can_continue)
        if self.explain_response_mode == "manual" and self.explain_index == len(self.explain_sequence) and self.manual_waiting_for_drop:
            self.explain_status.setText(
                "Your turn: click one of the opponent's pieces, then a highlighted legal square, "
                "or drag a piece to its destination. Stockfish will reply immediately."
            )
        elif self.explain_index == 0:
            self.explain_status.setText("Starting position.")
        elif self.explain_finished and self.explain_index == len(self.explain_sequence):
            self.explain_status.setText("Purpose demonstrated: " + self.explain_purpose)
        elif self.explain_index < len(self.explain_sequence):
            entry = self.explain_sequence[self.explain_index - 1]
            self.explain_status.setText(
                f"Reviewing move {self.explain_index}: {entry['side'].title()} played {entry['san']}. "
                "Orange = starting square; green = destination square. Press Next to continue."
            )
        else:
            self.explain_status.setText("Press Next to calculate the next move.")

    def select_table_move(self, row, column):
        if self.tactical_exploration or not 0 <= row < len(self.analysis_results):
            return
        if self.explain_active:
            self.stop_explain()
        self.show_move_detail(row, after_move=True)

    def show_position(self):
        if hasattr(self, "best_move_overlay"):
            self.best_move_overlay.setGeometry(self.best_move_overlay.parent().rect())
        if self.game is None:
            board = chess.Board()
        else:
            board = self.game.board()
            for move in self.moves[:self.move_index]:
                board.push(move)

        if self.explain_active and self.explain_sequence:
            self.show_explain_position()
            return
        self.render_board(board, self.moves[self.move_index - 1] if self.move_index > 0 and self.moves else None)

    def _update_review_best_arrow(self, board):
        """Show the engine recommendation for the actual displayed PGN position."""
        if (not self.tactical_exploration and not self.explain_active
                and 0 <= self.move_index < len(self.analysis_results)
                and self.move_index < len(self.moves)):
            try:
                move = self.resolve_engine_move(self.analysis_results[self.move_index], board)
            except (ValueError, TypeError):
                pass
            else:
                self.best_move_overlay.set_move(
                    chess.square_name(move.from_square),
                    chess.square_name(move.to_square),
                )
                return
        # No analysed continuation at the end of the game; variation modes
        # manage their own arrows independently.
        self.best_move_overlay.set_move()

    def render_board(self, board, last_move=None):
        self._displayed_annotation_board = board.copy(stack=False)
        if hasattr(self, "best_move_overlay"):
            self.best_move_overlay.setGeometry(self.best_move_overlay.parent().rect())

        # The recommendation follows the displayed position, not the selected
        # review row. In Moves, a selected row is already played, so the arrow
        # must point to the next side's legal recommendation.
        self._update_review_best_arrow(board)

        # The classification badge belongs to the LAST move already played.
        completed_review = None
        completed_row = self.move_index - 1
        if (not self.tactical_exploration and not self.explain_active
                and self.analysis_results
                and 0 <= completed_row < len(self.analysis_results)):
            completed_review = self.analysis_results[completed_row]

        if completed_review and completed_review.get("played_move_uci"):
            played_move = chess.Move.from_uci(completed_review["played_move_uci"])
            self.classification_overlay.set_badge(
                completed_review.get("classification"),
                chess.square_name(played_move.to_square),
            )
        else:
            self.classification_overlay.set_badge()

        self._saved_variation_marker_square = None
        self._saved_variation_marker_count = 0
        self.saved_variation_marker.hide()

        for row in range(8):
            for col in range(8):
                if self.user_color == chess.WHITE:
                    square_name = f"{chr(97+col)}{8-row}"
                else:
                    square_name = f"{chr(104-col)}{row+1}"
                square_index = chess.parse_square(square_name)
                piece = board.piece_at(square_index)
                square = self.squares[row][col]
                square.square_name = square_name
                if piece:
                    square.setPixmap(self.render_piece(piece))
                else:
                    square.clear()

                background = LIGHT_SQUARE if (row + col) % 2 == 0 else DARK_SQUARE
                if last_move and square_index == last_move.from_square:
                    # Tactical exploration and Explain Mode share clear move
                    # origin/destination colours: orange source, green target.
                    background = "#b88936" if (self.explain_active or self.tactical_exploration) else (
                        LIGHT_HIGHLIGHT if (row + col) % 2 == 0 else DARK_HIGHLIGHT
                    )
                elif last_move and square_index == last_move.to_square:
                    # Green identifies where the candidate/played piece landed.
                    background = "#398653" if (self.explain_active or self.tactical_exploration) else (
                        LIGHT_HIGHLIGHT if (row + col) % 2 == 0 else DARK_HIGHLIGHT
                    )
                if (self.explain_active and self.explain_response_mode == "manual"
                        and self.manual_waiting_for_drop):
                    if square_index == self.explain_selected_square:
                        background = "#f6f669"
                    elif square_index in self.explain_legal_targets:
                        background = "#baca44"
                if (self.tactical_exploration and self.tactical_candidate_pending
                        and self.tactical_candidate_selected
                        and self.tactical_candidate_move is not None):
                    if square_index == self.tactical_candidate_move.from_square:
                        background = "#f6f669"
                    elif square_index == self.tactical_candidate_move.to_square:
                        background = "#baca44"
                square.setStyleSheet(
                    f"background-color:{background};padding:0;margin:0;"
                    "border:0;border-radius:9px;"
                )

        # Attach 🥸 to the destination square of the last move that reached
        # this position. This makes saved branches discoverable while browsing
        # the game, without confusing them with the upcoming move's badge.
        saved_variations = []
        if (not self.explain_active and not self.tactical_exploration
                and self.game is not None):
            saved_variations = self._saved_variations_for_fen(board.fen())

        if saved_variations and last_move is not None:
            destination_name = chess.square_name(last_move.to_square)
            variation_count = len(saved_variations)
            variation_names = [
                str(v.get("name", f"Variation {i + 1}"))
                for i, v in enumerate(saved_variations)
            ]
            tooltip = (
                f"{variation_count} saved Position Lab variation(s):\n"
                + "\n".join(f"• {name}" for name in variation_names)
                + "\nClick to reopen Position Lab."
            )
            destination_widget = next(
                (
                    square_widget
                    for square_row in self.squares
                    for square_widget in square_row
                    if square_widget.square_name == destination_name
                ),
                None,
            )
            if destination_widget is not None:
                marker = self.saved_variation_marker
                marker.setText("🥸" if variation_count == 1 else f"🥸{variation_count}")
                marker.setToolTip(tooltip)
                # Store the target square, not a one-time pixel position.
                # _sync_main_board_overlays() recalculates its position after
                # every window or board-layout change.
                self._saved_variation_marker_square = destination_name
                self._saved_variation_marker_count = variation_count

        if hasattr(self, "position_lab_button"):
            if saved_variations:
                self.position_lab_button.setText(
                    "🥸  Open Position Lab" + (f" ({len(saved_variations)})" if len(saved_variations) > 1 else "")
                )
                names = [str(v.get("name", "Variation")) for v in saved_variations]
                self.position_lab_button.setToolTip(
                    "Saved variations for this exact position:\n" + "\n".join(names)
                )
            else:
                self.position_lab_button.setText("🧪  Open Position Lab")
                self.position_lab_button.setToolTip(
                    "Experiment with legal variations from the currently displayed game position. "
                    "Position Lab never changes the original game."
                )

        # The bar must follow the board's current position, independent of
        # which review row is selected or which side has the next move.
        self.eval_bar.set_orientation(self.user_color == chess.WHITE)
        if self.explain_active:
            # The root is a reviewed position; unanalysed variation plies
            # must not inherit an unrelated game evaluation.
            if self.explain_index == 0 and board.fen() == self.explain_start_fen:
                score, score_text = review_position_evaluation(
                    self.analysis_results, self.explain_base_move_index
                )
            else:
                score, score_text = None, None
        elif self.tactical_exploration:
            score, score_text = None, None
        else:
            score, score_text = review_position_evaluation(self.analysis_results, self.move_index)
        self.eval_bar.set_evaluation(score, score_text)

        if self.explain_active:
            self.position_label.setText(
                f"Explain variation {self.explain_index} / {len(self.explain_sequence)}"
                f"     •     {'White' if board.turn else 'Black'} to move"
            )
        else:
            self.position_label.setText(
                f"Position {self.move_index} / {len(self.moves)}     •     "
                f"{'White' if board.turn else 'Black'} to move"
            )

        self.prev_button.setEnabled(self.move_index > 0 and not self.explain_active)
        self.first_button.setEnabled(self.move_index > 0 and not self.explain_active)
        self.next_button.setEnabled(self.move_index < len(self.moves) and not self.explain_active)
        self.last_button.setEnabled(self.move_index < len(self.moves) and not self.explain_active)
        self._sync_main_board_overlays()
        if self.tactical_exploration:
            self.tactical_arrow_overlay.set_annotations(
                self.tactical_exploration_arrows,
                self.tactical_exploration_square_marks,
            )
            self.tactical_arrow_overlay.show()
            if self.tactical_candidate_pending:
                self.best_move_overlay.raise_()
            else:
                self.tactical_arrow_overlay.raise_()
        mode = ("explain" if self.explain_active else
                "tactical" if self.tactical_exploration else "review")
        present_effects(self, self.board_shell, self.squares, self.render_piece,
                        board, (id(self.game), self.user_color, mode))

    def _navigate_position(self, position):
        """Keep the Moves table on the played move and preserve Overview previews."""
        if self.explain_active or self.tactical_exploration or not 0 <= position <= len(self.moves):
            return
        if (0 < position <= len(self.analysis_results)
                and (self.moves_table.isVisible() or position == len(self.moves))):
            self.show_move_detail(position - 1, after_move=True)
        elif position < len(self.analysis_results):
            self.show_move_detail(position)
        else:
            self.move_index = position
            self.selected_review_row = -1
            self.show_position()

    def go_first(self):
        self._navigate_position(0)

    def go_last(self):
        self._navigate_position(len(self.moves))

    def next_move(self):
        self._navigate_position(self.move_index + 1)

    def previous_move(self):
        self._navigate_position(self.move_index - 1)

    def closeEvent(self, event):
        if self._shutdown_ready:
            event.accept()
            return
        event.ignore()
        if self._closing:
            return
        self._closing = True
        self._coach_poll_timer.stop()
        self.setEnabled(False)
        self.progress.setFormat("Closing Phoenix and finishing pending saves…")
        annotations = getattr(self, "manual_annotations", None)
        if annotations is not None:
            annotations.dispose()
        self._shutdown_review = self._profile_jobs.get("review")
        self._detach_profile_jobs()
        # One serial writer. The barrier runs after every accepted save and pause.
        self._shutdown_barrier = self._profile_pool.submit(lambda: None)
        self._profile_pool.shutdown(wait=False)
        for worker in self.findChildren(QThread):
            if worker.isRunning():
                worker.finished.connect(self._check_shutdown, Qt.ConnectionType.QueuedConnection)
                worker.requestInterruption()
        # Also covers already-finished signals and the non-Qt writer.
        self._shutdown_poll = QTimer(self)
        self._shutdown_poll.timeout.connect(self._check_shutdown)
        self._shutdown_poll.start(30)
        QTimer.singleShot(0, self._check_shutdown)

    def _check_shutdown(self):
        if self._shutdown_ready or not self._shutdown_poll.isActive():
            return
        if not self._shutdown_barrier.done() or any(w.isRunning() for w in self.findChildren(QThread)):
            return
        self._shutdown_poll.stop()
        if self._shutdown_review:
            try:
                _, warning, error, opening_error = self._shutdown_review[1].result()
                issue = error or warning or opening_error
            except Exception as exc:
                issue = str(exc)
            if issue:
                QMessageBox.warning(self, "Review save issue during shutdown", issue)
        self._shutdown_ready = True
        self.close()


if __name__ == "__main__":
    app = QApplication(sys.argv)
    window = ChessAnalyzer()
    if not window.select_startup_profile():
        sys.exit(0)
    window.show()
    sys.exit(app.exec())
