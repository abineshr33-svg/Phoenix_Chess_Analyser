"""Phoenix Chess Analyzer — Tactical Pattern Detector.

The detector scans each reviewed game ply twice when useful:
- the move actually played;
- Stockfish's top move for that position when it differs.

It reports candidate geometric motifs. It does not claim a motif is a forced
win; the existing Stockfish evaluation and continuation remain the authority
for whether the move is objectively sound.
"""
from __future__ import annotations

from collections import Counter
from typing import Any

import chess
import chess.pgn
from PySide6.QtCore import Qt, Signal
from PySide6.QtGui import QColor, QFont
from PySide6.QtWidgets import (
    QAbstractItemView,
    QComboBox,
    QDialog,
    QFrame,
    QHBoxLayout,
    QHeaderView,
    QLabel,
    QPushButton,
    QTableWidget,
    QTableWidgetItem,
    QVBoxLayout,
    QWidget,
)


PIECE_NAMES = {
    chess.PAWN: "Pawn",
    chess.KNIGHT: "Knight",
    chess.BISHOP: "Bishop",
    chess.ROOK: "Rook",
    chess.QUEEN: "Queen",
    chess.KING: "King",
}
PIECE_VALUES = {
    chess.PAWN: 1.0,
    chess.KNIGHT: 3.0,
    chess.BISHOP: 3.2,
    chess.ROOK: 5.0,
    chess.QUEEN: 9.0,
    chess.KING: 100.0,
}
SLIDER_DIRECTIONS = {
    chess.ROOK: ((1, 0), (-1, 0), (0, 1), (0, -1)),
    chess.BISHOP: ((1, 1), (1, -1), (-1, 1), (-1, -1)),
    chess.QUEEN: (
        (1, 0), (-1, 0), (0, 1), (0, -1),
        (1, 1), (1, -1), (-1, 1), (-1, -1),
    ),
}
PATTERN_ORDER = (
    "Checkmate",
    "Double check",
    "Fork",
    "Pin",
    "Skewer",
    "Discovered check",
    "Discovered attack",
    "Check",
    "Undefended piece attacked",
)


def _side_name(color: chess.Color) -> str:
    return "White" if color == chess.WHITE else "Black"


def _piece_label(piece: chess.Piece) -> str:
    return f"{_side_name(piece.color)} {PIECE_NAMES[piece.piece_type]}"


def _piece_at(board: chess.Board, square: chess.Square) -> chess.Piece | None:
    return board.piece_at(square)


def _square(square: chess.Square) -> str:
    return chess.square_name(square)


def _piece_value(piece: chess.Piece) -> float:
    return PIECE_VALUES[piece.piece_type]


def _ray_tactics(board: chess.Board, attacker_color: chess.Color) -> dict[tuple, dict[str, Any]]:
    """Find pins and skewers formed by one of the side's sliding pieces."""
    found: dict[tuple, dict[str, Any]] = {}
    for attacker_square, attacker in board.piece_map().items():
        if attacker.color != attacker_color or attacker.piece_type not in SLIDER_DIRECTIONS:
            continue
        source_file = chess.square_file(attacker_square)
        source_rank = chess.square_rank(attacker_square)
        for df, dr in SLIDER_DIRECTIONS[attacker.piece_type]:
            file_index = source_file + df
            rank_index = source_rank + dr
            front_square = None
            front_piece = None
            while 0 <= file_index < 8 and 0 <= rank_index < 8:
                target_square = chess.square(file_index, rank_index)
                target_piece = board.piece_at(target_square)
                if target_piece is not None:
                    if front_piece is None:
                        # The first blocker must be an enemy piece.
                        if target_piece.color == attacker_color:
                            break
                        front_square = target_square
                        front_piece = target_piece
                    else:
                        # The second blocker must also be an enemy piece.
                        if target_piece.color != attacker_color:
                            front_value = _piece_value(front_piece)
                            rear_value = _piece_value(target_piece)
                            pattern = None
                            detail = ""
                            if target_piece.piece_type == chess.KING:
                                pattern = "Pin"
                                detail = "absolute pin to the king"
                            elif rear_value > front_value:
                                pattern = "Pin"
                                detail = "relative pin to a more valuable piece"
                            elif front_value > rear_value and front_value >= 3.0:
                                pattern = "Skewer"
                                detail = "the more valuable front piece is exposed ahead of a second target"

                            if pattern:
                                key = (pattern, attacker_square, front_square, target_square)
                                found[key] = {
                                    "pattern": pattern,
                                    "attacker_square": attacker_square,
                                    "front_square": front_square,
                                    "rear_square": target_square,
                                    "detail": detail,
                                }
                        break
                file_index += df
                rank_index += dr
    return found


def _live_attackers(board: chess.Board, color: chess.Color, square: chess.Square) -> set[chess.Square]:
    """Return attackers while excluding pieces absolutely pinned to their king."""
    attackers = set(board.attackers(color, square))
    return {
        attacker_square for attacker_square in attackers
        if not board.is_pinned(color, attacker_square)
    }


def _candidate_patterns(
    board_before: chess.Board,
    move: chess.Move,
    *,
    ply_index: int,
    move_number: int,
    mover_name: str,
    source_kind: str,
    classification: str,
    game_move_san: str,
    game_move_uci: str,
    analysis_aligned: bool,
) -> list[dict[str, Any]]:
    """Detect motifs created by one candidate move from a legal position."""
    if move not in board_before.legal_moves:
        return []

    actor = board_before.turn
    enemy = not actor
    mover_piece = board_before.piece_at(move.from_square)
    if mover_piece is None:
        return []

    san = board_before.san(move)
    move_label = f"{move_number}{'.' if actor == chess.WHITE else '...'}{san}"
    game_move_label = f"{move_number}{'.' if actor == chess.WHITE else '...'}{game_move_san}"
    before = board_before.copy(stack=True)
    after = board_before.copy(stack=True)
    before_ray_patterns = set(_ray_tactics(before, actor))
    before_attack_map = {
        square: set(before.attackers(actor, square))
        for square, piece in before.piece_map().items()
        if piece.color == enemy
    }
    before_enemy_king = before.king(enemy)
    was_check = bool(
        before_enemy_king is not None
        and before.is_attacked_by(actor, before_enemy_king)
    )

    after.push(move)
    findings: list[dict[str, Any]] = []
    seen: set[tuple] = set()

    def add(pattern: str, description: str, squares: list[chess.Square], signature: tuple):
        if signature in seen:
            return
        seen.add(signature)
        findings.append({
            "pattern": pattern,
            "description": description,
            "squares": list(dict.fromkeys(square for square in squares if square is not None)),
            "ply_index": ply_index,
            "move_number": move_number,
            "side": mover_name,
            "move_san": san,
            "move_label": move_label,
            "move_uci": move.uci(),
            "game_move_san": game_move_san,
            "game_move_label": game_move_label,
            "game_move_uci": game_move_uci,
            "source_kind": source_kind,
            "source_label": (
                f"Actual game move — {move_label} (played)" if source_kind == "played"
                else f"Stockfish alternative — {move_label} (NOT played); game move: {game_move_label}"
            ),
            "classification": classification,
            "analysis_aligned": bool(analysis_aligned),
            "fen_before": before.fen(),
            "fen_after": after.fen(),
        })

    moved_piece_after = after.piece_at(move.to_square)
    moved_label = _piece_label(moved_piece_after) if moved_piece_after else _piece_label(mover_piece)

    # 1. Fork: the piece that just moved directly attacks at least two
    # meaningful enemy targets. Pawn-only attacks are intentionally omitted
    # to reduce noisy results in the first detector release.
    fork_targets: list[chess.Square] = []
    for target_square, target_piece in after.piece_map().items():
        if target_piece.color == actor:
            continue
        if target_piece.piece_type == chess.PAWN:
            continue
        if move.to_square in after.attackers(actor, target_square):
            fork_targets.append(target_square)
    if len(fork_targets) >= 2:
        target_text = ", ".join(
            f"{_piece_label(after.piece_at(sq))} on {_square(sq)}"
            for sq in fork_targets
        )
        add(
            "Fork",
            f"The {moved_label} on {_square(move.to_square)} attacks multiple targets: {target_text}.",
            [move.from_square, move.to_square] + fork_targets,
            ("fork", move.to_square, tuple(sorted(fork_targets))),
        )

    # 2. New pins and skewers. Compare before/after signatures so a pre-existing
    # alignment is not repeatedly reported on every later move.
    after_ray_patterns = _ray_tactics(after, actor)
    for signature, motif in after_ray_patterns.items():
        if signature in before_ray_patterns:
            continue
        attacker_piece = after.piece_at(motif["attacker_square"])
        front_piece = after.piece_at(motif["front_square"])
        rear_piece = after.piece_at(motif["rear_square"])
        if not attacker_piece or not front_piece or not rear_piece:
            continue
        if motif["pattern"] == "Pin":
            description = (
                f"The {_piece_label(attacker_piece)} on {_square(motif['attacker_square'])} "
                f"pins the {_piece_label(front_piece)} on {_square(motif['front_square'])} "
                f"to the {_piece_label(rear_piece)} on {_square(motif['rear_square'])} "
                f"({motif['detail']})."
            )
        else:
            description = (
                f"The {_piece_label(attacker_piece)} on {_square(motif['attacker_square'])} "
                f"skewers the {_piece_label(front_piece)} on {_square(motif['front_square'])}; "
                f"the {_piece_label(rear_piece)} on {_square(motif['rear_square'])} is behind it."
            )
        add(
            motif["pattern"], description,
            [motif["attacker_square"], motif["front_square"], motif["rear_square"]],
            signature,
        )

    # 3. Discovered attacks: a friendly rook/bishop/queen gains a new line
    # attack because the just-moved piece vacated a square between it and target.
    for target_square, target_piece in after.piece_map().items():
        if target_piece.color == actor:
            continue
        before_attackers = before_attack_map.get(target_square, set())
        after_attackers = set(after.attackers(actor, target_square))
        for slider_square in after_attackers - before_attackers:
            if slider_square == move.to_square:
                continue
            slider_piece = after.piece_at(slider_square)
            if not slider_piece or slider_piece.piece_type not in SLIDER_DIRECTIONS:
                continue
            between_mask = chess.between(slider_square, target_square)
            if not (chess.BB_SQUARES[move.from_square] & between_mask):
                continue
            pattern = (
                "Discovered check" if target_piece.piece_type == chess.KING
                else "Discovered attack"
            )
            description = (
                f"Moving the {moved_label} from {_square(move.from_square)} "
                f"uncovered the {_piece_label(slider_piece)} on {_square(slider_square)} "
                f"against the {_piece_label(target_piece)} on {_square(target_square)}."
            )
            add(
                pattern, description,
                [move.from_square, move.to_square, slider_square, target_square],
                ("discovered", slider_square, target_square),
            )

    # 4. Check, double check and immediate checkmate.
    enemy_king = after.king(enemy)
    checking_attackers = (
        set(after.attackers(actor, enemy_king)) if enemy_king is not None else set()
    )
    if after.is_checkmate():
        add(
            "Checkmate",
            f"{san} delivers checkmate. The opposing king has no legal escape.",
            [move.from_square, move.to_square, enemy_king] if enemy_king is not None else [move.from_square, move.to_square],
            ("checkmate", move.uci()),
        )
    elif len(checking_attackers) >= 2:
        attacker_squares = sorted(checking_attackers)
        add(
            "Double check",
            "The opposing king is checked by two pieces at once: "
            + ", ".join(
                f"{_piece_label(after.piece_at(sq))} on {_square(sq)}"
                for sq in attacker_squares if after.piece_at(sq)
            ) + ".",
            [move.from_square, move.to_square, enemy_king] + attacker_squares,
            ("double-check", tuple(attacker_squares), enemy_king),
        )
    elif checking_attackers and not was_check:
        add(
            "Check",
            f"{san} gives check to the {_side_name(enemy)} king.",
            [move.from_square, move.to_square, enemy_king],
            ("check", move.uci()),
        )

    # 5. Newly attacked undefended valuable pieces. This is explicitly marked
    # as a candidate because static attack geometry is not a substitute for
    # checking the full tactical exchange with the engine.
    for target_square, target_piece in after.piece_map().items():
        if target_piece.color == actor or target_piece.piece_type in (chess.PAWN, chess.KING):
            continue
        old_attackers = before_attack_map.get(target_square, set())
        new_attackers = _live_attackers(after, actor, target_square)
        newly_attacked_by = new_attackers - old_attackers
        if not newly_attacked_by:
            continue
        defenders = _live_attackers(after, enemy, target_square)
        if defenders:
            continue
        attacker_square = min(newly_attacked_by)
        attacker_piece = after.piece_at(attacker_square)
        if attacker_piece is None:
            continue
        description = (
            f"The {_piece_label(target_piece)} on {_square(target_square)} is newly attacked by "
            f"the {_piece_label(attacker_piece)} on {_square(attacker_square)} and has no geometric defender. "
            "Check the engine line before assuming it can be won safely."
        )
        add(
            "Undefended piece attacked", description,
            [move.from_square, move.to_square, attacker_square, target_square],
            ("undefended", attacker_square, target_square),
        )

    return findings


def scan_game_tactics(
    game: chess.pgn.Game,
    moves: list[chess.Move],
    analysis_results: list[dict[str, Any]],
) -> list[dict[str, Any]]:
    """Scan every PGN ply using the board itself as the source of move/side labels.

    The PGN mainline is canonical for the move that was actually played. Analysis
    metadata is cross-checked before a Stockfish alternative is attached to that
    ply, preventing a stale/misaligned analysis row from being labelled as the
    actual game move or attributed to the wrong player.
    """
    if game is None or not moves or not analysis_results:
        return []

    pgn_moves = list(game.mainline_moves())
    supplied_moves = list(moves)
    if pgn_moves != supplied_moves:
        raise ValueError(
            "The reviewed move list does not match the loaded PGN mainline. "
            "Reload and analyse this game before running the tactical scan."
        )
    if len(analysis_results) != len(pgn_moves):
        raise ValueError(
            f"Analysis alignment error: the PGN has {len(pgn_moves)} plies, "
            f"but Stockfish has {len(analysis_results)} result rows. Re-run game analysis."
        )

    board = game.board()
    findings: list[dict[str, Any]] = []

    for index, played_move in enumerate(pgn_moves):
        if played_move not in board.legal_moves:
            raise ValueError(
                f"The PGN contains an illegal or out-of-sync move at ply {index + 1}."
            )

        result = analysis_results[index]
        # Always derive mover and move number from the exact PGN position.
        # Never trust side/move-number labels copied from an analysis row.
        mover_name = _side_name(board.turn)
        move_number = board.fullmove_number
        played_san = board.san(played_move)
        classification = str(result.get("classification") or "Unclassified")

        # Validate that the analysis row really belongs to this exact PGN ply.
        # If anything disagrees, retain detections from the real played move but
        # do not attach an alternative move or a potentially incorrect label.
        alignment_issues: list[str] = []
        if result.get("ply") is not None:
            try:
                if int(result["ply"]) != index + 1:
                    alignment_issues.append("ply index")
            except (TypeError, ValueError):
                alignment_issues.append("invalid ply index")
        if result.get("player") and str(result["player"]) != mover_name:
            alignment_issues.append("side to move")
        if result.get("move_number") is not None:
            try:
                if int(result["move_number"]) != move_number:
                    alignment_issues.append("move number")
            except (TypeError, ValueError):
                alignment_issues.append("invalid move number")

        stored_played_uci = result.get("played_move_uci")
        if stored_played_uci:
            try:
                if chess.Move.from_uci(stored_played_uci) != played_move:
                    alignment_issues.append("played move")
            except (TypeError, ValueError):
                alignment_issues.append("invalid played move")

        aligned = not alignment_issues
        if not aligned:
            classification = "Analysis alignment mismatch"

        # This is always the actual move in the PGN, not a value copied from
        # analysis_results. A finding with source_kind='played' therefore cannot
        # accidentally describe an engine alternative.
        findings.extend(_candidate_patterns(
            board, played_move,
            ply_index=index,
            move_number=move_number,
            mover_name=mover_name,
            source_kind="played",
            classification=classification,
            game_move_san=played_san,
            game_move_uci=played_move.uci(),
            analysis_aligned=aligned,
        ))

        best_move = None
        if aligned:
            try:
                best_uci = result.get("best_move_uci")
                if best_uci:
                    candidate = chess.Move.from_uci(best_uci)
                    if candidate in board.legal_moves:
                        best_move = candidate
            except (TypeError, ValueError):
                best_move = None

        if best_move is not None and best_move != played_move:
            findings.extend(_candidate_patterns(
                board, best_move,
                ply_index=index,
                move_number=move_number,
                mover_name=mover_name,
                source_kind="best",
                classification=str(result.get("classification") or "Unclassified"),
                game_move_san=played_san,
                game_move_uci=played_move.uci(),
                analysis_aligned=True,
            ))

        board.push(played_move)

    # Stable order: chronological PGN ply, actual move before engine alternative,
    # then a consistent motif priority.
    priority = {name: rank for rank, name in enumerate(PATTERN_ORDER)}
    findings.sort(key=lambda item: (
        item["ply_index"],
        0 if item["source_kind"] == "played" else 1,
        priority.get(item["pattern"], 99),
    ))
    return findings


class TacticalPatternDialog(QDialog):
    """Review candidate tactical motifs and jump to their game positions."""

    jump_requested = Signal(object)

    def __init__(self, findings: list[dict[str, Any]], parent=None):
        super().__init__(parent)
        self.findings = list(findings or [])
        self.visible_findings: list[dict[str, Any]] = []
        self.selected_finding: dict[str, Any] | None = None
        self.setWindowTitle("Phoenix — Tactical Pattern Detector")
        self.resize(1080, 690)
        self.setMinimumSize(850, 560)

        root = QVBoxLayout(self)
        root.setContentsMargins(18, 16, 18, 16)
        root.setSpacing(10)

        title = QLabel("♞  TACTICAL PATTERN DETECTOR")
        title.setStyleSheet("font-size:22px;font-weight:800;color:#f1f1f1;")
        root.addWidget(title)

        intro = QLabel(
            "Phoenix scans the reviewed game for tactical patterns in the moves that were played "
            "and in Stockfish's top alternatives when they differ. Select a finding to inspect it on the board."
        )
        intro.setWordWrap(True)
        intro.setStyleSheet("color:#b7b7b7;font-size:13px;")
        root.addWidget(intro)

        summary = QFrame()
        summary.setStyleSheet("QFrame {background:#292929;border:1px solid #414141;border-radius:8px;}")
        summary_layout = QHBoxLayout(summary)
        summary_layout.setContentsMargins(12, 10, 12, 10)
        summary_layout.setSpacing(12)
        counts = Counter(item["pattern"] for item in self.findings)
        summary_layout.addWidget(self._metric("Patterns found", str(len(self.findings))))
        summary_layout.addWidget(self._metric("Findings from played moves", str(sum(1 for item in self.findings if item["source_kind"] == "played"))))
        summary_layout.addWidget(self._metric("Findings from Stockfish alternatives", str(sum(1 for item in self.findings if item["source_kind"] == "best"))))
        summary_layout.addStretch(1)
        root.addWidget(summary)

        filter_row = QHBoxLayout()
        filter_label = QLabel("Filter pattern:")
        filter_label.setStyleSheet("color:#dddddd;font-weight:600;")
        filter_row.addWidget(filter_label)
        self.filter_combo = QComboBox()
        self.filter_combo.addItem("All patterns", "All")
        for pattern in PATTERN_ORDER:
            if counts.get(pattern):
                self.filter_combo.addItem(f"{pattern} ({counts[pattern]})", pattern)
        self.filter_combo.currentIndexChanged.connect(self._refresh_table)
        filter_row.addWidget(self.filter_combo, 1)
        filter_row.addStretch(2)
        root.addLayout(filter_row)

        self.table = QTableWidget(0, 6)
        self.table.setHorizontalHeaderLabels([
            "Candidate move", "Side", "Pattern", "Source", "Actual game move", "Key squares"
        ])
        header = self.table.horizontalHeader()
        header.setSectionResizeMode(QHeaderView.ResizeMode.Interactive)
        header.setStretchLastSection(False)
        self.table.setWordWrap(True)
        self.table.setTextElideMode(Qt.TextElideMode.ElideNone)
        self.table.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.table.verticalHeader().setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        header.sectionResized.connect(lambda *_: self.table.resizeRowsToContents())
        self.table.verticalHeader().setVisible(False)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.table.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        self.table.setAlternatingRowColors(True)
        self.table.cellClicked.connect(self._show_detail)
        self.table.setStyleSheet(
            "QTableWidget {background:#202020;alternate-background-color:#292929;gridline-color:#414141;"
            "selection-background-color:#3d6542;color:#f1f1f1;border:1px solid #414141;}"
            "QHeaderView::section {background:#323232;color:#f1f1f1;padding:7px;border:0;font-weight:700;}"
        )
        root.addWidget(self.table, 1)

        self.detail_label = QLabel("Select a pattern to see what it means and which squares are involved.")
        self.detail_label.setWordWrap(True)
        self.detail_label.setMinimumHeight(72)
        self.detail_label.setStyleSheet(
            "background:#292929;border:1px solid #414141;border-radius:8px;padding:10px;color:#d9e9c5;"
        )
        root.addWidget(self.detail_label)

        note = QLabel(
            "Important: these are geometry-based pattern candidates, not proof of a forced win. "
            "Pins, forks and discovered attacks can be positionally relevant even when the engine does not recommend a material gain. "
            "Use the existing Stockfish evaluation and continuation to judge the tactic."
        )
        note.setWordWrap(True)
        note.setStyleSheet("color:#a9a9a9;font-size:11px;")
        root.addWidget(note)

        footer = QHBoxLayout()
        footer.addStretch(1)
        self.view_button = QPushButton("Show selected candidate on board")
        self.view_button.setEnabled(False)
        self.view_button.setStyleSheet(
            "QPushButton {background:#81b64c;color:#172012;border:0;border-radius:7px;padding:10px 16px;font-weight:700;}"
            "QPushButton:disabled {background:#444444;color:#888888;}"
        )
        self.view_button.clicked.connect(self._jump_to_selected)
        footer.addWidget(self.view_button)
        close_button = QPushButton("Close")
        close_button.clicked.connect(self.reject)
        close_button.setStyleSheet("QPushButton {background:#414141;color:#f1f1f1;border:0;border-radius:7px;padding:10px 16px;font-weight:700;}")
        footer.addWidget(close_button)
        root.addLayout(footer)

        self.setStyleSheet(
            "QDialog {background:#202020;color:#f1f1f1;font-family:'Segoe UI',Arial;font-size:13px;}"
            "QComboBox {background:#323232;color:#f1f1f1;border:1px solid #555555;border-radius:6px;padding:7px;}"
        )
        self._refresh_table()

    @staticmethod
    def _metric(label: str, value: str) -> QWidget:
        widget = QWidget()
        layout = QVBoxLayout(widget)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(2)
        value_label = QLabel(value)
        value_label.setStyleSheet("font-size:20px;font-weight:800;color:#c9f0a7;")
        text_label = QLabel(label)
        text_label.setStyleSheet("font-size:11px;color:#b7b7b7;")
        layout.addWidget(value_label)
        layout.addWidget(text_label)
        return widget

    def _refresh_table(self):
        pattern_filter = self.filter_combo.currentData()
        self.visible_findings = [
            item for item in self.findings
            if pattern_filter == "All" or item["pattern"] == pattern_filter
        ]
        self.table.setRowCount(len(self.visible_findings))
        self.selected_finding = None
        self.view_button.setEnabled(False)

        for row, finding in enumerate(self.visible_findings):
            source_text = (
                "PLAYED IN GAME" if finding["source_kind"] == "played"
                else "Stockfish alternative\nNOT PLAYED"
            )
            values = [
                finding.get("move_label", f"{finding['move_number']}{'.' if finding['side'] == 'White' else '...'}{finding['move_san']}"),
                finding["side"],
                finding["pattern"],
                source_text,
                finding.get("game_move_label", "Unknown"),
                ", ".join(_square(sq) for sq in finding["squares"]),
            ]
            for column, value in enumerate(values):
                cell = QTableWidgetItem(value)
                cell.setFlags(cell.flags() & ~Qt.ItemFlag.ItemIsEditable)
                cell.setToolTip(value)
                if column in (0, 4):
                    font = cell.font()
                    font.setBold(True)
                    cell.setFont(font)
                if column == 2:
                    cell.setForeground(QColor("#c9f0a7" if finding["source_kind"] == "played" else "#f0c36a"))
                    cell.setFont(QFont("Segoe UI", 9, QFont.Weight.Bold))
                elif column == 3:
                    cell.setForeground(QColor("#c9f0a7" if finding["source_kind"] == "played" else "#f0c36a"))
                    cell.setToolTip(finding.get("source_label", value))
                elif column == 4 and finding["source_kind"] == "best":
                    cell.setForeground(QColor("#f0c36a"))
                    cell.setToolTip("This is the actual move played in the PGN; the candidate in column 1 was not played.")
                self.table.setItem(row, column, cell)

        # Measure all populated cells after applying their fonts and the dialog style.
        self.table.resizeColumnsToContents()
        for column, minimum in enumerate((125, 65, 195, 180, 145, 110)):
            self.table.setColumnWidth(column, max(minimum, self.table.columnWidth(column) + 12))
        self.table.resizeRowsToContents()

        if self.visible_findings:
            self.table.selectRow(0)
            self._show_detail(0, 0)
        else:
            if self.findings:
                text = "No findings match this filter. Choose another pattern or select All patterns."
            else:
                text = (
                    "No candidate tactical patterns were found in this game by the current detector. "
                    "That does not prove the game contained no tactics; this first version focuses on "
                    "forks, pins, skewers, discovered attacks, checks, checkmates and newly attacked undefended pieces."
                )
            self.detail_label.setText(text)

    def _show_detail(self, row: int, column: int):
        if not (0 <= row < len(self.visible_findings)):
            self.selected_finding = None
            self.view_button.setEnabled(False)
            return
        finding = self.visible_findings[row]
        self.selected_finding = finding
        self.view_button.setEnabled(True)
        source_text = finding["source_label"]
        classification = finding.get("classification", "Unclassified")
        if finding["source_kind"] == "played":
            provenance = (
                f"ACTUAL GAME MOVE: {finding.get('game_move_label', finding['move_label'])} "
                f"was played by {finding['side']} in the real game. The study board will start BEFORE this move "
                "so you can replay it on a temporary copy, then use exactly the same manual arrows and annotations "
                "available for Stockfish alternatives. The PGN itself is never changed."
            )
            self.view_button.setText("Explore played move on sandbox")
        else:
            provenance = (
                f"STOCKFISH ALTERNATIVE: {finding['move_label']} was NOT played. "
                f"The actual move in the PGN was {finding.get('game_move_label', 'unknown')}. "
                "The study board starts BEFORE this candidate so you can play it on a temporary copy, then add manual arrows."
            )
            self.view_button.setText("Explore Stockfish alternative on sandbox")
        alignment_note = (
            "\nWARNING: the associated Stockfish row did not match the PGN side/move metadata. "
            "Only the actual PGN move was scanned; no Stockfish alternative was attached."
            if not finding.get("analysis_aligned", True) else ""
        )
        self.detail_label.setText(
            f"{finding['pattern']}  ·  Candidate: {finding.get('move_label', finding['move_san'])}\n"
            f"{provenance}\n{source_text}  ·  Actual move classification: {classification}{alignment_note}\n\n"
            f"{finding['description']}\n"
            f"Key squares: {', '.join(_square(sq) for sq in finding['squares'])}."
        )

    def _jump_to_selected(self):
        if not self.selected_finding:
            return
        finding = self.selected_finding
        # Pass the complete finding so the main window can validate the PGN
        # move, side, candidate UCI and source kind before changing the board.
        self.jump_requested.emit(dict(finding))
        self.accept()
