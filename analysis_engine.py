
import chess
import chess.engine
import chess.pgn
import io
from stockfish_manager import StockfishSession


class StockfishAnalyzer:

    def __init__(self):
        self.session = StockfishSession()
        self.engine_path = self.session.engine_path
        self.engine = self.session.start()

        print("Stockfish connected successfully!")

    def analyze_position(self, board, depth=12):

        result = self.engine.analyse(
            board,
            chess.engine.Limit(depth=depth)
        )

        best_move = result["pv"][0]

        return {
            "best_move": board.san(best_move),
            "evaluation": result["score"].white().score(
                mate_score=100000
            ) / 100
        }

    def analyze_game(self, pgn_text, depth=12):

        game = chess.pgn.read_game(io.StringIO(pgn_text))

        if game is None:
            raise ValueError("Invalid PGN game.")

        moves = list(game.mainline_moves())

        if not moves:
            raise ValueError(
                "PGN was read, but no chess moves were found."
            )

        board = game.board()
        results = []

        print("Total moves found:", len(moves))

        for move_number, move in enumerate(moves, start=1):

            player = "White" if board.turn == chess.WHITE else "Black"

            before = self.engine.analyse(
                board,
                chess.engine.Limit(depth=depth)
            )

            best_move = before["pv"][0]
            best_move_san = board.san(best_move)
            played_move_san = board.san(move)

            before_score = before["score"].pov(
                board.turn
            ).score(mate_score=100000)

            board.push(move)

            after = self.engine.analyse(
                board,
                chess.engine.Limit(depth=depth)
            )

            after_score = after["score"].pov(
                not board.turn
            ).score(mate_score=100000)

            centipawn_loss = max(
                0,
                before_score - after_score
            )

            move_data = {
                "move_number": move_number,
                "player": player,
                "played_move": played_move_san,
                "best_move": best_move_san,
                "evaluation_before": round(before_score / 100, 2),
                "evaluation_after": round(after_score / 100, 2),
                "centipawn_loss": centipawn_loss
            }

            results.append(move_data)

            print(
                f"{move_number}. {player}: "
                f"{played_move_san} | "
                f"Best: {best_move_san} | "
                f"Loss: {centipawn_loss} cp"
            )

        return results

    def close(self):
        self.session.close()
        self.engine = None


if __name__ == "__main__":

    sample_pgn = """[Event "Test Game"]
[Site "Local"]
[Date "2026.12.25"]
[Round "1"]
[White "Player 1"]
[Black "Player 2"]
[Result "*"]

1. e4 e5 2. Nf3 Nc6 3. Bb5 a6 *
"""

    analyzer = StockfishAnalyzer()

    try:
        results = analyzer.analyze_game(
            sample_pgn,
            depth=12
        )

        print("\n========== GAME ANALYSIS ==========\n")

        for move in results:
            print(move)

    except Exception as error:
        print("ANALYSIS ERROR:", error)

    finally:
        analyzer.close()
