import chess
import chess.engine
from stockfish_manager import StockfishSession


if __name__ == "__main__":
    session = StockfishSession()
    try:
        engine = session.start()
        print("Stockfish connected successfully!")
        board = chess.Board()
        print("\nStarting position:")
        print(board)
        result = engine.analyse(board, chess.engine.Limit(time=2.0))
        best_move = result["pv"][0]
        print("\nStockfish Analysis")
        print("-------------------")
        print("Best Move:", board.san(best_move))
        print("Evaluation:", result["score"].white())
        print("\nAnalysis completed successfully!")
    finally:
        session.close()
