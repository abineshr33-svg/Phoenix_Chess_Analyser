# Architecture

Phoenix is a modular Python desktop application. PySide6 supplies the GUI, python-chess handles chess positions and notation, and Stockfish performs local UCI engine analysis. Requests accesses public Chess.com archives. JSON files hold local profile state.

| Module | Responsibility |
|---|---|
| app.py | GUI entry point, game review, Explain Mode, profile coordination |
| analysis_engine.py | Evaluation and analysis helpers |
| stockfish_manager.py | Engine session ownership, cancellation and cleanup |
| chesscom_sync.py | Archive fetching, caching, game identity and incremental training planning |
| personalized_coach.py | Player performance storage, coaching dashboard and trends |
| opening_performance.py | Opening statistics and accuracy calculations |
| opening_repertoire.py | Repertoire storage and interactive practice |
| position_lab.py | Position analysis and saved variations |
| training_generator.py | Guided training and imported puzzle management |
| tactical_detector.py | Tactical pattern detection and display |
| board_effects.py | Board animation and presentation effects |
| main.py | Standalone engine connectivity example |
| Phoenix_Phase_7_Test.py | Historical acceptance and stability probe |

## Data flow

1. Select a profile and import a completed game or position.
2. Parse chess moves and evaluate positions using isolated Stockfish sessions.
3. Present evaluations, tactical findings and training opportunities in the GUI.
4. Save relevant results to the active profile and update its performance dashboard.

Background workers keep long-running analysis and network tasks away from the GUI thread. Engine sessions have explicit cancellation and cleanup. Profile-specific storage and duplicate checks support incremental coaching. Atomic save operations protect selected persistent records against interrupted writes.

The public source removes a hardcoded legacy owner. It does not introduce a new coaching algorithm or change engine search depth.
