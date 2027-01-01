# Phoenix Chess Analyzer

**A Windows desktop chess analysis and personalized training application powered by Stockfish.**

![Python](https://img.shields.io/badge/Python-3.14-blue) ![Platform](https://img.shields.io/badge/Platform-Windows-blue) ![License](https://img.shields.io/badge/License-GPL--3.0-green)

Phoenix helps players understand their completed games, explore alternatives and turn mistakes into targeted practice. It is an analysis-only application, not a bot for playing online games.

## Features

- **Game Review:** PGN and Chess.com game import, evaluation graph, move classifications, best lines, accuracy estimates and phase breakdowns.
- **Explain Mode:** guided and interactive exploration of moves and alternatives.
- **Tactical analysis:** tactical pattern detection and exploration.
- **Position and Variation Labs:** analyze positions, save lines and compare alternatives.
- **Training:** Standard Guided and Full Line practice, hints and solutions; import custom puzzles.
- **Opening Performance:** opening statistics, results and accuracy across games.
- **Opening Repertoire:** build, import and practice opening lines.
- **Personalized Coach:** initial analysis of up to 100 recent games, incremental updates, performance trends and accuracy history.
- **Multiple profiles:** separate local data for each Chess.com username.

Accuracy and performance ratings are Phoenix estimates, not official Chess.com metrics. Coaching uses engine evaluations and statistical tracking, not a separately trained neural network.

## Technology

Python, PySide6 (Qt), python-chess, Stockfish (UCI), Requests, JSON persistence and background workers.

## Run from source on Windows

Use a writable project folder. The original Windows build was tested with Python 3.14.5. The public source variant still requires a fresh runtime check.

1. Download or clone this repository and open PowerShell in its root.
2. Create a virtual environment and install dependencies:

   ```powershell
   py -3.14 -m venv .venv
   .\.venv\Scripts\python.exe -m pip install -r requirements.txt
   ```

3. Download a compatible Windows x86-64 Stockfish executable from the [official releases](https://github.com/official-stockfish/Stockfish/releases). Extract it and place the executable at `engine/stockfish-windows-x86-64-universal.exe` (rename the executable if needed; choose a build compatible with your CPU). Retain its accompanying license files locally.
4. Launch the GUI:

   ```powershell
   .\.venv\Scripts\python.exe app.py
   ```

5. Enter your Chess.com username. Internet access is needed for online game fetching. PGN analysis uses the local engine.

`main.py` is a separate command-line engine connectivity example, not the GUI entry point.

## Data and privacy

The source application stores profile data in the project directory, including `player_data/` and JSON files. These are excluded from version control. Never commit your personal game history, credentials or local configuration. Back up data before changing versions. For old single-player data only, `PHOENIX_LEGACY_OWNER` can explicitly identify its owner before startup; leave it unset for a fresh installation. Do not point the public source copy at your only backup.

## Engineering and testing

The original Windows v1.0 build underwent staged optimization, manual regression checks and an eight-hour stability probe. See [performance results](docs/PERFORMANCE.md) and [architecture](docs/ARCHITECTURE.md). The historical acceptance probe is retained as evidence of the original test procedure; it intentionally checks the original source and engine hashes and will reject the privacy-adjusted public variant.

## Status

Version 1.0 was installed and manually verified by the developer. This public source variant removes a personal default username. Its fresh-install and migration checks remain pending. A downloadable Windows installer is not included in this repository package. Voice coaching is a future enhancement.

## License and acknowledgements

Phoenix source is offered under GPL-3.0-only; see [LICENSE](LICENSE). Third-party components retain their own licenses; see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). Phoenix is an independent project and is not affiliated with Chess.com, Lichess or Stockfish.
