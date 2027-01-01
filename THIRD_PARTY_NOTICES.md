# Third-party software

This source package does not vendor dependency binaries. Install dependencies separately using the instructions in README.md. The following upstream projects retain their own copyright and license terms.

| Component | License | Upstream |
|---|---|---|
| python-chess / chess | GPL-3.0-or-later | https://github.com/niklasf/python-chess |
| Stockfish | GPL-3.0 | https://github.com/official-stockfish/Stockfish |
| PySide6 and Shiboken6 | Qt open-source LGPLv3/GPL options or commercial terms, depending on component | https://doc.qt.io/qtforpython-6/licenses.html |
| Requests | Apache-2.0 | https://github.com/psf/requests |
| psutil (test dependency) | BSD-3-Clause | https://github.com/giampaolo/psutil |

Chess piece SVGs are rendered using python-chess; retain upstream artwork attribution and license notices. Chess.com public API data and optional Lichess puzzle data are external resources, not included datasets. Review their applicable terms before redistribution.

Before distributing a bundled executable or installer, inventory the exact dependencies and artwork, retain all applicable copyright/license notices, provide corresponding source and build instructions as required by GPL, and satisfy applicable Qt LGPL/GPL obligations. A link to an upstream project alone is not a complete binary distribution compliance plan. This document is an initial source-release inventory, not a legal certification. Verify exact installed dependency metadata and transitive licenses before binary publication.
