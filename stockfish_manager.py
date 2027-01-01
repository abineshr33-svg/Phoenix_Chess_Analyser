"""Shared Stockfish process lifecycle for Phoenix Chess Analyzer.

Each analysis task owns its own session. This avoids sharing one python-chess
engine process across GUI/background threads, which is unsafe.
"""
from pathlib import Path
from threading import Event

import chess.engine


def retire_worker(worker):
    """GUI thread only. Keep a closing dialog's task alive until it exits."""
    from PySide6.QtCore import QCoreApplication

    if worker is None:
        return
    owner = worker.parent()
    while owner is not None and owner.parent() is not None:
        owner = owner.parent()
    # A standalone dialog has no main window. Avoid parenting to that dialog.
    if owner is None or owner.inherits("QDialog"):
        owner = QCoreApplication.instance()
    if worker.parent() is not owner:
        worker.setParent(owner)
    worker.finished.connect(worker.deleteLater)
    if worker.isRunning():
        worker.requestInterruption()
    else:
        # finished may already have been emitted before we connected.
        worker.deleteLater()


class EngineWorkerMixin:
    """Mix into QThread workers. Keep the command-line engine independent of Qt."""
    _session = None

    def bind_session(self, session):
        self._session = session
        if self.isInterruptionRequested():
            session.cancel()
        return session

    def requestInterruption(self):
        super().requestInterruption()
        session = self._session
        if session is not None:
            session.cancel()


class StockfishSession:
    """Start, configure, and safely close one Stockfish process."""

    def __init__(self, engine_path=None):
        project_dir = Path(__file__).resolve().parent
        self.engine_path = Path(engine_path) if engine_path else (
            project_dir / "engine" / "stockfish-windows-x86-64-universal.exe"
        )
        self.engine = None
        self._cancelled = Event()

    def cancel(self):
        """Request UCI stop on the engine loop. Escalate only for this process."""
        if self._cancelled.is_set():
            return
        self._cancelled.set()
        engine = self.engine
        if engine is None:
            return  # start() checks again after the UCI handshake.

        def force_close():
            if self.engine is engine and not engine.returncode.done() and not engine.transport.is_closing():
                engine.transport.close()

        def stop(retry=True):
            if self.engine is not engine or engine.returncode.done() or engine.transport.is_closing():
                return
            if retry:
                # A first stop can precede "go" during UCI readiness negotiation.
                engine.protocol.loop.call_later(0.1, stop, False)
                engine.protocol.loop.call_later(0.75, force_close)
            try:
                engine.protocol.send_line("stop")
            except (OSError, RuntimeError, chess.engine.EngineError):
                force_close()

        try:
            engine.protocol.loop.call_soon_threadsafe(stop)
        except RuntimeError:
            pass  # The engine event loop already exited.

    def start(self, *, show_wdl=False, skill_level=None):
        if self._cancelled.is_set():
            raise InterruptedError("Stockfish task cancelled.")
        if self.engine is not None:
            return self.engine
        if not self.engine_path.is_file():
            raise FileNotFoundError(f"Stockfish was not found:\n{self.engine_path}")
        self.engine = chess.engine.SimpleEngine.popen_uci(str(self.engine_path))
        try:
            if self._cancelled.is_set():
                raise InterruptedError("Stockfish task cancelled during startup.")
            options = {}
            if show_wdl and "UCI_ShowWDL" in self.engine.options:
                options["UCI_ShowWDL"] = True
            if skill_level is not None and "Skill Level" in self.engine.options:
                options["Skill Level"] = max(0, min(20, int(skill_level)))
            if options:
                self.engine.configure(options)
        except Exception:
            self.close()
            raise
        return self.engine

    def close(self):
        engine = self.engine
        if engine is not None:
            try:
                # This timeout applies only to quit, never to the search.
                engine.timeout = 2.0
                engine.quit()
            except Exception:
                try:
                    engine.close()
                except Exception:
                    pass
            finally:
                self.engine = None

    def __enter__(self):
        return self.start()

    def __exit__(self, exc_type, exc_value, traceback):
        self.close()
        return False
