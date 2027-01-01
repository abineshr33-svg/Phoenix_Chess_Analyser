"""Phoenix 7 acceptance probe. Run with the Phoenix interpreter and psutil.
Default is a short check. Use --soak for eight hours. All app writes go to a temporary copy.
No results from this program certify the interactive checklist.
"""
import argparse, csv, hashlib, json, math, os, platform, shutil, statistics, subprocess
import sys, tempfile, threading, time, traceback
from datetime import datetime, timezone
from pathlib import Path

EXPECTED = {
    "app.py": "132680f92dfe9e164656cc6835a6ebd257b883aa971bc07f194f4e63213b7f1c",
    "personalized_coach.py": "074c9a23c8d09fe23fd92459e3df875341059e7e13b52bc67f8bd9d29497921b",
    "training_generator.py": "df6d84e771abe34280ca7689005cf926077042e970905303bf6e2efca9dbee1d",
    "chesscom_sync.py": "dfe156f8553732ba11b182bf042da9163ef0a8488d96e3b49100d4e0a0e82f19",
    "position_lab.py": "aa51da3c639d52ef0f4b9bd687fab3f909a10cdb7c86ed44520bf8382e9d1718",
    "stockfish_manager.py": "7d9b720083ee8bbfd8d1eddc42fe03a1f5e5a2193e4e05e20b7e671720dafcb8",
    "analysis_engine.py": "1c3e3aa7ee99f8f296480a257828f7c457dfab2b299250222f02f325200d747a",
    "board_effects.py": "6a321715480543a1ab2a6430bde8a9310d83969ab21d9e1e9cd80fe95965fc1e",
    "main.py": "317c61ba33486e1966fef1ba615b01dc5b64b01308c593329fe11cca65c7c9e4",
    "opening_performance.py": "a07bf82a7b05212d14846c7cd8921121041b37fb3b1a5d9e443cf32af878a0fb",
    "opening_repertoire.py": "3aae43caf80dd472ec1a170cd49300a7f182b919c98fdb3441463700350480ba",
    "tactical_detector.py": "ad6f9a6c40c223f184c827630ee669a0a61ea2920fbc4b40cc3594809ff45a5c",
}
WINDOWS_ENGINE = "45bc8e4969147db9c2eb533810637994619bff0eacc81ccfd9854394901bcbd0"
here = Path(__file__).resolve().parent
clock = time.perf_counter


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def stats(values):
    xs = sorted(values)
    if not xs:
        return {}
    return dict(samples=len(xs), median=round(statistics.median(xs), 2),
                p95=round(xs[math.ceil(.95*len(xs))-1], 2), worst=round(xs[-1], 2))


def runtime(root, engine):
    sys.path.insert(0, str(root))
    os.environ['QT_QPA_PLATFORM'] = 'offscreen'
    import app, stockfish_manager as sm, requests
    from PySide6.QtCore import QCoreApplication, QEvent
    from PySide6.QtTest import QTest
    for name in EXPECTED:
        mod = sys.modules.get(Path(name).stem)
        if mod:
            check(Path(mod.__file__).resolve().parent == root, "Wrong import path for "+name)
    errors = []
    def unexpected(*args, **kwargs):
        errors.append("Unexpected network request or modal message")
        raise RuntimeError(errors[-1])
    def hook(t, v, tb):
        traceback.print_exception(t, v, tb)
        errors.append(str(v))
    sys.excepthook = hook
    requests.sessions.Session.request = unexpected
    app.QMessageBox.question = lambda *a, **k: app.QMessageBox.StandardButton.Yes
    app.QMessageBox.information = app.QMessageBox.warning = app.QMessageBox.critical = unexpected
    original = sm.StockfishSession.__init__
    sm.StockfishSession.__init__ = lambda self, engine_path=None: original(self, engine)
    # Retain the timer but disable live polling. Use a deterministic archive fixture below.
    app.ChessAnalyzer.schedule_coach_sync = lambda *a, **k: None
    qt = app.QApplication([])
    qt.setQuitOnLastWindowClosed(False)
    w = app.ChessAnalyzer()
    check(w.project_dir.resolve() == root, "Isolation failed")
    def pump(ms=5, cleanup=False):
        QTest.qWait(ms)
        QCoreApplication.sendPostedEvents(None, QEvent.Type.DeferredDelete)
        if errors and not cleanup:
            raise RuntimeError(errors[0])
    w.show()
    pump()
    return app, qt, w, pump, errors


def stop(w, pump):
    w.close()
    deadline = clock()+60
    while not w._shutdown_ready and clock()<deadline:
        pump(10, cleanup=True)
    check(w._shutdown_ready, "Shutdown timeout")
    pump(20, cleanup=True)


def fixture(user, index):
    link = 'https://www.chess.com/game/live/'+str(70000000000+index)
    white, black = (user, 'opponent') if index == 1 else ('opponent', user)
    pgn = (f'[Event "Local test"]\n[White "{white}"]\n[Black "{black}"]\n'
           f'[Result "1-0"]\n[Link "{link}"]\n[Date "2026.12.20"]\n[TimeControl "600"]\n\n'
           '1. e4 e5 1-0')
    return dict(pgn=pgn, url=link, white=dict(username=white), black=dict(username=black),
                time_class='rapid', time_control='600', rules='chess', end_time=1797811200+index)


def archive_test(user, row, path):
    import chesscom_sync as cs
    import requests
    from unittest.mock import patch
    now = datetime(2026,12,24,tzinfo=timezone.utc)
    class Reply:
        status_code, headers, text = 200, {}, ''
        def __init__(self, url):
            self.url = url
        def json(self):
            if self.url.endswith('/archives'):
                return dict(archives=[self.url[:-8]+'2026/12'])
            if self.url.endswith('/stats'):
                return {}
            return dict(games=[row] if self.url.endswith('/2026/12') else [])
        def raise_for_status(self):
            pass
    def online(url, **kw):
        return Reply(url)
    def offline(*a, **kw):
        raise requests.Timeout("synthetic outage")
    def read(transport):
        return cs.fetch_recent_games(user, 50, transport=transport, now=now,
                                     cache_path=path, allow_cached_on_error=True)
    with patch.object(cs, '_retry_wait', lambda *a, **kw: None):
        check(read(online)==[row], 'Wrong archive')
        before = path.read_bytes()
        saved = read(offline)
        check(saved.cached_only and saved==[row] and path.read_bytes()==before, 'Cache drift')
        back = read(online)
        check(back==[row] and not back.cached_only, 'Reconnect failed')


def sample_processes(parent, done, dest, start, issues, seen):
    import psutil
    with dest.open('w', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['seconds','role','pid','cpu_s','rss_bytes','private_bytes','handles','threads'])
        while not done.is_set():
            try:
                for proc in [parent]+parent.children(recursive=True):
                    try:
                        with proc.oneshot():
                            mem, cpu = proc.memory_info(), proc.cpu_times()
                            handles = proc.num_handles() if os.name=='nt' else ''
                            if proc != parent:
                                seen[proc.pid] = proc
                            writer.writerow([round(clock()-start,3), 'parent' if proc==parent else 'child',
                                             proc.pid, round(cpu.user+cpu.system,3), mem.rss,
                                             getattr(mem,'private',''), handles, proc.num_threads()])
                    except psutil.NoSuchProcess:
                        continue
                f.flush()
            except Exception as ex:
                issues.append(str(ex))
                return
            done.wait(.2)


def exercise(root, engine, out, soak):
    import psutil
    app, qt, w, pump, errors = runtime(root, engine)
    from PySide6.QtCore import QTimer, QThread
    from personalized_coach import PersonalizedCoachDialog
    from concurrent.futures import ThreadPoolExecutor
    parent = psutil.Process()
    seen, issues, done = {}, [], threading.Event()
    start = clock()
    mon = threading.Thread(target=sample_processes, args=(parent,done,out/'resources.csv',start,issues,seen),daemon=True)
    mon.start()
    last, gap = start, 0
    def heartbeat():
        nonlocal last, gap
        now = clock()
        gap = max(gap, (now-last)*1000)
        last = now
    timer = QTimer()
    timer.timeout.connect(heartbeat)
    timer.start(10)
    def wait(pred, limit=90):
        end = clock()+limit
        while not pred():
            check(clock()<end, 'Timed out waiting for '+str(pred))
            pump()
        pump()
    entries = []
    def dashboard():
        dlg = PersonalizedCoachDialog(user,w.player_performance_store,w.player_snapshot_store,
                                      w,executor=w._profile_pool)
        try:
            dlg.show()
            wait(lambda: dlg._view_future is None)
            games = dlg.filtered_games
            check(len(games)==1 and games[0]['username'].lower()==user, 'Wrong or duplicate profile game')
            check(dlg.timer.isActive(), 'Coach timer missing')
        finally:
            dlg.reject()
            dlg.deleteLater()
            pump()
        check(not w.findChildren(PersonalizedCoachDialog), 'Coach retained')
    try:
        with (out/'cycles.csv').open('w', newline='') as report, ThreadPoolExecutor(1) as pool:
            writer = None
            for i in range(240 if soak else 30):
                user = ('phoenix_testa','phoenix_testb')[i%2]
                row = fixture(user,i%2+1)
                t = clock()
                check(w._switch_to_profile(user), 'Profile switch failed')
                pump()
                switched = clock()
                job = pool.submit(archive_test,user,row,root/(user+'.json'))
                wait(job.done)
                job.result()
                review = clock()
                w.load_pgn_text(row['pgn'],user,row)
                w.start_analysis()
                wait(lambda: not w._review_busy())
                check(len(w.analysis_results)==2 and w.active_player_username.lower()==user,'Review failed')
                check(not w.opening_stats_button.toolTip().startswith('Could not'), 'Opening save failed')
                opened = clock()
                dashboard()
                closed = clock()
                board = w.game.board()
                expected = [board.fen()]
                for uci in ("e2e4","e7e5"):
                    board.push_uci(uci)
                    expected.append(board.fen())
                for move in (1,2,1,0):
                    w.move_index=move
                    w.show_position()
                    pump()
                    check(w._displayed_annotation_board.fen()==expected[move],'Board mismatch')
                wait(lambda: not parent.children() and not w.findChildren(QThread), 5)
                check(w._coach_poll_timer.isActive() and w._coach_poll_timer.interval()==120000,'Timer changed')
                check(not issues, str(issues))
                heartbeat()
                active_gap = gap
                gap = 0
                if soak:
                    # Idle between cycles, keeping the event loop running.
                    until = start+(i+1)*120
                    while clock()<until:
                        pump(50)
                heartbeat()
                check(gap < 10000, "Idle gap above 10 seconds. Check sleep or a UI stall.")
                info = parent.memory_info()
                entry = dict(cycle=i+1, seconds=round(clock()-start,2), switch_ms=round((switched-t)*1000,2),
                             archive_ms=round((review-switched)*1000,2),review_ms=round((opened-review)*1000,2),
                             coach_ms=round((closed-opened)*1000,2), max_active_gap_ms=round(active_gap,2),
                             max_idle_gap_ms=round(gap,2) if soak else '',rss_mib=round(info.rss/1048576,2),
                             timers=sum(x.isActive() for x in w.findChildren(QTimer)),
                             qt_threads=len(w.findChildren(QThread)),os_threads=parent.num_threads(),
                             handles=parent.num_handles() if os.name=='nt' else '', children=len(parent.children()))
                if writer is None:
                    writer=csv.DictWriter(report, fieldnames=list(entry))
                    writer.writeheader()
                writer.writerow(entry)
                report.flush()
                entries.append(entry)
                print('Cycle',i+1,'done',entry['seconds'],'s',flush=True)
                gap=0
    finally:
        timer.stop()
        try:
            stop(w,pump)
        finally:
            done.set()
            mon.join(5)
    check(not errors and not issues and not mon.is_alive(), str(errors+issues))
    check(not parent.children() and not any(p.is_running() for p in seen.values()), 'Child survived')
    check(seen,'No engine samples captured')
    check(len(set(r['timers'] for r in entries[3:]))==1,'Timer count drift')
    check(not any(r['children'] or r['qt_threads'] for r in entries),'Worker retained')
    check(not soak or clock()-start>=28800,'Soak ended early')
    return dict(elapsed_s=round(clock()-start,2),cycles=len(entries),child_pids_sampled=len(seen),
                stats={k:stats([r[k] for r in entries]) for k in entries[0] if entries[0][k]!='' and k.endswith('_ms')},
                after_warmup=entries[4],final=entries[-1],remaining_children=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',type=Path,default=here)
    parser.add_argument('--engine',type=Path)
    parser.add_argument('--soak',action='store_true')
    args = parser.parse_args()
    project = args.project.resolve()
    engine = (args.engine or project/'engine'/'stockfish-windows-x86-64-universal.exe').resolve()
    out = here/datetime.now().strftime('Phoenix_Test_%Y%m%d_%H%M%S_%f')
    out.mkdir()
    print('Test reports in',out,flush=True)
    meta = dict(platform=platform.platform(),python=sys.version,mode='8 hours' if args.soak else '30 cycles',
                interactive_checks='pending', release='manual review required')
    try:
        import psutil, PySide6, chess
        meta.update(psutil=psutil.__version__,qt=PySide6.__version__,chess=chess.__version__)
        with tempfile.TemporaryDirectory(prefix='phoenix_check_') as folder:
            root=Path(folder).resolve()
            actual={}
            for name in EXPECTED:
                src=project/name
                if src.is_file():
                    dst=root/name
                    shutil.copyfile(src,dst)
                    actual[name]=hashlib.sha256(dst.read_bytes()).hexdigest()
            meta['modules']=actual
            mismatch=[name for name in EXPECTED if actual.get(name)!=EXPECTED[name]]
            check(not mismatch, 'Missing or different source files. Preserve your copies and compare hashes in summary.json. '+', '.join(mismatch))
            check(engine.is_file(), 'Missing engine. Specify --engine with its full path.')
            with engine.open('rb') as f:
                h=hashlib.sha256()
                for block in iter(lambda:f.read(1048576),b''):
                    h.update(block)
            meta['engine_sha256']=h.hexdigest()
            if os.name=='nt':
                check(h.hexdigest()==WINDOWS_ENGINE,'Different Windows engine. Keep existing engine and review version.')
            os.environ['PYTHONDONTWRITEBYTECODE']='1'
            script=Path(__file__).resolve()
            old=Path.cwd()
            try:
                os.chdir(root)
                launches=[]
                for i in range(11):
                    t=clock()
                    child=subprocess.Popen([sys.executable,str(script),'--sample-window'],cwd=root,stdout=subprocess.PIPE,
                                           text=True)
                    try:
                        output,_=child.communicate(timeout=60)
                        check(child.returncode==0,'Launch sample failed')
                        stamp=float(next(s[6:] for s in output.splitlines() if s.startswith('READY ')))
                    finally:
                        if child.poll() is None:
                            child.kill()
                            child.wait()
                    launches.append(round((stamp-t)*1000,2))
                meta.update(first_window_ms=launches[0],warm_windows_ms=launches[1:],warm_stats=stats(launches[1:]))
                print('Launch probes done. Starting isolated exercise.',flush=True)
                meta.update(exercise(root,engine,out,args.soak))
            finally:
                os.chdir(old)
        meta['probe']='completed'
    except BaseException as e:
        meta['probe']='incomplete'
        meta['reason']=str(e) or type(e).__name__
        raise
    finally:
        (out/'summary.json').write_text(json.dumps(meta,indent=2),encoding='utf-8')
        print('Probe',meta['probe'],'|',out,flush=True)


if __name__=='__main__':
    if sys.argv[1:]==['--sample-window']:
        root=Path.cwd().resolve()
        check(root.name.startswith('phoenix_check_') and root.parent==Path(tempfile.gettempdir()).resolve(),'Invalid probe location')
        app,qt,w,pump,errors=runtime(root,None)
        print('READY',clock(),flush=True)
        stop(w,pump)
        check(not errors,str(errors))
    else:
        main()
