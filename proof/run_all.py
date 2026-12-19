"""Reproduces the whole computation behind PROOF.md.

    python proof/run_all.py [step ...]      steps: build checks capacity census hard capture   (default: all, in this order)

Everything is written to results/ (logs and leaf dumps to results/work/).  Environment: NW = number of workers (default 9);
CERT_STORE = a directory: also store every certificate (trace), zstd-compressed, as <run name>.trc.zst.

Every engine run writes its certificate (TRACE=-, proof/CERTIFICATE.md) into a pipe read by the independent checker
build/sqcheck; the verdict recorded is the CHECKER's, and the capture step's leaf boxes are the checker's leaf dump.
Per run the certificate's SHA-256, record count and byte size and the CPU times of engine and checker are recorded.

  build     compile the engine src/sqx.c -> build/sqx and the checker check/sqcheck.c -> build/sqcheck
  checks    exact checks of the cell layout, the zero-face identity of the endgame, the upper bound (Wainwright's packing)
  capacity  no cell can hold the centres of two squares (engine runs for the three wall cell types; interior cells by diameter)
  census    all 22,475 symmetry classes of 19-of-25 occupancy patterns, propagation only; three classes are deferred to 'capture'
  hard      classes left open by 'census': engine with position branching
  capture   the three deferred classes: angle windows of two squares are tiled; every node is infeasible or passes the endgame test
"""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import sys, os, math, subprocess, time, json, itertools, hashlib, threading, re
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from cells import Layout, LG_of, ONE, MAPS, canon, cells_of, show, check_symmetry
RES = os.path.join(ROOT, 'results'); WORK = os.path.join(RES, 'work'); SQX = os.path.join(ROOT, 'build', 'sqx')
SQCHECK = os.path.join(ROOT, 'build', 'sqcheck'); CERT_STORE = os.environ.get('CERT_STORE')
NW = int(os.environ.get('NW', '9'))
MD = 1 << 22
ARGS_ROOT = ['0.001', '0.7', '0', '0', '0.02', '2', '0.9', '60000']                              # propagation only
ARGS_POS = ['0.001', '0.7', '40', '0', '0.02', '2', '0.9', '200000', '1', '1e-3', '0.7']         # position branching
ARGS_CAP = ['0.01', '0.0875', '0', '0', '0.02', '3', '0.9', '400000']                            # propagation only, finer angle rows
# cells of the squares of Wainwright's packing (numbering of data/wainwright19.json), and the two other deferred classes
WCELL = {1: 20, 2: 21, 3: 15, 4: 4, 5: 3, 6: 2, 7: 9, 8: 8, 9: 14, 10: 24, 11: 19, 12: 23, 13: 13, 14: 17, 15: 0, 16: 1, 17: 5, 18: 7, 19: 11}
CLASSES = {'W': {}, 'A': {12: 22}, 'B': {16: 5, 17: 10}}
CUTS14 = [30, 32, 34, 36, 38, 40, 41.5, 42.5, 43.5, 44.5, 45.5, 46.5, 47.5, 49, 52, 60]
CUTS19 = [30, 41, 42.5, 43.5, 44.5, 45.5, 46.5, 47.5, 48.5, 50, 52, 56, 60]

def class_cells(cls):
    cellof = dict(WCELL); cellof.update(CLASSES[cls]); cells = sorted(cellof.values()); assert len(set(cells)) == 19
    return cells, {s: cells.index(c) for s, c in cellof.items()}
def class_mask(cls): return canon(sum(1 << c for c in class_cells(cls)[0]))
def dump(name, obj): json.dump(obj, open(os.path.join(RES, name), 'w'), indent=0)
def load(name): return json.load(open(os.path.join(RES, name)))

def _wait(p):
    """wait for a child and return its CPU time (user + system, seconds)"""
    _, st, ru = os.wait4(p.pid, 0); p.returncode = os.waitstatus_to_exitcode(st); return ru.ru_utime + ru.ru_stime

def sqx(inst, args, restrict=None, leaf=None, name=None, timeout=None):
    """engine | checker.  Returns (verdict, info, cert): verdict is the checker's ('INFEASIBLE', 'OPEN'), or 'ABORTED' (engine
    gave up; the checker does not accept), 'REJECTED' (the checker refused the certificate), 'TIMEOUT'.  info = the engine's
    RESULT line; cert = dict(sha256, records, bytes, cpu_engine, cpu_check, checker=<checker's ACCEPT/REJECT line>).
    With 'leaf', the checker writes its leaf dump there (the engine's own dump goes to leaf + '.engine')."""
    e = {k: v for k, v in os.environ.items() if k not in ('RESTRICT', 'WITNESS', 'LEAFDUMP', 'TRACE')}; e['TRACE'] = '-'
    if restrict: e['RESTRICT'] = restrict
    if leaf: e['LEAFDUMP'] = leaf + '.engine'
    eng = subprocess.Popen([SQX, inst] + args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=e)
    chk = subprocess.Popen([SQCHECK] + (['-r', restrict] if restrict else []) + (['-l', leaf] if leaf else []) + [inst, '-'],
                           stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    store = subprocess.Popen(['zstd', '-q', '-f', '-3', '-o', os.path.join(CERT_STORE, name + '.trc.zst')], stdin=subprocess.PIPE) \
        if CERT_STORE and name else None
    timed_out = []
    def kill():
        timed_out.append(1)
        for p in (eng, chk):
            try: p.kill()
            except ProcessLookupError: pass          # already reaped
    timer = threading.Timer(timeout, kill) if timeout else None
    if timer: timer.start()
    errbuf = []; t_err = threading.Thread(target=lambda: errbuf.append(eng.stderr.read())); t_err.start()
    outbuf = []; t_out = threading.Thread(target=lambda: outbuf.append(chk.stdout.read())); t_out.start()
    h = hashlib.sha256(); nbytes = 0
    try:
        while True:
            b = eng.stdout.read1(1 << 20)
            if not b: break
            h.update(b); nbytes += len(b); chk.stdin.write(b)
            if store: store.stdin.write(b)
    except BrokenPipeError:                          # the checker stopped reading (it rejects): the verdict says why.
        eng.kill()                                   # Stop the engine, which would otherwise block on its full pipe.
    for f in [chk.stdin] + ([store.stdin] if store else []):
        try: f.close()
        except BrokenPipeError: pass
    cpu_e = _wait(eng); cpu_c = _wait(chk); t_err.join(); t_out.join()
    if store and store.wait() != 0: raise RuntimeError(f'CERT_STORE: zstd failed for {name} (exit {store.returncode}); the stored certificate is incomplete')
    if timer: timer.cancel()
    eout = errbuf[0].decode(errors='replace'); cout = outbuf[0].decode(errors='replace')
    res = [l for l in eout.splitlines() if l.startswith('RESULT')]; info = res[0] if res else 'NORESULT ' + eout[-200:]
    acc = [l for l in cout.splitlines() if l.startswith('ACCEPT')]; rej = [l for l in cout.splitlines() if l.startswith('REJECT')]
    stats = dict(re.findall(r'(\w+)=(\d+)', ' '.join(l for l in cout.splitlines() if l.startswith('STATS'))))
    cert = dict(sha256=h.hexdigest(), records=int(stats.get('records', -1)), bytes=nbytes, cpu_engine=round(cpu_e, 3),
                cpu_check=round(cpu_c, 3), checker=(acc + rej + [cout[-200:]])[0])
    if timed_out: verdict = 'TIMEOUT'
    elif chk.returncode == 0 and len(acc) == 1 and not rej: verdict = acc[0].split()[1]
    elif info.startswith('RESULT ABORTED'): verdict = 'ABORTED'
    else: verdict = 'REJECTED'
    if verdict in ('INFEASIBLE', 'OPEN') and not info.startswith('RESULT ' + verdict): verdict = 'MISMATCH'   # engine and checker disagree
    return verdict, info, cert

# ------------------------------------------------------------------ steps
def step_build():
    os.makedirs(os.path.join(ROOT, 'build'), exist_ok=True)
    subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-o', SQX, os.path.join(ROOT, 'src', 'sqx.c'), '-lm'], check=True); print('built', os.path.relpath(SQX, ROOT))
    src = os.path.join(ROOT, 'check', 'sqcheck.c'); txt = re.sub(r'/\*.*?\*/|//[^\n]*', ' ', open(src).read(), flags=re.S)   # code without comments
    assert not re.search(r'\b(float|double|long double)\b|math\.h|\bsqrt\b', txt), 'the checker must not use floating point'
    subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-o', SQCHECK, src], check=True); print('built', os.path.relpath(SQCHECK, ROOT))

def step_checks():
    import endgame as EG, verify_upper
    lay = Layout(LG_of('star'))
    assert lay.check_tiling() and check_symmetry(lay)
    x0 = EG.x0max_of(lay.LG)                      # asserts Lc > L*
    ok, _ = EG.zero_face_identity(); assert ok
    verify_upper.main(os.path.join(ROOT, 'data', 'wainwright19.json'))
    print(f'layout: LG = {lay.LG} (Lc = {lay.LG / ONE:.15f} > L*), cells tile the centre box, symmetry maps verified; zero-face identity verified')
    dump('checks.json', dict(LG=lay.LG, tiling=True, symmetry=True, zero_face_identity=True, upper_bound=True))

def step_capacity():
    lay = Layout(LG_of('star')); out = {}
    orbit = set(m[c] for m in MAPS for c in (0, 1, 2)); interior = {r * 5 + c for r in (1, 2, 3) for c in (1, 2, 3)}
    assert orbit | interior == set(range(25)) and not (orbit & interior)
    for c in (0, 1, 2):
        inst = os.path.join(WORK, f'cap_{c}.txt'); lay.write(inst, [c, c])
        r, info, cert = sqx(inst, ARGS_ROOT, name=f'cap_{c}')
        if r != 'INFEASIBLE': r, info, cert = sqx(inst, ARGS_POS, name=f'cap_{c}_pos')
        out[c] = dict(verdict=r, engine=info, cert=cert); print(f'  two centres in cell {c}: {r} (checker)  engine: {info}'); assert r == 'INFEASIBLE'
    dump('capacity.json', out); certsum('capacity', [v['cert'] for v in out.values()])

# No wall-clock limit by default: the engine's own node limit bounds every run, and a wall-clock limit would make the
# outcome depend on the machine's speed.  With CENSUS_TIMEOUT=<seconds> a run that is cut off counts as not excluded
# and goes to the 'hard' step like an OPEN class (sound: only the checker's INFEASIBLE excludes a class).
CENSUS_TIMEOUT = float(os.environ['CENSUS_TIMEOUT']) if os.environ.get('CENSUS_TIMEOUT') else None
def _census_job(m):
    lay = Layout(LG_of('star')); inst = os.path.join(WORK, f'cen_{m}.txt'); lay.write(inst, cells_of(m)); t0 = time.time()
    r, info, cert = sqx(inst, ARGS_ROOT, name=f'cen_{m}', timeout=CENSUS_TIMEOUT); os.remove(inst)
    return m, r, round(time.time() - t0, 2), info, cert

def step_census():
    full = (1 << 25) - 1; reps = set()
    for empty in itertools.combinations(range(25), 6):
        mask = full
        for c in empty: mask &= ~(1 << c)
        reps.add(canon(mask))
    deferred = {class_mask(c): c for c in CLASSES}; assert len(deferred) == 3 and all(m in reps for m in deferred)
    todo = sorted(reps - set(deferred)); print('classes', len(reps), 'deferred to capture:', deferred); sys.stdout.flush()
    res = {}; t0 = time.time()
    with ThreadPoolExecutor(max_workers=NW) as ex:
        for k, (m, r, dt, info, cert) in enumerate(ex.map(_census_job, todo)):
            res[str(m)] = [r, dt, info, cert]
            if (k + 1) % 4000 == 0: print(' ..', k + 1, round(time.time() - t0), 's'); sys.stdout.flush()
    for m, c in deferred.items(): res[str(m)] = ['DEFERRED', 0, c]
    cnt = {}
    for v in res.values(): cnt[v[0]] = cnt.get(v[0], 0) + 1
    print('census:', cnt, 'wall', round(time.time() - t0), 's')
    assert set(cnt) <= {'INFEASIBLE', 'OPEN', 'ABORTED', 'TIMEOUT', 'DEFERRED'}, 'a certificate was rejected or a run failed'
    dump('census.json', res); certsum('census', [v[3] for v in res.values() if len(v) > 3])

def _hard_job(m):
    lay = Layout(LG_of('star')); inst = os.path.join(WORK, f'hard_{m}.txt'); lay.write(inst, cells_of(m))
    r, info, cert = sqx(inst, ARGS_POS, name=f'hard_{m}'); return m, r, info, cert

def step_hard():
    cen = load('census.json'); todo = [int(m) for m, v in cen.items() if v[0] not in ('INFEASIBLE', 'DEFERRED')]; out = {}
    with ThreadPoolExecutor(max_workers=NW) as ex:
        for m, r, info, cert in ex.map(_hard_job, todo):
            out[str(m)] = dict(verdict=r, engine=info, cert=cert); print(f'  class {m} {show(m)}: {r} (checker)  engine: {info}'); assert r == 'INFEASIBLE'
    dump('hard.json', out); certsum('hard', [v['cert'] for v in out.values()])

def kdeg(d):
    if d <= 0: return 0
    if d >= 90: return 2 * MD
    t = math.radians(d); return round(MD * math.tan(t)) if d <= 45 else round(2 * MD - MD / math.tan(t))
def degk(k): return math.degrees(math.atan2(k if k <= MD else MD, MD if k <= MD else 2 * MD - k))
def pieces(cuts):
    ks = [0] + [kdeg(d) for d in cuts] + [2 * MD]; assert all(a < b for a, b in zip(ks[:-1], ks[1:])); return list(zip(ks[:-1], ks[1:]))

def _capture_job(job):
    """one node: angle windows (k units) for squares 14 and possibly 19.  Returns (win, result, sym, slope, info)."""
    import endgame as EG
    cls, win = job; cells, owner_of = class_cells(cls); inst = os.path.join(WORK, f'capinst_{cls}.txt')
    name = f'cap_{cls}' + ''.join(f'_s{s}_{a}_{b}' for s, (a, b) in sorted(win.items())); leaf = os.path.join(WORK, name + '.leaf')
    if os.path.exists(leaf): os.remove(leaf)
    r, info, cert = sqx(inst, ARGS_CAP, restrict=','.join(f'{owner_of[s]}:k:{a}:{b}' for s, (a, b) in win.items()), leaf=leaf, name=name)
    sym_used = None; slope = None; why = ''
    if r == 'OPEN':                               # the leaf boxes are the CHECKER's
        r = 'UNRESOLVED'; leaves = EG.read_leaves(leaf); assert len(leaves) == 1; lf = leaves[0]
        for sym in ('id', 'rho'):
            sq = EG.squares_from_leaf(lf, owner_of, sym)
            if sq is None: why += f' [{sym}: angle windows]'; continue
            ok, worst, msg = EG.leaf_test(sq, x0max=EG.x0max_of(lf['LG']))
            if ok: r = 'CAPTURED'; sym_used = sym; slope = float(worst); break
            why += f' [{sym}: {msg[:80]}]'
    return win, r, sym_used, slope, info + why, cert

def step_capture():
    lay = Layout(LG_of('star')); allok = True
    for cls in CLASSES:
        cells, owner_of = class_cells(cls); lay.write(os.path.join(WORK, f'capinst_{cls}.txt'), cells)
        fmt = lambda win: ' '.join(f'sq{s}:[{degk(a):6.2f},{degk(b):6.2f}]' for s, (a, b) in sorted(win.items()))
        todo = [{14: p} for p in pieces(CUTS14)]; record = []; tally = {}; t0 = time.time()
        for level in (1, 2):
            with ProcessPoolExecutor(max_workers=NW) as ex: res = list(ex.map(_capture_job, [(cls, w) for w in todo]))
            nxt = []
            for (win, r, sym, slope, info, cert) in res:
                print(f'  {cls} L{level} {fmt(win):42s} {r:10s}' + (f' endgame({sym}) min slope {slope:.4f}' if r == 'CAPTURED' else '') + (f' {info}' if r == 'UNRESOLVED' else '')); sys.stdout.flush()
                if r == 'UNRESOLVED' and level == 1: nxt += [{**win, 19: p} for p in pieces(CUTS19)]; r = 'SPLIT'
                tally[r] = tally.get(r, 0) + 1; record.append(dict(windows={str(s): list(w) for s, w in win.items()}, result=r, sym=sym, min_slope=slope, engine=info, cert=cert))
            todo = nxt
            if not todo: break
        ok = all(k in ('INFEASIBLE', 'CAPTURED', 'SPLIT') for k in tally); allok &= ok
        print(f'capture class {cls} (mask {class_mask(cls)}): {tally}  {"CLOSED" if ok else "NOT CLOSED"}  ({round(time.time() - t0)} s)'); sys.stdout.flush()
        dump(f'capture_{cls}.json', dict(mask=class_mask(cls), cells=cells, tally=tally, closed=ok, nodes=record))
        certsum(f'capture_{cls}', [n['cert'] for n in record])
    assert allok

def certsum(step, certs):
    """totals per step -> results/certificates.json (one entry per step; the per-run data are in the step's own file)"""
    path = os.path.join(RES, 'certificates.json'); tot = json.load(open(path)) if os.path.exists(path) else {}
    h = hashlib.sha256(''.join(sorted(c['sha256'] for c in certs)).encode()).hexdigest()
    tot[step] = dict(runs=len(certs), records=sum(c['records'] for c in certs), bytes=sum(c['bytes'] for c in certs),
                     cpu_engine=round(sum(c['cpu_engine'] for c in certs), 1), cpu_check=round(sum(c['cpu_check'] for c in certs), 1),
                     sha256_of_sorted_run_hashes=h)
    json.dump(tot, open(path, 'w'), indent=1)
    t = tot[step]; print(f'certificates {step}: {t["runs"]} runs, {t["records"]:,} records, {t["bytes"] / 1e9:.3f} GB, '
                         f'cpu engine {t["cpu_engine"]:.0f} s, checker {t["cpu_check"]:.0f} s'); sys.stdout.flush()

STEPS = dict(build=step_build, checks=step_checks, capacity=step_capacity, census=step_census, hard=step_hard, capture=step_capture)
if __name__ == '__main__':
    os.makedirs(WORK, exist_ok=True)
    if CERT_STORE: os.makedirs(CERT_STORE, exist_ok=True)
    if not sys.argv[1:] and os.path.exists(os.path.join(RES, 'certificates.json')): os.remove(os.path.join(RES, 'certificates.json'))
    for st in (sys.argv[1:] or list(STEPS)):
        print(f'=== {st}'); sys.stdout.flush(); t0 = time.time(); STEPS[st](); print(f'=== {st} done ({round(time.time() - t0)} s)'); sys.stdout.flush()
    if not sys.argv[1:]: print('ALL STEPS PASSED: s(19) = 3 + 4*sqrt(2)/3 (subject to the correctness of this code; see PROOF.md)')
