"""Census 4, Run 1 (docs/census-brief-order7.md): one-parameter deformations of the seventh-order functions.

    F0(z) = sum_{n>=0} z^n q^{n^2}     / (q^{n+1};q)_n
    F1(z) = sum_{n>=0} z^n q^{n^2}     / (q^n;q)_n        (n = 0 term 1)
    F2(z) = sum_{n>=0} z^n q^{n(n+1)}  / (q^{n+1};q)_{n+1}
plus the control F(z) = sum z^n q^{n(n+1)/2}(-q;q)_n of census3 (Run 0).
Copied from census3/zfam.py; only the functions differ.  Term ratios P_n/P_{n-1}:
    F0: z (1-q^n)/((1-q^{2n-1})(1-q^{2n}))             P_0 = 1
    F1: z (1-q^{n-1})/((1-q^{2n-2})(1-q^{2n-1})), n>=2   P_1 = z/(1-q), plus the constant 1
    F2: z (1-q^n)/((1-q^{2n})(1-q^{2n+1}))             P_0 = 1/(1-q)
    python fam7.py --workers 8 [--nmax 12] [--limit 300] [--only F0,F1,F2,F]
"""
import sys, os, json, time, signal
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'census3'))
from fractions import Fraction
from math import gcd
from multiprocessing import Pool
from flint import acb
import catalog, probe

NMAX = int(sys.argv[sys.argv.index('--nmax') + 1]) if '--nmax' in sys.argv else 12
LIMIT = int(sys.argv[sys.argv.index('--limit') + 1]) if '--limit' in sys.argv else 300
ONLY = sys.argv[sys.argv.index('--only') + 1].split(',') if '--only' in sys.argv else ['F0', 'F1', 'F2']
OUT = os.path.join(HERE, 'results', 'fam7_results.jsonl')

def unit(k, N):
    return lambda: (acb(2 * k) / N).exp_pi_i() if N > 1 else acb(1)

def F(zf):      # census3 control, identical to census3/zfam.py
    return catalog.eul(lambda n: n * (n + 1) // 2, lambda n, Q: zf() * (1 + Q(n)))
def F0(zf):
    return catalog.eul(lambda n: n * n, lambda n, Q: zf() * (1 - Q(n)) / ((1 - Q(2 * n - 1)) * (1 - Q(2 * n))))
def F1(zf):
    return catalog.eul(lambda n: n * n, lambda n, Q: zf() * (1 - Q(n - 1)) / ((1 - Q(2 * n - 2)) * (1 - Q(2 * n - 1))),
                       n0=1, init=lambda Q: zf() / (1 - Q(1)), const=1)
def F2(zf):
    return catalog.eul(lambda n: n * (n + 1), lambda n, Q: zf() * (1 - Q(n)) / ((1 - Q(2 * n)) * (1 - Q(2 * n + 1))),
                       init=lambda Q: 1 / (1 - Q(1)))
MAKE = dict(F=F, F0=F0, F1=F1, F2=F2)

FRACS = sorted({Fraction(k, N) for N in range(1, NMAX + 1) for k in range(N) if gcd(k, N) == 1})
NEW = []
for a in FRACS:
    tag = f"{a.numerator}/{a.denominator}"
    for nm in ONLY:
        catalog.add(f"{nm}[{tag}]", nm, '7' if nm != 'F' else '', MAKE[nm](unit(a.numerator, a.denominator))); NEW.append(f"{nm}[{tag}]")
catalog.BY = {e['name']: e for e in catalog.E}

class Timeout(BaseException):
    pass
def _alarm(*a):
    raise Timeout()
def init_worker():
    try: os.nice(19)
    except OSError: pass
    signal.signal(signal.SIGALRM, _alarm)
def work(job):
    signal.alarm(LIMIT)
    t0 = time.time()
    try:
        r = probe.probe(job)
    except Timeout:
        r = dict(name=job[0], h=job[1], m=job[2], error='timeout')
    finally:
        signal.alarm(0)
    r['secs'] = round(time.time() - t0, 2)
    return r
def ct(r):
    if 'error' in r: return '?'
    if r['resid'] < 1e-25 and r['kappa_err'] < 1e-20: return 'E'
    if abs(r['kappa']) < 1e-4: return 'Q'
    if r['kappa_err'] < 1e-8 and Fraction(r['kappa_rat']).denominator <= 500: return 'R'
    return 'X'

if __name__ == '__main__':
    workers = int(sys.argv[sys.argv.index('--workers') + 1]) if '--workers' in sys.argv else 2
    roots = probe.ROOTS
    if '--roots' in sys.argv:
        roots = [tuple(map(int, s.split('/'))) for s in sys.argv[sys.argv.index('--roots') + 1].split(',')]
    done = set()
    if os.path.exists(OUT):
        for l in open(OUT):
            d = json.loads(l)
            if 'error' not in d or '--retry' not in sys.argv: done.add((d['name'], d['h'], d['m']))
    jobs = [(n, h, m) for (h, m) in roots for n in NEW if (n, h, m) not in done]
    print(f"{len(NEW)} functions, {len(jobs)} probes to do ({len(done)} done)", flush=True)
    t0 = time.time()
    with Pool(workers, initializer=init_worker) as p, open(OUT, 'a') as f:
        for k, r in enumerate(p.imap_unordered(work, jobs), 1):
            f.write(json.dumps(r) + '\n'); f.flush()
            msg = r.get('error') or f"kappa {r['kappa_rat']}"
            el = time.time() - t0
            print(f"  [{k}/{len(jobs)}] {r['name']} at {r['h']}/{r['m']}: {ct(r)} {msg}, {r['secs']} s | eta {el / k * (len(jobs) - k) / 3600:.2f} h", flush=True)
