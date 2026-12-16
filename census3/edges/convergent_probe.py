"""Probes of F(z) at order 5 on the rays closest to the true growth edges (Claude Opus, 16 Dec 2026).

The edges at order 5 are at a = (j +- a0)/5, a0 = 0.10736584..., irrational as far as known. The rays here are the
continued-fraction approximations to (1 + a0)/5 = 0.22147... and (2 - a0)/5 = 0.37853..., probed at all four roots
1/5, 2/5, 3/5, 4/5, with a long time limit. The census grid (denominators <= 12) only had 2/9 and 3/8.

Run from census3/ (Linux or WSL; the time limit uses signal.alarm):
    python3 edges/convergent_probe.py --workers 4 --limit 3600
Resumable: results are appended to edges/convergent_results.jsonl, finished probes are skipped; a probe that timed
out is retried only with --retry. Afterwards:
    python3 edges/convergent_probe.py --summary
"""
import sys, os, json
from fractions import Fraction
argv = sys.argv[:]; sys.argv = sys.argv[:1]
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE)); sys.path.insert(0, HERE)
from multiprocessing import Pool
import catalog, zfam

def opt(name, default):
    return type(default)(argv[argv.index(name) + 1]) if name in argv else default

RAYS = [Fraction(2, 9), Fraction(21, 95), Fraction(33, 149),                    # -> (1 + a0)/5 from outside / inside
        Fraction(3, 8), Fraction(11, 29), Fraction(14, 37), Fraction(67, 177)]  # -> (2 - a0)/5
ROOTS = [(1, 5), (2, 5), (3, 5), (4, 5)]
OUT = os.path.join(HERE, 'convergent_results.jsonl')

def register(a):
    name = f"F[{a.numerator}/{a.denominator}]"
    if name not in catalog.BY:
        catalog.add(name, 'F', '', zfam.F(zfam.unit(a.numerator, a.denominator)))
        catalog.BY = {e['name']: e for e in catalog.E}
    return name

def init(limit):
    zfam.LIMIT = limit
    for a in RAYS: register(a)
    zfam.init_worker()

def load():
    R = {}
    if os.path.exists(OUT):
        for l in open(OUT):
            r = json.loads(l); k = (r['name'], r['h'], r['m'])
            if k not in R or ('error' in R[k] and 'error' not in r): R[k] = r
    return R

def summary():
    from predict import kappa1, edge
    a0 = edge(); R = load()
    print(f"a0 = {a0:.10f}")
    for a in RAYS:
        u = float(5 * a) % 1; d = min(u, 1 - u)
        print(f"a = {a}  (5a is {d:.6f} of a turn from 1; {'inside' if d < a0 else 'outside'} the arc by {abs(d - a0):.6f}; "
              f"predicted kappa = {kappa1(float(5 * a)):+.3e})")
        for h, m in ROOTS:
            r = R.get((f"F[{a.numerator}/{a.denominator}]", h, m))
            if r is None: print(f"    {h}/{m}: not run"); continue
            if 'error' in r: print(f"    {h}/{m}: {r['error']} after {r['secs']} s"); continue
            print(f"    {h}/{m}: {zfam.ct(r)}  kappa = {r['kappa']:+.3e} +- {r['kappa_err']:.1e}  ({r['secs']} s)")

if __name__ == '__main__':
    if '--summary' in argv:
        summary(); sys.exit()
    limit, workers = opt('--limit', 3600), opt('--workers', 2)
    for a in RAYS: register(a)
    done = load()
    jobs = [(f"F[{a.numerator}/{a.denominator}]", h, m) for a in RAYS for (h, m) in ROOTS]
    jobs = [j for j in jobs if j not in done or ('error' in done[j] and '--retry' in argv)]
    print(f"{len(jobs)} probes, {workers} workers, limit {limit} s", flush=True)
    with Pool(workers, initializer=init, initargs=(limit,)) as p, open(OUT, 'a') as f:
        for r in p.imap_unordered(zfam.work, jobs):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(r['name'], f"{r['h']}/{r['m']}", zfam.ct(r), r.get('error') or f"{r['kappa']:+.3e}", f"{r['secs']} s", flush=True)
