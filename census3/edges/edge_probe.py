"""Dense probes of F(z), z = e^(2 pi i a), next to the predicted growth edges ||m a|| = a0 (Claude Opus, 16 Dec 2026).
Run from census3/: python3 edges/edge_probe.py [--workers 2]. Appends to edges/edge_results.jsonl (resumable)."""
import sys, os, json
from fractions import Fraction
argv = sys.argv[:]; sys.argv = sys.argv[:1]
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from multiprocessing import Pool
import catalog, zfam
A0 = 0.107365841812
OFF = [-0.06, -0.04, -0.025, -0.015, -0.008, -0.004, 0.004, 0.008, 0.015, 0.03]
ROWS = [(0, 1), (1, 3), (1, 5), (1, 7), (1, 9)]
jobs = []
for (h, m) in ROWS:                       # the edge at j = 0: m a = a0 + offset
    for d in OFF:
        jobs.append((Fraction(round((A0 + d) / m * 10**5), 10**5), h, m))
for d in [-0.025, -0.008, 0.008, 0.03]:   # symmetry: the edge at j = 2 for order 5, m a = 2 + a0 + d
    jobs.append((Fraction(round((2 + A0 + d) / 5 * 10**5), 10**5), 1, 5))
for a, h, m in jobs:
    name = f"F[{a.numerator}/{a.denominator}]"
    if name not in catalog.BY:
        catalog.add(name, 'F', '', zfam.F(zfam.unit(a.numerator, a.denominator)))
        catalog.BY = {e['name']: e for e in catalog.E}
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'edge_results.jsonl')
done = set()
if os.path.exists(OUT):
    for l in open(OUT):
        d = json.loads(l); done.add((d['name'], d['h'], d['m']))
todo = [(f"F[{a.numerator}/{a.denominator}]", h, m) for a, h, m in jobs]
todo = [j for j in todo if j not in done]
w = int(argv[argv.index('--workers') + 1]) if '--workers' in argv else 2
print(len(todo), 'probes', flush=True)
with Pool(w, initializer=zfam.init_worker) as p, open(OUT, 'a') as f:
    for r in p.imap_unordered(zfam.work, todo):
        f.write(json.dumps(r) + '\n'); f.flush()
        print(r['name'], f"{r['h']}/{r['m']}", zfam.ct(r), r.get('error') or r['kappa'], r['secs'], flush=True)
