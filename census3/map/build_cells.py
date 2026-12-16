"""Builds map/cells-v1.json for census3-map-v1.html (Claude Opus, 16 Dec 2026).
Run from census3/: python3 map/build_cells.py. One record per cell:
[family, a numerator, a denominator, h, m, class (zfam.ct), kappa_rat, kappa, extra-run flag].
Cells at (m-h)/m are read off the conjugate parameter at h/m, as in zreport.py."""
import json, sys
from fractions import Fraction
sys.argv = sys.argv[:1]
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.dirname(__import__("os").path.abspath(__file__))))
import probe
from zfam import ct

def load(fn):
    R = {}
    for l in open(fn):
        r = json.loads(l); k = (r['name'], r['h'], r['m'])
        if k not in R or ('error' in R[k] and 'error' not in r):
            R[k] = r
    return R

def parse(n):
    f, a = n[:-1].split('['); return f, Fraction(a)

def partner(n):
    f, a = parse(n); b = (1 - a) % 1; return f"{f}[{b.numerator}/{b.denominator}]"

R, X = load('zfam_results.jsonl'), load('zextra_results.jsonl')
names = sorted({k[0] for k in R})
extra = [(1, 9), (2, 9), (4, 9), (1, 11), (1, 13), (1, 15)]
cells = []
for src, roots, isx in [(R, probe.ROOTS, 0), (X, extra, 1)]:
    for n in names:
        f, a = parse(n)
        for (h, m) in roots:
            for mir in ([False, True] if (h != 0 and 2 * h != m) else [False]):
                r = src.get((partner(n) if mir else n, h, m))
                if r is None:
                    continue
                cells.append([f, a.numerator, a.denominator, m - h if mir else h, m, ct(r),
                              None if 'error' in r else r['kappa_rat'],
                              None if 'error' in r else round(r['kappa'], 7), isx])
json.dump(cells, open('map/cells-v1.json', 'w'), separators=(',', ':'))
print(len(cells), 'cells')
