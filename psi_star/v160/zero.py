"""The functions without a saddle of non-zero volume, and two checks (addendum v160). Reads classes.jsonl (written by classes.py).

python3 zero.py      1 minute
  1. the classes without saddle volume: members, census class, cells, exponents, fitted c and beta;
  2. the one function whose three-point fit misses the largest volume by more than 0.03 (d459): a scan in N;
  3. are the 24 series equal to a fifth-order mock theta function (f0, f1, psi0, psi1, phi0, phi1, F0, F1 at q or -q),
     times +-q^k (k <= 3), plus a constant in {0, +-1, +-2}?  (30 coefficients)
"""
import json, sys, os, math, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'v159'))
from rootval import value
R = os.path.join(HERE, '..', '..', 'census2')
rows = [json.loads(l) for l in open(os.path.join(HERE, 'classes.jsonl'))]
rep = json.load(open(os.path.join(R, 'results', 'report2.json'))); info = {x['id']: x for lst in rep.values() for x in lst}
by = {x['id']: x for x in json.load(open(os.path.join(R, 'cands2.json')))}
ok = True
print('1. functions without a saddle of non-zero volume: %d of %d' % (sum(r['vmax'] == 0 for r in rows), len(rows)))
cl = collections.defaultdict(list); allcl = collections.Counter()
for r in rows:
    p = r['par']; k = (p[0], p[1], p[2], p[5], p[6], p[7], p[8]); allcl[k] += 1
    if r['vmax'] == 0: cl[k].append(r)
for k, v in sorted(cl.items()):
    print('   class %s: %d members without saddle volume, %d members in the census' % (k, len(v), allcl[k])); ok &= len(v) == allcl[k]
    for r in sorted(v, key=lambda r: r['id']):
        x = info[r['id']]
        print('      d%-5d %-8s (d, e) = (%d, %d)  cells %-20s exponents %-9s  c = %+.5f  beta = %.2f' % (r['id'], r['cls'], r['par'][3], r['par'][4], x['cells'], ','.join(x['kappas']), r['c'], r['beta']))
        ok &= abs(r['c']) < 3.2e-3
print('   smallest 2 pi c among the functions with a saddle volume: %.4f' % min(r['vol_fit'] for r in rows if r['vmax'] > 0))
bad = [r for r in rows if r['vmax'] > 0 and abs(r['vol_fit'] - r['vmax']) >= 0.03]
print('2. three-point fit more than 0.03 from the largest volume:', [(r['id'], round(r['vol_fit'], 4), r['vmax']) for r in bad])
for r in bad:
    seq = [float(abs(value(tuple(r['par']), N, 1)).log()) - r['vmax']*N/(2*math.pi) - math.log(N) for N in range(301, 362, 6)]
    print('   d%d: log|f°| - Vol N/(2 pi) - log N at N = 301, 307, ..., 361: %s' % (r['id'], ' '.join('%.2f' % x for x in seq)))
    ok &= max(seq) - min(seq) < 2.0
M = 60
def mul(a, b):
    c = [0]*M
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= M: break
                c[i + j] += x*y
    return c
def inv(a):
    b = [0]*M; b[0] = 1
    for n in range(1, M): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))
    return b
def poch(sign, step, start, n):
    r = [0]*M; r[0] = 1
    for j in range(n):
        e = start + j*step
        if e >= M: break
        f = [0]*M; f[0] = 1; f[e] -= sign; r = mul(r, f)
    return r
def mono(e):
    r = [0]*M
    if 0 <= e < M: r[e] = 1
    return r
def ssum(ts):
    s = [0]*M
    for t in ts: s = [x + y for x, y in zip(s, t)]
    return s
mq = lambda n: poch(-1, 1, 1, n); N0 = 12
known = {'f0': ssum([mul(mono(n*n), inv(mq(n))) for n in range(N0)]), 'f1': ssum([mul(mono(n*n + n), inv(mq(n))) for n in range(N0)]),
         'psi0': ssum([mul(mono((n + 1)*(n + 2)//2), mq(n)) for n in range(N0)]), 'psi1': ssum([mul(mono(n*(n + 1)//2), mq(n)) for n in range(N0)]),
         'phi0': ssum([mul(mono(n*n), poch(-1, 2, 1, n)) for n in range(N0)]), 'phi1': ssum([mul(mono((n + 1)**2), poch(-1, 2, 1, n)) for n in range(N0)]),
         'F0': ssum([mul(mono(2*n*n), inv(poch(1, 2, 1, n))) for n in range(N0)]), 'F1': ssum([mul(mono(2*n*n + 2*n), inv(poch(1, 2, 1, n))) for n in range(N0)])}
def census_series(p):
    s = [0]*M; fac = lambda f, k: inv(mq(k)) if f == '1/(-q)' else mq(k)
    for m in range(14):
        for n in range(14):
            E = (p['a']*m*m + 2*p['b']*m*n + p['c']*n*n + p['d']*m + p['e']*n)//2
            if 0 <= E < M:
                t = mul(mono(E), mul(fac(p['f1'], m), fac(p['f2'], n))); sg = (p['s1']**m)*(p['s2']**n)
                s = [x + sg*y for x, y in zip(s, t)]
    return s
hits = 0
for r in rows:
    if r['vmax'] == 0:
        s = census_series(by[r['id']])
        for name, k in known.items():
            for kk in (k, [(-1)**j*x for j, x in enumerate(k)]):
                for sh in range(4):
                    for sgn in (1, -1):
                        for const in (0, 1, -1, 2, -2):
                            t = [sgn*x for x in ([0]*sh + kk)[:M]]; t[0] += const
                            hits += t[:30] == s[:30]
print('3. matches of the 24 series with a single fifth-order function (as described above):', hits)
print('all checks passed:', ok)
