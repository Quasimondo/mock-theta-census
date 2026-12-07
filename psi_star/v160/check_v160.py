"""Independent check of addendum v160, Claude Opus 5.5, 7 Dec 2026. Own code; the functions BW, volumes, fcirc, logabs, fit are
those of my check of v159 (check_v159.py, copied). Reads census2/cands2.json and census2/results/report2.json only.
  1. The selection: 916 functions with factors 1/(-q), (-q) and no coupling factor; their census classes and factor pairs
     (the table of v160 §1); none of the modular ones.
  2. The saddle volumes of all 916 (by class (a, b, c, s1, s2, F1, F2)): exactly 24 functions without a saddle of non-zero
     volume, four complete classes of six, with members, census classes, cells and exponents as in v160 §2.
  3. f°(e^{2 pi i/N}) at N = 201, 401, 801: all 24 without exponential growth; 60 random functions with a saddle volume (seed 160)
     at the largest volume; d459 and its class.
"""
import json, re, random, math, time
import numpy as np
import sympy as sp
from mpmath import mp, mpf, mpc, polylog, log, arg, polyroots
from flint import acb, arb, ctx
ROOT = '../../census2/'
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
C = {x['id']: x for x in json.load(open(ROOT + 'cands2.json'))}
R = json.load(open(ROOT + 'results/report2.json'))
REP = {x['id']: (cls, x) for cls, v in R.items() for x in v}
mp.dps = 30
X, Y = sp.symbols('x y')
key = lambda i: (C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'], C[i]['f1'], C[i]['f2'])
def BW(z):                                                # Bloch-Wigner D(z) = Im Li2(z) + arg(1 - z) log|z|
    z = mpc(z); return polylog(2, z).imag + arg(1 - z)*log(abs(z))
X, Y = sp.symbols('x y')
def eqpoly(s, ex, ey, eps, var_other, which):
    """s x^ex y^ey = (1 + v)^eps as a polynomial (cleared of negative powers), v the variable of 'which'"""
    lhs = s*X**ex*Y**ey; v = X if which == 'x' else Y
    rhs = (1 + v)**eps
    e = sp.together(lhs - rhs); num, den = sp.fraction(e)
    return sp.Poly(sp.expand(num), X, Y)
def volumes(a, b, c, s1, s2, f1, f2):
    e1 = 1 if f1 == '1/(-q)' else -1; e2 = 1 if f2 == '1/(-q)' else -1
    P1 = sp.expand(sp.fraction(sp.together(s1*X**a*Y**b - (1 + X)**e1))[0])
    P2 = sp.expand(sp.fraction(sp.together(s2*X**b*Y**c - (1 + Y)**e2))[0])
    vols = []
    res = sp.Poly(sp.resultant(P1, P2, Y), X)
    for xr in polyroots([complex(cf) for cf in res.all_coeffs()], maxsteps=400, extraprec=200) if res.degree() > 0 else []:
        if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
        py = sp.Poly(P1.subs(X, sp.Float(xr.real, 30) + sp.I*sp.Float(xr.imag, 30)), Y)
        cy = [complex(cf) for cf in py.all_coeffs()]
        if len(cy) < 2: continue
        for yr in polyroots(cy, maxsteps=400, extraprec=200):
            if abs(yr) < 1e-12 or abs(1 + yr) < 1e-12: continue
            r1 = s1*xr**a*yr**b - (1 + xr)**e1; r2 = s2*xr**b*yr**c - (1 + yr)**e2
            if abs(r1) < 1e-15 and abs(r2) < 1e-15:
                vols.append(('mn', abs(e1*BW(-xr) + e2*BW(-yr))))
    for (s, ex, e, tag) in ((s1, a, e1, 'm'), (s2, c, e2, 'n')):
        p = sp.Poly(sp.expand(sp.fraction(sp.together(s*X**ex - (1 + X)**e))[0]), X)
        for xr in polyroots([complex(cf) for cf in p.all_coeffs()], maxsteps=400, extraprec=200):
            if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
            vols.append((tag, abs(BW(-xr))))
    return vols
def fcirc(i, N, j=1, prec=None):
    """f°(zeta), zeta = e(j/N), N odd, ball arithmetic"""
    x = C[i]; a, b, c, d, e, s1, s2 = x['a'], x['b'], x['c'], x['d'], x['e'], x['s1'], x['s2']
    ctx.prec = prec or (64 + int(1.3*N))
    zp = [acb(arb(2*j*t)/N).exp_pi_i() for t in range(N)]                     # zeta^t
    def facs(f):
        out = [acb(1)]; p = acb(1)
        for r in range(1, N):
            p = p*(1 + zp[(j*0 + r) % N])                                    # (-zeta; zeta)_r = prod_{t=1}^r (1 + zeta^t)
            out.append(1/p if f == '1/(-q)' else p)
        return out
    F1, F2 = facs(x['f1']), facs(x['f2'])
    A = [zp[((a*r*r + d*r)//2) % N]*F1[r]*(s1**r) for r in range(N)]
    Bv = [zp[((c*s*s + e*s)//2) % N]*F2[s]*(s2**s) for s in range(N)]
    tot = acb(0)
    for r in range(N):
        inner = acb(0); br = (b*r) % N
        for s in range(N): inner += zp[(br*s) % N]*Bv[s]
        tot += A[r]*inner
    g = lambda f, s: 1/(1 - acb(s)/2) if f == '1/(-q)' else 1/(1 - 2*acb(s))
    return tot*g(x['f1'], s1)*g(x['f2'], s2)
def logabs(i, N):
    v = fcirc(i, N); return float(abs(v).log())
def fit(i, Ns):
    L = [logabs(i, N) for N in Ns]
    Mx = np.array([[N, math.log(N), 1] for N in Ns], float); c, beta, gam = np.linalg.solve(Mx, np.array(L))
    return 2*math.pi*c, beta

FS = ('1/(-q)', '(-q)')
sel = [i for i in C if C[i]['cp'] == '' and C[i]['f1'] in FS and C[i]['f2'] in FS]
cls = {i: REP[i][0] for i in sel}
import collections
tab = collections.Counter((cls[i], C[i]['f1'], C[i]['f2']) for i in sel)
for k, v in sorted(tab.items()): print('  ', k, v)
byc = collections.Counter(cls.values())
report(f'1. {len(sel)} functions with factors 1/(-q), (-q), no coupling: {dict(byc)}',
       len(sel) == 916 and byc == {'quantum type': 254, 'R type': 300, 'neither': 361, 'mock': 1})
classes = {}
for i in sel: classes.setdefault(key(i), []).append(i)
t0 = time.time(); VOL = {k: max([x for t, x in volumes(*k)] or [mpf(0)]) for k in classes}
nov = [k for k in classes if VOL[k] < 1e-12]
novf = sorted(i for k in nov for i in classes[k])
print(f'   volumes of {len(classes)} classes [{time.time() - t0:.0f} s]')
expect = {(2, -1, 2, 1, 1, '1/(-q)', '1/(-q)'): [1151, 1176, 1201, 1243, 1268, 1328],
          (1, -1, 2, -1, 1, '1/(-q)', '1/(-q)'): [61, 81, 101, 124, 147, 170],
          (1, 1, 2, 1, 1, '1/(-q)', '1/(-q)'): [259, 287, 316, 346, 376, 404],
          (1, 1, 2, 1, 1, '(-q)', '1/(-q)'): [262, 290, 319, 349, 379, 407]}
report(f'2. {len(novf)} functions without a saddle of non-zero volume: the four classes of v160 §2 with exactly the listed members',
       len(novf) == 24 and {k: sorted(classes[k]) for k in nov} == expect)
cells = {1151: 'QEQEQEQEEEEQQQEEEEE', 1176: 'QRQRQQ', 1243: 'QRQRQQ', 1328: 'QRQRQQ', 1201: 'QR', 1268: 'QR', 101: 'QR'}
for i in (61, 81, 124, 147, 170, 259, 287, 316, 346, 376, 404): cells[i] = 'QRQQQ'
for i in (262, 290, 319, 349, 379, 407): cells[i] = 'R'
ok = all(REP[i][1]['cells'] == c for i, c in cells.items())
expo = {**{i: '1/24' for i in expect[(2, -1, 2, 1, 1, '1/(-q)', '1/(-q)')]}, **{i: '1/60' for i in expect[(1, -1, 2, -1, 1, '1/(-q)', '1/(-q)')] + expect[(1, 1, 2, 1, 1, '1/(-q)', '1/(-q)')]},
        **{i: '1/240' for i in expect[(1, 1, 2, 1, 1, '(-q)', '1/(-q)')]}}
ok &= all(REP[i][1]['kappas'] == [e] for i, e in expo.items())
ok &= all(cls[i] == ('mock' if i == 1151 else 'R type') for i in novf)
report('   their census classes (d1151 mock, 23 R type), cells and exponents 1/24, 1/60, 1/240 as in the table of v160 §2', ok)
okd = all((C[i]['d'], C[i]['e']) == de for i, de in {1151: (0, 0), 1176: (0, 2), 1243: (2, 2), 1328: (4, 4), 1201: (0, 4), 1268: (2, 4), 101: (1, 4)}.items())
report('   the linear terms (d, e) listed for the class of d1151 and for d101', okd)
# 3.
t0 = time.time(); mx = 0
for i in novf:
    r, b = fit(i, (201, 401, 801)); mx = max(mx, abs(r))
report(f'3. the 24 without saddle volume: |2 pi c| <= {mx:.1e} at N = 201, 401, 801 (v160: |c| < 3e-3) [{time.time() - t0:.0f} s]', mx < 0.02)
random.seed(160)
pool = [i for i in sel if VOL[key(i)] > 1e-12 and cls[i] != 'quantum type']
smp = random.sample(pool, 60); bad = []; t0 = time.time()
for i in smp:
    r, b = fit(i, (201, 401, 801))
    if abs(r - float(VOL[key(i)])) > 0.03: bad.append((i, float(VOL[key(i)]), r))
report(f'   60 random functions of R type and "neither" with a saddle volume: 2 pi c within 0.03 of the largest volume for all but {bad} [{time.time() - t0:.0f} s]', not bad)
r, b = fit(459, (201, 401, 801)); V = float(VOL[key(459)])
L = [logabs(459, N) - V*N/(2*math.pi) - math.log(N) for N in range(301, 362, 6)]
report(f'   d459: Vol {V:.6f}, three-point fit {r:.4f}, beta {b:.1f}; log|f°| - Vol N/2pi - log N for N = 301..361 between {min(L):.2f} and {max(L):.2f} (v160: 1.393402, 1.3625, 3.8, -2.72 to -1.19)',
       abs(V - 1.393402) < 2e-6 and abs(r - 1.3625) < 5e-4 and min(L) > -3 and max(L) < -1)
print('ALL OK' if ok_all else 'SOME FAILED')
