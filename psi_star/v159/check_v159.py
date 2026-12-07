"""Independent check of addendum v159, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from rootval.py,
saddles.py or survey.py; reads census2/cands2.json and census2/results/report2.json only.
  1. The selection: 254 functions of quantum type with factors 1/(-q), (-q) and no coupling factor; the classes
     (a, b, c, s1, s2, F1, F2): their number and sizes.
  2. The saddle volumes from my own elimination (sympy resultant, then all roots with mpmath) and the Bloch-Wigner D:
     the largest volume of each class, the number of distinct volumes, d1151 without a saddle of non-zero volume, and the
     examples of v159 §3 (d429, d2613, d900).
  3. Lemma P155 numerically: f°(zeta) as the finite sum (ball arithmetic) against the double series summed over several
     periods at q = zeta (two factors 1/(-q): absolutely convergent).
  4. Observation M40: log|f°(e^{2 pi i/N})| fitted by cN + beta log N + gamma from N = 401, 801, 1601 for one member of
     each class and the control d1151, and from N = 201, 401, 801 for 40 further members chosen at random (seed 159).
  5. Observation M39: the radial limit by direct summation (numpy) at 1 - rho = 8, 4, 2, 1 * 10^-4 with three Richardson
     steps, for d2613 and d429 at e(1/3) and e(1/5) (two factors 1/(-q)).
"""
import json, sys, random, math, time
import numpy as np
import sympy as sp
from mpmath import mp, mpf, mpc, polylog, log, arg, pi as mppi, exp as mpexp, polyroots
from flint import acb, arb, ctx

ROOT = '../../census2/'
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)

C = {x['id']: x for x in json.load(open(ROOT + 'cands2.json'))}
R = json.load(open(ROOT + 'results/report2.json'))
qt = [x['id'] for x in R['quantum type']]
sel = [i for i in qt if C[i]['cp'] == '' and C[i]['f1'] in ('1/(-q)', '(-q)') and C[i]['f2'] in ('1/(-q)', '(-q)')]
def B(i): return C[i]['b']                              # the census stores b with E = (a m^2 + 2 b m n + c n^2 + d m + e n)/2 ?
# check the convention against the label
import re
def parse(i):
    lab = C[i]['label']; m = re.search(r'q\^\(\((\-?\d+)m²([+-]\d+)mn([+-]\d+)n²([+-]\d+)m([+-]\d+)n\)/2\)', lab)
    return tuple(int(g) for g in m.groups())
okconv = all(parse(i) == (C[i]['a'], 2*C[i]['b'], C[i]['c'], C[i]['d'], C[i]['e']) for i in sel + [1151])
report(f'1. {len(sel)} functions selected (quantum type, factors 1/(-q), (-q), no coupling); the census stores b with 2b mn in E (label)', len(sel) == 254 and okconv)
key = lambda i: (C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'], C[i]['f1'], C[i]['f2'])
classes = {}
for i in sel: classes.setdefault(key(i), []).append(i)
sizes = sorted(len(v) for v in classes.values())
report(f'   {len(classes)} classes, sizes {sizes[0]} to {sizes[-1]} (v159: 24 classes of 6 to 16)', len(classes) == 24 and sizes[0] == 6 and sizes[-1] == 16)

# ---------- 2. saddle volumes
mp.dps = 30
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
VOL = {}
for k in classes:
    v = volumes(*k); top = max(v, key=lambda t: t[1])
    tags = sorted(set(t for t, x in v if abs(x - top[1]) < 1e-12))
    VOL[k] = (top[1], tags, v)
distinct = sorted(set(round(float(v[0]), 6) for v in VOL.values()))
report(f'2. largest volumes of the 24 classes: {len(distinct)} distinct, from {distinct[0]} to {distinct[-1]} (v159: 17, 0.791583 to 1.962738)',
       len(distinct) == 17 and abs(distinct[0] - 0.791583) < 2e-6 and abs(distinct[-1] - 1.962738) < 2e-6)
expect = {'d2829': 0.791583, 'd900': 0.791583, 'd2619': 0.846406, 'd681': 0.942707, 'd4526': 0.942707, 'd437': 0.942707, 'd3768': 1.328182,
          'd2075': 1.328182, 'd1666': 1.362985, 'd4211': 1.362985, 'd3711': 1.414061, 'd443': 1.459020, 'd4217': 1.481811, 'd700': 1.533904,
          'd2613': 1.588647, 'd429': 1.588647, 'd1060': 1.588647, 'd4516': 1.700343, 'd2329': 1.738087, 'd4532': 1.828721, 'd2835': 1.831931,
          'd694': 1.885415, 'd3728': 1.948712, 'd4201': 1.962738}
ok = all(abs(float(VOL[key(int(n[1:]))][0]) - v) < 1.5e-6 for n, v in expect.items())
reps = {key(int(n[1:])): int(n[1:]) for n in expect}
ok &= len(reps) == 24
report('   the table of v159 §4: the largest volume of each class as listed, the 24 examples one per class', ok)
tagexp = {'d2829': ['m'], 'd900': ['m'], 'd2619': ['m'], 'd681': ['n'], 'd4526': ['n'], 'd437': ['n']}
report('   the six classes whose largest volume is a saddle in one variable (m or n), as listed',
       all(VOL[key(int(n[1:]))][1] == t for n, t in tagexp.items()) and all('mn' in VOL[k][1] for k in classes if reps[k] not in [int(n[1:]) for n in tagexp]))
c1151 = C[1151]; k1151 = key(1151); v1151 = volumes(*k1151)
report(f'   d1151 {k1151}: no solution with non-zero volume (max {float(max([x for t, x in v1151] or [0])):.1e})', max([x for t, x in v1151] or [0]) < 1e-20)
G = mpf('0.915965594177219015054603514932')
ok = abs(VOL[key(2835)][0] - 2*G) < 1e-12 and abs(VOL[key(3711)][0] - 1.5*VOL[key(681)][0]) < 1e-12 and abs(VOL[key(694)][0] - 2*VOL[key(681)][0]) < 1e-12   # roots from double-precision coefficients: about 1e-16
d900v = [x for t, x in volumes(*key(900)) if t == 'mn']
ok &= any(abs(x - mpf('0.471354')) < 1e-6 for x in d900v) and any(abs(x - mpf('0.942707')) < 1e-6 for t, x in VOL[key(681)][2])
report('   2G (d2835), 3/2 and 2 times 0.942707 (d3711, d694), d900 in two variables 0.471354', ok)

# ---------- 3. f°(zeta), Lemma P155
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
def direct(i, N, periods, j=1):                                              # the double series at q = zeta, (r, s) < periods*N
    x = C[i]; a, b, c, d, e, s1, s2 = x['a'], x['b'], x['c'], x['d'], x['e'], x['s1'], x['s2']
    ctx.prec = 200; M = periods*N
    zp = [acb(arb(2*j*t)/N).exp_pi_i() for t in range(N)]
    P = [acb(1)]
    for r in range(1, M): P.append(P[-1]*(1 + zp[r % N]))
    tot = acb(0)
    for r in range(M):
        for s in range(M):
            E = (a*r*r + 2*b*r*s + c*s*s + d*r + e*s)//2
            tot += (s1**r)*(s2**s)*zp[E % N]/(P[r]*P[s])
    return tot
ok = True
for i in (429, 2613, 3711):
    for N in (3, 5, 7):
        fc = fcirc(i, N, prec=200); dsum = direct(i, N, 12)
        ok &= abs(complex(fc - dsum)) < 2e-3*abs(complex(fc))          # the tail beyond 12 periods is about 2^-12 relative
report('3. Lemma P155: f°(zeta) = the double series at q = zeta (12 periods each way; error 2^-12 relative), d429, d2613, d3711, N = 3, 5, 7', ok)

# ---------- 4. Observation M40
def logabs(i, N):
    v = fcirc(i, N); return float(abs(v).log())
def fit(i, Ns):
    L = [logabs(i, N) for N in Ns]
    Mx = np.array([[N, math.log(N), 1] for N in Ns], float); c, beta, gam = np.linalg.solve(Mx, np.array(L))
    return 2*math.pi*c, beta
t0 = time.time(); okr = True; okb = True; rows = []
for k, i in sorted(reps.items(), key=lambda t: float(VOL[t[0]][0])):
    rate, beta = fit(i, (401, 801, 1601)); V = float(VOL[k][0]); one = VOL[k][1] in (['m'], ['n'])
    osc = abs(V - 1.328182) < 1e-6
    okr &= abs(rate - V) < (3e-3 if osc else 1e-4); okb &= osc or abs(beta - (0.5 if one else 1.0)) < 0.05
    rows.append((i, V, rate, beta))
for i, V, rate, beta in rows: print(f'   d{i}: Vol {V:.6f}, 2 pi c {rate:.6f}, beta {beta:.3f}')
report(f'4. M40, one member per class, N = 401, 801, 1601: 2 pi c within 1e-4 of the largest volume (3e-3 for the class 1.328182) [{time.time() - t0:.0f} s]', okr)
report('   beta = 1 (saddle in two variables) or 1/2 (one variable) within 0.05, except the oscillating class', okb)
rate, beta = fit(1151, (401, 801, 1601))
report(f'   control d1151: 2 pi c = {rate:.1e}, beta = {beta:.3f} (growth like N)', abs(rate) < 1e-3 and abs(beta - 1) < 0.05)
random.seed(159); others = random.sample([i for i in sel if i not in reps.values()], 40)
bad = []; t0 = time.time()
for i in others:
    rate, beta = fit(i, (201, 401, 801)); V = float(VOL[key(i)][0])
    if abs(rate - V) > 3e-3: bad.append((i, V, rate))
print(f'   40 random members, N = 201, 401, 801: {len(bad)} outside 3e-3 of the largest volume of their class: {bad} [{time.time() - t0:.0f} s]')
report('   ... all of them in the class of volume 1.328182 (the oscillating one), none at a smaller volume of the list',
       all(abs(V - 1.328182) < 1e-6 and abs(rate - V) < 0.05 for i, V, rate in bad))

# ---------- 5. Observation M39, the radial limit
def radial(i, N, h):
    x = C[i]; a, b, c, d, e, s1, s2 = x['a'], x['b'], x['c'], x['d'], x['e'], x['s1'], x['s2']
    q = (1 - h)*np.exp(2j*np.pi/N)
    Mx = int(math.sqrt(2*45/(h*min(a, c)*(1 - abs(b)/math.sqrt(a*c))))) + 10
    idx = np.arange(Mx)
    P = np.cumprod(np.concatenate([[1], 1 + q**idx[1:]]))
    w1 = (s1**idx)*q**((a*idx**2 + d*idx)/2)/P
    w2 = (s2**idx)*q**((c*idx**2 + e*idx)/2)/P
    cross = q**(b*np.outer(idx, idx))
    return w1 @ cross @ w2
def richardson(vals):                                     # h, h/2, h/4, h/8 -> three steps, error O(h)
    v = list(vals)
    for k in range(1, len(v)):
        v = [(2**k*v[j + 1] - v[j])/(2**k - 1) for j in range(len(v) - 1)]
    return v[0]
ok = True
for i in (2613, 429):
    for N in (3, 5):
        vals = [radial(i, N, h*1e-4) for h in (8, 4, 2, 1)]
        lim = richardson(vals); ref = complex(fcirc(i, N, prec=200))
        rel = abs(lim - ref)/abs(ref); print(f'   d{i}, e(1/{N}): relative difference {rel:.1e} (unextrapolated {abs(vals[-1] - ref)/abs(ref):.1e})')
        ok &= rel < 1e-3
report('5. M39: the radial limit (three Richardson steps) equals f°(zeta), d2613, d429 at e(1/3), e(1/5)', ok)
print('ALL OK' if ok_all else 'SOME FAILED')
