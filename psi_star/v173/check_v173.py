"""Independent check of addendum v173, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from termwise.py.
  1. kappa_term for the 916 functions with two factors (-q)_n^{+-1} and no coupling factor, both parities, by a grid on
     [0, 8]^2 and Nelder-Mead refinement from the best grid points (H with A, B from scipy's spence); the maximisers and
     values of the table of §2; the three non-rational values against their closed forms at the roots of y^4 + y^3 = 1,
     y^3 + y^2 = 1, y^3 + y = 1; no rational p/q with q <= 480 within 1e-9; Remark 3: 1/32 and 5/96 for (1, +-1, 2).
  2. Theorem 168 numerically: t log f(e^{-t}) -> 4 pi^2 kappa_term for two sums with positive terms (mpmath-free, numpy logs).
  3. Observation M49: the census cells (stages A-D, the last stage overriding) against kappa_term: none above, the counts
     420 (192 + 228), 1,580, 4,544; the rule at q = 1 (228 / 194 / 194); the 11 classes at even order (96 functions);
     the table by class of the census.
"""
import math, json, collections
from fractions import Fraction
import numpy as np
from scipy.special import spence
from scipy.optimize import minimize, brentq
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
Li2 = lambda x: spence(1 - x)                   # scipy: spence(z) = Li2(1 - z), also for real z > 1
A = lambda u: np.pi**2/6 - Li2(np.exp(-u))
B = lambda u: Li2(-np.exp(-u)) + np.pi**2/12
def Hfun(c, parity):
    a, b, cc = c['a'], c['b'], c['c']
    e1 = 1 if c['f1'] == '1/(-q)' else -1; e2 = 1 if c['f2'] == '1/(-q)' else -1
    if parity == 'even': return lambda u, v: -(a*u*u + 2*b*u*v + cc*v*v)/2 + e1*A(u) + e2*A(v)
    return lambda u, v: -(a*u*u + 2*b*u*v + cc*v*v)/2 - e1*B(u) - e2*B(v)
G = np.linspace(0, 8, 321); UU, VV = np.meshgrid(G, G, indexing='ij')
def kterm(c, parity):
    H = Hfun(c, parity)
    with np.errstate(divide='ignore', invalid='ignore'):
        Z = H(np.maximum(UU, 1e-300), np.maximum(VV, 1e-300))
    Z = np.nan_to_num(Z, nan=-1e9)
    best = (max(0.0, Z.max()), (0.0, 0.0))
    idx = np.argsort(Z, axis=None)[-6:]
    f = lambda x: -H(max(x[0], 0.0), max(x[1], 0.0))
    for k in idx:
        i, j = np.unravel_index(k, Z.shape)
        for st in ((UU[i, j], VV[i, j]), (0.0, VV[i, j]), (UU[i, j], 0.0)):
            r = minimize(f, st, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-15, maxiter=4000))
            if -r.fun > best[0]: best = (-r.fun, (max(r.x[0], 0), max(r.x[1], 0)))
    return best[0]/(4*np.pi**2), best[1]
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
F = sorted(i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)'))
KT = {i: {p: kterm(C[i], p) for p in ('even', 'odd')} for i in F}
# ---------------- 1. closed forms
y4 = brentq(lambda y: y**4 + y**3 - 1, 0, 1); y3 = brentq(lambda y: y**3 + y**2 - 1, 0, 1); yc = brentq(lambda y: y**3 + y - 1, 0, 1)
k1 = (-math.log(y3)**2 + Li2(-y3) + math.pi**2/12)/(4*math.pi**2)
k2 = (-1.5*math.log(y4)**2 + Li2(-y4) + math.pi**2/12)/(4*math.pi**2)
k3 = (-3*math.log(yc)**2 + 2*(math.pi**2/6 - Li2(yc)))/(4*math.pi**2)
vals = sorted({round(KT[i][p][0], 9) for i in F for p in KT[i]})
irr = [v for v in vals if v > 1e-9 and abs(float(Fraction(v).limit_denominator(480)) - v) > 1e-9]
ok = all(any(abs(v - k) < 2e-9 for v in irr) for k in (k1, k2, k3))      # (that only these three are attained: part 3)
ok &= abs(y3 - 0.75488) < 1e-5 and abs(y4 - 0.81917) < 1e-5 and abs(yc - 0.68233) < 1e-5
print(f'    closed forms: {k1:.7f} {k2:.7f} {k3:.7f}; census fits 1/407 = {1/407:.7f}, 7/4007 = {7/4007:.7f}, 112/3903 = {112/3903:.7f}')
print(f'    {len(irr)} values of kappa_term (all functions, both parities) have no form p/q with q <= 480; the three above are among them')
fits = abs(1/407 - k1) < 2e-7 and abs(7/4007 - k2) < 2e-7 and abs(112/3903 - k3) < 2e-7
report('1. the three non-rational exponents of the table: closed forms at y^3 + y^2 = 1, y^4 + y^3 = 1, y^3 + y = 1 equal kappa_term of the census functions, no p/q with q <= 480; the census fits 1/407, 7/4007, 112/3903 are within 2e-7', ok and fits and abs(k1 - 0.0024569) < 5e-8 and abs(k2 - 0.0017469) < 5e-8 and abs(k3 - 0.0286958) < 5e-8)
def cls(i): c = C[i]; return (c['a'], c['b'], c['c'], c['s1'], c['s2'], c['f1'], c['f2'])
r3 = {}
for i in F:
    c = C[i]
    if (c['a'], abs(c['b']), c['c'], c['f1'], c['f2']) == (1, 1, 2, '1/(-q)', '1/(-q)'): r3.setdefault(c['b'], set()).add(round(KT[i]['even'][0], 10))
report(f'   Remark 3: kappa_term at even order for (1, 1, 2) and (1, -1, 2) with two factors 1/(-q): {r3}', r3 == {1: {round(1/32, 10)}, -1: {round(5/96, 10)}})
# ---------------- 2. Theorem 168
def flog(a, b, c, d, e, F1, F2, t):
    M = int(6/t) + 50; k = np.arange(1, M + 1)
    lp = np.concatenate([[0.0], np.cumsum(np.log1p(np.exp(-t*k)))])
    m = np.arange(M + 1)[:, None]; n = np.arange(M + 1)[None, :]
    L = -t*(a*m*m + 2*b*m*n + c*n*n + d*m + e*n)/2 + (lp[:, None] if F1 == '(-q)' else -lp[:, None]) + (lp[None, :] if F2 == '(-q)' else -lp[None, :])
    mx = L.max(); return mx + math.log(np.exp(L - mx).sum())
ok = True; out = []
for (a, b, c, d, e, F1, F2, kap) in ((2, -1, 2, 1, 1, '(-q)', '(-q)', 1/120), (1, -1, 2, 0, 1, '(-q)', '1/(-q)', None)):
    if kap is None: kap = kterm(dict(a=a, b=b, c=c, f1=F1, f2=F2), 'odd')[0]
    v = [t*flog(a, b, c, d, e, F1, F2, t) for t in (0.02, 0.01, 0.005)]
    tgt = 4*math.pi**2*kap
    out.append((round(kap, 7), [round(x, 5) for x in v], round(tgt, 5)))
    ok &= all(abs(x - tgt) < 6*t*math.log(1/t) for x, t in zip(v, (0.02, 0.01, 0.005))) and abs(v[2] - tgt) < abs(v[0] - tgt)
print('    (kappa_term, t log f at t = 0.02, 0.01, 0.005, 4 pi^2 kappa_term):', out)
report('2. Theorem 168: t log f(e^{-t}) -> 4 pi^2 kappa_term within 6 t log(1/t) for (2, -1, 2; (-q), (-q)) and (1, -1, 2; (-q), 1/(-q))', ok)
# ---------------- 3. Observation M49
cells = collections.defaultdict(dict)
for st in 'ABCD':
    for l in open(f'../../census2/results/stage{st}.jsonl'):
        try: r = json.loads(l)
        except json.JSONDecodeError: continue
        i = int(r['name'][1:])
        if i in KT and 'error' not in r: cells[i][(r['h'], r['m'])] = r
def survey(TOLZ, TOL, GROW, verbose):
    cnt = collections.Counter(); above = []; att = collections.defaultdict(set)
    for i in F:
        for (h, m), r in cells[i].items():
            p = 'even' if m % 2 == 0 else 'odd'; kt = KT[i][p][0]; km = r['kappa']
            if km > kt + max(TOL, 1e-3*kt): above.append((i, h, m, km, kt))
            if kt > 1e-7 and abs(km - kt) < TOL: cnt['pos_' + ('q1' if m == 1 else p)] += 1; att[i].add(m)
            elif kt <= 1e-7 and abs(km) < TOLZ: cnt['zero_' + p] += 1
            else: cnt['not'] += 1
    T = collections.defaultdict(collections.Counter)
    for i in F:
        ks = [r['kappa'] for r in cells[i].values()]
        if att[i]:
            kt = max(KT[i]['even' if m % 2 == 0 else 'odd'][0] for m in att[i])
            T[klass[i]]['rational' if abs(float(Fraction(kt).limit_denominator(480)) - kt) < 1e-9 else 'irrational'] += 1
        elif max(ks) > GROW: T[klass[i]]['below'] += 1
        else: T[klass[i]]['bounded'] += 1
    return cnt, above, att, {k: dict(v) for k, v in T.items()}
R = json.load(open('../../census2/results/report2.json')); klass = {x['id']: k for k, v in R.items() for x in v}
ncell = sum(len(v) for v in cells.values())
cnt, above, att, T = survey(1e-5, 1e-5, 1e-6, True)            # the thresholds of the addendum (termwise.py: TOL = 1e-5, grows if > 1e-6)
cntC, aboveC, attC, TC = survey(1e-4, 1e-5, 1e-4, True)        # the census threshold for a bounded cell (run2.ct: |kappa| < 1e-4)
print(f'    {ncell} cells; with the thresholds of the addendum: {dict(cnt)}; with |kappa| < 1e-4 as 0: {dict(cntC)}; above the bound: {above[:5]}')
ok = ncell == 6544 and not above and cnt['pos_even'] == 192 and cnt['pos_q1'] == 228 and cnt['pos_odd'] == 0 and cnt['zero_odd'] == 1580 and cnt['not'] == 4544 and cnt['zero_even'] == 0
report('3. Observation M49: 6,544 cells, none above kappa_term; attained with kappa_term > 0 in 420 (192 even, 228 at q = 1), with both 0 in 1,580 at odd order, not attained in 4,544', ok)
ok = attC == att and cntC['zero_odd'] == 1581 and cntC['not'] == 4543
report('   with the census threshold |kappa| < 1e-4 for 0 (run2.ct) one cell moves from "not attained" to "both 0": d1702 at e(2/5), kappa = -2.0e-5; the 420 attained cells are the same', ok)
# the rule at q = 1
pos1 = [i for i in F if KT[i]['odd'][0] > 1e-7]
def sign_on_minus(i): c = C[i]; return (c['s1'] < 0 and c['f1'] == '(-q)') or (c['s2'] < 0 and c['f2'] == '(-q)')
def meas1(i): return cells[i][(0, 1)]['kappa']
g = collections.Counter()
for i in pos1:
    a1 = 1 in att[i]; c = C[i]; nm = (c['f1'] == '(-q)') + (c['f2'] == '(-q)')
    if not sign_on_minus(i): g['nosign_' + str(a1)] += 1
    elif nm == 1: g['sign_one_' + ('bounded' if abs(meas1(i)) < 1e-4 else 'grows')] += 1
    else: g['sign_two_' + ('below' if 1e-4 < meas1(i) < KT[i]["odd"][0] - 1e-5 else 'other')] += 1
print(f'    q = 1: {len(pos1)} functions with kappa_term > 0: {dict(g)}')
report('   at q = 1: 616 functions with kappa_term > 0; attained exactly by the 228 with no sign on a variable with (-q); 194 with one (-q) and a sign on it are bounded; 194 with two factors (-q) grow below the bound',
       len(pos1) == 616 and g == collections.Counter({'nosign_True': 228, 'sign_one_bounded': 194, 'sign_two_below': 194}))
# even order: the classes
ev = collections.defaultdict(list)
for i in F:
    if any(m % 2 == 0 for m in att[i]): ev[cls(i)].append(i)
tab = {(2, -1, 2, 1, 1, '1/(-q)', '1/(-q)'): (6, 1/24), (2, -1, 2, -1, 1, '1/(-q)', '1/(-q)'): (9, 1/24),
       (2, 1, 2, 1, 1, '1/(-q)', '1/(-q)'): (6, k3), (2, 1, 2, -1, 1, '1/(-q)', '1/(-q)'): (9, k3)}
for (a, b, n) in ((1, 1, 6), (1, -1, 6), (2, 1, 9), (2, -1, 9), (3, 1, 12), (3, -1, 12), (3, 2, 12)): tab[(a, b, 2, -1, 1, '(-q)', '1/(-q)')] = (n, 1/60)
ok = set(ev) == set(tab) and all(len(ev[k]) == tab[k][0] and all(abs(KT[i]['even'][0] - tab[k][1]) < 1e-9 for i in ev[k]) for k in tab)
mxs = {k: tuple(round(x, 3) for x in KT[ev[k][0]]['even'][1]) for k in ev}
ok &= all(abs(mxs[k][0] - 0.693) < 2e-3 and abs(mxs[k][1] - 0.693) < 2e-3 for k in tab if k[1] == -1 and k[5] == '1/(-q)')
ok &= all(abs(mxs[k][0]) < 2e-3 and abs(mxs[k][1] - 0.481) < 2e-3 for k in tab if k[5] == '(-q)')
ok &= all(abs(mxs[k][0] - 0.382) < 2e-3 and abs(mxs[k][1] - 0.382) < 2e-3 for k in tab if k[1] == 1 and k[5] == '1/(-q)')
print(f'    even order: {len(ev)} classes, {sum(len(v) for v in ev.values())} functions')
report('   at even order: the 11 classes of the table with their function counts (96), kappa_term and maximisers', ok and sum(len(v) for v in ev.values()) == 96)
# q = 1 rows of the table
q1 = collections.defaultdict(list)
for i in F:
    if 1 in att[i]: q1[cls(i)].append(i)
rows = {}
for (a, b, n) in ((2, 1, 6), (2, -1, 6), (3, 1, 8), (3, -1, 8)): rows[(a, b, 1, -1, 1, '1/(-q)', '(-q)')] = (n, 1/240, (0, 0.481))
for (b, cc, n) in ((1, 2, 6), (-1, 2, 6), (1, 3, 8), (-1, 3, 8)): rows[(1, b, cc, 1, 1, '(-q)', '1/(-q)')] = (n, 1/240, (0.481, 0))
rows[(2, -1, 2, 1, 1, '(-q)', '(-q)')] = (6, 1/120, (0.481, 0.481))
for (a, b, n) in ((1, 1, 6), (1, -1, 6), (2, 1, 9), (2, -1, 9), (3, 1, 12), (3, -1, 12), (3, 2, 12)): rows[(a, b, 2, -1, 1, '1/(-q)', '(-q)')] = (n, k1, (0, 0.281))
for (a, b, n) in ((1, 1, 8), (1, -1, 8), (2, 1, 12), (2, -1, 12), (2, 2, 12), (3, 1, 16), (3, -1, 16), (3, 2, 16)): rows[(a, b, 3, -1, 1, '1/(-q)', '(-q)')] = (n, k2, (0, 0.199))
ok = set(q1) == set(rows) and all(len(q1[k]) == rows[k][0] and all(abs(KT[i]['odd'][0] - rows[k][1]) < 1e-9 for i in q1[k]) for k in rows)
ok &= all(max(abs(x - y) for x, y in zip(KT[q1[k][0]]['odd'][1], rows[k][2])) < 2e-3 for k in rows)
report(f'   at q = 1: the 24 classes of the table ({sum(len(v) for v in q1.values())} functions) with kappa_term and maximisers', ok and sum(len(v) for v in q1.values()) == 228)
# by class of the census
print('    by class (thresholds of the addendum):', T)
print('    by class (a cell counts as growing only if kappa > 1e-4, as in the census):', TC)
want = {'mock': {'rational': 1}, 'R type': {'rational': 128, 'below': 172}, 'neither': {'rational': 14, 'irrational': 181, 'below': 166}, 'quantum type': {'below': 5, 'bounded': 249}}
report('   the table by class of the census with the thresholds of the addendum (mock 1; R type 128 + 172; neither 14 + 181 + 166; quantum type 5 + 249)', T == want)
wantC = dict(want); wantC['quantum type'] = {'bounded': 254}
report('   with the census threshold the 5 quantum-type functions "below the bound" (largest kappa 1.2e-6 to 3.2e-6, inside the scatter of the fits) are bounded: quantum type 0 + 254', TC == wantC)
irrA = sorted({round(KT[i]['even' if m % 2 == 0 else 'odd'][0], 9) for i in F for m in att[i] if abs(float(Fraction(KT[i]['even' if m % 2 == 0 else 'odd'][0]).limit_denominator(480)) - KT[i]['even' if m % 2 == 0 else 'odd'][0]) > 1e-9})
report(f'   the attained exponents without a rational form are exactly the three closed forms: {irrA}', len(irrA) == 3 and all(any(abs(v - k) < 2e-9 for v in irrA) for k in (k1, k2, k3)))
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
