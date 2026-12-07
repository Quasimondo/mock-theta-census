"""Independent check of addendum v174, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from attained.py.
  1. Lemma P168: on a grid, H_even <= pi^2/15 - U log(1/U) for the seven classes (a, b) with c = 2, (-q)_m, 1/(-q)_n, with
     equality only at (0, log phi); v(s) < w(s) and v(s) <= s + 1; Li2(1/phi) = pi^2/10 - log^2 phi.
  2. Theorem 169: the 19 classes (194 functions) of the census with 1/(-q)_m, (-q)_n: s1 = -1, s2 = +1, the hypothesis on b;
     f/psi^{(c,e)} at q = e^{-t} (t = 0.01, 0.005, 0.0025, double sum in float64 with log magnitudes), two Richardson steps,
     against 1/(1 - s1 y_c^b/2); the table of constants; d63; t log psi -> k_c(v_c).
  3. Theorem 170: the four classes (2, -+1, 2; +-, +; 1/(-q), 1/(-q)) (30 functions): f/E2 at q = -e^{-t} against
     x1^{d/2} x2^{e/2} Xi_f(-1) and the closed form 1 + s1 r1 + s2 r2 + (-1)^b s1 s2 r1 r2; the table of §5; at zeta = i and
     e(1/6) for some classes. Remark 2: the relation among the Xi and the identity between the double sums as series.
  4. Theorem 171: the seven classes (a, b, 2; -, +; (-q), 1/(-q)) (66 functions) at q = -e^{-t}, and some at i and e(1/6),
     f/E against sum_{m<M} s1^m zeta^{(am^2+dm)/2} (-zeta; zeta)_m lambda_{e+2bm}(zeta); Lambda_e(-1)/Lambda_0(-1) = 1, -phi, 1/phi.
  5. Observation M50: the zeros of Xi for (2, -1, 2) and N <= 14; none for (2, 1, 2); the zeros among the census members for
     N <= 20; f/(t E2) at the two zeros at q = -1; the 66 constants of Theorem 171 at even N <= 20 (smallest modulus).
  6. Corollary 39: the counts.
"""
import math, cmath, json, collections
import numpy as np
from scipy.special import spence
from scipy.optimize import brentq
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
Li2 = lambda x: spence(1 - x)
A = lambda u: np.pi**2/6 - Li2(np.exp(-u)); B = lambda u: Li2(-np.exp(-u)) + np.pi**2/12
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
F = sorted(i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)'))
def cls(i): c = C[i]; return (c['a'], c['b'], c['c'], c['s1'], c['s2'], c['f1'], c['f2'])
# ---------------- 1. Lemma P168
ok = abs(Li2(1/PHI) - (math.pi**2/10 - math.log(PHI)**2)) < 1e-14
U = np.linspace(1e-6, 3, 1501)[:, None]; V = np.linspace(0, 4, 2001)[None, :]
for (a, b) in ((1, 1), (1, -1), (2, 1), (2, -1), (3, 1), (3, -1), (3, 2)):
    H = -a*U*U/2 - b*U*V - V*V - A(U) + A(V)
    ok &= (H <= math.pi**2/15 - U*np.log(1/U) + 1e-12).all()
    V0 = np.linspace(0, 4, 4001); K = A(V0) - V0*V0
    ok &= abs(K.max() - math.pi**2/15) < 1e-6 and abs(V0[K.argmax()] - math.log(PHI)) < 2e-3
s = np.linspace(1e-4, 8, 4000)
v = np.array([brentq(lambda x: 2*x + math.log(1 - math.exp(-x)) - si, 1e-12, si + 2) for si in s])
w = s - np.log(1 - np.exp(-s))
ok &= (v < w).all() and (v <= s + 1).all() and abs(brentq(lambda x: 2*x + math.log(1 - math.exp(-x)), 0.1, 2) - math.log(PHI)) < 1e-12
report('1. Lemma P168: H_even <= pi^2/15 - U log(1/U) on a grid for the seven classes; max of A(V) - V^2 is pi^2/15 at log phi; v(s) < w(s), v(s) <= s + 1; Li2(1/phi)', ok)
# ---------------- 2. Theorem 169
cl169 = collections.defaultdict(list)
for i in F:
    c = C[i]
    if (c['f1'], c['f2']) == ('1/(-q)', '(-q)'): cl169[cls(i)].append(i)
def yc(c): return brentq(lambda y: y**c*(1 + y) - 1, 0, 1)
ok = len(cl169) == 19 and sum(map(len, cl169.values())) == 194 and all(k[3] == -1 and k[4] == 1 for k in cl169)
ok &= all(k[1] >= 0 or ((k[0] - 0.5)*k[2] >= k[1]**2 and abs(k[1])*(-math.log(yc(k[2]))) < math.log(2)) for k in cl169)
ok &= {k[1] for k in cl169} == {-1, 1, 2} and {k[2] for k in cl169} == {1, 2, 3}
report('2. Theorem 169: 19 classes, 194 functions, all with s1 = -1, s2 = +1, b in {-1, 1, 2}, c in {1, 2, 3}; the hypothesis holds for every class with b = -1', ok)
def lse(L, sign):                         # log|sum sign e^L| and its sign, for real arrays
    mx = L.max(); S = (sign*np.exp(L - mx)).sum(); return mx + math.log(abs(S)), np.sign(S)
def f169(c, t):
    a, b, cc, d, e, s1 = c['a'], c['b'], c['c'], c['d'], c['e'], c['s1']
    vcc = -math.log(yc(cc)); kc = -cc*vcc**2/2 + float(B(vcc))
    nmax = int((vcc + math.sqrt(2*(kc + 50*t)/cc) + 0.3)/t) + 30
    mmax = int(60/(math.log(2)/4)) + int(40/math.sqrt(t))
    j = np.arange(1, max(nmax, mmax) + 1); lp = np.concatenate([[0.0], np.cumsum(np.log1p(np.exp(-t*j)))])
    m = np.arange(mmax)[:, None]; n = np.arange(nmax)[None, :]
    L = -t*(a*m*m + 2*b*m*n + cc*n*n + d*m + e*n)/2 - lp[:mmax][:, None] + lp[:nmax][None, :]
    sg = np.where(m % 2 == 1, s1, 1)*np.ones_like(L)
    lf, sf = lse(L, sg)
    Lpsi = -t*(cc*n*n + e*n)/2 + lp[:nmax][None, :]
    lpsi, _ = lse(Lpsi, np.ones_like(Lpsi))
    return sf*math.exp(lf - lpsi), lpsi
ts = (0.01, 0.005, 0.0025)
rows = collections.defaultdict(float); d63 = None; okp = True
for k, ids in cl169.items():
    a, b, cc, s1 = k[0], k[1], k[2], k[3]
    L = 1/(1 - s1*yc(cc)**b/2)
    for i in ids:
        vals = []; lps = []
        for t in ts:
            r, lpsi = f169(C[i], t); vals.append(r); lps.append(lpsi*t)
        v1 = [2*vals[1] - vals[0], 2*vals[2] - vals[1]]; ex = (4*v1[1] - v1[0])/3
        rows[(cc, b)] = max(rows[(cc, b)], abs(ex - L)/L)
        if i == 63: d63 = (vals, ex)
        vc_ = -math.log(yc(cc)); kc = -cc*vc_**2/2 + float(B(vc_))
        okp &= lps[0] > lps[1] > lps[2] > kc and lps[2] - kc < 3*ts[2]*math.log(1/ts[2])
consts = {(cc, b): 1/(1 + yc(cc)**b/2) for (cc, b) in rows}
tabc = {(1, -1): 0.552786, (1, 1): 0.763932, (2, -1): 0.601555, (2, 1): 0.725985, (2, 2): 0.778258, (3, -1): 0.620975, (3, 1): 0.709428, (3, 2): 0.748771}
okc = set(consts) == set(tabc) and all(abs(consts[k] - tabc[k]) < 1e-6 for k in tabc) and abs(consts[(1, -1)] - 2/(2 + PHI)) < 1e-14 and abs(consts[(1, 1)] - 2/PHI**2) < 1e-14
print('    largest relative error of the extrapolated f/psi by (c, b):', {k: f'{v:.0e}' for k, v in sorted(rows.items())})
print(f'    d63: {[round(x, 6) for x in d63[0]]}, extrapolated {d63[1]:.6f}')
okd = all(abs(x - y) < 1.5e-6 for x, y in zip(d63[0], (0.602338, 0.601946, 0.601751))) and abs(d63[1] - 0.601555) < 1.5e-6
report('   f/psi^{(c,e)} -> 1/(1 - s1 y_c^b/2) for all 194 functions within 5e-6 (relative); the table of constants (with 2/(2 + phi), 2/phi^2); d63; t log psi decreases to k_c(v_c)',
       max(rows.values()) < 5e-6 and okc and okd and okp)
# ---------------- 3. Theorem 170
def mpow_log(h, N, t, M):                 # complex log of (-q)_j, j = 0..M, q = e(h/N) e^{-t}
    j = np.arange(1, M + 1)
    return np.concatenate([[0], np.cumsum(np.log(1 + np.exp(2j*np.pi*((h*j) % N)/N - t*j)))])
def dsum(h, N, t, a, b, cc, F1, F2, members, mmax, nmax, Esub='E2'):
    """sum over m < mmax, n < nmax of s1^m s2^n q^{(a m^2 + 2b mn + c n^2 + dm + en)/2} F1(m) F2(n) for each member (d, e, s1, s2),
    with E2 = sum over m, n = 0 mod N of q^{Q(m,n)}/((-q)_m(-q)_n) (both factors 1/(-q)) or E = sum_b q^{(Nb)^2}/(-q)_{Nb}."""
    M = max(mmax, nmax); lp = mpow_log(h, N, t, M)
    m = np.arange(mmax)[:, None]; n = np.arange(nmax)[None, :]
    Q2 = a*m*m + 2*b*m*n + cc*n*n                              # 2 Q, even for the forms here
    base = -t*Q2/2 + (lp[:mmax][:, None] if F1 == '(-q)' else -lp[:mmax][:, None]) \
           + (lp[:nmax][None, :] if F2 == '(-q)' else -lp[:nmax][None, :])
    sh = base.real.max()
    W = np.exp(base - sh)
    out = []
    for (d, e, s1, s2) in members:
        Ex = Q2 + d*m + e*n; assert (Ex % 2 == 0).all()             # the phase from the whole exponent: (Q2//2) + ((dm+en)//2) loses 1 when both are odd
        lin = np.exp(2j*np.pi*((h*(Ex//2)) % N)/N - t*(d*m + e*n)/2)
        sg = np.where(m % 2 == 1, s1, 1)*np.where(n % 2 == 1, s2, 1)
        out.append((W*lin*sg).sum())
    if Esub == 'E2':
        E = (W*np.exp(2j*np.pi*((h*(Q2//2)) % N)/N))[::N, ::N].sum()
        return [x/E for x in out], sh + math.log(abs(E))
    bb = np.arange(0, M + 1, N)
    LE = 2j*np.pi*((h*bb*bb) % N)/N - t*bb*bb - lp[bb]
    E = np.exp(LE - sh).sum()
    return [x/E for x in out], None
def maxim(a, b, cc):                      # the maximiser of H_even for two factors 1/(-q): X^{a}Y^{b} = 1 - X, X^{b}Y^{c} = 1 - Y, X = e^{-U}
    from scipy.optimize import fsolve
    sol = fsolve(lambda p: [a*p[0] + b*p[1] + math.log(1 - math.exp(-p[0])), b*p[0] + cc*p[1] + math.log(1 - math.exp(-p[1]))], [0.5, 0.5], xtol=1e-14)
    return sol
def Xi(h, N, a, b, cc, d, e, s1, s2):
    U, V = maxim(a, b, cc); x1, x2 = math.exp(-U/N), math.exp(-V/N)
    z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
    p1 = [1]; p2 = [1]
    for c in range(1, N): p1.append(p1[-1]*(1 + z(c)*x1)); p2.append(p2[-1]*(1 + z(c)*x2))
    s = 0
    for c1 in range(N):
        for c2 in range(N):
            s += s1**c1*s2**c2*z((a*c1*c1 + 2*b*c1*c2 + cc*c2*c2 + d*c1 + e*c2)//2)*x1**(a*c1 + b*c2)*x2**(b*c1 + cc*c2)/(p1[c1]*p2[c2])
    return s, x1, x2
def const170(h, N, a, b, cc, d, e, s1, s2):
    X, x1, x2 = Xi(h, N, a, b, cc, d, e, s1, s2); return x1**(d/2)*x2**(e/2)*X
cl170 = collections.defaultdict(list)
for i in F:
    c = C[i]
    if (c['a'], abs(c['b']), c['c'], c['f1'], c['f2'], c['s2']) == (2, 1, 2, '1/(-q)', '1/(-q)', 1): cl170[cls(i)].append(i)
ok = len(cl170) == 4 and sum(map(len, cl170.values())) == 30 and all(C[i]['d'] % 2 == 0 and C[i]['e'] % 2 == 0 for v in cl170.values() for i in v)
# closed form at -1
okcf = True
for k, ids in cl170.items():
    a, b, cc = k[:3]; U, V = maxim(a, b, cc); x1, x2 = math.exp(-U/2), math.exp(-V/2)
    r1, r2 = math.sqrt((1 + x1)/(1 - x1)), math.sqrt((1 + x2)/(1 - x2))
    for i in ids:
        c = C[i]; sg1 = c['s1']*(-1)**((a + c['d'])//2); sg2 = c['s2']*(-1)**((cc + c['e'])//2)
        X = Xi(1, 2, a, b, cc, c['d'], c['e'], c['s1'], c['s2'])[0]
        okcf &= abs(X - (1 + sg1*r1 + sg2*r2 + (-1)**b*sg1*sg2*r1*r2)) < 1e-10
report('3. Theorem 170: four classes, 30 functions, d and e even; Xi_f(-1) = 1 + s1 r1 + s2 r2 + (-1)^b s1 s2 r1 r2 for all 30', ok and okcf)
U1, _ = maxim(2, -1, 2); U2, _ = maxim(2, 1, 2)
ok = abs(math.exp(-U1) - 0.5) < 1e-12 and abs(math.exp(-U2)**3 + math.exp(-U2) - 1) < 1e-12 and abs(math.exp(-U2) - 0.68233) < 1e-5
rr = math.sqrt((1 + math.exp(-U2/2))/(1 - math.exp(-U2/2)))
ok &= abs(rr - 3.23980) < 1e-5 and abs(1 - 2*rr - rr*rr + 15.976) < 1e-3 and abs(1 + rr*rr - 11.496) < 1e-3 and abs(1 + 2*rr - rr*rr + 3.017) < 1e-3
report('   the table of §3: X = 1/2 and X^3 + X = 1; r = 3.23980 and the three values of Xi(-1) for (2, 1, 2)', ok)
tab5 = {1162: 6.8284, 1187: 0, 1212: 3.4142, 1230: -6.8284, 1254: 3.4142, 1279: -3.4142, 1297: 3.4142, 1315: 0, 1339: 1.7071,
        1460: -15.9759, 1484: 9.4963, 1508: -10.9008, 1548: -2.0584, 1572: 6.4796, 1630: -7.4379,
        1469: 11.4963, 1493: -2.4919, 1517: 7.8443, 1535: -13.1966, 1557: 7.8443, 1581: -9.0044, 1599: 7.8443, 1617: -1.7003, 1639: 5.3524}
ok = all(abs(const170(1, 2, *cls(i)[:3], C[i]['d'], C[i]['e'], C[i]['s1'], C[i]['s2']).real - v) < 1e-4 for i, v in tab5.items())
ok &= set(tab5) | set(cl170[(2, -1, 2, 1, 1, '1/(-q)', '1/(-q)')]) == set(i for v in cl170.values() for i in v)
report('   the table of §5 (constants x1^{d/2} x2^{e/2} Xi at q = -1 for the 24 members of the three classes other than d1151\'s)', ok)
def run170(h, N, ts, keys):
    res = {}
    for k in keys:
        a, b, cc = k[:3]; U, V = maxim(a, b, cc); us = max(U, V)/N
        mem = [(C[i]['d'], C[i]['e'], C[i]['s1'], C[i]['s2']) for i in cl170[k]]
        vals = []
        for t in ts:
            mm = int((us + math.sqrt(400*t))/t) + 20
            r, lE = dsum(h, N, t, a, b, cc, '1/(-q)', '1/(-q)', mem, mm, mm)
            vals.append((r, lE))
        for j, i in enumerate(cl170[k]):
            v = [vals[q][0][j] for q in range(3)]
            v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; res[i] = (v, (4*v1[1] - v1[0])/3, [vals[q][1]*ts[q] for q in range(3)])
    return res
res = run170(1, 2, (0.01, 0.005, 0.0025), [k for k in cl170])
worst = {}
for k, ids in cl170.items():
    for i in ids:
        cst = const170(1, 2, *k[:3], C[i]['d'], C[i]['e'], C[i]['s1'], C[i]['s2'])
        if abs(cst) > 1e-9: worst[k] = max(worst.get(k, 0), abs(res[i][1] - cst)/abs(cst))
print('    q = -1, largest relative error by class:', {k[:4]: f'{v:.0e}' for k, v in worst.items()})
tl = res[1460][2]; mu = 4*math.pi**2*0.0286958/4
print(f'    t log|E2| for (2, 1, 2) at q = -1: {[round(x, 4) for x in tl]} -> {mu:.4f}')
ok = max(worst.values()) < 3e-5 and abs(tl[0] - 0.3138) < 2e-4 and abs(tl[1] - 0.3020) < 2e-4 and abs(tl[2] - 0.2943) < 2e-4
# M50 (b): at the zeros
z1187 = [x.real/t for x, t in zip(res[1187][0], (0.01, 0.005, 0.0025))]; z1315 = [x.real/t for x, t in zip(res[1315][0], (0.01, 0.005, 0.0025))]
ex = lambda v: (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3
print(f'    f/(t E2): d1187 {[round(x, 4) for x in z1187]} -> {ex(z1187):.4f}; d1315 {[round(x, 4) for x in z1315]} -> {ex(z1315):.4f}')
okz = abs(ex(z1187) + (1 + 2**0.5)/2**0.5) < 2e-4 and abs(ex(z1315) + 1.5*(1 + 2**0.5)/2**0.5) < 3e-4
okz &= all(abs(a - b) < 2e-4 for a, b in zip(z1187, (-1.7131, -1.7101, -1.7086))) and all(abs(a - b) < 2e-4 for a, b in zip(z1315, (-2.6018, -2.5812, -2.5709)))
report('   f/E2 at q = -e^{-t} (t = 0.01, 0.005, 0.0025), two Richardson steps, against the constants for the 30 functions (within 3e-5); t log|E2| as in §5', ok)
report('   Observation M50 (b): at the zeros f/(t E2) -> -(1 + sqrt 2)/sqrt 2 (d1187) and -(3/2)(1 + sqrt 2)/sqrt 2 (d1315); the three values of the table', okz)
# at i and e(1/6)
ok = True; out = []
for (h, N, ts_, keys, tol) in ((1, 4, (0.002, 0.001, 0.0005), [k for k in cl170 if k != (2, -1, 2, 1, 1, '1/(-q)', '1/(-q)')], 3e-6),
                               (1, 6, (0.001, 0.0005, 0.00025), [(2, 1, 2, 1, 1, '1/(-q)', '1/(-q)')], 5e-5)):
    r = run170(h, N, ts_, keys); wst = 0
    for i, (v, e_, _) in r.items():
        cst = const170(h, N, *cls(i)[:3], C[i]['d'], C[i]['e'], C[i]['s1'], C[i]['s2'])
        if abs(cst) > 1e-9: wst = max(wst, abs(e_ - cst)/abs(cst))
        else: out.append((i, N, e_/ts_[2]))
    out.append((N, wst)); ok &= wst < tol
print('    at i and e(1/6):', out)
report('   Theorem 170 at zeta = i (three classes, t from 0.002) and e(1/6) (class (2, 1, 2; +, +), t from 0.001): within 3e-6 and 5e-5', ok)
# Remark 2
ok = True
for (h, N) in ((1, 2), (1, 4), (1, 6), (3, 8)):
    for b in (-1, 1):
        U, _ = maxim(2, b, 2); x = math.exp(-U/N); zz = cmath.exp(2j*math.pi*h/N)
        for s1 in (1, -1):
            for d in range(0, 2*N, 2):
                for e in range(0, 2*N, 2):
                    L = Xi(h, N, 2, b, 2, d, e, s1, 1)[0] + x*Xi(h, N, 2, b, 2, d + 2, e, s1, 1)[0]
                    R = s1*x**(2 + b)*zz**(1 + d//2)*Xi(h, N, 2, b, 2, d + 4, e + 2*b, s1, 1)[0]
                    ok &= abs(L - R) < 1e-9*(1 + abs(L))
# the identity between the double sums, as power series to order 60
P = 60
def ser_dbl(b, d, e, s1):
    S = np.zeros(P + 1, dtype=object)
    inv = [np.zeros(P + 1, dtype=object)]; inv[0][0] = 1
    for j in range(1, P + 1):                       # 1/(-q)_j = 1/(-q)_{j-1} * 1/(1 + q^j)
        g = inv[-1].copy()
        for k in range(j, P + 1): g[k] -= g[k - j]
        inv.append(g)
    for m in range(0, P + 1):
        for n in range(0, P + 1):
            E2 = 2*m*m + 2*b*m*n + 2*n*n + d*m + e*n
            if E2 % 2 or E2 < 0 or E2//2 > P: continue
            E = E2//2; pr = np.convolve(inv[m], inv[n])[:P + 1 - E]
            S[E:] += s1**m*pr
    return S
def phi_ser(e):
    S = np.zeros(P + 1, dtype=object); inv = [np.zeros(P + 1, dtype=object)]; inv[0][0] = 1
    for j in range(1, P + 1):
        g = inv[-1].copy()
        for k in range(j, P + 1): g[k] -= g[k - j]
        inv.append(g)
    for n in range(P + 1):
        E = n*n + e*n//2
        if E <= P: S[E:] += inv[n][:P + 1 - E]
    return S
oks = True; ctl = True
for (b, d, e, s1) in ((-1, 0, 2, 1), (1, 2, 0, -1), (-1, 4, 4, -1)):
    lhs = ser_dbl(b, d, e, s1) + ser_dbl(b, d + 2, e, s1)
    sh = 1 + d//2; rhs = 2*phi_ser(e); tail = ser_dbl(b, d + 4, e + 2*b, s1)
    rhs[sh:] += s1*tail[:P + 1 - sh]
    oks &= all(lhs[k] == rhs[k] for k in range(P + 1 - 2))
    rhs2 = 2*phi_ser(e); rhs2[sh + 1:] += s1*tail[:P - sh]           # control: the wrong power of q
    ctl &= any(lhs[k] != rhs2[k] for k in range(P + 1 - 2))
report('   Remark 2 of §3: Xi_{d,e} + x Xi_{d+2,e} = s1 x^{2+b} zeta^{1+d/2} Xi_{d+4,e+2b} (N = 2, 4, 6, 8, b = +-1, s1 = +-1, all d, e mod 2N); '
       'the identity F(d,e) + F(d+2,e) = 2 Phi(e) + s1 q^{1+d/2} F(d+4, e+2b) as series to q^58 (control with q^{2+d/2} fails)', ok and oks and ctl)
# ---------------- 4. Theorem 171
def Lam(h, N, e):
    x = PHI**(-1/N); z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
    s = 0; den = 1
    for c in range(N):
        if c: den *= 1 + z(c)*x
        s += z(c*c + e*c//2)*x**(2*c + e/2)/den
    return s
def lam(h, N, e):
    if e >= 0: return Lam(h, N, e)
    return cmath.exp(2j*math.pi*h*((1 + e//2) % N)/N)*lam(h, N, e + 4) - lam(h, N, e + 2)
def const171(h, N, a, b, d, e, s1):
    M = N//2; z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N); s = 0; poch = 1
    for m in range(M):
        if m: poch *= 1 + z(m)
        s += s1**m*z((a*m*m + d*m)//2)*poch*lam(h, N, e + 2*b*m)
    return s
L0 = [Lam(1, 2, e).real for e in (0, 2, 4)]
ok = all(abs(a - b) < 1e-4 for a, b in zip(L0, (-1.8901, 3.0582, -1.1681))) and abs(L0[1]/L0[0] + PHI) < 1e-12 and abs(L0[2]/L0[0] - 1/PHI) < 1e-12
cl171 = collections.defaultdict(list)
for i in F:
    c = C[i]
    if (c['f1'], c['f2'], c['c'], c['s1'], c['s2']) == ('(-q)', '1/(-q)', 2, -1, 1): cl171[(c['a'], c['b'])].append(i)
ok &= sorted(cl171) == sorted([(1, 1), (1, -1), (2, 1), (2, -1), (3, 1), (3, -1), (3, 2)]) and sum(map(len, cl171.values())) == 66
ok &= all(abs(const171(1, 2, a, b, C[i]['d'], C[i]['e'], -1) - Lam(1, 2, C[i]['e'])) < 1e-12 for (a, b), v in cl171.items() for i in v)
report('4. Theorem 171: seven classes, 66 functions with s1 = -1; Lambda_e(-1) = -1.8901, 3.0582, -1.1681 with ratios 1, -phi, 1/phi; at q = -1 the constant is Lambda_e(-1)', ok)
def run171(h, N, ts, a, b, ids):
    mem = [(C[i]['d'], C[i]['e'], -1, 1) for i in ids]; vals = []
    for t in ts:
        mm = 30*N; nn = int((math.log(PHI)/N + math.sqrt(400*t))/t) + 30*N*max(1, -b) + 20
        vals.append(dsum(h, N, t, a, b, 2, '(-q)', '1/(-q)', mem, mm, nn, Esub='E')[0])
    out = {}
    for j, i in enumerate(ids):
        v = [vals[q][j] for q in range(3)]; v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; out[i] = (4*v1[1] - v1[0])/3
    return out
ok = True; msg = []
for (a, b), ids in sorted(cl171.items()):
    r = run171(1, 2, (0.004, 0.002, 0.001), a, b, ids)
    wst = max(abs(r[i] - Lam(1, 2, C[i]['e']))/abs(Lam(1, 2, C[i]['e'])) for i in ids)
    msg.append(f'({a}, {b}): {wst:.0e}'); ok &= wst < (5e-6 if b > 0 else 3e-5)
print('    q = -1, largest relative error by class:', ', '.join(msg))
for (h, N, ts_, sel, tol) in ((1, 4, (0.001, 0.0005, 0.00025), [((2, 1), 2), ((3, 2), -1), ((1, -1), 1), ((2, -1), 0)], 1e-5),
                              (1, 6, (0.001, 0.0005, 0.00025), [((1, -1), 3)], 2e-4)):
    for ((a, b), d) in sel:
        ids = [i for i in cl171[(a, b)] if C[i]['d'] == d]
        r = run171(h, N, ts_, a, b, ids)
        wst = max(abs(r[i] - const171(h, N, a, b, d, C[i]['e'], -1))/abs(const171(h, N, a, b, d, C[i]['e'], -1)) for i in ids)
        msg.append(f'e({h}/{N}) ({a}, {b}) d = {d}: {wst:.0e}'); ok &= wst < tol
print('    ' + '; '.join(msg[7:]))
report('   f/E -> the constant: all 66 at q = -1 (t = 0.004, 0.002, 0.001; within 5e-6 for b > 0, 3e-5 for b = -1), and the classes of §5 at i and e(1/6)', ok)
# ---------------- 5. Observation M50
ok = True
for N in range(2, 15, 2):
    hs = [h for h in range(1, N) if math.gcd(h, N) == 1]
    for b in (-1, 1):
        for h in hs:
            Z = set()
            for d in range(0, 2*N, 2):
                for e in range(0, 2*N, 2):
                    if abs(Xi(h, N, 2, b, 2, d, e, 1, 1)[0]) < 1e-9: Z.add((d, e))
            if b == 1: ok &= not Z
            else:
                want = {(d, e) for d in range(0, 2*N, 2) for e in range(0, 2*N, 2) if (d + e) % (2*N) == 0 and d % 4 == 2}
                if N % 4 == 0: want |= {(N, N + 2), (N + 2, N)}
                ok &= Z == want
report('5. Observation M50 (a): for (2, -1, 2), s = (+, +), every primitive zeta of even order N <= 14: Xi = 0 exactly on {d + e = 0 mod 2N, d = 2 mod 4} and, if 4 | N, {(N, N+2), (N+2, N)}; for (2, 1, 2) no zero', ok)
zeros = []
for k, ids in cl170.items():
    for i in ids:
        c = C[i]
        for N in range(2, 21, 2):
            for h in range(1, N):
                if math.gcd(h, N) == 1 and abs(Xi(h, N, *k[:3], c['d'], c['e'], c['s1'], c['s2'])[0]) < 1e-9: zeros.append((i, h, N))
want = [(1243, 1, 2), (1187, 1, 2), (1315, 1, 2), (1254, 1, 4), (1254, 3, 4), (1279, 1, 4), (1279, 3, 4), (1315, 1, 6), (1315, 5, 6)]
print('    zeros of Xi among the 30 census members, N <= 20:', sorted(zeros))
report('   the zeros among the census members for N <= 20: d1243, d1187, d1315 at -1; d1254, d1279 at +-i; d1315 at e(+-1/6); no others', sorted(zeros) == sorted(want))
mn = min(abs(const171(h, N, a, b, C[i]['d'], C[i]['e'], -1)) for (a, b), ids in cl171.items() for i in ids for N in range(2, 21, 2) for h in range(1, N) if math.gcd(h, N) == 1)
report(f'   M50 (c): the 66 constants of Theorem 171 at all primitive roots of even order N <= 20 have modulus >= {mn:.4f} (= |Lambda_4(-1)|)', abs(mn - abs(L0[2])) < 1e-9)
# ---------------- 6. Corollary 39
pos34 = [i for i in F if C[i]['s1'] == 1 and C[i]['s2'] == 1]
from itertools import chain
def kodd(c):                                   # kappa_term at q = 1 > 0?  for positive terms: Theorem 168
    a, b, cc = c['a'], c['b'], c['c']; e1 = 1 if c['f1'] == '1/(-q)' else -1; e2 = 1 if c['f2'] == '1/(-q)' else -1
    G = np.linspace(0, 4, 401); UU, VV = np.meshgrid(G, G, indexing='ij')
    return (-(a*UU*UU + 2*b*UU*VV + cc*VV*VV)/2 - e1*B(UU) - e2*B(VV)).max() > 1e-6
n34 = sum(1 for i in pos34 if kodd(C[i]))
ev = sum(map(len, cl170.values())) + sum(map(len, cl171.values()))
zero_m1 = {i for (i, h, N) in zeros if N == 2}
R = json.load(open('../../census2/results/report2.json')); klass = {x['id']: k for k, v in R.items() for x in v}
nei169 = sum(1 for k, v in cl169.items() for i in v if k[2] in (2, 3) and klass[i] == 'neither')
nei212 = sum(1 for k, v in cl170.items() for i in v if k[1] == 1 and klass[i] == 'neither')
nei_c2 = sum(1 for k, v in cl169.items() for i in v if k[2] == 2 and klass[i] == 'neither')
print(f'    positive terms with kappa_term(1) > 0: {n34}; even-order functions: {ev}, zeros at -1: {sorted(zero_m1)}; "neither" in Theorem 169 with c = 2, 3: {nei169} ({nei_c2} with c = 2); in (2, 1, 2): {nei212}')
report('6. Corollary 39: 34 + 194 = 228 at q = 1; 96 - 3 = 93 at q = -1; the 181 "neither" functions with a non-rational exponent: 166 (c = 2, 3, Theorem 169) + 15 ((2, 1, 2), Theorem 170)',
       n34 == 34 and ev == 96 and len(zero_m1) == 3 and nei169 == 166 and nei_c2 == 66 and nei212 == 15)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
