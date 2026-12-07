"""Independent check of addendum v176, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from boundary.py.
  1. Lemma P170: (b) |P(s)| against C e^{(B(u+) + theta^2/4)/t} on a grid (complex128 products); the integral
     int_0^inf phi_theta(e^{-y}) dy = theta^2/4 (mpmath quadrature); (c) log P(s) - s log 2 = O(t); (d) the integral = 1/(1 + r).
  2. Theorem 175: the four samples of the table: I_n as an alternating sum in mpmath (60 digits) and L_n by the trapezoidal rule
     (step 0.02) with P(s) from its product in complex128; |I_n - L_n| against max(bound, quadrature accuracy); I_n and
     1/(1 + 2e^{-bnt}) to the printed digits; theta0 (a/2 + 1/4) = pi/2 and the gain pi^2/(2a+1).
  3. Theorem 176: the 194 census functions (-, +; (-q)_m, (-q)_n): f/psi^{(c,e)} at t = 0.02, 0.01, 0.005 from the double sums in
     ball arithmetic (python-flint arb; the inner sums are alternating with terms up to e^{M/t}), two Richardson steps, against
     1/(1 + 2 y_c^b); the hypothesis Q* < pi^2/(2a+1) for the 19 forms (largest left side, smallest margin); the table of constants.
  4. Theorem 177: the 194 functions (-, +; (-q)_m, 1/(-q)_n): f(e^{-t}) at the same t, extrapolated to 2/3; the five rows of
     the table; (f - 2/3)/t at t = 0.005; the hypothesis Q** < pi^2/(2a+1).
  5. Corollary 41: the counts 300 + 228 + 194 + 194 = 916 and 181 + 166 + 14 = 361 of the class "neither".
"""
import math, cmath, json, collections, time
import numpy as np
from mpmath import mp, mpf, mpc, quad, polylog, exp as mexp, log as mlog, cosh as mcosh, inf, pi as mpi
from flint import arb, arb_poly, ctx
from scipy.special import spence
from scipy.optimize import brentq
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
Li2 = lambda x: spence(1 - x)
B = lambda u: float(Li2(-math.exp(-u))) + math.pi**2/12
def logP(s, t, J=None):                         # log P(s) = sum_j log(1 + q^j) - log(1 + q^{j+s}), s complex array
    J = J or int(50/t)
    j = np.arange(1, J + 1)[:, None]; s = np.atleast_1d(s)[None, :]
    return (np.log1p(np.exp(-t*j)) - np.log(1 + np.exp(-t*(j + s)))).sum(axis=0)
# ---------------- 1. Lemma P170
mp.dps = 30
ok = True
for th in (0.3, 1.0, 2.0, 2.5):
    val = quad(lambda y: mlog(1 + mexp(-y)) - mlog(abs(1 + mexp(-y)*mexp(-1j*th))), [0, 1, 10, inf])
    ok &= abs(val - th**2/4) < 1e-15                   # quadrature accuracy (8e-19 at theta = 0.3)
    al = mpi - th
    ok &= abs(polylog(2, mexp(1j*al)).real - (mpi**2/6 - mpi*al/2 + al**2/4)) < 1e-25
worst = -1e9; t = 0.01; th1 = 2*math.pi/3
for sig in np.linspace(-0.5, 400, 60):
    taus = np.linspace(-th1/t, th1/t, 201)
    lp = logP(sig + 1j*taus, t).real
    u = max(t*sig, 0.0)
    bound = (B(u) + (t*taus)**2/4)/t
    worst = max(worst, (lp - bound).max())
okb = worst <= math.log(2) + 0.5*abs(math.log(math.cos(th1/2))) + 1e-9
dev = []
for t in (0.02, 0.01, 0.005):
    ss = np.array([0, 1, -0.5 + 2j, 3 - 3j, 2.5 + 1j])
    dev.append(np.abs(logP(ss, t) - ss*math.log(2)).max()/t)
okc = max(dev) < 3*min(dev) and max(dev) < 50
okd = True
for r in (0.1, 0.7, 1.0, 2.0, 9.0):
    I = quad(lambda tau: (mpf(r)**mpc(-0.5, tau)).real/mcosh(mpi*tau), [-inf, 0, inf])/2
    okd &= abs(I - 1/(1 + mpf(r))) < 1e-20
print(f'    (b): largest log|P(s)| - (B(u+) + theta^2/4)/t = {worst:.3f} <= log 2 + |log cos(theta1/2)|/2 = {math.log(2) + 0.5*abs(math.log(math.cos(th1/2))):.3f} (t = 0.01, theta <= 2 pi/3); (c): max |log P(s) - s log 2|/t = {[round(x, 2) for x in dev]}')
report('1. Lemma P170: (b) on a grid (sigma in [-1/2, 400], theta up to 2 pi/3); int phi_theta = theta^2/4 and Re Li2(e^{i alpha}); (c) the error is O(t); (d) for five r', ok and okb and okc and okd)
# ---------------- 2. Theorem 175
mp.dps = 60
def I_alt(a, b, d, n, t):
    q = mexp(-mpf(t)); s = mpf(0); poch = mpf(1); m = 0; big = mpf(0)
    while True:
        if m: poch *= 1 + q**m
        term = q**(mpf(a*m*m + d*m)/2 + b*n*m)*poch
        big = max(big, term); s += (-1)**m*term
        if m > 20 and term < big*mpf(10)**-45: break
        m += 1
    return s, big
def L_quad(a, b, d, n, t, h=0.02):
    th0 = math.pi/(a + 0.5); tau0 = th0/t
    tau = np.arange(-tau0, tau0 + h/2, h)
    s = -0.5 + 1j*tau
    lg = (a*s*s + d*s)/2*(-t) + (-t)*b*n*s + logP(s, t, J=int(60/t))
    w = np.ones_like(tau); w[0] = w[-1] = 0.5          # trapezoid (the integrand is e^{-99} or less at the ends)
    return (0.5*h*(w*np.exp(lg)/np.cosh(np.pi*tau)).sum()).real
def Mv(a, b, v):
    from scipy.optimize import minimize_scalar
    r = minimize_scalar(lambda u: -(-a*u*u/2 - b*v*u + B(u)), bounds=(0, 10), method='bounded', options=dict(xatol=1e-12))
    return max(0.0, -r.fun)
tab = [((2, -1, 0), 6, 0.05, 0.26688196, 0.27029090), ((1, 1, 1), 10, 0.05, 0.46041821, 0.45186276),
       ((3, 2, 1), 4, 0.05, 0.43343814, 0.42723356), ((2, -1, 0), 15, 0.02, 0.26897917, 0.27029090)]
ok = all(abs((math.pi/(a + 0.5))*(a/2 + 0.25) - math.pi/2) < 1e-14 for a in (1, 2, 3))
rows = []
for (a, b, d), n, t, In_t, geo in tab:
    In, big = I_alt(a, b, d, n, t); Ln = L_quad(a, b, d, n, t)
    bnd = math.exp((Mv(a, b, n*t) - math.pi**2/(2*a + 1))/t)/t
    diff = abs(float(In) - Ln)
    rows.append((a, b, d, n, t, float(big), float(In), diff, bnd))
    ok &= abs(float(In) - In_t) < 6e-9 and abs(1/(1 + 2*math.exp(-b*n*t)) - geo) < 6e-9 and diff <= max(5*bnd, 2e-12*max(1, float(big)))
for r_ in rows: print(f'    (a, b, d) = {r_[:3]}, n = {r_[3]}, t = {r_[4]}: largest term {r_[5]:.2g}, I_n = {r_[6]:.8f}, |I_n - L_n| = {r_[7]:.1e} (complex128 quadrature), bound {r_[8]:.1e}')
report('2. Theorem 175: the four samples: I_n (alternating sum, 60 digits) to the printed digits, 1/(1 + 2e^{-bnt}); I_n = L_n within the bound for T_n or the accuracy of a double-precision quadrature (2e-12 times the largest term)', ok)
# ---------------- 3., 4. the census
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
F = [i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)')]
fam176 = [i for i in F if (C[i]['f1'], C[i]['f2'], C[i]['s1'], C[i]['s2']) == ('(-q)', '(-q)', -1, 1)]
fam177 = [i for i in F if (C[i]['f1'], C[i]['f2'], C[i]['s1'], C[i]['s2']) == ('(-q)', '1/(-q)', -1, 1)]
forms176 = {(C[i]['a'], C[i]['b'], C[i]['c']) for i in fam176}; forms177 = {(C[i]['a'], C[i]['b'], C[i]['c']) for i in fam177}
ok = len(fam176) == 194 and len(fam177) == 194 and forms176 == forms177 and len(forms176) == 19 and max(f[0] for f in forms176) <= 3
hyp1 = {f: (math.log(2)**2*(f[0] + f[2] - 2*f[1])/(2*(f[0]*f[2] - f[1]**2)), math.pi**2/(2*f[0] + 1)) for f in forms176}
hyp2 = {f: (math.log(2)**2*f[2]/(2*(f[0]*f[2] - f[1]**2)), math.pi**2/(2*f[0] + 1)) for f in forms177}
m1 = min(hyp1.items(), key=lambda kv: kv[1][1] - kv[1][0]); m2 = min(hyp2.items(), key=lambda kv: kv[1][1] - kv[1][0])
L1 = max(v[0] for v in hyp1.values()); L2 = max(v[0] for v in hyp2.values())
print(f'    hypothesis of 176: largest left side {L1:.3f}; smallest margin {m1[1][1] - m1[1][0]:.3f} at {m1[0]} ({m1[1][0]:.3f} against {m1[1][1]:.3f}); of 177: largest {L2:.3f}, smallest margin {m2[1][1] - m2[1][0]:.3f} at {m2[0]}')
ok &= all(v[0] < v[1] for v in hyp1.values()) and all(v[0] < v[1] for v in hyp2.values())
ok &= abs(L1 - 5*math.log(2)**2/2) < 1e-12 and m1[0] == (3, -1, 1) and abs(m1[1][1] - m1[1][0] - 0.69) < 0.01 and abs(L2 - math.log(2)**2) < 1e-12 and m2[0] == (3, 2, 2) and abs(m2[1][1] - m2[1][0] - 1.17) < 0.01
report('3. the two families: 194 + 194 functions, the same 19 forms (a <= 3); both hypotheses hold for all forms (largest left sides 5 log^2 2/2 and log^2 2; smallest margins 0.69 at (3, -1, 1), 1.17 at (3, 2, 2))', ok)
def yc(c): return brentq(lambda y: y**c*(1 + y) - 1, 0, 1)
def kc(c): v = -math.log(yc(c)); return -c*v*v/2 + B(v)
def inner_polys(a, b, d, t, mmax, prec):
    """coefficients (-1)^m q^{(am^2+dm)/2} (-q)_m, m < mmax, as an arb_poly in x = q^{bn}"""
    ctx.prec = prec; q = arb(-t).exp(); co = []; poch = arb(1)
    for m in range(mmax):
        if m: poch *= 1 + q**m
        E = arb(-t)*((a*m*m + d*m)/arb(2))
        co.append((-1)**m*E.exp()*poch)
    return arb_poly(co)
def fsum(c_, t, second):
    a, b, cc, d, e = c_['a'], c_['b'], c_['c'], c_['d'], c_['e']
    if second == '(-q)': vcen = -math.log(yc(cc)); nmax = int((vcen + math.sqrt(120*t/cc) + 0.3)/t) + 10
    else: nmax = int(100/math.log(1.5)) + 20
    V = nmax*t
    Mmax = max(Mv(a, b, v) for v in np.linspace(0, V, 30))
    A1 = abs(b)*V + math.log(2) + abs(d)*t
    umax = (A1 + math.sqrt(A1*A1 + 2*a*(1 + Mmax + 2*kc(cc))))/a + 0.5
    mmax = int(umax/t) + 20
    prec = int((Mmax + 1)/t/math.log(2)) + 160
    P_ = inner_polys(a, b, d, t, mmax, prec)
    q = arb(-t).exp(); f = arb(0); psi = arb(0); poch = arb(1)
    for n in range(nmax):
        if n: poch *= 1 + q**n
        wn = (arb(-t)*((cc*n*n + e*n)/arb(2))).exp()*(poch if second == '(-q)' else 1/poch)
        In = P_((arb(-t)*(b*n)).exp())
        f += wn*In; psi += wn
    return f, psi, mmax, nmax, prec
ts = (0.02, 0.01, 0.005)
def rich(v): v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; return (4*v1[1] - v1[0])/3
t0 = time.time(); err176 = collections.defaultdict(float); okp = True
for i in fam176:
    c_ = C[i]; vals = []
    for t in ts:
        f, psi, mm, nn, pr = fsum(c_, t, '(-q)')
        okp &= f.rad() < 1e-12*abs(f.mid()) if hasattr(f, 'rad') else True
        vals.append(float((f/psi).mid()))
    Lc = 1/(1 + 2*yc(c_['c'])**c_['b'])
    err176[(c_['c'], c_['b'])] = max(err176[(c_['c'], c_['b'])], abs(rich(vals) - Lc))   # absolute, as in the table
consts = {(cc, b): 1/(1 + 2*yc(cc)**b) for (cc, b) in err176}
tabc = {(1, -1): 0.236068, (1, 1): 0.447214, (2, -1): 0.274015, (2, 1): 0.398445, (2, 2): 0.467359, (3, -1): 0.290572, (3, 1): 0.379025, (3, 2): 0.426970}
PHI = (1 + 5**0.5)/2
okc = set(consts) == set(tabc) and all(abs(consts[k] - tabc[k]) < 1e-6 for k in tabc) and abs(consts[(1, -1)] - PHI**-3) < 1e-14 and abs(consts[(1, 1)] - 5**-0.5) < 1e-14
print(f'    Theorem 176, largest (absolute) error by (c, b): { {k: f"{v:.0e}" for k, v in sorted(err176.items())} } [{time.time() - t0:.0f} s]')
tabe = {(1, -1): 2e-6, (1, 1): 2e-6, (2, -1): 3e-5, (2, 1): 3e-5, (2, 2): 6e-5, (3, -1): 8e-5, (3, 1): 8e-5, (3, 2): 2e-4}
report('4. Theorem 176: f/psi^{(c,e)} -> 1/(1 + 2 y_c^b) for all 194 functions (two Richardson steps), the error of each row within 1.5 times that of the table (largest 2e-4); the constants of the table (1/phi^3, 1/sqrt 5 exactly); balls tight', all(err176[k] <= 1.5*tabe[k] for k in tabe) and okc and okp)
t0 = time.time(); worst = 0; slope = []; five = {}
for i in fam177:
    c_ = C[i]; vals = [float(fsum(c_, t, '1/(-q)')[0].mid()) for t in ts]
    worst = max(worst, abs(rich(vals) - 2/3)); slope.append((vals[2] - 2/3)/0.005)
    if i in (67, 900, 1475, 2979, 4217): five[i] = (vals, rich(vals))
tab5 = {67: (0.640428, 0.652474, 0.659252), 900: (0.644211, 0.655139, 0.660824), 1475: (0.650047, 0.657775, 0.662049),
        2979: (0.628791, 0.646608, 0.656305), 4217: (0.635245, 0.649495, 0.657613)}
ok5 = all(abs(five[i][0][k] - tab5[i][k]) < 1.5e-6 for i in tab5 for k in range(3))
dev005 = max(abs(s)*0.005 for s in slope)
print(f'    Theorem 177: extrapolated within {worst:.1e} of 2/3; |f - 2/3| at t = 0.005 at most {dev005:.3f}; (f - 2/3)/t in [{min(slope):.2f}, {max(slope):.2f}] [{time.time() - t0:.0f} s]')
for i, (v, e_) in five.items(): print(f'      d{i}: {[round(x, 6) for x in v]} -> {e_:.6f}')
report('5. Theorem 177: all 194 extrapolate to 2/3 within 9e-4; the five rows of the table to the printed digits; |f - 2/3| <= 0.022 at t = 0.005; (f - 2/3)/t between -4.5 and 0.8',
       worst < 9e-4 and ok5 and dev005 <= 0.0225 and -4.55 <= min(slope) and max(slope) <= 0.85)
# ---------------- 5. Corollary 41: counts
R = json.load(open('../../census2/results/report2.json')); klass = {x['id']: k for k, v in R.items() for x in v}
two_inv = [i for i in F if (C[i]['f1'], C[i]['f2']) == ('1/(-q)', '1/(-q)')]
neither = [i for i in F if klass[i] == 'neither']
n176 = sum(1 for i in fam176 if klass[i] == 'neither'); n176c = sum(1 for i in fam176 if klass[i] == 'neither' and C[i]['c'] in (2, 3))
print(f'    two factors 1/(-q): {len(two_inv)}; neither: {len(neither)}; of them in Theorem 176: {n176} (c = 2, 3: {n176c}), in Theorem 177: {sum(1 for i in fam177 if klass[i] == "neither")}')
report('6. Corollary 41: 300 + 228 + 194 + 194 = 916; the 166 functions of Theorem 176 with c = 2, 3 are the ones of the class "neither" in that family; 361 = 181 + 166 + 14',
       len(two_inv) == 300 and len(F) == 916 and n176 == 166 and n176c == 166 and len(neither) == 361)
# the measured exponents at q = 1 (stage A) for the family of Theorem 176
meas = {}
for l in open('../../census2/results/stageA.jsonl'):
    try: r_ = json.loads(l)
    except json.JSONDecodeError: continue
    meas[int(r_['name'][1:])] = r_['kappa']
dk = max(abs(meas[i] - kc(C[i]['c'])/(4*math.pi**2)) for i in fam176)
report(f'7. the census exponents at q = 1 of the 194 functions of Theorem 176 equal k_c(v_c)/(4 pi^2) within {dk:.0e} (the addendum: 8e-10)', dk < 1e-9)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
