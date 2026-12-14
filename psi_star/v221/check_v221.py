"""Independent check of docs/addendum-v221.md (Claude Opus). Own code (mpmath, numpy, python-flint); nothing from the
scripts of v221. The coefficients d^+-_j of the sixth roots come from my recipe (R_N') of psi_star/v216/check_v216.py,
the beta_j from my ball recipe of psi_star/v214/check_v214.py (both executed from their source).
Parts: A Lemmas P277 and P274 at more roots; B Lemma P278 (grids with the derivative bounds); C Lemma P279 numerically;
D Lemma P280; E Theorem 234, Observation M87 against exact p(n), and R_Sigma by quadrature; F the exponents; G M88.
"""
import sys, time, math, io, contextlib, os, re
import numpy as np
import mpmath as mp
from flint import acb, arb, acb_poly, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
V = float(mp.clsin(2, mp.pi/3))
# ---------------------------------------------------------------- A
print('Part A. Lemmas P277, P274')
mp.mp.dps = 25
worst = 0
for hk in ((0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (1, 4), (2, 5), (1, 6)):
    h, k = hk; zeta = mp.expj(mp.pi*h/k); nu = k; ep = (-1)**nu
    for t in (mp.mpf('0.004'), mp.mpf('0.001')):
        for sg in (0, 3, -12, 70):
            tau = t*(1 + 1j*sg); q = zeta*mp.exp(-tau)
            for Mt in (0.05, 0.3, 1, 3):
                M = int(Mt/t)
                L = -mp.fsum(mp.log(abs(1 + q**(2*kk))) for kk in range(1, M + 1))
                main = mp.re((mp.polylog(2, ep) - mp.polylog(2, ep*mp.exp(-2*nu*M*tau)))/(2*nu*nu*tau))
                worst = max(worst, abs(L - main)/mp.log(2/t))
report(f'P277: |difference| <= {mp.nstr(worst, 3)} log(2/t) at the eight roots of the text, sigma up to 70', worst < 1)
worst = 0
for h, k in ((1, 6), (1, 7), (2, 7), (1, 8), (1, 9), (1, 1), (1, 3)):
    zeta = mp.expj(mp.pi*h/k); nu = k; eps = (-1)**(h + k)
    for t in (mp.mpf('0.004'), mp.mpf('0.001')):
        for sg in (0, 3, -12, 70):
            tau = t*(1 + 1j*sg); q = zeta*mp.exp(-tau)
            for Mt in (0.05, 0.3, 1, 3):
                M = int(Mt/t)
                L = -mp.fsum(mp.log(abs(1 + q**(2*kk + 1))) for kk in range(M))
                main = mp.re((mp.polylog(2, eps) - mp.polylog(2, eps*mp.exp(-2*nu*M*tau)))/(2*nu*nu*tau))
                worst = max(worst, abs(L - main)/mp.log(2/t))
report(f'P274 (a) of v220 at h/k = 1/6, 1/7, 2/7, 1/8, 1/9, 1, 1/3, sigma up to 70: <= {mp.nstr(worst, 3)} log(2/t)', worst < 2)
# ---------------------------------------------------------------- B
print('Part B. Lemma P278')
def Egrid(sign, sgs, Ymax=2.62, dx=2e-5):
    x = np.arange(dx, Ymax + dx/2, dx); xx = np.concatenate([[0], x]); out = []
    for s in sgs:
        t1 = complex(1, s)
        if sign > 0:
            g = np.log(np.abs(1 + np.exp(-x*t1)))
            I = np.concatenate([[0], np.cumsum((np.concatenate([[math.log(2)], g[:-1]]) + g)/2*dx)])
        else:
            reg = np.log(np.abs((1 - np.exp(-x*t1))/(x*t1)))
            Ireg = np.concatenate([[0], np.cumsum((np.concatenate([[0.0], reg[:-1]]) + reg)/2*dx)])
            I = Ireg + np.where(xx > 0, xx*np.log(np.maximum(xx, 1e-300)*abs(t1)) - xx, 0)
        out.append(-xx*xx/8 - I/2)
    return xx, np.array(out)
def var(xx):
    dEdY = xx/4 + 0.5*np.maximum(math.log(2), -np.log(1 - np.exp(-np.maximum(xx, 1e-12))))
    return 0.01*xx + 0.0075*xx*dEdY
res = {}
for name, sign, lo, hi, bound in (('E+', 1, 0, 70, 0.02), ('E- (sigma >= 20)', -1, 20, 70, 0.0275), ('E- (sigma >= sqrt15)', -1, math.sqrt(15), 70, 0.135)):
    sgs = np.arange(lo, hi + 1e-9, 0.02)
    best = (-9, 0, 0); bestm = -9
    for chunk in np.array_split(sgs, 20):
        xx, E = Egrid(sign, chunk)
        i, j = np.unravel_index(np.argmax(E), E.shape)
        if E[i, j] > best[0]: best = (E[i, j], chunk[i], xx[j])
        bestm = max(bestm, float(np.max(E + var(xx)[None, :])))
    res[name] = (best, bestm, bound)
    print(f'    {name}: largest value {best[0]:.5f} at sigma = {best[1]:.2f}, Y = {best[2]:.4f}; with the cell variation {bestm:.4f} (bound {bound})')
ok = all(r[1] <= r[2] for r in res.values())
ok &= abs(res['E- (sigma >= 20)'][0][0] - 0.0253) < 2e-4 and abs(res['E- (sigma >= sqrt15)'][0][0] - 0.1270) < 2e-3
report('P278 (a), (b), (c): the three bounds hold with the cell variation; the largest values of E- as in the text (0.0253, 0.1270); for E+ my largest value is 0.0136 at sigma = 18.2 (text: 0.0133 at 16.04)', ok)
report('P278: Y <= 0.003 gives at most 0.0103; max E- ~ V sigma/(2(1+sigma^2)): %.5f at 20; V sigma/(2(1+sigma^2)) = V/36 at sigma = %.2f'
       % (V*20/(2*401), (lambda: [s for s in np.arange(10, 30, 0.001) if V*s/(2*(1 + s*s)) <= V/36][0])()),
       0.5*0.003*(1 + math.log(1/0.003) + 0.003) <= 0.0103 and abs(V*20/(2*401) - 0.02531) < 1e-5 and abs([s for s in np.arange(10, 30, 0.001) if V*s/(2*(1 + s*s)) <= V/36][0] - 17.94) < 0.01)
# ---------------------------------------------------------------- C
print('Part C. Lemma P279')
def Pval(q, tol=mp.mpf(10)**-30):
    s = 0; m = 1; den = mp.mpc(1)
    while True:
        den *= (1 + q**(4*m - 3))*(1 + q**(4*m - 1))
        term = (-1)**(m - 1)*q**(2*m*m)/den; s += term
        if m > 3 and abs(term) < tol*max(1, abs(s)) and abs(q)**(2*m*m) < tol: return s
        m += 1
def v1val(q, tol=mp.mpf(10)**-30):
    s = 0; m = 0; term = mp.mpc(1)
    while True:
        s += term
        if m > 3 and abs(term) < tol*max(1, abs(s)): return s
        m += 1; term = term*q**m/(1 + q**(2*m))
mp.mp.dps = 40
t = mp.mpf('0.002'); L = lambda v: float(t*mp.log(abs(v)))
r1 = [L(Pval(-mp.exp(-t*(1 + 1j*s)))) for s in (20, 30, 50, 70)]
zeta = mp.expj(mp.pi/3)
r2 = [L(Pval(zeta*mp.exp(-t*(1 + 1j*s)))) for s in (-1, 1, 3.873, 8, 20)]
r3 = max(L(Pval(mp.exp(-t*(1 + 1j*s)))) for s in (0, 5, -20, 70))
r4 = max(L(Pval(mp.expj(mp.pi/5)*mp.exp(-t*(1 + 1j*s)))) for s in (-3, -1, 0, 1, 3))
r5 = max(L(Pval(mp.expj(mp.pi/7)*mp.exp(-t*(1 + 1j*s)))) for s in (-3, -1, 0, 1, 3))
r6 = max(L(v1val(mp.exp(-t*(1 + 1j*s)))) for s in (0, 3, 20, 70))
r7 = max(L(v1val(mp.expj(4*mp.pi/3)*mp.exp(-t*(1 + 1j*s)))) for s in (0, 3, -20, 70))
ok = all(abs(a - b) < 5e-4 for a, b in zip(r1, (0.0277, 0.0189, 0.0116, 0.0087))) and all(abs(a - b) < 5e-4 for a, b in zip(r2, (0.0325, 0.0212, 0.0078, 0.0011, -0.0004)))
ok &= r3 <= 0.0018 and r4 <= math.pi**2/20/25 and r5 <= math.pi**2/20/49 and r6 <= 0.0074 and r7 <= 0.0018     # near e^(i pi/5), e^(i pi/7): the bounds (pi^2/20)/k^2 of the proof (my samples include sigma = +-3; the text quotes 0.0140, 0.0078)
report('P279: t log|P| at -1 (sigma = 20 .. 70): ' + ', '.join(f'{v:.4f}' for v in r1) + '; at e^(i pi/3): ' + ', '.join(f'{v:.4f}' for v in r2) +
       f'; near 1 <= {r3:.4f}; near e^(i pi/5) <= {r4:.4f}, e^(i pi/7) <= {r5:.4f}; t log|v1| near 1 <= {r6:.4f}, near e^(4 pi i/3) <= {r7:.4f}', ok)
# scan in double precision (numpy), t = 0.004
t = 0.004; th = np.arange(0, math.pi - 20*t + 1e-12, 0.0005)
th = th[np.abs(th - math.pi/3) >= math.sqrt(15)*t]
q = np.exp(-t + 1j*th); s = np.zeros_like(q); den = np.ones_like(q); m = 1
while 2*m*m*t < 80:
    den = den*(1 + q**(4*m - 3))*(1 + q**(4*m - 1)); s = s + (-1)**(m - 1)*q**(2*m*m)/den; m += 1
vals = t*np.log(np.abs(s)); i = int(np.argmax(vals))
report(f'P279 (b): scan of the arc outside the sectors at t = 0.004: max t log|P| = {vals[i]:.4f} at theta = {th[i]:.4f} (pi - 20t = {math.pi - 20*t:.4f}; text 0.0288)', abs(vals[i] - 0.0288) < 5e-4 and abs(th[i] - (math.pi - 20*t)) < 1e-3)
# ---------------------------------------------------------------- D
print('Part D. Lemma P280')
mp.mp.dps = 30
ok = True
a_ = [1, mp.expj(4*mp.pi/3), mp.expj(4*mp.pi/3)]
ok &= all(abs((-1)**k*zeta**(k*k) - a_[k % 3]) < 1e-25 for k in range(-30, 30))
ah0 = sum(a_)/3; ok &= abs(ah0 + 1j/mp.sqrt(3)) < 1e-25
for tau in (mp.mpc('0.05', '0.1'), mp.mpc('0.02', '-0.07')):
    lhs = mp.jtheta(4, 0, zeta*mp.exp(-tau))
    rhs = mp.sqrt(mp.pi/tau)*mp.nsum(lambda j: sum(a_[r]*mp.expj(2*mp.pi*j*r/3) for r in range(3))/3*mp.exp(-mp.pi**2*j*j/(9*tau)), [-mp.inf, mp.inf])
    ok &= abs(lhs - rhs) < 1e-20*abs(lhs)
ok &= abs(sum((-1)**k*mp.expj(2*mp.pi/3)**(k*k) for k in range(6))) < 1e-25
report('P280: (-1)^k zeta^(k^2) depends on k mod 3; a-hat_0 = -i/sqrt3; the transformation at two tau; the mean value at the third roots is 0', ok)
# ---------------------------------------------------------------- E
print('Part E. Theorem 234, Observation M87')
src = open('../v216/check_v216.py').read()
seg = src[src.index("def ppolys(Nn):"):src.index("# N' = 1 and 2 against the references")]
ns = {'mp': mp, 'acb': acb, 'arb': arb, 'acb_poly': acb_poly, 'ctx': ctx, 'math': math}
mp.mp.dps = 120; ctx.prec = 400
exec(seg, ns)
recipeN, m2a, a2m = ns['recipeN'], ns['m2a'], ns['a2m']
w = mp.expj(2*mp.pi/3); ap = [(2 + w**2)/3, (1 + 2*w)/3, (2 + w**2)/3]
JD = 10
dp = [acb(0)]*(JD + 1); dm = [acb(0)]*(JD + 1)
for k in range(3):
    c = -1j*w**k
    cc, Ec, fc, linc, _ = recipeN(3, m2a(w), m2a(c*mp.expj(-mp.pi/18)), m2a(-mp.pi/18), JD)
    for j in range(JD + 1): dp[j] += m2a((1 - 1j)/2*ap[k])*fc*cc[j]
    c2 = -1j*w**(-k)
    cc2, Ec2, fc2, linc2, _ = recipeN(3, m2a(w**2), m2a(c2*mp.expj(-mp.pi/18)), m2a(-mp.pi/18), JD)
    for j in range(JD + 1): dm[j] += m2a((1 + 1j)/2*ap[k])*(fc2*cc2[j]).conjugate()
dp = [a2m(x) for x in dp]; dm = [a2m(x) for x in dm]
e4 = mp.expj(mp.pi/4)
rp = [dp[j]/(e4*(-1j)**(j - 1)) for j in range(1, JD + 1)]; rm = [dm[j]/(e4*(-1j)**j) for j in range(JD + 1)]
ok = all(abs(mp.im(x)) < 1e-60 for x in rp + rm)
ok &= abs(mp.re(rm[1]) - mp.mpf('0.109758466521')) < 1e-11 and abs(mp.re(rm[2]) + mp.mpf('0.720031173678')) < 1e-11 and abs(mp.re(rm[3]) - mp.mpf('8.24889797483')) < 1e-10
ok &= abs(mp.re(rp[1]) - mp.mpf('11.5731812761')) < 1e-9 and abs(mp.re(rp[2]) - mp.mpf('203.852931583')) < 1e-8
qm = [abs(dm[j]/dm[j - 1])/j for j in (4, 6, 8, 10)]; qp_ = [abs(dp[j]/dp[j - 1])/j for j in (4, 6, 8, 10)]
ok &= all(abs(a - b) < 0.01 for a, b in zip(qm, (5.17, 6.22, 6.82, 7.20))) and all(abs(a - b) < 0.01 for a, b in zip(qp_, (6.63, 7.39, 7.76, 7.98)))
report('M87 (a): d+_j = e^(i pi/4)(-i)^(j-1) r+_j, d-_j = e^(i pi/4)(-i)^j r-_j with real r; r-_1..3, r+_2, r+_3 and the quotients as in the text', ok,
       'quotients d-: ' + ', '.join(mp.nstr(x, 3) for x in qm))
# beta_j and exact p(n)
src214 = open('../v214/check_v214.py').read(); cut = src214.index("t = time.time(); al = recipe_ball")
ns2 = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir('../v214')
with contextlib.redirect_stdout(io.StringIO()): exec(src214[:cut], ns2)
os.chdir(cwd); ctx.prec = 400
be = ns2['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 45)
mp.mp.dps = 90
bj = [mp.mpc(mp.mpf(x.real.mid().str(100, radius=False)), mp.mpf(x.imag.mid().str(100, radius=False))) for x in be]
V_ = mp.clsin(2, mp.pi/3); A1 = 1j*V_/2; zeta = mp.expj(mp.pi/3)
N = 6402
Pc = [0]*(N + 1); m = 1
while 2*m*m <= N:
    s = [0]*(N + 1); s[2*m*m] = (-1)**(m - 1)
    for kk in range(2*m):
        e = 2*kk + 1
        for i in range(e, N + 1): s[i] -= s[i - e]
    Pc = [a + b for a, b in zip(Pc, s)]; m += 1
def B12(j, A, n): return (A/n)**(mp.mpf(2*j + 1)/4)*mp.besseli(-j - mp.mpf(1)/2, 2*mp.sqrt(A*n))
def CJ(n, J): return (-1)**n*mp.sqrt(mp.pi)*mp.re((1 + 1j)*(2/mp.sqrt(3))**0.5*mp.fsum(bj[j]*B12(j, A1, n) for j in range(J)))
def C6(n, J):
    B = -1j*V_/18
    return 2*mp.sqrt(mp.pi/3)*mp.re(-1j*zeta**(-n)*mp.fsum(dm[j]*B12(j, B, n) + dp[j]*B12(j, -B, n) for j in range(J)))
def S6(n):
    x = mp.sqrt(V_*n)/3
    return 3**(-mp.mpf(7)/12)/mp.sqrt(n)*mp.exp(x)*mp.cos(x + mp.pi*n/3 + mp.pi/4)
tab = {400: (0.336299, 0.337341, -0.021), 401: (0.477783, 0.518358, -0.813), 1600: (0.470265, 0.476031, -0.231), 6400: (0.478674, 0.480317, -0.131), 6401: (0.049695, 0.051594, -0.152)}
ok = True
for n, (a1, a2, a3) in tab.items():
    J = math.isqrt(n)//2; x = mp.sqrt(V_*n)/3
    r = -2*Pc[n] - CJ(n, J)
    v1 = r*mp.sqrt(n)*mp.exp(-x); v2 = S6(n)*mp.sqrt(n)*mp.exp(-x); v3 = (r - S6(n))*n*mp.exp(-x)
    v6 = [(r - C6(n, J6))*mp.exp(-3*x/5) for J6 in (1, 2, 4, 10)]
    print(f'    n = {n}: {mp.nstr(v1, 6)}, {mp.nstr(v2, 6)}, {mp.nstr(v3, 3)}; after C6_J6, J6 = 1, 2, 4, 10: ' + ', '.join(mp.nstr(v, 3) for v in v6))
    ok &= abs(v1 - a1) < 2e-6 and abs(v2 - a2) < 2e-6 and abs(v3 - a3) < 2e-3 and abs(v6[2]) < 0.05 and abs(v6[3] - v6[2]) < 2e-3
    ok &= abs(C6(n, 1) - S6(n)) < 1e-6*mp.exp(x)/mp.sqrt(n)
report('Thm 234, M87 (b): the table at n = 400, 401, 1600, 6400, 6401; C6_1 = S6; after C6_J6 the rest is below 0.05 e^(3x/5) and stable for J6 >= 4', ok)
# (c): R_Sigma by quadrature in double precision at n = 6400, Sigma = 40
n = 6400; t = float(mp.sqrt(V_)/(6*mp.sqrt(n))); Sg = 40
h = 1e-5
th = np.arange(0, math.pi - Sg*t, h); th = np.concatenate([th, [math.pi - Sg*t]])
q = np.exp(-t + 1j*th); s = np.zeros_like(q); den = np.ones_like(q); m = 1
while 2*m*m*t < 80:
    den = den*(1 + q**(4*m - 3))*(1 + q**(4*m - 1)); s = s + (-1)**(m - 1)*q**(2*m*m)/den; m += 1
f = -2*s*np.exp(n*t - 1j*n*th)
wts = np.full(len(th), h); wts[0] = h/2; wts[-2] = (th[-1] - th[-2] + h)/2; wts[-1] = (th[-1] - th[-2])/2
I = np.sum(f*wts)
R = 2*I.real/(2*math.pi)          # the arc from -(pi - Sigma t) to 0 is the conjugate
unit = float(mp.exp(mp.sqrt(V_*n)/3)/mp.sqrt(n))
Rr = R/unit
diffs = [(R - float(C6(n, J)))/unit for J in (1, 2, 3, 6)]
report(f'M87 (c): n = 6400, Sigma = 40: R = {Rr:.6f} (text 0.478676), R - C6_J for J = 1, 2, 3, 6: ' + ', '.join(f'{d:.1e}' for d in diffs),
       abs(Rr - 0.478676) < 2e-5 and abs(diffs[0] + 1.6e-3) < 2e-4 and abs(diffs[3]) < 2e-5)
# ---------------------------------------------------------------- F
print('Part F. the exponents')
chk = [abs(V/36 + 0.0275 - 0.055693) < 1e-6, abs((V/36 + 0.0275)/(V/18) - 0.988) < 1e-3, abs(V/36 + 0.02 - 0.0482) < 1e-4, abs(V/36 + V/72 - 0.0423) < 1e-4,
       abs(V/36 + V/(18*math.sqrt(15)) - 0.0428) < 1e-4, V/18 - math.pi**2/144 < 0, abs(math.pi**2/(6*100) - 0.01645) < 1e-5, math.pi**2/(6*math.sqrt(1 + 70**2)) <= 0.0235,
       abs(0.135/9 - 0.015) < 1e-12, abs(math.pi**2/20/25 - 0.01974) < 1e-5, 0.02/9 < 0.0023, 0.0023 < V/72, abs(V/18 - 0.056386) < 1e-6, abs(V/36 - 0.028193) < 1e-6]
report('Thm 234: 0.055693 = 0.988 V/18, 0.0482, 0.0423, 0.0428, V/18 - pi^2/144 < 0, 0.01645, 0.0235, 0.015, 0.01974, 0.0023', all(chk), f'{chk.count(False)} false')
# ---------------------------------------------------------------- G
print('Part G. Observation M88')
sg = np.linspace(0.01, 30, 300001); mm = np.sqrt(1 + sg**2); G = V*(sg/(2*mm) - mm/36)
i = int(np.argmax(G)); zero = sg[np.where((G[:-1] > 0) & (G[1:] <= 0))[0][-1]]
ctx.prec = 80
Va = arb(mp.nstr(V_, 28), '1e-26')
def f_arb(u): return acb(0, 1)*Va/2 + u*u/2 - ((acb(0, 1)*u).exp()*acb(0, 1)).polylog(2)/2
def bmin(left, d_=2e-4):
    corners = [(left, -1.1), (0.55, -1.1), (0.55, 1.0), (left, 1.0)]; mn = 9
    for (xa, ya), (xb, yb) in zip(corners, corners[1:] + corners[:1]):
        mstep = int(math.ceil(math.hypot(xb - xa, yb - ya)/d_))
        for k in range(mstep): mn = min(mn, float(abs(f_arb(acb(xa + (xb - xa)*k/mstep, ya + (yb - ya)*k/mstep))).mid()))
    return mn
b44, b45 = bmin(-1.44), bmin(-1.45)
report(f'M88: max V(sigma/(2m) - m/36) = {G[i]:.4f} at sigma = {sg[i]:.2f}, zero at {zero:.2f}; min |f| on the boundary with the left side at -1.44, -1.45: {b44:.4f}, {b45:.4f}; pi (pi/2 - 1.45) = {math.pi*(math.pi/2 - 1.45):.4f}',
       abs(G[i] - 0.3953) < 1e-4 and abs(sg[i] - 2.49) < 0.01 and abs(zero - 17.94) < 0.01 and abs(b44 - 0.4029) < 1e-4 and abs(b45 - 0.4111) < 1e-4 and abs(math.pi*(math.pi/2 - 1.45) - 0.3795) < 1e-4)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
