# Independent check of addendum v285 (Claude Opus 5.5, 27 Dec 2026). Own code, nothing imported from verify_mirror_oddeven.py.
# The alpha_j, beta_j come from my own recipe_ball (psi_star/v214/check_v214.py), as in my checks of v230 and v232.
import os, sys, io, contextlib, time, math
import mpmath as mp
from flint import arb, acb, ctx
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
mp.mp.dps = 30
pi = mp.pi; V = mp.clsin(2, pi/3); A0 = pi**2/20; phi = (1 + mp.sqrt(5))/2; L = mp.log(phi)
def Phi(u): return -u*u/2 + mp.polylog(2, -mp.exp(1j*u))/2
# ---- Lemma P401 (1): the real-axis maximum of (Re Phi + s Im Phi)/(1 + s^2) = max over u of (|Phi| + Re Phi)/2
mx = -9; at = None
for i in range(1, 4001):
    u = mp.mpf(i)/4000*12
    P = Phi(u); val = (abs(P) + mp.re(P))/2          # sup_s (A + sB)/(1 + s^2) = (|P| + Re P)/2 for P = A + iB
    if val > mx: mx, at = val, u
bnd = V**2/(16*(pi**2/24 + 3*V**2/(8*mp.log(2)**2)))
okre = all(abs(mp.re(Phi(mp.mpf(u))) - (-pi**2/24 - 3*mp.mpf(u)**2/8)) < 1e-25 for u in (0.3, 1.7, 3.0))
rep('Lemma P401 (1): sup over u, s of (Re Phi_{-1} + s Im Phi_{-1})/(1 + s^2) (computed exactly in s) is %.6f at u = %.3f, below the bound %.6f < 0.053 < pi^2/180; Re Phi = -pi^2/24 - 3u^2/8 on |u| <= pi' % (mx, at, bnd),
    mx < bnd < 0.053 < float(pi**2/180) and okre)
# (2) saddle and the three pieces of the U-contour, |sigma| <= 1
us = -1j*L
ok = abs(Phi(us) + A0) < 1e-25 and abs(-us - 0.5j*mp.log(1 + mp.exp(1j*us))) < 1e-25
h = mp.mpf('1e-8'); d2 = (Phi(us + h) - 2*Phi(us) + Phi(us - h))/h**2
ok &= abs(d2 + mp.sqrt(5)/(2*phi)) < 1e-6
worst = {'bottom': -9, 'vert': -9, 'tail': -9}
for sg in [-1 + k/10 for k in range(21)]:
    for i in range(-100, 101):
        v = pi/2*i/100; P = Phi(v - 1j*L)
        worst['bottom'] = max(worst['bottom'], float(mp.re(P) + sg*mp.im(P) + A0 + v*v/5))
    for i in range(0, 101):
        y = L*i/100
        for sgn in (1, -1):
            P = Phi(sgn*pi/2 - 1j*y); worst['vert'] = max(worst['vert'], float(mp.re(P) + sg*mp.im(P) + A0 + mp.mpf(1)/4))
    for i in range(0, 200):
        v = pi/2 + i*mp.mpf('0.05')
        for sgn in (1, -1):
            P = Phi(sgn*v); bound = -A0 - (mp.mpf(1)/4 if v <= pi else v*v/4)
            worst['tail'] = max(worst['tail'], float(mp.re(P) + sg*mp.im(P) - bound))
rep('Lemma P401 (2): Phi(-iL) = -pi^2/20, Phi\' = 0, Phi\'\' = -sqrt5/(2 phi); bottom <= -A0 - v^2/5, vertical and tails <= -A0 - 1/4 (resp. -v^2/4), |sigma| <= 1 (grid; max excess %s)' % {k: round(v_, 4) for k, v_ in worst.items()},
    ok and all(v_ <= 1e-12 for v_ in worst.values()))
# ---- Lemma P402 (1): the shifted Euler-Maclaurin expansion of -log(-e^{-tau/2 + iu}; Q)
def Lineg(r, z):           # Li_{1-r}(z), r >= 0
    if r == 0: return -mp.log(1 - z)
    f = lambda x: x/(1 - x)
    return mp.diff(lambda lx: f(mp.exp(lx)), mp.log(z), r - 1)
ok = True; info = []
for (u, sg) in ((mp.mpc(0.3, -0.2), 0.8), (mp.mpc(-1.2, -0.45), -1.0), (mp.mpc(1.5, -0.1), 0.5)):
    errs = []
    for t in (mp.mpf('0.02'), mp.mpf('0.01')):
        tau = t*(1 + 1j*sg); Q = mp.exp(-2*tau); x = -mp.exp(-tau/2 + 1j*u)
        exact = -mp.nsum(lambda k: mp.log(1 - x*Q**int(k)), [0, mp.inf])   # sum of principal logs (the log of the product may differ by 2 pi i)
        M = 5
        approx = mp.polylog(2, -mp.exp(1j*u))/(2*tau) - sum((-1)**r*mp.bernpoly(r + 1, mp.mpf(1)/4)/mp.factorial(r + 1)*(2*tau)**r*Lineg(r, -mp.exp(1j*u)) for r in range(M))
        errs.append(abs(exact - approx))
    ok &= errs[0]/errs[1] > 20
    info.append('%.1e -> %.1e' % (errs[0], errs[1]))
rep('Lemma P402 (1): -log(-e^{-tau/2+iu}; e^{-2tau}) against Li_2/(2tau) - sum_{r<5} B_{r+1}(1/4)-terms at three u in R, |sigma| <= 1 (error O(|tau|^5))', ok, '; '.join(info))
# ---- alpha_j, beta_j from my recipe_ball
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '..', 'v214', 'check_v214.py')).read(); cut = src.index("t = time.time(); al = recipe_ball")
ns = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir(os.path.join(here, '..', 'v214'))
with contextlib.redirect_stdout(io.StringIO()): exec(src[:cut], ns)
os.chdir(cwd); ctx.prec = 700
JM = 50
al = ns['recipe_ball'](acb((arb(5).sqrt() - 1)/2), JM); be = ns['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), JM)
cv = lambda x: mp.mpc(mp.mpf(x.real.mid().str(120, radius=False)), mp.mpf(x.imag.mid().str(120, radius=False)))
alm = [cv(x) for x in al]; bem = [cv(x) for x in be]
# ---- Theorem 328 (1): G(-1; e^{-tau}) = (2/sqrt5)^{1/2} e^{-A0/tau} sum alpha_j (-tau)^j
def Gs(s, q, dps):
    mp.mp.dps = dps
    tot = mp.mpc(0); term = mp.mpc(1); m = 0
    while True:
        tot += term
        m += 1
        term = term*s*q**m/(1 - q**(2*m))
        if abs(term) < mp.mpf(10)**(-dps + 5)*max(1, abs(tot)) and m > 20: return tot
ok = True; info = []
for sg in (0, 1, -1, 0.5):
    errs = []
    for t in (mp.mpf('0.04'), mp.mpf('0.02')):
        mp.mp.dps = 40
        tau = t*(1 + 1j*sg)
        dps = 40 + int(float(2*A0/t)/2.3)
        Gv = Gs(-1, mp.exp(-tau), dps); mp.mp.dps = 40
        pred = mp.sqrt(2/mp.sqrt(5))*mp.exp(-A0/tau)*mp.fsum(alm[j]*(-tau)**j for j in range(6))
        errs.append(float(abs(Gv/pred - 1)))
    ok &= 30 < errs[0]/errs[1] < 130          # O(|tau|^6)
    info.append('sigma=%g: %.2e -> %.2e' % (sg, *errs))
rep('Theorem 328 (1): G(-1; e^{-tau}) against (2/sqrt5)^{1/2} e^{-pi^2/(20 tau)} sum_{j<6} alpha_j (-tau)^j (alpha_j from my recipe): relative error O(|tau|^6) for sigma = 0, +-1, 0.5', ok, '; '.join(info))
# with +tau instead of -tau the error is O(tau): the Galois sign matters
mp.mp.dps = 40; t = mp.mpf('0.02'); Gv = Gs(-1, mp.exp(-t), 40 + int(float(2*A0/t)/2.3)); mp.mp.dps = 40
wrong = float(abs(Gv/(mp.sqrt(2/mp.sqrt(5))*mp.exp(-A0/t)*mp.fsum(alm[j]*t**j for j in range(6))) - 1))
rep('control: with sum alpha_j (+tau)^j the error is of order |alpha_1| tau (%.2e at tau = 0.02); alpha_1 = -sqrt5/40, alpha_2 = 0.0215625 (v224)' % wrong,
    wrong > 1e-3 and abs(alm[1] + mp.sqrt(5)/40) < 1e-30 and abs(alm[2] - mp.mpf('0.0215625')) < 1e-6)
# ---- Theorem 328 (2): the wide sector
ok = True; info = []
for sg in (3, 8, 14.9):
    for t in (mp.mpf('0.02'), mp.mpf('0.01')):
        mp.mp.dps = 40; tau = t*(1 + 1j*sg)
        Gv = Gs(-1, mp.exp(-tau), 40 + int(float(A0/t)/2.3) + 60); mp.mp.dps = 40
        e = float(t*mp.log(abs(Gv)))
        ok &= e < 0.053
        info.append('sigma=%g t=%g: %.4f' % (sg, float(t), e))
rep('Theorem 328 (2): t log|G(-1; e^{-tau})| < 0.053 on the wide sector (sigma up to 14.9)', ok, '; '.join(info))
# ---- Lemma P403 (1), (2)
ap = (3*(2 + mp.sqrt(3)))**(-mp.mpf(1)/4); am = (3*(2 - mp.sqrt(3)))**(-mp.mpf(1)/4)
ok = True; info = []
for sg in (1, -1, 2):
    errs = []
    for t in (mp.mpf('0.02'), mp.mpf('0.01'), mp.mpf('0.005')):
        mp.mp.dps = 40; tau = t*(1 + 1j*sg)
        Gv = Gs(-1, 1j*mp.exp(-tau), 40 + int(float(V/(8*t))/2.3) + 20); mp.mp.dps = 40
        pred = -mp.exp(1j*V/(8*tau))*1j*ap if sg > 0 else mp.exp(-1j*V/(8*tau))*am
        errs.append(float(abs(Gv/pred - 1)))
    ok &= 1.6 < errs[1]/errs[2] < 2.6
    info.append('sigma=%g: %.4f %.4f %.4f' % (sg, *errs))
rep('Lemma P403 (1): G(-1; i e^{-tau}) = -e^{iV/(8 tau)} (i a_+)(1 + O(tau)) for sigma > 0 and +e^{-iV/(8 tau)} a_-(1 + O(tau)) for sigma < 0 (the sign of d_0^+ flipped, d_0^- not)', ok, '; '.join(info))
ok = True; info = []
for (q0, lab, bound) in ((mp.exp(2j*pi/3), 'order 3', 0.006), (mp.exp(1j*pi/3), 'order 6', float(V/36))):
    vals = []
    for t in (mp.mpf('0.02'), mp.mpf('0.01'), mp.mpf('0.005')):
        mp.mp.dps = 40
        Gv = Gs(-1, q0*mp.exp(-t), 40 + int(float(A0/(9*t))/2.3) + 30); mp.mp.dps = 40
        vals.append(float(t*mp.log(abs(Gv))))
    ok &= max(vals) < bound
    info.append('%s: %s (bound %.4f)' % (lab, ', '.join('%.4f' % v_ for v_ in vals), bound))
rep('Lemma P403 (2): t log|G(-1; q)| at q = omega e^{-t} and zeta_6 e^{-t} below 0.006 and V/36', ok, '; '.join(info))
# ---- Theorem 329, Corollary 154, Observation M116 with exact g(n)
def gser(N):
    tot = [0]*(N + 1); ser = [0]*(N + 1); ser[0] = 1; m = 0
    while True:
        for n in range(N + 1): tot[n] += ser[n]
        m += 1
        if m*(m + 1)//2 > N: return tot
        new = [0]*(N + 1)
        for n in range(m, N + 1): new[n] = -ser[n - m]
        for n in range(2*m, N + 1): new[n] += new[n - 2*m]
        ser = new
NMAX = 10000
g = gser(NMAX)
mp.mp.dps = 110
pi = mp.pi; V = mp.clsin(2, pi/3); A1 = 1j*V/2
ap = (3*(2 + mp.sqrt(3)))**(-mp.mpf(1)/4); am = (3*(2 - mp.sqrt(3)))**(-mp.mpf(1)/4)
def B(j, A, n): return (A/n)**(mp.mpf(j + 1)/2)*mp.besseli(j + 1, 2*mp.sqrt(A*n))
def Wt(n, J): return mp.re((1 - 1j)*mp.sqrt(2/mp.sqrt(3))*mp.fsum(bem[j]*B(j, A1, n) for j in range(J)))
def F4t(n): return 2*mp.re(mp.mpc(0, 1)**(-n)*(-1j*ap*B(0, 1j*V/8, n) + am*B(0, -1j*V/8, n)))
NS = [900, 901, 902, 903, 2500, 2501, 2502, 2503, 4900, 4901, 4902, 4903, 8100, 8101, 8102, 8103]
R = []; Fu = []
for n in NS:
    J = int(mp.floor(mp.sqrt(n)/2)); w = mp.sqrt(V*n)/2
    rest = g[n] - (-1)**n*Wt(n, J)
    R.append((rest - F4t(n))*n**(mp.mpf(5)/4)*mp.exp(-w)); Fu.append(rest*n**(mp.mpf(3)/4)*mp.exp(-w))
rep('Theorem 329: (g(n) - (-1)^n W~_J(n) - F~_4(n)) n^{5/4} e^{-sqrt(Vn)/2} bounded at 16 n from 900 to 8103 (max %s; at 8100..8103: %s)' % (mp.nstr(max(abs(r) for r in R), 4), ', '.join(mp.nstr(r, 3) for r in R[-4:])),
    max(abs(r) for r in R) < 10 and max(abs(r) for r in R[-4:]) <= 1.3*max(abs(r) for r in R[:4]) + 1)
rep('Corollary 154 (1): |g(n) - (-1)^n W~_J(n)| n^{3/4} e^{-w} <= 0.40042 (1 + 3/sqrt n) at the same n (largest %s)' % mp.nstr(max(abs(f) for f in Fu), 5),
    all(abs(f) <= mp.mpf('0.40042')*(1 + 3/mp.sqrt(n)) for f, n in zip(Fu, NS)))
F4wrong = lambda n: 2*mp.re(mp.mpc(0, 1)**(-n)*(1j*ap*B(0, 1j*V/8, n) + am*B(0, -1j*V/8, n)))
Rw = [abs((g[n] - (-1)**n*Wt(n, int(mp.floor(mp.sqrt(n)/2))) - F4wrong(n))*n**(mp.mpf(5)/4)*mp.exp(-mp.sqrt(V*n)/2)) for n in NS[-4:]]
rep('control: with the unflipped fourth-root term of O (d_0^+ = +i a_+) the remainder is of size n^{1/2} larger (%s at n = 8100..8103)' % ', '.join(mp.nstr(r, 3) for r in Rw), min(Rw) > 5*max(abs(r) for r in R[-4:]) or max(Rw) > 20)
mp.mp.dps = 30; pi = mp.pi; V = mp.clsin(2, pi/3)
kap = 17*mp.sqrt(3*V)/432 - 3/(16*mp.sqrt(V)); Dg = 2*kap/mp.sqrt(V); C0 = (V/(6*pi**2))**(mp.mpf(1)/4)
worst = 0
for n in range(1000, NMAX):
    x = mp.sqrt(V*n) + 3*pi/8
    br = (1 + kap/mp.sqrt(n))*mp.sin(x) - kap/mp.sqrt(n)*mp.cos(x)
    e = abs((-1)**n*g[n]/(C0*n**(-mp.mpf(3)/4)*mp.exp(mp.sqrt(V*n))) - br)*n
    worst = max(worst, e)
rep('Corollary 154 (2): two-term asymptotic, |(-1)^n g(n)/(C_0 n^{-3/4} e^{sqrt(Vn)}) - bracket| n bounded on 1000 <= n < 10000 (max %.4f); kappa_g = %.6f, Delta_g = %.8f' % (worst, kap, Dg),
    worst < 0.5 and abs(Dg - (17*mp.sqrt(3)/216 - 3/(8*V))) < 1e-25 and abs(Dg + mp.mpf('0.233161')) < 1e-6)
pairs = [n for n in range(70, NMAX - 1) if g[n]*g[n + 1] > 0]
pred = [int(mp.floor(pi**2*(m - mp.mpf(3)/8)**2/V + Dg)) for m in range(4, 33)]
shifted = [m for m in range(4, 33) if int(mp.floor(pi**2*(m - mp.mpf(3)/8)**2/V + Dg)) != int(mp.floor(pi**2*(m - mp.mpf(3)/8)**2/V))]
d2 = 2*pi**2/V
rep('Observation M116: the %d same-sign pairs on 70 <= n < 10000 are floor(s_m + Delta_g), m = 4..32 (shifted m: %s); g(66), g(67), g(68) = %d, %d, %d; dist(2pi^2/V, Z) = %.6f' % (len(pairs), shifted, g[66], g[67], g[68], float(d2 - mp.nint(d2))),
    pairs == pred and len(pairs) == 29 and shifted == [5, 12, 14, 16, 20, 28, 29] and (g[66], g[67], g[68]) == (3, 0, -5) and abs(abs(d2 - mp.nint(d2)) - mp.mpf('0.448615')) < 1e-6)
print('all pass' if all(res) else '%d FAIL' % res.count(False))
