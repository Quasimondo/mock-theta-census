"""Independent check of addendum v232 (Claude Opus, 16 Dec 2026). Own code from the text; nothing from sharp.py.
The alpha_j, beta_j come from my own recipe_ball (psi_star/v214/check_v214.py), as in my check of v230.

Run: python3 check_v232.py > run_log_check_v232.txt   (mpmath, python-flint; a few minutes)

A  Lemma P303: the sign of Re Phi' (grid, including x near pi and y near 0); the zero y(x) by bisection;
   uniqueness (one sign change of Im Phi in y); Phi_c real, decreasing, the ends; y <= Cl2(x)/(2x); y3 < 0.0424;
   H <= h <= 0.032 on the exit line; the tail inequality for Lambda = sqrt(224); (d): u(s) of v210, continued by
   Newton from the saddle, lies on the graph (not on the imaginary axis).
B  Lemmas P304 (b), P305: g1(tau) by its series at new directions (sigma up to 14.9, both signs) against
   e^{A0 kappa} and t^{-1/2}; the cut series S_J at |sigma| <= 3.
C  The exponents of the proof of Theorem 243 recomputed (with the maximum over m^2 in [1, 10] for the J-term),
   the q = +-i bounds (the inequality for |e^{iV/(8 tau) + n tau}|), n - J/r1 > 0, the tail of M (0.29991).
D  Theorem 243 at new n (900..903, 2500..2503, 4900..4903, 8100..8103), OE(n) exact; the remainder in the unit
   n^{-5/4} e^{sqrt(V n)/2}; the cut J at n = 8100.
E  Corollary 97: a+^2 + a-^2 = sqrt 2, K4 2^{1/4} = V^{1/4}/sqrt(2 pi), F4 against its leading form;
   the size of OE - M_J - (-1)^n W_J in the unit n^{-3/4} e^{w} against the bound 0.40042.
"""
import os, sys, io, contextlib, time, math
import mpmath as mp
from flint import arb, acb, ctx

t00 = time.time()
mp.mp.dps = 40
OK = True
def report(msg, good):
    global OK
    OK &= bool(good)
    print(('PASS ' if good else 'FAIL ') + msg, flush=True)

pi = mp.pi
V = mp.clsin(2, pi / 3)
A0 = pi**2 / 20
phi = (1 + mp.sqrt(5)) / 2
def Phi(u): return -u * u / 2 + mp.polylog(2, mp.exp(1j * u)) / 2
def dPhi(u): return -u - 0.5j * mp.log(1 - mp.exp(1j * u))
def H(u): return (abs(Phi(u)) + mp.re(Phi(u))) / 2

# ------------------------------------------------------------------ A
print('A. Lemma P303')
worst = -mp.inf
for i in range(1, 200):
    x = pi * i / 200
    for y in [mp.mpf(0)] + [mp.mpf(10) ** (-k) for k in (6, 3)] + [mp.mpf(k) / 20 for k in range(1, 61)]:
        u = mp.mpc(x, y)
        worst = max(worst, mp.re(dPhi(u)) + x)     # must be <= 0
report(f'(a) Re Phi\'(x + iy) + x <= 0 on 199 x times 63 y (y = 0 included): max {mp.nstr(worst, 3)}', worst <= 1e-30)

def yzero(x):
    lo, hi = mp.mpf(0), mp.mpf(4)
    f = lambda y: mp.im(Phi(mp.mpc(x, y)))
    assert f(lo) > 0 > f(hi)
    for _ in range(110):
        mid = (lo + hi) / 2
        if f(mid) > 0: lo = mid
        else: hi = mid
    return (lo + hi) / 2
xs = [pi * mp.mpf(i) / 300 for i in range(1, 300)]
ys = [yzero(x) for x in xs]
# uniqueness: one sign change on a y-grid
uniq = all(sum(1 for k in range(80) if (mp.im(Phi(mp.mpc(x, mp.mpf(k) / 20))) > 0) != (mp.im(Phi(mp.mpc(x, mp.mpf(k + 1) / 20))) > 0)) == 1
           for x in xs[::10])
report('(a) Im Phi(x + iy) changes sign exactly once in 0 <= y <= 4 (30 values of x)', uniq)
Pc = [Phi(mp.mpc(x, y)) for x, y in zip(xs, ys)]
real = max(abs(mp.im(p)) for p in Pc)
dec = all(mp.re(Pc[i + 1]) < mp.re(Pc[i]) for i in range(len(Pc) - 1))
report(f'(c) on the graph Phi is real ({mp.nstr(real, 3)}) and strictly decreasing at 299 points', real < 1e-30 and dec)
x_small = mp.mpf(10) ** -8
report(f'(b) y(1e-8) - log phi = {mp.nstr(yzero(x_small) - mp.log(phi), 3)}; Phi_c(1e-8) - A0 = {mp.nstr(mp.re(Phi(mp.mpc(x_small, yzero(x_small)))) - A0, 3)}',
       abs(yzero(x_small) - mp.log(phi)) < 1e-10 and abs(mp.re(Phi(mp.mpc(x_small, yzero(x_small)))) - A0) < 1e-10)
xe = pi - mp.mpf(10) ** -6
report(f'(c) Phi_c(pi - 1e-6) + 13 pi^2/24 = {mp.nstr(mp.re(Phi(mp.mpc(xe, yzero(xe)))) + 13 * pi**2 / 24, 3)}',
       abs(mp.re(Phi(mp.mpc(xe, yzero(xe)))) + 13 * pi**2 / 24) < 1e-4)
bnd = all(y <= mp.clsin(2, x) / (2 * x) <= (pi - x) * mp.log(2) / (2 * x) for x, y in zip(xs, ys))
report('(a) y(x) <= Cl2(x)/(2x) <= (pi - x) log2/(2x) at 299 points', bnd)
y3 = yzero(mp.mpf('2.8'))
report(f'(e) y3 = y(2.8) = {mp.nstr(y3, 8)} < 0.0424; Cl2(2.8)/5.6 = {mp.nstr(mp.clsin(2, mp.mpf(2.8)) / 5.6, 8)}', y3 < mp.mpf('0.0424'))
h = lambda x, yy: (x * yy + V / 2)**2 / (4 * (x**2 / 2 - yy**2 / 2 - pi**2 / 12))
hmax = max(h(mp.mpf('2.8') + k / mp.mpf(10), mp.mpf('0.0424')) for k in range(0, 400))
Hmax = max(H(mp.mpc(mp.mpf('2.8') + k / mp.mpf(10), y3)) for k in range(0, 400))
Hle = all(H(mp.mpc(mp.mpf('2.8') + k / mp.mpf(10), y3)) <= h(mp.mpf('2.8') + k / mp.mpf(10), mp.mpf('0.0424')) for k in range(0, 400))
rePhi_neg = all(mp.re(Phi(mp.mpc(mp.mpf('2.8') + k / mp.mpf(10), y3))) < 0 for k in range(0, 400))
report(f'(e) on x + i y3, 2.8 <= x <= 42.7: Re Phi < 0, H <= h; max H = {mp.nstr(Hmax, 4)}, max h = h(2.8) = {mp.nstr(hmax, 5)} < 0.032', Hle and rePhi_neg and hmax < 0.032)
Lam = mp.sqrt(224); XL = 4 * Lam + 4
tailok = True
for k in range(0, 200):
    x = XL + k / mp.mpf(4)
    P = Phi(mp.mpc(x, y3))
    for s in [-Lam, -5, -1, 0, 1, 5, Lam]:
        if (mp.re(P) + s * mp.im(P)) / (1 + s * s) > -x**2 / (4 * (1 + Lam**2)): tailok = False
report(f'(e) t Re(Phi/tau) <= -x^2/(4(1 + Lambda^2)) for x >= X_Lambda = 4 Lambda + 4 = {mp.nstr(XL, 5)}, 7 values of sigma, Lambda = sqrt 224', tailok)
# (d): u(s) of v210 by Newton from the saddle, along increasing s; must lie on the graph with Re u > 0
u = 1j * mp.log(phi); worst_d = 0; reu_pos = True
beta0 = 1 + phi / 2      # -Phi''(u0), Lemma P187 (c) of v189
u = 1j * mp.log(phi) + mp.sqrt(2 / beta0) * mp.mpf('0.01')
for k in range(1, 74):
    s = mp.mpf(k) / 100
    for _ in range(30):
        u = u - (Phi(u) - (A0 - s * s / 2)) / dPhi(u)
    if mp.re(u) <= 0: reu_pos = False
    worst_d = max(worst_d, abs(mp.im(u) - yzero(mp.re(u))))
    u = u + mp.mpf('0.01') / dPhi(u) * (-(s + mp.mpf('0.005')))   # predictor: du/ds = -s/Phi'(u)
report(f'(d) u(s), 0 < s <= 0.73, continued from the saddle: Re u > 0 and Im u = y(Re u) to {mp.nstr(worst_d, 3)}', reu_pos and worst_d < 1e-25)
u1 = mp.mpc('0.53996', '0.43208')
report(f'(d) u1 of v210: A0 - Phi(u1) = {mp.nstr(A0 - Phi(u1), 6)}, Im u1 - y(Re u1) = {mp.nstr(mp.im(u1) - yzero(mp.re(u1)), 3)}',
       abs(A0 - Phi(u1) - mp.mpf('0.25')) < 1e-4 and abs(mp.im(u1) - yzero(mp.re(u1))) < 1e-4)

# ------------------------------------------------------------------ alpha_j, beta_j (my recipe_ball)
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '..', 'v214', 'check_v214.py')).read(); cut = src.index("t = time.time(); al = recipe_ball")
ns = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir(os.path.join(here, '..', 'v214'))
with contextlib.redirect_stdout(io.StringIO()): exec(src[:cut], ns)
os.chdir(cwd); ctx.prec = 700
JM = 50
al = ns['recipe_ball'](acb((arb(5).sqrt() - 1) / 2), JM); be = ns['recipe_ball'](acb(arb(-1) / 2, -arb(3).sqrt() / 2), JM)
cv = lambda x: mp.mpc(mp.mpf(x.real.mid().str(120, radius=False)), mp.mpf(x.imag.mid().str(120, radius=False)))
alm = [cv(x) for x in al]; bem = [cv(x) for x in be]
mp.mp.dps = 110
pi = mp.pi; V = mp.clsin(2, pi / 3); A0 = pi**2 / 20; A1 = 1j * V / 2
report(f'beta_1 = {mp.nstr(bem[1], 12)} against -17 sqrt3 i/216 = {mp.nstr(-17 * mp.sqrt(3) / 216, 12)} i; alpha_1 = {mp.nstr(alm[1], 10)} = -sqrt5/40',
       abs(bem[1] + 17j * mp.sqrt(3) / 216) < 1e-40 and abs(alm[1] + mp.sqrt(5) / 40) < 1e-40)

# ------------------------------------------------------------------ B
print('B. Lemmas P304 (b), P305')
def g1(tau):
    Q = mp.exp(-2 * tau); s = mp.mpf(0); poch = mp.mpf(1); m = 0
    while True:
        if m: poch *= 1 - Q**m
        term = mp.exp(-tau * m * (m + 1) / 2) / poch
        s += term
        if m > 20 and abs(term) < mp.mpf(10) ** (-60) * max(1, abs(s)): return s
        m += 1
mp.mp.dps = 60
rows = []; good = True
for t in [mp.mpf('0.02'), mp.mpf('0.01')]:
    for sg in [2.5, 4, 7, 10.5, 13, 14.9, -6, -14.9]:
        tau = t * (1 + 1j * sg); kap = 1 / (t * (1 + sg * sg))
        r = abs(g1(tau)) / mp.exp(A0 * kap)
        rows.append(r)
        if not r * mp.sqrt(t) < 1: good = False
report(f'(P305 b) |g1(tau)|/e^(A0 kappa) at t = 0.02, 0.01, sigma = 2.5, 4, 7, 10.5, 13, 14.9, -6, -14.9: from {mp.nstr(min(rows), 4)} to {mp.nstr(max(rows), 4)} (bound C t^(-1/2) with C = 1 holds)', good)
mp.mp.dps = 110
devs = []
for t in [mp.mpf('0.01'), mp.mpf('0.005')]:
    J = int(mp.floor(mp.sqrt(V) / (8 * t)))
    for sg in [0, 1.5, -3]:
        tau = t * (1 + 1j * sg)
        S = mp.sqrt(2 / mp.sqrt(5)) * mp.exp(A0 / tau) * mp.fsum(alm[j] * tau**j for j in range(J))
        devs.append((t, sg, J, abs(g1(tau) - S), mp.exp(mp.mpf('0.032') / t) / mp.sqrt(t)))
report('(P305 a) |g1 - S_J| at |sigma| <= 3 below t^(-1/2) e^(0.032/t): ' + '; '.join(f't={mp.nstr(d[0], 2)}, sigma={d[1]}, J={d[2]}: {mp.nstr(d[3], 3)}' for d in devs),
       all(d[3] < d[4] for d in devs))

# ------------------------------------------------------------------ C
print('C. The exponents of Theorem 243')
mp.mp.dps = 30
pi = mp.pi; V = mp.clsin(2, pi / 3); A0 = pi**2 / 20
kJ = mp.sqrt(V) / 8; rho1 = mp.mpf('1.95'); g0 = A0; lam = mp.sqrt(15)
lim = V / 8
ex = {}
ex['rest'] = V / 16 + pi**2 / 180
ex['q=1, 3<=|s|<=L'] = V / 16 + max(A0 / 10, mp.mpf('0.032'))
ex['q=1, e^0.032'] = V / 16 + mp.mpf('0.032')
ex['q=1, J-term (max over m^2 in [1,10])'] = max(V / 16 + A0 / M + kJ * (mp.log(kJ * M / rho1) - 1) for M in [1 + 9 * mp.mpf(k) / 1000 for k in range(1001)])
ex['q=1, arc r1 = sqrt10 t'] = V / 16 + A0 / 10
ex['q=i, upper ray'] = V / 16 + V / (8 * lam)
ex['q=i, E'] = V / 16 + mp.mpf('0.00875')
for k, v in ex.items(): print(f'     {k}: {mp.nstr(v, 6)}')
report(f'all these below the limit V/8 = {mp.nstr(lim, 6)}; the J-term maximum {mp.nstr(ex["q=1, J-term (max over m^2 in [1,10])"], 5)} (text 0.08595, at sigma = 0)', max(ex.values()) < lim)
c1 = mp.mpf('0.9') * (1 + mp.log(rho1 / (mp.mpf('0.9') * g0)))
report(f'0.9 (1 + ln(rho1/(0.9 gamma0))) = {mp.nstr(c1, 5)} >= 1; kappa_J m^2/(e rho1) <= {mp.nstr(kJ * 10 / (mp.e * rho1), 4)} < 1; J r1/(e rho1) <= {mp.nstr(kJ * mp.sqrt(10) / (mp.e * rho1), 4)} < 1',
       c1 >= 1 and kJ * 10 / (mp.e * rho1) < 1)
report(f'n - J/r1 = (V/16 - kappa_J/sqrt10)/t^2 = {mp.nstr(V / 16 - kJ / mp.sqrt(10), 5)}/t^2 > 0', V / 16 - kJ / mp.sqrt(10) > 0)
worst = -mp.inf
for sg in [k / mp.mpf(100) for k in range(0, 388)]:
    lhs = mp.re(1j * V / (8 * (1 + 1j * sg))) + V / 16          # times 1/t
    worst = max(worst, lhs - (V / 8 - V / 256 * (1 - sg)**2))
report(f'q = i: Re(iV/(8 tau)) + nt <= V/(8t) - (V/(256 t))(1 - sigma)^2 on 0 <= sigma <= sqrt15: max excess {mp.nstr(worst, 3)}', worst <= 1e-25)
tail = 2 * A0 - mp.log(rho1 / A0) / 2
report(f'Corollary 97 (c): 2 A0 - ln(rho1/A0)/2 = {mp.nstr(tail, 6)} < sqrt(V)/2 = {mp.nstr(mp.sqrt(V) / 2, 6)}', tail < mp.sqrt(V) / 2)

# ------------------------------------------------------------------ D, E
print('D, E. Theorem 243 and Corollary 97 at new n')
def OEser(N):
    tot = [0] * (N + 1); ser = [0] * (N + 1); ser[0] = 1; m = 0
    while True:
        for n in range(N + 1): tot[n] += ser[n]
        m += 1
        if m * (m + 1) // 2 > N: return tot
        new = [0] * (N + 1)                         # ser * q^m / (1 - q^{2m})
        for n in range(m, N + 1): new[n] = ser[n - m]
        for n in range(2 * m, N + 1): new[n] += new[n - 2 * m]
        ser = new
NS = [900, 901, 902, 903, 2500, 2501, 2502, 2503, 4900, 4901, 4902, 4903, 8100, 8101, 8102, 8103]
oe = OEser(max(NS))
mp.mp.dps = 110
pi = mp.pi; V = mp.clsin(2, pi / 3); A0 = pi**2 / 20; A1 = 1j * V / 2
ap = (3 * (2 + mp.sqrt(3)))**(-mp.mpf(1) / 4); am = (3 * (2 - mp.sqrt(3)))**(-mp.mpf(1) / 4)
def B(j, A, n): return (A / n)**(mp.mpf(j + 1) / 2) * mp.besseli(j + 1, 2 * mp.sqrt(A * n))
def MJ(n, J): return mp.re(mp.sqrt(2 / mp.sqrt(5)) * mp.fsum(alm[j] * B(j, A0, n) for j in range(J)))
def WJ(n, J): return mp.re((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * mp.fsum(bem[j] * B(j, A1, n) for j in range(J)))
def F4(n): return 2 * mp.re(mp.mpc(0, 1)**(-n) * (1j * ap * B(0, 1j * V / 8, n) + am * B(0, -1j * V / 8, n)))
K4 = (2 * V)**(mp.mpf(1) / 4) / (2 * mp.sqrt(pi))
def F4lead(n):
    w = mp.sqrt(V * n) / 2
    return K4 * n**(-mp.mpf(3) / 4) * mp.exp(w) * (ap * mp.cos(w + 5 * pi / 8 - pi * n / 2) + am * mp.cos(w + pi / 8 + pi * n / 2))
R = []; Fu = []; Fl = []
for n in NS:
    J = int(mp.floor(mp.sqrt(n) / 2))
    w = mp.sqrt(V * n) / 2
    rest = oe[n] - MJ(n, J) - (-1)**n * WJ(n, J)
    R.append((rest - F4(n)) * n**(mp.mpf(5) / 4) * mp.exp(-w))
    Fu.append(rest * n**(mp.mpf(3) / 4) * mp.exp(-w))
    Fl.append((F4(n) - F4lead(n)) * n**(mp.mpf(5) / 4) * mp.exp(-w))
print('     (OE - M_J - (-1)^n W_J - F4) n^(5/4) e^(-w): ' + ', '.join(f'{n}: {mp.nstr(r, 4)}' for n, r in zip(NS, R)))
report(f'Theorem 243: the remainder in the unit n^(-5/4) e^(w) at 16 new n stays bounded (max {mp.nstr(max(abs(r) for r in R), 4)}) and does not grow from n = 900 to 8100',
       max(abs(r) for r in R) < 10 and max(abs(r) for r in R[-4:]) <= 1.3 * max(abs(r) for r in R[:4]) + 1)
print('     (OE - M_J - (-1)^n W_J) n^(3/4) e^(-w): ' + ', '.join(f'{n}: {mp.nstr(f, 5)}' for n, f in zip(NS, Fu)))
report(f'Corollary 97 (b): |that| <= 0.40042 (1 + 3 n^(-1/2)) at all 16 n (largest {mp.nstr(max(abs(f) for f in Fu), 5)})',
       all(abs(f) <= mp.mpf('0.40042') * (1 + 3 / mp.sqrt(n)) for f, n in zip(Fu, NS)))
report(f'Corollary 97 (a): (F4 - its leading form) n^(5/4) e^(-w) bounded: max {mp.nstr(max(abs(f) for f in Fl), 4)}', max(abs(f) for f in Fl) < 5)
report(f'a+^2 + a-^2 - sqrt2 = {mp.nstr(ap**2 + am**2 - mp.sqrt(2), 3)}; K4 2^(1/4) = {mp.nstr(K4 * 2**(mp.mpf(1) / 4), 8)} = V^(1/4)/sqrt(2 pi) = {mp.nstr(V**(mp.mpf(1) / 4) / mp.sqrt(2 * pi), 8)}',
       abs(ap**2 + am**2 - mp.sqrt(2)) < 1e-50 and abs(K4 * 2**(mp.mpf(1) / 4) - V**(mp.mpf(1) / 4) / mp.sqrt(2 * pi)) < 1e-50)
n = 8100; w = mp.sqrt(V * n) / 2
cuts = []
for J in (25, 35, 45, 50):
    cuts.append((oe[n] - MJ(n, J) - WJ(n, J) - F4(n)) * n**(mp.mpf(5) / 4) * mp.exp(-w))
report('n = 8100, cuts J = 25, 35, 45, 50: ' + ', '.join(mp.nstr(c, 8) for c in cuts), max(abs(c - cuts[2]) for c in cuts) < 1e-6)
print(('ALL PASSED' if OK else 'SOME CHECKS FAILED') + f'  ({time.time() - t00:.0f} s)')
