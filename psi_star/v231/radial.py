"""Addendum v231: the radial growth of F(z; q) = sum z^n q^(n(n+1)/2) (-q; q)_n at a root of unity of any order.
Numerical companion of Theorems 241, 242 (Claude Fable 5.2, 16 Dec 2026).  Run: python3 radial.py > run_log.txt
Parts: A leading term at odd order; B the bounded range at odd order; C even order; D the inequalities of the proof;
E the analytic interpolation and its expansion; F the summation formula of Lemma P301; G the amplitude at z = 1."""
import mpmath as mp
from math import gcd
mp.mp.dps = 30
I = mp.mpc(0, 1); pi = mp.pi
ok_all = True
def check(name, cond):
    global ok_all
    ok_all = ok_all and bool(cond)
    print("   [%s] %s" % ("ok" if cond else "FAILED", name))

def F_direct(a, h, m, t):
    """the series itself; the terms reach e^(pi^2/(60 m^2 t)) for odd m, so the working precision is raised by that many digits"""
    old = mp.mp.dps
    mp.mp.dps = old + 10 + (int(0.1645 / (m * m * t) / 2.3) if m % 2 else 0)
    z = mp.e**(2 * pi * I * mp.mpf(a)); q = mp.e**(2 * pi * I * mp.mpf(h) / m - mp.mpf(t))
    tot = mp.mpc(0); P = mp.mpc(1); n = 0; qn = mp.mpc(1); zq = mp.mpc(1)     # zq = z^n q^(n(n+1)/2)
    while True:
        term = zq * P
        tot += term; n += 1; qn *= q; zq *= z * qn; P *= (1 + qn)
        if n > 60 and abs(term) < mp.mpf(10)**(-40): break
    mp.mp.dps = old
    return +tot

def saddle(alpha):
    """the root w of w^2 + w = e^(-2 pi i alpha) with |w| <= 1, and X* = -log w (principal)"""
    u = mp.e**(-2 * pi * I * alpha)
    r1 = (-1 + mp.sqrt(1 + 4 * u)) / 2; r2 = (-1 - mp.sqrt(1 + 4 * u)) / 2
    w = r1 if abs(r1) <= abs(r2) else r2
    if alpha == mp.mpf(1) / 2: w = mp.e**(-2 * pi * I / 3)     # both roots have modulus 1; this one is the limit from alpha < 1/2
    return w, -mp.log(w)
def V(alpha, X): return 2 * pi * I * alpha * X - X**2 / 2 + mp.polylog(2, -mp.e**(-X)) + pi**2 / 12
def reduce(a, m):
    ma = m * mp.mpf(a); N = mp.floor(ma + mp.mpf(1) / 2); return ma - N
def amplitude(z, zeta, y, m):
    A = mp.mpc(0); prod = mp.mpc(1)
    for r in range(m):
        if r > 0: prod *= z * y * (1 + zeta**r * y)
        A += zeta**(r * (r + 1) // 2) * prod
    return A
def lead(a, h, m, t):
    """the leading term of Theorem 241; all logarithms principal"""
    z = mp.e**(2 * pi * I * mp.mpf(a)); zeta = mp.e**(2 * pi * I * mp.mpf(h) / m)
    alpha = reduce(a, m)
    sgn = 1
    if alpha < 0 and alpha > -mp.mpf(1) / 2: alpha = -alpha; sgn = -1          # the theorem is stated for alpha >= 0; alpha < 0 by conjugation
    if sgn == -1: z = mp.conj(z); zeta = mp.conj(zeta)
    w, X = saddle(alpha); T = m * m * t; y = mp.e**(-X / m)
    G = mp.e**(-X / (2 * m)) * mp.e**(sum((mp.mpf(r) / m - mp.mpf(1) / 2) * (mp.log(1 + zeta**r * y) - mp.log(1 + zeta**r)) for r in range(1, m + 1)))
    A = amplitude(z, zeta, y, m)
    val = mp.sqrt(2 * pi * (1 + w) / (T * (1 + 2 * w))) * G * A * mp.e**(V(alpha, X) / T)
    if sgn == -1: val = mp.conj(val)
    return val, alpha * sgn, mp.re(V(alpha, X)), abs(A)

print("A. The leading term of Theorem 241 at odd order (F = lead*(1 + O(t)) + O(1))")
print("    m h    a      alpha     Phi*      |A|        t        |F|          |F/lead-1| |F - lead|/(t|lead| + 1)")
worst = 0; okrel = True
for (m, h, a, t0) in [(1, 0, '0', '0.004'), (1, 0, '0.05', '0.004'), (1, 0, '0.09', '0.002'), (1, 0, '0.1', '0.0005'), (1, 0, '-0.07', '0.002'),
                      (3, 1, '0', '0.002'), (3, 1, '0.35333', '0.002'), (3, 2, '0.02', '0.002'), (3, 2, '-0.025', '0.002'),
                      (5, 1, '0', '0.0005'), (5, 1, '0.21', '0.0005'), (5, 2, '0.21', '0.0005'), (5, 3, '0.39', '0.0005'),
                      (7, 3, '0.01', '0.0005'), (9, 2, '0.115', '0.00025'), (11, 4, '0.004', '0.00025'), (15, 4, '0', '0.0001')]:
    dprev = None
    for t in (mp.mpf(t0), mp.mpf(t0) / 2, mp.mpf(t0) / 4):
        Fd = F_direct(a, h, m, t); L, alpha, Phi, absA = lead(a, h, m, t)
        K = abs(Fd - L) / (t * abs(L) + 1); worst = max(worst, K); d = abs(Fd / L - 1)
        if dprev is not None and abs(L) > mp.mpf(10)**8: okrel = okrel and d < mp.mpf('0.6') * dprev
        dprev = d
        print("   %2d %d %8s %+.4f %+.5f %.5f %.6f  %-12s %-10s %s" % (m, h, a, float(alpha), float(Phi), float(absA), float(t), mp.nstr(abs(Fd), 6), mp.nstr(d, 4), mp.nstr(K, 4)))
check("A1 |F - lead| <= 20*(t*|lead| + 1) at all 51 points (largest ratio %s)" % mp.nstr(worst, 4), worst < 20)
check("A1' where |lead| > 10^8, halving t brings |F/lead - 1| below 0.6 of its value", okrel)
# the m = 1 case against the prediction of the z-family documents: (1+W) W^(1/2) (pi/(t(1+2W)))^(1/2) e^(V/t)
w, X = saddle(mp.mpf('0.05')); t = mp.mpf('0.002')
L1 = lead('0.05', 0, 1, t)[0]; L2 = (1 + w) * mp.sqrt(w) * mp.sqrt(pi / (t * (1 + 2 * w))) * mp.e**(V(mp.mpf('0.05'), X) / t)
check("A2 at m = 1 the leading term is (1+w) w^(1/2) (pi/(t(1+2w)))^(1/2) e^(V/t) (difference %s)" % mp.nstr(abs(L1 / L2 - 1), 3), abs(L1 / L2 - 1) < mp.mpf(10)**(-25))

print("B. Odd order, alpha beyond the threshold: F stays bounded")
print("    m h    a      alpha     Phi*      |F| at m^2 t = 0.004, 0.001, 0.00025")
mx = 0
for (m, h, a) in [(1, 0, '0.12'), (1, 0, '0.3'), (1, 0, '0.5'), (3, 1, '0.05'), (3, 1, '0.5'), (5, 2, '0.03'), (5, 1, '0.1'), (7, 2, '0.02'), (9, 4, '0.0555555555555555555555555555556')]:
    vals = [abs(F_direct(a, h, m, mp.mpf(t) / (m * m))) for t in ('0.004', '0.001', '0.00025')]
    alpha = abs(reduce(a, m)); alpha = mp.mpf(1) / 2 if abs(alpha - mp.mpf(1) / 2) < mp.mpf(10)**(-20) else alpha
    Phi = mp.re(V(alpha, saddle(alpha)[1])); mx = max(mx, max(vals))
    print("   %2d %d %8s %+.4f %+.5f   %s" % (m, h, a[:8], float(alpha), float(Phi), "  ".join(mp.nstr(v, 8) for v in vals)))
check("B1 |F| <= 4 at these 27 points (largest %s)" % mp.nstr(mx, 5), mx < 4)

print("C. Even order: F(z; zeta e^(-t)) = S + O(t), S the sum over n < m/2 at q = zeta (Theorem 242)")
print("    m h    a       (F - S)/t at m^2 t = 0.004, 0.002, 0.001")
okC = True
for (m, h, a) in [(2, 1, '0'), (2, 1, '0.3'), (4, 1, '0'), (4, 3, '0.17'), (6, 1, '0.41'), (6, 5, '0'), (8, 3, '0.25'), (10, 3, '0.05'), (12, 5, '0.33')]:
    z = mp.e**(2 * pi * I * mp.mpf(a)); zeta = mp.e**(2 * pi * I * mp.mpf(h) / m)
    S = mp.mpc(0); P = mp.mpc(1)
    for n in range(m // 2):
        if n > 0: P *= (1 + zeta**n)
        S += z**n * zeta**(n * (n + 1) // 2) * P
    vals = [(F_direct(a, h, m, mp.mpf(t) / (m * m)) - S) / (mp.mpf(t) / (m * m)) for t in ('0.004', '0.002', '0.001')]
    okC = okC and abs(vals[2] - vals[1]) < mp.mpf('0.7') * abs(vals[1] - vals[0]) and abs(vals[2] - vals[1]) < mp.mpf('0.05') * abs(vals[2])
    print("   %2d %d %6s   %s" % (m, h, a, "   ".join(mp.nstr(v, 6) for v in vals)))
check("C1 (F - S)/t converges at all 9 points", okC)

print("D. The inequalities used in the proof of Theorem 241")
# D1: the saddle
mxy = 0; mns = 10; okmono = True; prev = None
for k in range(0, 501):
    alpha = mp.mpf(k) / 1000
    w, X = saddle(alpha)
    mxy = max(mxy, mp.im(X)); mns = min(mns, mp.re(X)) if k < 500 else mns
    okmono = okmono and mp.im(X) >= -mp.mpf(10)**(-25) and (prev is None or mp.re(V(alpha, X)) < prev)
    prev = mp.re(V(alpha, X))
check("D1 for alpha = 0, 0.001, ..., 0.5: 0 <= Im X* <= 2 pi/3 (largest %s, 2 pi/3 = %s), Re X* > 0 for alpha < 1/2, Phi(X*) decreasing" % (mp.nstr(mxy, 8), mp.nstr(2 * pi / 3, 8)), mxy <= 2 * pi / 3 + mp.mpf(10)**(-25) and mns > 0 and okmono)
a0 = mp.findroot(lambda al: mp.re(V(al, saddle(al)[1])), mp.mpf('0.107'))
check("D2 the zero of Phi(X*(alpha)): a0 = %s; Phi at 0: %s (pi^2/60 = %s), at 1/2: %s (-pi^2/3 = %s)" % (mp.nstr(a0, 12), mp.nstr(mp.re(V(0, saddle(0)[1])), 10), mp.nstr(pi**2 / 60, 10), mp.nstr(mp.re(V(mp.mpf(1) / 2, saddle(mp.mpf(1) / 2)[1])), 10), mp.nstr(-pi**2 / 3, 10)),
      abs(a0 - mp.mpf('0.1073658418')) < mp.mpf(10)**(-9) and abs(mp.re(V(0, saddle(0)[1])) - pi**2 / 60) < mp.mpf(10)**(-25))
# D3: Re V'' <= -2 + 2/sqrt(3) for Re X >= 0, |Im X| <= 2 pi/3; D4: Phi(s+iy) <= pi^2/60 - 2 pi alpha y + 3y^2/4
mp.mp.dps = 15
mxV2 = -10; mxD4 = -10
for i in range(0, 81):
    s = mp.mpf(i) / 16
    for jx in range(0, 41):
        y = 2 * pi / 3 * jx / 40
        wv = mp.e**(-s - I * y)
        mxV2 = max(mxV2, mp.re(-(1 + 2 * wv) / (1 + wv)))
        U = mp.re(-(s + I * y)**2 / 2 + mp.polylog(2, -wv) + pi**2 / 12)      # Phi + 2 pi alpha y
        mxD4 = max(mxD4, U - pi**2 / 60 - 3 * y * y / 4)
check("D3 max of Re V'' on the grid: %s <= -2 + 2/sqrt(3) = %s" % (mp.nstr(mxV2, 8), mp.nstr(-2 + 2 / mp.sqrt(3), 8)), mxV2 <= -2 + 2 / mp.sqrt(3) + mp.mpf(10)**(-12))
check("D4 max of Re U(s+iy) - pi^2/60 - 3y^2/4 on the grid: %s <= 0" % mp.nstr(mxD4, 4), mxD4 <= mp.mpf(10)**(-12))
mp.mp.dps = 30

print("E. The interpolation f_r of Lemma P300 and its expansion")
def qpinf(u, Q):
    """(u; Q)_infinity by the product itself"""
    P = mp.mpc(1); c = mp.mpc(u); eps = mp.mpf(10)**(-mp.mp.dps - 5)
    while abs(c) > eps: P *= (1 - c); c *= Q
    return P
def f_r(x, r, a, h, m, t):
    z = mp.e**(2 * pi * I * mp.mpf(a)); zeta = mp.e**(2 * pi * I * mp.mpf(h) / m); alpha = reduce(a, m); Q = mp.e**(-m * t)
    val = zeta**(r * (r + 1) // 2) * z**r * mp.e**(2 * pi * I * alpha * x) * mp.e**(-t * (x * m + r) * (x * m + r + 1) / 2)
    for rho in range(1, m + 1):
        u0 = -zeta**rho * mp.e**(-rho * t)
        u = -zeta**rho * mp.e**(-(rho + (m if rho <= r else 0)) * t) * mp.e**(-x * m * t)
        val *= qpinf(u0, Q) / qpinf(u, Q)
    return val
def f_r_model(x, r, a, h, m, t):
    z = mp.e**(2 * pi * I * mp.mpf(a)); zeta = mp.e**(2 * pi * I * mp.mpf(h) / m); alpha = reduce(a, m); T = m * m * t; X = x * T; Y = mp.e**(-X / m)
    val = zeta**(r * (r + 1) // 2) * (z * Y)**r * mp.sqrt(Y) * mp.e**(V(alpha, X) / T)
    for rho in range(1, m + 1):
        val *= mp.e**((mp.mpf(rho) / m - mp.mpf(1) / 2) * (mp.log(1 + zeta**rho * Y) - mp.log(1 + zeta**rho)))
        if rho <= r: val *= (1 + zeta**rho * Y)
    return val
mxE = 0
for (m, h, a, t) in [(3, 1, '0.05', mp.mpf('0.05')), (5, 2, '0.21', mp.mpf('0.02')), (7, 3, '0.01', mp.mpf('0.02'))]:
    z = mp.e**(2 * pi * I * mp.mpf(a)); q = mp.e**(2 * pi * I * mp.mpf(h) / m - t)
    for j in (0, 1, 4):
        for r in range(m):
            n = j * m + r
            term = z**n * q**(n * (n + 1) // 2) * mp.qp(-q, q, n)
            mxE = max(mxE, abs(f_r(j, r, a, h, m, t) - term) / abs(term))
check("E1 f_r(j) is the term n = jm + r of the series (largest relative difference %s)" % mp.nstr(mxE, 3), mxE < mp.mpf(10)**(-24))
print("    f_r(x)/model - 1 at complex X = xT = 0.4 + 1.1i, m = 5, h = 2, a = 0.21, r = 3:")
prevd = None; okE = True
for t in ('0.004', '0.002', '0.001'):
    t = mp.mpf(t); x = (mp.mpf('0.4') + mp.mpf('1.1') * I) / (25 * t)
    d = f_r(x, 3, '0.21', 2, 5, t) / f_r_model(x, 3, '0.21', 2, 5, t) - 1
    print("      t = %s: %s   (over t: %s)" % (mp.nstr(t, 3), mp.nstr(d, 6), mp.nstr(d / t, 6)))
    if prevd is not None: okE = okE and abs(d / t - prevd) < 0.05 * abs(prevd)
    prevd = d / t
check("E2 the relative error of the model is O(t) at this point", okE)

print("F. The summation formula of Lemma P301 for f_r (m = 3, h = 1, a = 0.05, r = 1, t = 0.1; kernel contours at Im X = +-0.5)")
mp.mp.dps = 15
m, h, a, r, t = 3, 1, '0.05', 1, mp.mpf('0.1'); T = m * m * t
alpha = reduce(a, m); w, Xs = saddle(alpha); ystar = mp.im(Xs); y0 = mp.mpf('0.5')
f = lambda x: f_r(x, r, a, h, m, t)
direct = sum(f(j) for j in range(1, 16))
half = mp.mpf(1) / 2; xmax = 11
def path(g, height):                        # from 1/2 vertically to 1/2 + i*height, then horizontally
    v = mp.quad(lambda e: g(half + I * e) * I, mp.linspace(0, height, 5))
    hz = mp.quad(lambda xi: g(xi + I * height), [half + k for k in range(0, xmax)])
    return v + hz
main = path(f, ystar / T)
kp = path(lambda x: f(x) * mp.e**(2 * pi * I * x) / (1 - mp.e**(2 * pi * I * x)), y0 / T)
km = path(lambda x: f(x) * mp.e**(-2 * pi * I * x) / (1 - mp.e**(-2 * pi * I * x)), -y0 / T)
print("    sum over j >= 1: %s" % mp.nstr(direct, 15)); print("    main integral:   %s" % mp.nstr(main, 15))
print("    kernel, above:   %s" % mp.nstr(kp, 15)); print("    kernel, below:   %s" % mp.nstr(km, 15))
check("F1 sum = main + two kernel integrals (difference %s)" % mp.nstr(abs(direct - main - kp - km), 3), abs(direct - main - kp - km) < mp.mpf(10)**(-10))
mp.mp.dps = 30

print("G. The amplitude A at z = 1 (y^m = 1/phi): where it vanishes, odd m <= 35")
phi = (1 + mp.sqrt(5)) / 2; zeros = []; smallest_other = 10
for m in range(1, 36, 2):
    y = phi**(-mp.mpf(1) / m)
    for h in range(1, m + 1):
        if gcd(h, m) != 1: continue
        A = abs(amplitude(1, mp.e**(2 * pi * I * mp.mpf(h) / m), y, m))
        expect = (m % 5 == 0) and (h % 5 in (2, 3))
        if A < mp.mpf(10)**(-22): zeros.append((h, m))
        if not expect: smallest_other = min(smallest_other, A)
        if expect != (A < mp.mpf(10)**(-22)): check("G pattern broken at h/m = %d/%d" % (h, m), False)
check("G1 A = 0 (to 22 digits) exactly at the %d fractions h/m with 5 | m, h = +-2 mod 5; smallest |A| elsewhere %s" % (len(zeros), mp.nstr(smallest_other, 5)), len(zeros) > 0 and smallest_other > mp.mpf(10)**(-4))
print("all checks passed: %s" % ok_all)
