"""Independent check of addendum v231 (Claude Opus, 16 Dec 2026). Own code from the text; nothing from radial.py.

Run: python3 check_v231.py > run_log_check_v231.txt   (mpmath; a few minutes)

Parts:
 1  Lemma P300 (a): exact congruence and block count for odd m <= 21 (integers); f_r(j) against the terms.
 2  Lemma P300 (b): (f_r / (e^{V/T} a_r) - 1)/t bounded as t -> 0, at complex X, m = 3, 7, all r.
 3  Lemma P301: the summation formula for a test function with poles outside the strip.
 4  Lemma P302 (a)-(e): saddle, V' = 0 (the branch of the logarithms), Phi* monotone, a0, the inequalities on grids
    including negative y (the sign in (d)).
 5  The constants of the proof: the kernel exponents (-0.45, -0.14), the integral <= 3, 0.1105 < 0.229.
 6  Theorem 241 (a): the series against the leading term at new points (m, h, a), h != 1 included, three t;
    (F/L - 1)/t should stay bounded.
 7  Theorem 241 (b): |F| beyond a0, new points, three t.
 8  Theorem 242: (F - S)/t at new points of even order, h != 1.
 9  Theorem 242: the block bound B_l <= (8/5) min(1, l T) directly.
"""
from mpmath import (mp, mpf, mpc, exp, log, polylog, pi, sqrt, findroot, fabs, re, im, quad, inf, nstr,
                    expjpi, arg, diff)
import math, itertools

mp.dps = 30
ok_all = True
def ok(cond, msg):
    global ok_all
    ok_all &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + msg, flush=True)

def e2(x): return expjpi(2 * mpf(x))          # e^{2 pi i x}

def qpoch_inf(u, Q, tol=None):
    """(u; Q)_inf by direct product."""
    p = mpf(1); k = 0
    eps = mpf(10) ** (-mp.dps - 5)
    while True:
        term = u * Q ** k
        p *= (1 - term)
        if abs(term) < eps: return p
        k += 1

def U(X): return -X**2 / 2 + polylog(2, -exp(-X)) + pi**2 / 12
def V(alpha, X): return 2j * pi * alpha * X + U(X)

def saddle(alpha):
    c = e2(-alpha)
    r1 = (-1 + sqrt(1 + 4 * c)) / 2; r2 = (-1 - sqrt(1 + 4 * c)) / 2
    w = r1 if abs(r1) < 1 else r2
    return w, -log(w)

# ---------------------------------------------------------------- 1
print('--- 1  Lemma P300 (a)')
good = True
for m in range(1, 22, 2):
    for n in range(0, 6 * m):
        j, r = divmod(n, m)
        if (n * (n + 1) // 2 - r * (r + 1) // 2) % m: good = False
        # residue classes: k = rho + l m, 0 <= l <= j - 1 + eps_rho
        ks = sorted(rho + l * m for rho in range(1, m + 1) for l in range(j + (1 if rho <= r else 0)))
        if ks != list(range(1, n + 1)): good = False
ok(good, 'n(n+1)/2 = r(r+1)/2 mod m and the factor count per residue class, odd m <= 21, n < 6m')

def f_r(r, x, m, h, a, t):
    zeta = e2(mpf(h) / m); z = e2(a); Q = exp(-m * t)
    alpha = m * mpf(a); alpha -= round(alpha)
    val = zeta ** ((r * (r + 1)) // 2) * z ** r * exp(2j * pi * alpha * x) * exp(-t * (m * x + r) * (m * x + r + 1) / 2)
    for rho in range(1, m + 1):
        eps = 1 if rho <= r else 0
        u0 = -zeta ** rho * exp(-rho * t)
        u = -zeta ** rho * exp(-(rho + m * eps) * t) * exp(-m * t * x)
        val *= qpoch_inf(u0, Q) / qpoch_inf(u, Q)
    return val

def term(n, m, h, a, t):
    q = e2(mpf(h) / m) * exp(-t); z = e2(a)
    p = mpf(1)
    for k in range(1, n + 1): p *= 1 + q ** k
    return z ** n * q ** (n * (n + 1) // 2) * p

worst = 0
for (m, h, a, t) in [(3, 2, mpf('0.37'), mpf('0.05')), (5, 3, mpf('0.81'), mpf('0.02')), (7, 4, mpf('0.13'), mpf('0.01'))]:
    for j in [0, 1, 3]:
        for r in range(m):
            n = j * m + r
            v1 = f_r(r, mpf(j), m, h, a, t); v2 = term(n, m, h, a, t)
            worst = max(worst, abs(v1 - v2) / max(abs(v2), mpf(1e-30)))
ok(worst < mpf(10) ** -20, f'f_r(j) = term n = jm + r (3 cases, j = 0, 1, 3, all r): max rel. dev {nstr(worst, 3)}')

# ---------------------------------------------------------------- 2
print('--- 2  Lemma P300 (b)')
def frak_a(r, X, m, h, a):
    zeta = e2(mpf(h) / m); z = e2(a)
    Y = exp(-X / m); Yh = exp(-X / (2 * m))
    g = Yh
    for rho in range(1, m + 1):
        g *= ((1 + zeta ** rho * Y) / (1 + zeta ** rho)) ** (mpf(rho) / m - mpf(1) / 2)
    P = mpf(1)
    for rho in range(1, r + 1): P *= 1 + zeta ** rho * Y
    return zeta ** ((r * (r + 1)) // 2) * (z * Y) ** r * P * g

for (m, h, a, X) in [(3, 1, mpf('0.04'), mpc('0.6', '1.5')), (7, 3, mpf('0.3'), mpc('0.35', '-1.9')), (5, 2, mpf('0.61'), mpc('1.4', '0.2'))]:
    alpha = m * a - round(m * a)
    rows = []
    for t in [mpf('0.004'), mpf('0.002'), mpf('0.001')]:
        T = m * m * t; x = X / T
        devs = [abs(f_r(r, x, m, h, a, t) / (exp(V(alpha, X) / T) * frak_a(r, X, m, h, a)) - 1) / t for r in range(m)]
        rows.append(max(devs))
    ok(rows[-1] < 1.2 * rows[0] + 1 and rows[-1] < 200,
       f'm={m}, h={h}, a={a}, X={nstr(X, 3)}: max_r |ratio - 1|/t = ' + ', '.join(nstr(v, 4) for v in rows))

# ---------------------------------------------------------------- 3
print('--- 3  Lemma P301')
def lhs(f): return mp.nsum(lambda j: f(j), [1, inf])
def gamma_int(g, c):
    v = quad(lambda y: g(mpf('0.5') + 1j * y) * 1j, [0, c]) if c != 0 else 0
    pts = [mpf('0.5') + mpf(k) / 2 for k in range(0, 241)]        # unit-half steps to 120.5, then the tail
    return v + quad(lambda s: g(s + 1j * c), pts) + quad(lambda s: g(s + 1j * c), [pts[-1], inf])
f_test = lambda x: exp(-x / 3) / (x + 2) ** 2  # analytic for Re x > -2, |f| <= C/(1 + |x|^2) in the strip
kp = lambda x: exp(2j * pi * x) / (1 - exp(2j * pi * x))
km = lambda x: exp(-2j * pi * x) / (1 - exp(-2j * pi * x))
for (e0, ep, em) in [(mpf('0.3'), mpf('0.5'), mpf('0.4')), (mpf('-0.2'), mpf('0.25'), mpf('0.7'))]:
    rhs = gamma_int(f_test, e0) + gamma_int(lambda x: f_test(x) * kp(x), ep) + gamma_int(lambda x: f_test(x) * km(x), -em)
    d = abs(lhs(f_test) - rhs)
    ok(d < mpf(10) ** -15, f'summation formula, eta0={e0}, eta+={ep}, eta-={em}: |difference| = {nstr(d, 3)}')

# ---------------------------------------------------------------- 4
print('--- 4  Lemma P302')
Vp = lambda al, X: 2j * pi * al - X + log(1 + exp(-X))
worst_vp = 0; ystar_ok = True; prev = None; mono = True
for i in range(0, 500):
    al = mpf(i) / 1000
    w, Xs = saddle(al)
    worst_vp = max(worst_vp, abs(Vp(al, Xs)))
    # also the analytic derivative of V by numerical differentiation (independent of the closed form)
    if i % 50 == 7:
        nd = diff(lambda X: V(al, X), Xs)
        worst_vp = max(worst_vp, abs(nd))
    if not (re(Xs) > 0 and 0 <= im(Xs) < 2 * pi / 3 and (im(Xs) > 0 or i == 0)): ystar_ok = False
    ph = re(V(al, Xs))
    if prev is not None and not ph < prev: mono = False
    prev = ph
ok(worst_vp < mpf(10) ** -25, f"(a) V'(X*) = 0 at alpha = 0, 0.001, ..., 0.499 (closed form and numerical derivative): max {nstr(worst_vp, 3)}")
ok(ystar_ok, '(a) s* > 0, 0 <= y* < 2 pi/3, y* > 0 for alpha > 0')
ok(mono, '(b) Phi*(alpha) strictly decreasing on the grid')
Phi = lambda al: re(V(al, saddle(al)[1]))
a0 = findroot(Phi, 0.107)
ok(fabs(Phi(0) - pi**2 / 60) < 1e-25 and fabs(a0 - mpf('0.1073658418')) < 1e-10, f'(b) Phi*(0) = pi^2/60, a0 = {nstr(a0, 12)}')
al = mpf('0.5') - mpf(10) ** -12
ok(fabs(Phi(al) + pi**2 / 3) < 1e-8, f'(b) Phi*(1/2 - 1e-12) + pi^2/3 = {nstr(Phi(al) + pi**2 / 3, 3)}')
# (c): Re V'' <= -2 + 2/sqrt 3 for s >= 0, |y| <= 2pi/3; grid including s large
Vpp = lambda X: -(1 + 2 * exp(-X)) / (1 + exp(-X))
mx = max(re(Vpp(mpc(s, y))) for s in [mpf(k) / 20 for k in range(0, 121)] for y in [2 * pi / 3 * mpf(k) / 40 for k in range(-40, 41)])
ok(mx <= -2 + 2 / sqrt(3) + mpf(10) ** -20 and -2 + 2 / sqrt(3) < -0.8, f"(c) max Re V'' on s in [0, 6], |y| <= 2pi/3: {nstr(mx, 6)}; bound -2 + 2/sqrt3 = {nstr(-2 + 2 / sqrt(3), 6)}")
# (d): Phi(s+iy) <= U(s) - 2 pi alpha y + 3 y^2/4 for s >= 0, |y| < pi, alpha in [0, 1/2]
md = -inf
for al in [mpf(0), mpf('0.1'), mpf('0.3'), mpf('0.5')]:
    for s in [mpf(k) / 10 for k in range(0, 41)]:
        for y in [pi * mpf(k) / 50 for k in range(-49, 50)]:
            d = re(V(al, mpc(s, y))) - (re(U(s)) - 2 * pi * al * y + 3 * y**2 / 4)
            md = max(md, d)
ok(md <= mpf(10) ** -20, f'(d) max of Phi - bound on the grid (y < 0 included): {nstr(md, 3)}')
eq = max(abs(re(V(mpf('0.3'), mpc(0, y))) - (-2 * pi * mpf('0.3') * y + 3 * y**2 / 4)) for y in [mpf('-2.5'), mpf('-1'), mpf('0.7'), mpf('3')])
ok(eq < 1e-20, f'(d) equality at s = 0 (y = -2.5, -1, 0.7, 3): {nstr(eq, 3)}')
me = max(max(re(U(s)) - pi**2 / 60, re(U(s)) - s * log(2), re(U(s)) - (pi**2 / 12 - s**2 / 2)) for s in [mpf(k) / 25 for k in range(0, 251)])
ok(me <= 1e-25, f'(e) the three bounds on U for s in [0, 10]: max excess {nstr(me, 3)}')

# ---------------------------------------------------------------- 5
print('--- 5  constants of the proof')
y0 = mpf('0.1')
e_plus = -2 * pi * y0 + pi**2 / 60 + 3 * y0**2 / 4
e_minus = -2 * pi * y0 + pi * y0 + pi**2 / 60 + 3 * y0**2 / 4
ok(e_plus < -0.45 and e_minus < -0.14, f'kernel exponents {nstr(e_plus, 5)} < -0.45, {nstr(e_minus, 5)} < -0.14 (alpha <= 1/2)')
I3 = max(quad(lambda s: exp((min(pi**2 / 60, pi**2 / 12 - s**2 / 2) - pi**2 / 60) / T), [0, sqrt(2 * pi**2 / 15), inf]) for T in [mpf(1), mpf('0.5'), mpf('0.01')])
ok(I3 <= 3, f'integral of e^((min(pi^2/60, pi^2/12 - s^2/2) - pi^2/60)/T) <= 3 for T <= 1: max {nstr(I3, 5)} (at T = 1)')
ok(log(mpf('1.6'))**2 / 2 < mpf('0.1105') + 1e-4 and log(mpf('2.5')) / 4 > mpf('0.229'),
   f'Theorem 242: (log 1.6)^2/2 = {nstr(log(mpf(1.6))**2 / 2, 5)} < log(2.5)/4 = {nstr(log(mpf(2.5)) / 4, 5)}')
ok(3 * y0 / 4 < 2 * pi and pi + 3 * y0 / 4 < 2 * pi, 'vertical parts of the kernel integrals: 3/40 < 2pi and pi + 3/40 < 2pi')

# ---------------------------------------------------------------- 6
print('--- 6  Theorem 241 (a), new points')
def F_series(m, h, a, t):
    q = e2(mpf(h) / m) * exp(-t); z = e2(a)
    s = mpf(0); p = mpf(1); qn = mpf(1); n = 0; tiny = mpf(10) ** (-25)
    zn = mpf(1); peak = mpf(0)
    while True:
        tm = zn * q ** (n * (n + 1) // 2) * p
        s += tm; peak = max(peak, abs(tm))
        if n > 10 and abs(tm) < tiny * max(1, abs(s)) and n * t > 5: break
        n += 1; zn *= z; p *= 1 + q ** n
    return s

def leading(m, h, a, t):
    alpha = m * mpf(a); alpha -= round(alpha)
    zeta = e2(mpf(h) / m); z = e2(a)
    w, Xs = saddle(abs(alpha)) if alpha >= 0 else saddle(alpha)
    if alpha < 0:  # the root of w^2 + w = e^{-2 pi i alpha} in the unit disc, directly
        c = e2(-alpha); r1 = (-1 + sqrt(1 + 4 * c)) / 2; r2 = (-1 - sqrt(1 + 4 * c)) / 2
        w = r1 if abs(r1) < 1 else r2; Xs = -log(w)
    y = exp(-Xs / m); beta = (1 + 2 * w) / (1 + w)
    A = mpf(0); P = mpf(1)
    for r in range(m):
        if r: P *= z * y * (1 + zeta ** r * y)
        A += zeta ** ((r * (r + 1)) // 2) * P
    g = exp(-Xs / (2 * m))
    for rho in range(1, m + 1):
        g *= ((1 + zeta ** rho * y) / (1 + zeta ** rho)) ** (mpf(rho) / m - mpf(1) / 2)
    T = m * m * t
    pre = sqrt(2 * pi / (T * beta))
    if re(pre) < 0: pre = -pre
    return pre * exp(V(alpha, Xs) / T) * g * A, A, alpha

for (m, h, a) in [(1, 0, mpf('-0.06')), (3, 2, mpf('0.31')), (5, 4, mpf('0.585')), (7, 3, mpf('0.4314')), (9, 4, mpf('0.4555'))]:
    rows = []; Aval = None
    for T in [mpf('0.02'), mpf('0.01'), mpf('0.005')]:
        t = T / m**2
        mp.dps = int(pi**2 / (60 * T) / 2.3026) + 30
        L, Aval, alpha = leading(m, h, a, t)
        Fv = F_series(m, h, a, t)
        rows.append(abs(Fv / L - 1) / t)
        mp.dps = 30
    ok(rows[-1] < 1.5 * rows[0] + 5, f'm={m}, h={h}, a={a} (alpha={nstr(alpha, 3)}, |A|={nstr(abs(Aval), 3)}): |F/L - 1|/t = ' + ', '.join(nstr(v, 4) for v in rows))

# ---------------------------------------------------------------- 7
print('--- 7  Theorem 241 (b): beyond a0')
for (m, h, a) in [(3, 1, mpf('0.05')), (5, 2, mpf('0.43')), (7, 6, mpf('0.32'))]:
    vals = []
    for T in [mpf('0.01'), mpf('0.005'), mpf('0.0025')]:
        t = T / m**2
        mp.dps = int(pi**2 / (60 * T) / 2.3026) + 30
        vals.append(abs(F_series(m, h, a, t)))
        mp.dps = 30
    alpha = m * a - round(m * a)
    ok(max(vals) < 10 and abs(vals[-1] - vals[-2]) <= abs(vals[1] - vals[0]) + 1e-3,
       f'm={m}, h={h}, a={a} (|alpha|={nstr(abs(alpha), 3)} > a0): |F| = ' + ', '.join(nstr(v, 6) for v in vals))

# ---------------------------------------------------------------- 8
print('--- 8  Theorem 242')
for (m, h, a) in [(4, 3, mpf('0.3')), (6, 5, mpf('0.77')), (10, 3, mpf('0.123')), (2, 1, mpf('0.5'))]:
    zeta = e2(mpf(h) / m); z = e2(a)
    S = mpf(0); p = mpf(1)
    for n in range(0, m // 2):
        if n: p *= 1 + zeta ** n
        S += z ** n * zeta ** (n * (n + 1) // 2) * p
    vals = []
    for T in [mpf('0.004'), mpf('0.002'), mpf('0.001')]:
        t = T / m**2
        vals.append((F_series(m, h, a, t) - S) / t)
    d1, d2 = abs(vals[1] - vals[0]), abs(vals[2] - vals[1])
    ok(d2 < 0.75 * d1 + 1e-6, f'm={m}, h={h}, a={a}: (F - S)/t = ' + ', '.join(nstr(v, 6) for v in vals))

# ---------------------------------------------------------------- 9
print('--- 9  Theorem 242: the block bound')
good = True; worst = 0
for (m, h) in [(4, 1), (6, 5), (8, 3), (12, 7)]:
    zeta = e2(mpf(h) / m)
    delta = min(abs(1 + zeta**rho * lam) for rho in range(1, m + 1) if rho != m // 2 for lam in [mpf(k) / 200 for k in range(201)])
    for t in [mpf('1e-3'), mpf('1e-4')]:
        if (1 + m * t / delta) ** (m - 1) > mpf(16) / 15: continue
        T = m * m * t
        for l in list(range(1, 50)) + [100, 1000, 10000]:
            B = mpf(1)
            for rho in range(1, m + 1):
                k = l * m + rho
                B *= abs(1 + zeta**k * exp(-k * t))
            bound = mpf(8) / 5 * min(1, l * T)
            worst = max(worst, B / bound)
            if B > bound: good = False
ok(good, f'B_l <= (8/5) min(1, lT) for m = 4, 6, 8, 12, two t, l up to 10^4: max B/bound = {nstr(worst, 4)}')

print('ALL PASSED' if ok_all else 'SOME CHECKS FAILED')
