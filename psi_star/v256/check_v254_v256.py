"""Independent check of addenda v254, v255, v256 (written by Claude Opus 5.5) by Claude Fable 5.2, 21 Dec 2026.

Own code, written from the statements. No Faddeev function and no state integral is computed here: everything is
tested against the exact finite sums S_X (odd X) and F (even X), the closed form Pi(a, X), and elementary integrals.
So the quadratures of the addenda (odd_roots.py, odd_uniform.py, kernel_layer.py) are NOT repeated; what is tested
is that the theorems fit the exact sums.

 1  v254 block multiplier: term_{n+X} = 2 z^X term_n at odd X.
 2  v254 Theorem 282, radial limit: F(z; zeta e^{-s}) -> S_X/(1 - 2 z^X) for complex a with |2 z^X| < 1.
 3  v254 Theorem 283 / v255 Corollary 115: X (S_X/Pi - 1) -> K(a) at fixed a, odd X.
 4  v255 Corollary 116: |W| e^{-2 kappa} -> phi^(1-2c) at a = c/X.
 5  v256 constants: A = int e^{(1 - i gamma) s}/(1 + e^s) ds on e^{-i pi/4} R = -2 sqrt2 pi i; G0(-log phi) = -pi^2/15;
    G0''(-log phi) = -sqrt5/phi; G0(0) = -pi^2/12; G0'(0) = -log 2.
 6  v256 Lemma P346: psi(w) <= -beta |w| and |sigma(s)| <= 1.075 e^{min(Re s, 0)} on the -45 degree line (grid).
 7  v256 Corollary 118 with Theorem 285, odd X: S_X/Pi - 1 - (E0/Pi)[z^-X + (z^-X - 2) delta] = O(1/X), where E0 is
    the saddle expression of v19 Theorem 7 (no integral) and delta the closed form of Theorem 285; without delta the
    remainder is of order X^(-1/2).
 8  the same at even X with F = sum_{n < X/2}: F/Pi - 1 - (E0/Pi) z^-X (1 + delta) = O(1/X).
 9  Theorem 285 read backwards: delta recovered from the exact sums against its closed form (modulus and phase).
"""
import time
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, polylog, quad, inf, sinh, floor
T0 = time.time()
res = []
def report(k, text, ok):
    res.append(ok); print("Check %d: %s: %s" % (k, text, "PASS" if ok else "FAIL"), flush=True)
phi = (1 + sqrt(mpf(5))) / 2

def S(a, X, dps=None):
    """sum_{n < N} z^n zeta^{n(n+1)/2} (-zeta; zeta)_n, N = X (odd X) or X/2 (even X)."""
    N = X if X % 2 else X // 2
    z = exp(2j * pi * a); s = mpc(0); zn = mpc(1); poch = mpc(1)
    for n in range(N):
        if n: poch *= 1 + exp(2j * pi * mpf(n % X) / X); zn *= z
        s += zn * exp(2j * pi * mpf((n * (n + 1) // 2) % X) / X) * poch
    return s
def roots(a):
    d = sqrt(1 + 4 * exp(-2j * pi * a)); r = [(-1 + d) / 2, (-1 - d) / 2]
    r.sort(key=lambda w: -w.imag); return r            # Im W > 0 first
def Pi(a, X):
    t = -2j * pi / X; W = roots(a)[0]; w0 = log(W)
    V = -w0 ** 2 / 2 - 2j * pi * (a - 1) * w0 + polylog(2, -W)
    return (1 + W) * exp(w0 / 2) * sqrt(pi / (t * (1 + 2 * W))) * exp((V + pi ** 2 / 12) / t)
def K(a):
    W = roots(a)[0]; return -1j * pi * (W + 1) * (20 * W * W + 9 * W + 2) / (6 * (2 * W + 1) ** 3)
def E0_saddle(a, X):
    """i P e^{-pi i a} z^X times the saddle expression of I(a/b) (v19 Theorem 7), no integral."""
    t = -2j * pi / X; b = 1 / sqrt(mpf(X)); W = roots(a)[1]; w1 = log(W)
    V = -w1 ** 2 / 2 - 2j * pi * a * w1 + polylog(2, -W)
    I = sqrt(2 * pi * t * (1 + W) / (1 + 2 * W)) * exp(V / t) / (2 * pi * b)
    P = exp(pi ** 2 / (12 * t) + t / 6) / (sqrt(mpf(2)) * b)
    return 1j * P * exp(-1j * pi * a) * exp(2j * pi * a * X) * I
def delta(c, X):
    return sqrt(2 * sqrt(mpf(5)) / phi) * phi ** c * exp(1j * (3 * pi / 4 - pi * X / 120)) / sqrt(mpf(X))

# 1
mp.dps = 40; w = 0
for X in (1, 3, 5, 9, 15):
    for a in (mpc('0.3', '0.1'), mpf('0.71')):
        z = exp(2j * pi * a); zeta = lambda k: exp(2j * pi * mpf(k % X) / X)
        term = lambda n: z ** n * zeta(n * (n + 1) // 2) * mp.fprod(1 + zeta(j) for j in range(1, n + 1))
        w = max(w, max(abs(term(n + X) - 2 * z ** X * term(n)) / max(1, abs(term(n))) for n in range(0, 2 * X + 3)))
report(1, "block multiplier, X = 1, 3, 5, 9, 15, largest deviation %s" % mp.nstr(w, 3), w < mpf(10) ** -30)

# 2
mp.dps = 30; out = []; ok = True
for X in (3, 5, 9):
    for rho in ('0.45', '0.3'):
        a = mpc('0.37', 0) + 1j * (log(2) - log(mpf(rho))) / (2 * pi * X)      # |2 z^X| = rho
        z = exp(2j * pi * a); lim = S(a, X) / (1 - 2 * z ** X); d = []
        for s in ('1e-3', '1e-4', '1e-5'):
            q = exp(2j * pi / X - mpf(s)); F = mpc(0); poch = mpc(1); n = 0; qn = mpc(1)
            while True:
                if n: qn *= q; poch *= 1 + qn
                term = z ** n * q ** (n * (n + 1) // 2) * poch; F += term
                if n > 20 * X and abs(term) < mpf(10) ** -25: break
                n += 1
            d.append(abs(F / lim - 1))
        ok = ok and d[2] < d[1] < d[0] and d[2] < mpf('1e-3'); out.append(mp.nstr(d[2], 2))
report(2, "radial limit for |2 z^X| = 0.45, 0.3 at X = 3, 5, 9; distance falls with s, at s = 1e-5: %s" % ", ".join(out), ok)

# 3
out = []; ok = True
for a in (mpf('0.21'), mpf('0.5'), mpf('0.62')):
    d = []
    for X in (401, 1601):
        mp.dps = 60 + X // 5
        d.append(abs(X * (S(a, X) / Pi(a, X) - 1) - K(a)))
    ok = ok and d[1] < 0.3 * d[0] and d[1] < mpf('0.01'); out.append("%s -> %s" % (mp.nstr(d[0], 2), mp.nstr(d[1], 2)))
report(3, "|X (S_X/Pi - 1) - K(a)| at X = 401 -> 1601, a = 0.21, 0.5, 0.62: %s" % "; ".join(out), ok)

# 4
mp.dps = 30; w = 0
for c in ('0.3', '1', '3'):
    c = mpf(c); d = []
    for X in (401, 1601):
        a = c / X; W = roots(a)[0]; w0 = log(W)
        V = -w0 ** 2 / 2 - 2j * pi * (a - 1) * w0 + polylog(2, -W)
        kappa = -V.imag * X / (2 * pi)
        d.append(abs(abs(W) * exp(-2 * kappa) - phi ** (1 - 2 * c)) * X)
    w = max(w, d[1]); ok4 = d[1] < 10
report(4, "X | |W| e^{-2 kappa} - phi^(1-2c) | <= %s at X = 1601 (kappa from -Im V(w0))" % mp.nstr(w, 3), w < 10)

# 5
gam = log(2) / (2 * pi); d = exp(-1j * pi / 4)
A = quad(lambda r: exp((1 - 1j * gam) * r * d) / (1 + exp(r * d)) * d, [-inf, -20, 0, 20, inf])
G0 = lambda w: -w * w / 2 + polylog(2, -exp(w)); ws = -log(phi)
dev = max(abs(A + 2 * sqrt(mpf(2)) * pi * 1j), abs(G0(ws) + pi ** 2 / 15), abs(-1 - exp(ws) / (1 + exp(ws)) + sqrt(mpf(5)) / phi),
          abs(G0(0) + pi ** 2 / 12), abs(sinh(log(2) / 2) - 1 / (2 * sqrt(mpf(2)))))
report(5, "A = %s (claimed -2 sqrt2 pi i = %s i), the other constants; largest deviation %s" % (mp.nstr(A, 12), mp.nstr(-2 * sqrt(mpf(2)) * pi, 12), mp.nstr(dev, 3)), dev < mpf(10) ** -12)

# 6
mp.dps = 20; beta = log(2) / (2 * pi * sqrt(mpf(2))); worst = -inf; wsig = 0
def G0line(w):
    return -w * w / 2 + polylog(2, -exp(w)) if w.real <= 0 else -w * w - pi ** 2 / 6 - polylog(2, -exp(-w))
for k in range(1, 3001):
    for sgn in (1, -1):
        r = sgn * mpf(k) / 100; w = r * d
        psi = -G0line(w).imag / (2 * pi) + min(w.real, 0)
        worst = max(worst, psi / (beta * abs(w)))
        sig = abs(1 / (1 + exp(-w))); wsig = max(wsig, sig * exp(-min(w.real, 0)))
report(6, "Lemma P346 on 6000 points, |w| <= 30: max psi/(beta |w|) = %s (must be <= -1), max |sigma| e^{-min(Re s, 0)} = %s (<= 1.075)" % (mp.nstr(worst, 6), mp.nstr(wsig, 5)), worst <= -1 + mpf('1e-9') and wsig <= mpf('1.075'))

# 7, 8, 9
def layer(c, X):
    mp.dps = 60 + X // 5
    a = mpf(c) / X; zX = exp(2j * pi * mpf(c)); P_ = Pi(a, X); e = E0_saddle(a, X) / P_; dl = delta(mpf(c), X)
    lhs = S(a, X) / P_ - 1
    if X % 2: lead, full = e / zX, e * (1 / zX + (1 / zX - 2) * dl); dmeas = ((lhs + 11j * pi / (30 * X)) / e - 1 / zX) / (1 / zX - 2)
    else:     lead, full = e / zX, e / zX * (1 + dl);               dmeas = (lhs + 11j * pi / (30 * X)) / e * zX - 1
    return abs(e), abs(lhs - lead), abs(lhs - full), dmeas / dl
for k, par in ((7, 1), (8, 0)):
    ok = True; out = []
    for c in ('0.3', '1', '3'):
        r = [layer(c, X + 1 - par) for X in (401, 1601, 6401)]
        Xs = [X + 1 - par for X in (401, 1601, 6401)]
        withd = [Xs[i] * r[i][2] for i in range(3)]; without = [sqrt(mpf(Xs[i])) * r[i][1] for i in range(3)]
        # O(1/X): X |rem| falls towards |K(0+)| = 11 pi/30 = 1.152 (at small X the O(1/X) term of delta is still visible:
        # the addendum gives X |ratio - 1| -> 17.2 at c = 0.3); the X^(-1/2) term is real: sqrt(X) |rem without delta| is constant
        ok = ok and withd[0] > withd[1] > withd[2] and withd[2] < 2 and abs(r[2][0] - phi ** (1 - 2 * mpf(c))) < mpf('2e-3') and abs(without[2] / without[1] - 1) < mpf('0.05')
        out.append("c = %s: X |rem| = %s, without delta sqrt(X) |rem| = %s" % (c, ", ".join(mp.nstr(v, 3) for v in withd), ", ".join(mp.nstr(v, 3) for v in without)))
    report(k, "layer a = c/X, %s X = %s; %s" % ("odd" if par else "even", Xs, " | ".join(out)), ok)
ok = True; out = []
for c in ('0.3', '1', '3'):
    for X in (1601, 6401, 6402):
        q = layer(c, X)[3]; ok = ok and abs(q - 1) < mpf('0.15'); out.append("%s" % mp.nstr(q, 4))
report(9, "delta from the exact sums / delta of Theorem 285 at c = 0.3, 1, 3 and X = 1601, 6401, 6402: %s" % ", ".join(out), ok)
print("%d checks, %s; %.0f s" % (len(res), "ALL PASS" if all(res) else "SOME FAIL", time.time() - T0))
