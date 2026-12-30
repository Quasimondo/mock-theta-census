#!/usr/bin/env python3
"""Checks for Section 10 of
'A two-variable family containing the fifth-order mock theta functions, IV: roots of unity of odd order'
(the root e^{2 pi i/X}, X odd, through the exact formula of Part I), in floating point.

Faddeev's function at real b and the integrals I, J are computed as in the program verify_even.py of Part I
(trapezoidal rule for Faddeev's integral in double precision, inversion relation for Re w > 0, functional equation
outside the strip); the finite sums are computed with mpmath.
 1  Theorem 10.2: F_[X](z; zeta) against i P e^{-pi i a}[(1 - 2 z^X) J(a/b) - I((a-1)/b) + z^X I(a/b)], for
    X = 3, 5, 7 (integrals over L; real and complex a) and X = 9, 15 (state integrals over the contours of Part I)
 2  Corollary 10.3: F(z; zeta e^{-t}) for small t against the state-integral expression (X = 3, 5; |alpha| > a_0)
 3  Lemma 10.4 (a): I_{n-1} + z^X I_n = z^X I_{n+1}; (b): the two modes and the three forms of c_X(a)
 4  Theorem 10.5 for X = 17, 33, 65, 129: rho_1 X is bounded, |E_J| is below its bound, |E_dec| divided by
    its formula tends to 1, and the three terms add up to F_[X]
 5  Proposition 10.6 (a): |rho| against 2 phi e^{-X Vol(z)/pi}; (b): c_X(1/X) against the closed form
Usage: python3 zf4_state.py        (about 8 minutes; needs mpmath and numpy)
"""
import mpmath as mp
import numpy as np
import time
mp.mp.dps = 30
pi, I1 = mp.pi, mp.mpc(0, 1)
t0 = time.time(); results = []
def report(name, ok, info=""):
    results.append(bool(ok)); print(("PASS  " if ok else "FAIL  ") + name + ("   [" + info + "]" if info else ""))
PHI = (1 + 5 ** 0.5) / 2
# ---------------------------------------------------------------------------------------------------- series
def Fsum(z, q, nmax):                                        # sum of z^n q^(n(n+1)/2) (-q;q)_n for n < nmax
    s = mp.mpc(0); t = mp.mpc(1); qn = mp.mpc(1)
    for n in range(nmax):
        s += t; qn *= q; t = t * z * qn * (1 + qn)
    return s
def FX(a, X):                                                # F_[X](z; e^{2 pi i/X}), with enough digits for the cancellation
    old = mp.mp.dps; mp.mp.dps = 40 + X // 3
    v = Fsum(mp.exp(2 * mp.pi * I1 * mp.mpmathify(a)), mp.exp(2 * mp.pi * I1 / X), X)
    mp.mp.dps = old
    return complex(v)
def Frad(z, q):
    s = mp.mpc(0); t = mp.mpc(1); qn = mp.mpc(1); n = 0
    while True:
        s += t; n += 1; qn *= q; t = t * z * qn * (1 + qn)
        if abs(t) < mp.mpf(10) ** -35 and n > 50: return s
def roots(a):                                                # W of Part I: W^2 + W = 1/z, Im W > 0
    z = mp.exp(2 * pi * I1 * a); d = mp.sqrt(1 + 4 / z)
    r = [(-1 + d) / 2, (-1 - d) / 2]
    W = r[0] if mp.im(r[0]) > 0 else r[1]
    return W, -1 - W
def small_w(alpha):                                          # w of this paper: w^2 + w = e^{-2 pi i alpha}, |w| < 1
    d = np.sqrt(1 + 4 * np.exp(-2j * np.pi * alpha)); r1 = (-1 + d) / 2; r2 = (-1 - d) / 2
    return r1 if abs(r1) < 1 else r2
def V(w, a, k): return -w * w / 2 - 2 * pi * I1 * (a + k) * w + mp.polylog(2, -mp.exp(w))
def bw(z): return mp.im(mp.polylog(2, z)) + mp.arg(1 - z) * mp.log(abs(z))
# ---------------------------------------------------------------------------------------------------- Faddeev
def logsinh(u):
    sg = np.where(u.real >= 0, 1.0, -1.0)
    return np.where(sg > 0, 0.0, 1j * np.pi) + sg * u - np.log(2.0) + np.log1p(-np.exp(-2 * sg * u))
def LamN(w, x):
    w = np.atleast_1d(np.asarray(w, dtype=complex)); h = 0.05; t = -2j * np.pi * x
    S = np.arange(-11 / x, 11 / x + h / 2, h) + 0.3j
    lker = -np.log(4 * S) - logsinh(np.pi * S) - logsinh(np.pi * x * S)
    right = w.real > 0; wl = np.where(right, -w, w); out = np.empty(len(w), dtype=complex)
    for i in range(0, len(w), 200):
        out[i:i + 200] = np.exp(-1j * np.outer(wl[i:i + 200], S) + lker).sum(axis=1) * h
    return np.where(right, -out - t / 24 + np.pi ** 2 / (6 * t) + w * w / (2 * t), out)
def invPhiW(w, x):                                           # 1/Phi_b at y = w/(2 pi b), real b = sqrt(x)
    w = np.atleast_1d(np.asarray(w, dtype=complex)); p = np.exp(-1j * np.pi / x)
    N = np.floor((w.imag + np.pi) / (2 * np.pi)).astype(int); ws = w - 2j * np.pi * N
    val = np.exp(-LamN(ws, x))
    for n in np.unique(N):
        if n == 0: continue
        m = N == n; ev = np.exp(ws[m] / x)
        for j in range(abs(n)):
            if n > 0: val[m] = val[m] * (1 + ev * p ** (-(2 * j + 1)))
            else: val[m] = val[m] / (1 + ev * p ** (2 * j + 1))
    return val
def I_L(ap, x, delta=0.75, R=8.0, h=0.004):                  # I(a'/b) over L, from the definition; a' may be complex
    b = np.sqrt(x); d = np.exp(-1j * delta); y = d * np.arange(-R, R + h / 2, h)
    return (np.exp(-1j * np.pi * y * y + 2 * np.pi * (ap / b) * y) * invPhiW(2 * np.pi * b * y, x)).sum() * h * d
def J_L(a, x, delta=0.2, R=None, h=0.004):                   # J(a/b) over L; a may be complex with 0 < Re a < 1
    b = np.sqrt(x); R = 34.0 * b if R is None else R; d = np.exp(-1j * delta); y = d * np.arange(-R, R + h / 2, h); s = y / b
    return (np.exp(-1j * np.pi * y * y) * invPhiW(2 * np.pi * b * y, x) / (np.exp(-2 * np.pi * a * s) + np.exp(2 * np.pi * (1 - a) * s))).sum() * h * d
def Qf(w, ap): return -w * w / 2 - 2j * np.pi * ap * w
def piece(f, a_, b_, n=1200):
    xg, wg = np.polynomial.legendre.leggauss(n); mid = (a_ + b_) / 2; half = (b_ - a_) / 2
    return (f(mid + half * xg) * wg).sum() * half
def I_dec(a, x, w1):                                         # I(a/b) over the line of Part I, Section 7
    t = -2j * np.pi * x; b = np.sqrt(x); f = lambda w: np.exp(Qf(w, a) / t) * invPhiW(w, x)
    R = 10.0 + 280 * x
    return (piece(f, w1 - R, w1, 3000) + piece(f, w1, w1 + R, 3000)) / (2 * np.pi * b)
def I_gro(a, x, w0):                                         # I((a-1)/b) over the contour of Part I, Section 8
    t = -2j * np.pi * x; b = np.sqrt(x); f = lambda w: np.exp(Qf(w, a - 1) / t) * invPhiW(w, x)
    r0 = w0.real; R1 = 6.0 / a + 2; R5 = abs(r0) + 6.0 / (1 - a) + 2
    tot = piece(f, -R1 + 2j * np.pi, 2j * np.pi) + piece(f, 2j * np.pi, 1j * np.pi) + piece(f, 1j * np.pi, r0 + 1j * np.pi)
    tot += piece(f, r0 + 1j * np.pi, w0) + piece(f, w0, complex(r0, 0)) + piece(f, complex(r0, 0), complex(R5, 0))
    return tot / (2 * np.pi * b)
def Pfac(x):
    t = -2j * np.pi * x
    return np.exp(np.pi ** 2 / (12 * t) + t / 6) / np.sqrt(2 * x)
# 1 ----------------------------------------------------------------------------------------------------
print('--- 1  Theorem 10.2')
worst = 0.0
for X in (3, 5, 7):
    x = 1.0 / X
    for a in (0.3, 0.45, 0.7, 0.9, 0.3 + 0.1j, 0.6 - 0.05j):
        z = np.exp(2j * np.pi * a); ref = FX(a, X)
        rhs = 1j * Pfac(x) * np.exp(-1j * np.pi * a) * ((1 - 2 * z ** X) * J_L(a, x) - I_L(a - 1, x) + z ** X * I_L(a, x))
        worst = max(worst, abs(rhs - ref) / abs(ref))
report('1  X = 3, 5, 7, integrals over L, four real and two complex a', worst < 1e-8, 'largest relative difference %.1e' % worst)
worst = 0.0
for X in (9, 15):
    x = 1.0 / X
    for a in (0.3, 0.45, 0.7, 0.9):
        z = np.exp(2j * np.pi * a); ref = FX(a, X); W, W1 = roots(a)
        rhs = 1j * Pfac(x) * np.exp(-1j * np.pi * a) * ((1 - 2 * z ** X) * J_L(a, x) - I_gro(a, x, complex(mp.log(W))) + z ** X * I_dec(a, x, complex(mp.log(W1))))
        worst = max(worst, abs(rhs - ref) / abs(ref))
report('1  X = 9, 15, state integrals over the contours of Part I, four a', worst < 1e-8, 'largest relative difference %.1e' % worst)
# 2 ----------------------------------------------------------------------------------------------------
print('--- 2  Corollary 10.3')
for (X, a) in ((3, 0.45), (5, 0.26), (5, 0.5)):
    x = 1.0 / X; z = np.exp(2j * np.pi * a); alpha = X * a - round(X * a)
    lim = 1j * Pfac(x) * np.exp(-1j * np.pi * a) * (J_L(a, x) - (I_L(a - 1, x) - z ** X * I_L(a, x)) / (1 - 2 * z ** X))
    zz = mp.exp(2 * pi * I1 * mp.mpf(a)); zeta = mp.exp(2 * pi * I1 / X)
    d = [abs(complex(Frad(zz, zeta * mp.exp(-mp.mpf(t)))) - lim) / t for t in (0.002, 0.001, 0.0005)]
    report('2  X = %d, a = %.2f (alpha = %.2f): |F(z; zeta e^-t) - limit|/t' % (X, a, alpha), abs(d[2] - d[1]) < 0.1 * d[2] + 1e-4, ', '.join('%.4g' % v for v in d))
# 3 ----------------------------------------------------------------------------------------------------
print('--- 3  Lemma 10.4')
worst = 0.0; worstb = 0.0
for X in (3, 5):
    x = 1.0 / X
    for a in (0.2, 0.55, 0.3 + 0.1j):
        z = np.exp(2j * np.pi * a); zX = z ** X
        Im1, I0, I1_ = I_L(a - 1, x), I_L(a, x), I_L(a + 1, x)
        worst = max(worst, abs(Im1 + zX * I0 - zX * I1_) / (abs(Im1) + abs(I0) + abs(I1_)))
        if isinstance(a, float):
            alpha = X * a - round(X * a); w = small_w(alpha)
            M = np.array([[1, 1], [1 + w, -w]]); AA, BB = np.linalg.solve(M, np.array([I0, I1_]))
            c1 = -Im1 + zX * w * I0; c2 = I0 / w - zX * I1_; c3 = zX * (1 + 2 * w) * BB
            sc = abs(Im1) + abs(I0) + abs(I1_)                # (c_X(a) itself is 0 at X = 5, a = 0.2: Proposition 10.6 (b))
            worstb = max(worstb, abs(AA / (1 + w) - BB / w - Im1) / sc, abs(c1 - c2) / sc, abs(c1 - c3) / sc)
report('3  (a) the shift identity, X = 3, 5, two real and one complex a', worst < 1e-8, '%.1e' % worst)
report('3  (b) the mode decomposition at n = -1 and the three forms of c_X(a)', worstb < 1e-7, '%.1e' % worstb)
# 4 ----------------------------------------------------------------------------------------------------
print('--- 4  Theorem 10.5')
for a in (0.5, 0.3, 0.75):
    W, W1 = roots(a); w0 = mp.log(W); w1 = mp.log(W1); vol = float(-bw(-W)); rows = []; ok = True
    for X in (17, 33, 65, 129):
        x = 1.0 / X; t = -2j * np.pi / X; z = np.exp(2j * np.pi * a)
        Pi = complex((1 + W) * mp.sqrt(W) * mp.sqrt(pi / (mp.mpc(t) * (1 + 2 * W))) * mp.exp((V(w0, a, -1) + pi ** 2 / 12) / mp.mpc(t)))
        pre = 1j * Pfac(x) * np.exp(-1j * np.pi * a)
        gro = -pre * I_gro(a, x, complex(w0)); EJ = pre * (1 - 2 * z ** X) * J_L(a, x); Ed = pre * z ** X * I_dec(a, x, complex(w1))
        kappa = X * vol / (2 * np.pi)
        rho1 = gro / Pi - 1; decf = (X / 2) ** 0.5 * (abs(W) / abs(1 + 2 * W)) ** 0.5 * np.exp(-kappa)
        tot = abs(gro + EJ + Ed - FX(a, X)) / abs(FX(a, X))
        rows.append('X=%d: rho_1 X = %.3f, |E_J| = %.3f, |E_dec|/formula = %.4f, sum %.0e' % (X, abs(rho1) * X, abs(EJ), abs(Ed) / decf, tot))
        ok = ok and abs(rho1) * X < 3 and abs(EJ) <= 3 / (2 * 2 ** 0.5 * np.sin(np.pi * a)) + 1e-9 and abs(abs(Ed) / decf - 1) < 3.0 / X and tot < 1e-7
    report('4  a = %.2f (Vol = %.4f)' % (a, vol), ok, '; '.join(rows))
# 5 ----------------------------------------------------------------------------------------------------
print('--- 5  Proposition 10.6')
ok = True; rows = []
for a in (0.3, 0.52, 0.75):
    W, W1 = roots(a); vol = float(-bw(-W))
    for X in (17, 33, 65):
        x = 1.0 / X; z = np.exp(2j * np.pi * a); alpha = X * a - round(X * a); w = small_w(alpha)
        Im1 = I_gro(a, x, complex(mp.log(W))); I0 = I_dec(a, x, complex(mp.log(W1)))
        rho = abs(z ** X * w * I0 / Im1); bound = 2 * PHI * np.exp(-X * vol / np.pi)
        ok = ok and rho <= bound
        rows.append('%.2f/%d: %.1e <= %.1e' % (a, X, rho, bound))
report('5  (a) |rho| <= 2 phi e^{-X Vol/pi}', ok, '; '.join(rows[:3]) + '; ...')
worst = 0.0; zeros = []
for X in (3, 5, 7, 9, 15, 25):
    x = 1.0 / X; a = 1.0 / X; w = 1 / PHI
    cX = I_L(a, x, R=10.0) / w - I_L(a + 1, x, R=12.0, h=0.002)       # the second form of (10.2); it is the stable one numerically
    closed = (1 + np.exp(-3j * np.pi * X / 5)) * np.exp(-1j * np.pi / 4) * (2 / 5 ** 0.5) * np.sin(2 * np.pi / 5) * np.exp(-19j * np.pi / (30 * X)) * np.exp(-1j * np.pi * X / 30)
    worst = max(worst, abs(cX - closed)); zeros.append((X, abs(cX) < 1e-5))
report('5  (b) c_X(1/X) = closed form for X = 3, 5, 7, 9, 15, 25; zero exactly for 5 | X', worst < 5e-6 and all(zz == (X % 5 == 0) for X, zz in zeros), '%.1e' % worst)
print('%d checks, %d passed; %.0f s' % (len(results), sum(results), time.time() - t0))
