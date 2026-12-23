"""Checks for Section 10 of the paper (even roots of unity and the volume rule), in floating point.

Faddeev's function at real b is computed as in verify_saddle.py (trapezoidal rule for Faddeev's integral in double
precision, inversion relation for Re w > 0, functional equation outside the strip); the finite sums and the series
are computed with mpmath (30 digits).
 1. Lemma 10.1: F(z; rho q_0) tends to the finite sum as rho -> 1 (X = 2, 4, 6; three z on the unit circle).
 2. Lemma 10.2 and the path x = 1/X + i eps: W(T; p) -> 1, W(p^2 T; p) -> 1, p T -> z^X, and |1 - p| <= 1.5 (1 - |p|).
 3. Theorem 2.4: the finite sum against i P e^(-pi i a) [J(a/b) - I((a-1)/b) + z^X I(a/b)] at real b, for
    X = 2, 4, 6 (integrals over L), X = 10, 16 (state integrals over the contours of Sections 7, 8), four a.
 4. Lemma 10.4: -i P e^(-pi i a) A e^(V(w_0)/t)/(2 pi b) = Pi e^(t/6) with the stated branches, and |Pi|, for nine
    values of a and X = 2, 8, 50, 51 (the identity does not need X even).
 5. Theorem 2.5 and Corollary 10.5 for X = 16, 32, 64, 128: rho_1 X is bounded, |E_J| is below its bound,
    |E_dec| divided by its formula tends to 1, and |F/Pi - 1| <= |rho_1| + T_J + T_dec (1 + |rho_2|).
    Here the two state integrals are taken over the contours of Sections 7 and 8.
 6. Remark 10.6: |F(-1; e^(2 pi i/X))| (X/2) divided by the Kashaev invariant of the figure-eight knot at N = X/2.
Usage: python3 verify_even.py        (about 4 minutes; needs mpmath and numpy)
"""
import mpmath as mp
import numpy as np
mp.mp.dps = 30
pi, I1 = mp.pi, mp.mpc(0, 1)
fails = 0
def report(name, ok, info=""):
    global fails
    fails += (not ok)
    print(("PASS  " if ok else "FAIL  ") + name + ("  (" + info + ")" if info else ""))
# ---------------------------------------------------------------------------------------------------- series
def Fsum(z, q, nmax):                                        # sum of z^n q^(n(n+1)/2) (-q;q)_n for n < nmax
    s = mp.mpc(0); poch = mp.mpc(1); qn = mp.mpc(1)
    for n in range(nmax):
        s += z ** n * q ** (n * (n + 1) // 2) * poch
        qn *= q; poch *= (1 + qn)
    return s
def Ffin(z, X): return Fsum(z, mp.exp(2 * pi * I1 / X), X // 2)
def Wser(T, p):                                              # W(T; p) = sum (-T)^k p^(k^2+k) (p; p^2)_k
    s = mp.mpc(0); poch = mp.mpc(1); k = 0
    while True:
        term = (-T) ** k * p ** (k * k + k) * poch
        s += term
        if k > 10 and abs(p) ** (k * k) < mp.mpf(10) ** -40: return s
        poch *= (1 - p ** (2 * k + 1)); k += 1
def roots(a):
    z = mp.exp(2 * pi * I1 * a); d = mp.sqrt(1 + 4 / z)
    r = [(-1 + d) / 2, (-1 - d) / 2]
    W = r[0] if mp.im(r[0]) > 0 else r[1]
    return W, -1 - W
def V(w, a, k): return -w * w / 2 - 2 * pi * I1 * (a + k) * w + mp.polylog(2, -mp.exp(w))
def bw(z): return mp.im(mp.polylog(2, z)) + mp.arg(1 - z) * mp.log(abs(z))
# ---------------------------------------------------------------------------------------------------- Faddeev
def logsinh(u):
    sg = np.where(u.real >= 0, 1.0, -1.0)
    return np.where(sg > 0, 0.0, 1j * np.pi) + sg * u - np.log(2.0) + np.log1p(-np.exp(-2 * sg * u))
def LamN(w, x):                                              # (5.3) on Im sigma = 0.3; for Re w > 0 through (5.4)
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
def I_L(ap, x, delta=0.75, R=8.0, h=0.004):                  # I(a'/b) over L, from the definition
    b = np.sqrt(x); d = np.exp(-1j * delta); y = d * np.arange(-R, R + h / 2, h)
    return (np.exp(-1j * np.pi * y * y + 2 * np.pi * (ap / b) * y) * invPhiW(2 * np.pi * b * y, x)).sum() * h * d
def J_L(a, x, delta=0.2, R=None, h=0.004):                   # J(a/b) over L, kernel written without overflow
    b = np.sqrt(x); R = 34.0 * b if R is None else R; d = np.exp(-1j * delta); y = d * np.arange(-R, R + h / 2, h); s = y / b
    return (np.exp(-1j * np.pi * y * y) * invPhiW(2 * np.pi * b * y, x) / (np.exp(-2 * np.pi * a * s) + np.exp(2 * np.pi * (1 - a) * s))).sum() * h * d
def Qf(w, ap): return -w * w / 2 - 2j * np.pi * ap * w
def piece(f, a_, b_, n=1200):
    xg, wg = np.polynomial.legendre.leggauss(n); mid = (a_ + b_) / 2; half = (b_ - a_) / 2
    return (f(mid + half * xg) * wg).sum() * half
def I_dec(a, x, w1):                                         # I(a/b) over the line of Section 7
    t = -2j * np.pi * x; b = np.sqrt(x); f = lambda w: np.exp(Qf(w, a) / t) * invPhiW(w, x)
    R = 10.0 + 280 * x
    return (piece(f, w1 - R, w1, 3000) + piece(f, w1, w1 + R, 3000)) / (2 * np.pi * b)
def I_gro(a, x, w0):                                         # I((a-1)/b) over the contour C of Section 8
    t = -2j * np.pi * x; b = np.sqrt(x); f = lambda w: np.exp(Qf(w, a - 1) / t) * invPhiW(w, x)
    r0 = w0.real; R1 = 6.0 / a + 2; R5 = abs(r0) + 6.0 / (1 - a) + 2
    tot = piece(f, -R1 + 2j * np.pi, 2j * np.pi) + piece(f, 2j * np.pi, 1j * np.pi) + piece(f, 1j * np.pi, r0 + 1j * np.pi)
    tot += piece(f, r0 + 1j * np.pi, w0) + piece(f, w0, complex(r0, 0)) + piece(f, complex(r0, 0), complex(R5, 0))
    return tot / (2 * np.pi * b)
def Pfac(x):
    t = -2j * np.pi * x
    return np.exp(np.pi ** 2 / (12 * t) + t / 6) / np.sqrt(2 * x)
# 1 ----------------------------------------------------------------------------------------------------
ok = True; out = []
for X in (2, 4, 6):
    q0 = mp.exp(2 * pi * I1 / X)
    for a in ("0.5", "0.3", "0.9"):
        z = mp.exp(2 * pi * I1 * mp.mpf(a)); lim = Ffin(z, X); d = []
        for dl in ("1e-2", "1e-3", "1e-4"):
            rho = 1 - mp.mpf(dl); nmax = int(mp.sqrt(2 * 80 / mp.mpf(dl))) + 50
            d.append(abs(Fsum(z, rho * q0, nmax) - lim))
        ok &= d[2] < d[1] / 5 < d[0] / 25 and d[2] < mp.mpf("1e-2")
        if a == "0.3": out.append("X = %d: %s" % (X, ", ".join(mp.nstr(v, 2) for v in d)))
report("1. Lemma 10.1: |F(z; rho q_0) - finite sum| at 1 - rho = 1e-2, 1e-3, 1e-4 falls by more than 5 each time", ok, "a = 0.3: " + "; ".join(out))
# 2 ----------------------------------------------------------------------------------------------------
ok = True; out = []
for X in (2, 4, 10):
    for a in ("0.5", "0.3", "0.75"):
        am = mp.mpf(a); d = []
        for ep in ("1e-2", "1e-3", "1e-4"):
            x = 1 / mp.mpf(X) + I1 * mp.mpf(ep) / X ** 2      # eps scaled so that 1 - |p| is about pi eps
            p = mp.exp(-pi * I1 / x); T = mp.exp(pi * I1 * (2 * am - 1) / x)
            stolz = abs(1 - p) / (1 - abs(p))
            d.append(max(abs(Wser(T, p) - 1), abs(Wser(p * p * T, p) - 1), abs(p * T - mp.exp(2 * pi * I1 * am * X))))
            ok &= stolz <= mp.mpf("1.5") and abs(abs(T) - abs(p) ** (1 - 2 * am)) < mp.mpf(10) ** -25
        ok &= d[2] < d[1] < d[0] and d[2] < mp.mpf("2e-3")
        if a == "0.3": out.append("X = %d: %s" % (X, ", ".join(mp.nstr(v, 2) for v in d)))
report("2. Lemma 10.2 on the path: max(|W(T;p) - 1|, |W(p^2 T;p) - 1|, |pT - z^X|) falls; Stolz constant <= 1.5", ok, "a = 0.3: " + "; ".join(out))
# 3 ----------------------------------------------------------------------------------------------------
# X = 2, 4, 6: the integrals over L, from the definition. X = 10, 16: the two state integrals over the contours of
# Sections 7 and 8 (over L the integrand of I((a-1)/b) is larger than the integral by many orders at these X, and
# double precision does not suffice; the two ways are compared in group 5 of verify_saddle.py). At a = 0.1 the
# integrand falls slowly along the contours, which are cut off at a fixed length: the tolerance there is 1e-6.
worst = 0.0; worst2 = 0.0; worst3 = 0.0; out = []
for X in (2, 4, 6, 10, 16):
    x = 1.0 / X
    for a in (0.5, 0.3, 0.75, 0.1):
        z = np.exp(2j * np.pi * a); lhs = complex(Ffin(mp.exp(2 * pi * I1 * mp.mpf(a)), X))
        if X <= 6:
            rhs = 1j * Pfac(x) * np.exp(-1j * np.pi * a) * (J_L(a, x) - I_L(a - 1, x) + z ** X * I_L(a, x))
            e = abs(rhs - lhs) / abs(lhs); worst = max(worst, e)
        else:
            W, W1 = roots(mp.mpf(a))
            rhs = 1j * Pfac(x) * np.exp(-1j * np.pi * a) * (J_L(a, x) - I_gro(a, x, complex(mp.log(W))) + z ** X * I_dec(a, x, complex(mp.log(W1))))
            e = abs(rhs - lhs) / abs(lhs)
            if a == 0.1: worst3 = max(worst3, e)
            else: worst2 = max(worst2, e)
    out.append("X = %d: %.1e" % (X, e))
report("3. Theorem 2.4 at X = 2, 4, 6, 10, 16 (relative error)", worst < 1e-9 and worst2 < 1e-8 and worst3 < 1e-6, "largest %.1e over L (four a), %.1e over the contours (a = 0.5, 0.3, 0.75), %.1e over the contours at a = 0.1; a = 0.1: %s" % (worst, worst2, worst3, ", ".join(out)))
# 4 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0)
for a in ("0.02", "0.1", "0.25", "0.4", "0.5", "0.6", "0.75", "0.9", "0.98"):
    am = mp.mpf(a); W, W1 = roots(am); w0 = mp.log(W); vol = -bw(-W)
    err = max(err, abs(mp.re((1 + W) / (1 + 2 * W)) - abs(mp.re((1 + W) / (1 + 2 * W)))))          # real part positive
    for X in (2, 8, 50, 51):
        t = -2 * pi * I1 / X; b = mp.sqrt(mp.mpf(1) / X)
        P = mp.exp(pi ** 2 / (12 * t) + t / 6) / (mp.sqrt(2) * b)
        A = mp.sqrt(2 * pi * t * (1 + W) / (1 + 2 * W))
        if mp.re(I1 * A) < 0: A = -A
        err = max(err, abs(A - mp.sqrt(2 * pi * t * (1 + W) / (1 + 2 * W))) / abs(A))               # it is the principal root
        Pi = (1 + W) * mp.exp(w0 / 2) * mp.sqrt(pi / (t * (1 + 2 * W))) * mp.exp((V(w0, am, -1) + pi ** 2 / 12) / t)
        lhs = -I1 * P * mp.exp(-pi * I1 * am) * A * mp.exp(V(w0, am, -1) / t) / (2 * pi * b)
        err = max(err, abs(lhs / (Pi * mp.exp(t / 6)) - 1))
        err = max(err, abs(abs(Pi) / (mp.sqrt(mp.mpf(X) / 2) * mp.sqrt(abs((1 + W) / (1 + 2 * W))) * mp.exp(X * vol / (2 * pi))) - 1))
report("4. Lemma 10.4: the identity of the leading term with its branches, and |Pi|, nine a, four X", err < mp.mpf(10) ** -25, "largest error %s" % mp.nstr(err, 3))
# 5 ----------------------------------------------------------------------------------------------------
ok = True; out = []
for a in (0.5, 0.3, 0.75):
    am = mp.mpf(a); W, W1 = roots(am); w0 = mp.log(W); w1 = mp.log(W1); vol = float(-bw(-W)); row = []
    for X in (16, 32, 64, 128):
        x = 1.0 / X; t = -2 * pi * I1 / X; kap = X * vol / (2 * np.pi)
        Pi = complex((1 + W) * mp.exp(w0 / 2) * mp.sqrt(pi / (t * (1 + 2 * W))) * mp.exp((V(w0, am, -1) + pi ** 2 / 12) / t))
        pre = 1j * Pfac(x) * np.exp(-1j * np.pi * a)
        gro = -pre * I_gro(a, x, complex(w0)); EJ = pre * J_L(a, x); Ed = pre * np.exp(2j * np.pi * a * X) * I_dec(a, x, complex(w1))
        F = complex(Ffin(mp.exp(2 * pi * I1 * am), X))
        rho1 = gro / Pi - 1
        rho2 = abs(Ed) / (np.sqrt(X / 2) * np.sqrt(abs(complex(W)) / abs(complex(1 + 2 * W))) * np.exp(-kap)) - 1
        TJ = np.exp(-kap) * np.sqrt(abs(complex((1 + 2 * W) / (1 + W)))) / (2 * np.sqrt(X) * np.sin(np.pi * a)); Td = abs(complex(W)) * np.exp(-2 * kap)
        ok &= abs(F - (gro + EJ + Ed)) / abs(F) < 1e-8                                   # the decomposition
        ok &= abs(EJ) <= 1 / (2 * np.sqrt(2) * np.sin(np.pi * a))
        ok &= abs(F / Pi - 1) <= abs(rho1) + TJ + Td * (1 + abs(rho2)) + 1e-9
        ok &= abs(rho1) * X < 2.0 and abs(rho2) * X < 2.0
        row.append("X = %d: %.3f, %.3f" % (X, abs(rho1) * X, abs(rho2) * X))
    out.append("a = %.2f: " % a + "; ".join(row))
report("5. Theorem 2.5, Corollary 10.5 at X = 16, 32, 64, 128: decomposition, bounds, X |rho_1| and X |rho_2| bounded", ok, " | ".join(out))
# 6 ----------------------------------------------------------------------------------------------------
vals = []
for X in (200, 400, 800, 1600):
    N = X // 2; xi = mp.exp(2 * pi * I1 / N); kash = mp.mpf(0); prod = mp.mpf(1); xm = mp.mpc(1)
    for m in range(N):
        kash += prod
        xm *= xi; prod *= abs(1 - xm) ** 2
    vals.append(abs(Ffin(mp.mpf(-1), X)) * N / kash)
ok = all(abs(v - 1) < mp.mpf("0.01") for v in vals) and abs(vals[3] - 1) < abs(vals[0] - 1)
report("6. Remark 10.6: |F(-1; e^(2 pi i/X))| (X/2) / <4_1>_(X/2) at X = 200, 400, 800, 1600", ok, ", ".join(mp.nstr(v, 7) for v in vals))
print("failures:", fails)
