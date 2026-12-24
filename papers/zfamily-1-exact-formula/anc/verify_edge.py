"""Checks for Remark 10.7 of the paper: the sizes of the error terms of Theorem 2.5 and of Theorem 2.3 (i), in
particular towards a = 0 and a = 1. Floating point (numpy, double precision; mpmath for the dilogarithm).

Faddeev's function at real b is computed as in verify_saddle.py. The state integrals are taken over the contours
of the proofs (the line of Section 7 and the contour C of Section 8), cut off where the integrand has fallen below
about 1e-10 of its size and divided into panels whose number of Gauss-Legendre nodes follows the phase of the
integrand; over the line L of the definition these computations are not possible in double precision.
Notation: -i P e^(-pi i a) I((a-1)/b) = Pi (1 + rho_1), E_dec = i P e^(-pi i a) z^X I(a/b), kappa = X Vol(z)/(2 pi).
 1. Theorem 2.3 (i) at real x = 1/X, X = 32, 64, 128: X times the relative error of I(a/b) at a = 0.5, 0.3, 0.75
    (the remark gives the limits 0.56, 0.26, 0.37).
 2. X |rho_1| at a = 0.5, 0.3, 0.75 and X = 32, 64, 128 (the remark gives 1.6, 1.45, 1.19).
 3. Towards a = 0 (a = 0.05, 0.02): r = rho_1 - (e^(t/6) - 1) + E_dec/Pi; X |r| stays small, so rho_1 contains the
    term -E_dec/Pi; the largest X |rho_1| is compared with |W| pi/(e Vol(z)) and with 0.62/a. E_dec/Pi is compared
    with its leading form lead = -z^X (W/(1+W))^(1/2) exp((V_0(w_1) - V_-1(w_0))/t + t/6) (principal root; the
    quotient of the two roots of Theorem 2.3 (i) and Lemma 10.4 is this root, nine a), and the number
    Re(V_0(w_1) - V_-1(w_0))/(2 pi^2), which governs the phase, with 3/5 - a (its limit at a = 0 is 3/5).
 4. Towards a = 1 (a = 0.95, 0.98): X |rho_1| is about 1.15 for all X tested; X |E_dec/Pi| is printed.
Usage: python3 verify_edge.py        (about eight minutes; needs mpmath and numpy)
"""
import mpmath as mp
import numpy as np
mp.mp.dps = 30
pi, I1 = mp.pi, mp.mpc(0, 1)
fails = 0
def report(name, ok, info=""):
    global fails
    fails += (not ok)
    print(("PASS  " if ok else "FAIL  ") + name + ("  (" + info + ")" if info else ""), flush=True)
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
def Qf(w, ap): return -w * w / 2 - 2j * np.pi * ap * w
def piece(f, a_, b_, n=1200):
    xg, wg = np.polynomial.legendre.leggauss(n); mid = (a_ + b_) / 2; half = (b_ - a_) / 2
    return (f(mid + half * xg) * wg).sum() * half
def I_dec(a, x, w1):                                         # I(a/b) over the line of Section 7
    t = -2j * np.pi * x; b = np.sqrt(x); f = lambda w: np.exp(Qf(w, a) / t) * invPhiW(w, x)
    R = 10.0 + 280 * x
    return (piece(f, w1 - R, w1, 3000) + piece(f, w1, w1 + R, 3000)) / (2 * np.pi * b)
def Pfac(x):
    t = -2j * np.pi * x
    return np.exp(np.pi ** 2 / (12 * t) + t / 6) / np.sqrt(2 * x)
def panels(f, a_, b_, X, hp=0.25):                           # a_ to b_ in panels; nodes follow the phase |w| X per unit length
    n = max(1, int(np.ceil(abs(b_ - a_) / hp))); tot = 0j
    for k in range(n):
        u = a_ + (b_ - a_) * k / n; v = a_ + (b_ - a_) * (k + 1) / n
        tot += piece(f, u, v, 24 + int(0.6 * max(abs(u), abs(v)) * X * abs(v - u)))
    return tot
def I_dec(a, x, w1):                                         # I(a/b) over the line Im w = Im w_1 (Section 7)
    t = -2j * np.pi * x; b = np.sqrt(x); X = 1 / x; f = lambda w: np.exp(Qf(w, a) / t) * invPhiW(w, x)
    R = 10.0 + 280 * x
    return (panels(f, w1 - R, w1, X) + panels(f, w1, w1 + R, X)) / (2 * np.pi * b)
def I_gro(a, x, w0):                                         # I((a-1)/b) over the contour C (Section 8)
    t = -2j * np.pi * x; b = np.sqrt(x); X = 1 / x; f = lambda w: np.exp(Qf(w, a - 1) / t) * invPhiW(w, x)
    r0 = w0.real; R1 = 25.0 / (a * X) + 2; R5 = abs(r0) + 25.0 / ((1 - a) * X) + 2    # exp(-a |r| X), exp(-(1-a) r X)
    tot = panels(f, -R1 + 2j * np.pi, 2j * np.pi, X) + panels(f, 2j * np.pi, 1j * np.pi, X) + panels(f, 1j * np.pi, r0 + 1j * np.pi, X)
    tot += panels(f, r0 + 1j * np.pi, w0, X) + panels(f, w0, complex(r0, 0), X) + panels(f, complex(r0, 0), complex(R5, 0), X)
    return tot / (2 * np.pi * b)
def data(a, X):
    am = mp.mpf(a); W, W1 = roots(am); w0 = mp.log(W); w1 = mp.log(W1); t = -2 * pi * I1 / X; vol = float(-bw(-W)); kap = X * vol / (2 * np.pi)
    Pi = complex((1 + W) * mp.exp(w0 / 2) * mp.sqrt(pi / (t * (1 + 2 * W))) * mp.exp((V(w0, am, -1) + pi ** 2 / 12) / t))
    return complex(W), complex(w0), complex(w1), complex(t), vol, kap, Pi
def rho1(a, X):
    W, w0, w1, t, vol, kap, Pi = data(a, X); x = 1.0 / X
    return -1j * Pfac(x) * np.exp(-1j * np.pi * a) * I_gro(a, x, w0) / Pi - 1
def Edec_over_Pi(a, X):
    W, w0, w1, t, vol, kap, Pi = data(a, X); x = 1.0 / X
    return 1j * Pfac(x) * np.exp(-1j * np.pi * a) * np.exp(2j * np.pi * a * X) * I_dec(a, x, w1) / Pi
# 1, 2 -------------------------------------------------------------------------------------------------
ok1 = True; ok2 = True; out1 = []; out2 = []
for a, lim1, lim2 in ((0.5, 0.56, 1.60), (0.3, 0.26, 1.45), (0.75, 0.37, 1.19)):
    v1 = []; v2 = []
    for X in (32, 64, 128):
        W, w0, w1, t, vol, kap, Pi = data(a, X); x = 1.0 / X; b = np.sqrt(x); W1 = -1 - W
        s1 = np.sqrt(2 * np.pi * t * (1 + W1) / (1 + 2 * W1))                       # principal
        lead = s1 / (2 * np.pi * b) * complex(mp.exp(V(mp.mpc(w1), mp.mpf(a), 0) / mp.mpc(t)))
        v1.append(X * abs(I_dec(a, x, w1) / lead - 1)); v2.append(X * abs(rho1(a, X)))
    ok1 &= abs(v1[-1] - lim1) < 0.03; ok2 &= abs(v2[-1] - lim2) < 0.03
    out1.append("a = %.2f: %s" % (a, ", ".join("%.3f" % v for v in v1))); out2.append("a = %.2f: %s" % (a, ", ".join("%.3f" % v for v in v2)))
report("1. Theorem 2.3 (i): X times the relative error of I(a/b) at X = 32, 64, 128", ok1, "; ".join(out1))
report("2. Theorem 2.5: X |rho_1| at X = 32, 64, 128", ok2, "; ".join(out2))
# 3 ----------------------------------------------------------------------------------------------------
ok = True; out = []
for a, Xs in ((0.05, (8, 16, 20, 24, 32, 64)), (0.02, (32, 48, 56, 64))):
    big = 0.0; rmax = 0.0; lmax = 0.0
    for X in Xs:
        W, w0, w1, t, vol, kap, Pi = data(a, X); r1 = rho1(a, X)
        ed = Edec_over_Pi(a, X); r = r1 - (np.exp(t / 6) - 1) + ed
        big = max(big, X * abs(r1)); rmax = max(rmax, X * abs(r))
        am = mp.mpf(a); Wm, W1m = roots(am); tm = -2 * pi * I1 / X                 # the leading form of E_dec/Pi
        lead = complex(-mp.exp(2 * pi * I1 * am * X) * mp.sqrt(Wm / (1 + Wm)) * mp.exp((V(mp.log(W1m), am, 0) - V(mp.log(Wm), am, -1)) / tm + tm / 6))
        lmax = max(lmax, X * abs(ed / lead - 1))
    pred = abs(W) * np.pi / (np.e * vol)
    rate = float(mp.re(V(mp.log(W1m), am, 0) - V(mp.log(Wm), am, -1)) / (2 * pi ** 2))
    ok &= rmax < 0.2 and lmax < 1.0 and abs(big / pred - 1) < 0.15 and abs(big * a / 0.62 - 1) < 0.15 and abs(rate - (0.6 - a)) < a * a
    out.append("a = %.2f: largest X|r| %.3f; largest X|E_dec/(Pi lead) - 1| %.3f; Re(V_0(w_1) - V_-1(w_0))/(2 pi^2) = %.5f; largest X|rho_1| %.2f, |W| pi/(e Vol) = %.2f, 0.62/a = %.2f" % (a, rmax, lmax, rate, big, pred, 0.62 / a))
errs = mp.mpf(0)
for a in ("0.02", "0.1", "0.25", "0.4", "0.5", "0.6", "0.75", "0.9", "0.98"):       # the root in the leading form
    am = mp.mpf(a); Wm, W1m = roots(am); tm = -2 * pi * I1 / 16
    errs = max(errs, abs(mp.sqrt(2 * pi * tm * (1 + W1m) / (1 + 2 * W1m)) / mp.sqrt(2 * pi * tm * (1 + Wm) / (1 + 2 * Wm)) - mp.sqrt(Wm / (1 + Wm))))
am = mp.mpf("1e-9"); Wm, W1m = roots(am); lim = mp.re(V(mp.log(W1m), am, 0) - V(mp.log(Wm), am, -1)) / (2 * pi ** 2)
ok &= errs < mp.mpf(10) ** -25 and abs(lim - mp.mpf(3) / 5) < mp.mpf(10) ** -8
report("3. Towards a = 0: rho_1 = e^(t/6) - 1 - E_dec/Pi + r with X |r| < 0.2; E_dec/Pi against its leading form; the rate 3/5 - a; the largest X |rho_1|", ok, "; ".join(out))
# 4 ----------------------------------------------------------------------------------------------------
ok = True; out = []
for a, Xs in ((0.95, (8, 16, 64)), (0.98, (16, 64))):
    vals = [X * abs(rho1(a, X)) for X in Xs]; ed = [X * abs(Edec_over_Pi(a, X)) for X in Xs]
    ok &= all(1.10 < v < 1.20 for v in vals)
    out.append("a = %.2f: X|rho_1| = %s; X|E_dec/Pi| = %s" % (a, ", ".join("%.3f" % v for v in vals), ", ".join("%.2f" % v for v in ed)))
report("4. Towards a = 1: X |rho_1| between 1.10 and 1.20", ok, "; ".join(out))
print("failures:", fails)
