# 25b, Priority 1: radial limits at all roots of unity of order <= 12, numerically from the q-series
# (v249 Corollary 113 with v250 Theorem 275, v251 Theorems 276 (3) and 277 (2)).
# At Q = zeta e^{-t}, t = 0.004 * 2^-k (k = 0..4), each series is summed in full (n up to 60/t and until the
# terms are below 1e-18; numpy complex128, all 46 roots at once), and the limit t -> 0 is extrapolated by a
# least-squares cubic in t through the five values (Richardson). Predicted limits:
#   P1(Q) = -1/2 sum (Q)_n Q^{n+1} h_n            -> -F1(1/zeta) = 2 P1term(zeta)   (Theorem 275 (3))
#   P3(Q) = 1/2 (1 - sum_{n>=1} (Q)_{n-1} Q^n h_n) ->  F3(1/zeta) = 2 P3term(zeta)
#   G1(x; Q) = sum (Q)_n Q^{n+1} H_n(x)  -> sum_{i<m} (zeta)_i zeta^{-i(i+1)} x^i   (|x| < 1, Theorem 275 (2))
#   G3(x; Q) = sum_{n>=1} (Q)_{n-1} Q^n H_n(x) -> 1 + sum_{i=1}^m (zeta)_{i-1} zeta^{-i^2} x^i
#   u_{-kappa}: from u_0 = -P1, u_{-1} = -Q P3 (v102 Corollary 7) and u_j = 1 - Q^{j-1}u_{j-1} + Q^{j-2}u_{j-2}
#               -> G(-zeta^{-kappa}; 1/zeta) = sum_{n<m} (zeta)_n zeta^{-n(n+1) - kappa n}  (Theorem 276 (3))
#   V_0 = sum Q^{2n+2} (Q^4;Q^4)_n, V_{-1} = -1/2 Q (1 - sum Q^{n+1} (-Q;-Q)_n), V_{-k-2} = (Q^2 + Q^{k+2}) V_{-k} - Q^{k+2}
#               -> F_{-kappa}^{(m)}(zeta) = sum_{n<m} zeta^{-n(n+1) - kappa n} (zeta^2; zeta^2)_n   (Theorem 277 (2), factor 1)
import math, time
import numpy as np

roots, orders = [], []
for m in range(1, 13):
    for h in range(m):
        if math.gcd(h, m) == 1:
            roots.append(np.exp(2j * np.pi * h / m)); orders.append(m)
Z = np.array(roots); Mo = np.array(orders)

def poch(z, n):
    r = 1.0 + 0j
    for i in range(1, n + 1): r *= (1 - z**i)
    return r

def predictions(z, m):
    zi = 1 / z
    F1 = sum((-1)**n * zi**(n * (n + 1) // 2) * poch(zi, n) for n in range(m))
    F3 = sum((-1)**n * zi**(n * (n + 1) // 2) * poch(zi, n - 1) for n in range(1, m + 1))
    # terminating P1term, P3term
    def hn(n, Q):
        h0, h1 = 1, 2
        if n == 0: return 1
        hp, hc = 1, 2
        for j in range(1, n):
            hp, hc = hc, 2 * hc - (1 - Q**j) * hp
        return hc
    P1t = -0.5 * sum(poch(z, n) * z**(n + 1) * hn(n, z) for n in range(m))
    P3t = 0.5 * (1 - sum(poch(z, n - 1) * z**n * hn(n, z) for n in range(1, m + 1)))
    G1 = {x: sum(poch(z, i) * z**(-i * (i + 1)) * x**i for i in range(m)) for x in (0.5, 0.7j)}
    G3 = {x: 1 + sum(poch(z, i - 1) * z**(-i * i) * x**i for i in range(1, m + 1)) for x in (0.5, 0.7j)}
    U = {k: sum(poch(z, n) * z**(-n * (n + 1) - k * n) for n in range(m)) for k in range(6)}
    Fv = {k: sum(z**(-n * (n + 1) - k * n) * poch(z**2, n) for n in range(m)) for k in range(6)}
    return dict(F1=F1, F3=F3, P1t=P1t, P3t=P3t, G1=G1, G3=G3, U=U, Fv=Fv)

import ctypes, os
_lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "radial_kernel.so"))
_lib.radial.argtypes = [ctypes.c_double, ctypes.c_double, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.c_long, ctypes.POINTER(ctypes.c_double)]
XS = (0.5, 0.7j)

def kernel(Q, t):
    xr = (ctypes.c_double * 2)(*[complex(x).real for x in XS]); xi = (ctypes.c_double * 2)(*[complex(x).imag for x in XS])
    out = (ctypes.c_double * 16)()
    _lib.radial(Q.real, Q.imag, xr, xi, int(80 / t) + 100, out)
    o = [complex(out[2 * i], out[2 * i + 1]) for i in range(8)]
    return o

def evaluate_point(z, t):
    """all quantities at Q = z e^{-t} (C kernel with log-scaled products)"""
    Q = z * np.exp(-t)
    sP1, sP3, g1a, g1b, g3a, g3b, sV0, sV1 = kernel(Q, t)
    P1 = -0.5 * sP1; P3 = 0.5 * (1 - sP3)
    U = {0: -P1, 1: -Q * P3}
    for kk in range(2, 6):     # u_{-kk} = Q^{2-j} (u_j - 1 + Q^{j-1} u_{j-1}), j = 2 - kk
        j = 2 - kk
        U[kk] = Q**(2 - j) * (U[kk - 2] - 1 + Q**(j - 1) * U[kk - 1])
    V = {0: sV0, 1: -0.5 * Q * (1 - sV1)}
    for kk in range(0, 4):
        V[kk + 2] = (Q**2 + Q**(kk + 2)) * V[kk] - Q**(kk + 2)
    return dict(P1=P1, P3=P3, G1={0.5: g1a, 0.7j: g1b}, G3={0.5: g3a, 0.7j: g3b}, U=U, V=V)

def tgrid(m):
    t0 = min(0.004, 0.08 / m**2)
    return [t0 / 2**k for k in range(6)]

if __name__ == "__main__":
    t0 = time.time()
    preds = [predictions(z, m) for z, m in zip(Z, Mo)]
    cor113 = max(max(abs(p["F1"] + 2 * p["P1t"]), abs(p["F3"] - 2 * p["P3t"])) for p in preds)
    print("Corollary 113 at the 46 roots of order <= 12 (finite sums): max |F1(1/z) + 2 P1term|, |F3(1/z) - 2 P3term| = %.1e" % cor113)
    # the kernel against mpmath (h_n and (Q)_n separately, 60 digits) at two points
    import mpmath as mp
    mp.mp.dps = 60
    for (z, t) in ((1, 0.0005), (np.exp(2j * np.pi / 7), 0.0005)):
        Q = mp.mpc(z) * mp.exp(-mp.mpf(t)); s = 0; poch = mp.mpc(1); hp, hc = None, mp.mpc(1); Qn = mp.mpc(1)
        for n in range(int(80 / t) + 100):
            s += poch * Qn * Q * hc
            nh = 2 * hc if n == 0 else 2 * hc - (1 - Qn) * hp
            hp, hc = hc, nh; Qn *= Q; poch *= (1 - Qn)
        k = kernel(complex(Q), t)[0]
        print("  kernel against mpmath at z = %s, t = %g: sum (Q)_n Q^{n+1} h_n = %s vs %s, difference %.1e" % (mp.nstr(mp.mpc(z), 4), t, mp.nstr(s, 12), k, abs(complex(s) - k)))
    print("  [%.0f s]" % (time.time() - t0), flush=True)
    keys = [("P1 -> -F1(1/z) = 2 P1term", "P1", None, "F1", None, -1), ("P3 -> F3(1/z) = 2 P3term", "P3", None, "F3", None, 1)]
    for x in XS:
        keys += [("G1(x = %s), factor 1" % x, "G1", x, "G1", x, 1), ("G3(x = %s), factor 1" % x, "G3", x, "G3", x, 1)]
    for kk in range(6): keys.append(("u_{-%d} -> G(-z^-%d; 1/z)" % (kk, kk), "U", kk, "U", kk, 1))
    for kk in range(6): keys.append(("V_{-%d} -> F_{-%d}(z), factor 1" % (kk, kk), "V", kk, "Fv", kk, 1))
    errs = {key[0]: np.zeros(len(Z)) for key in keys}; raws = {key[0]: np.zeros(len(Z)) for key in keys}; halves = {key[0]: np.zeros(len(Z)) for key in keys}
    for i, (z, m) in enumerate(zip(Z, Mo)):
        ts = tgrid(m)
        vals = [evaluate_point(z, t) for t in ts]
        A = np.array([[t**p for p in range(4)] for t in ts])
        for (name, key, sub, pk, psub, sc) in keys:
            y = np.array([v[key] if sub is None else v[key][sub] for v in vals])
            L = np.linalg.lstsq(A, y, rcond=None)[0][0]
            P = sc * (preds[i][pk] if psub is None else preds[i][pk][psub])
            errs[name][i] = abs(L - P); raws[name][i] = abs(y[-1] - P); halves[name][i] = abs(L - P / 2)
    print("extrapolated limits (cubic in t through t = t0/2^k, k = 0..5, t0 = min(0.004, 0.08/m^2)) against the predicted values, all 46 roots of order <= 12:")
    for (name, *_ ) in keys:
        e = errs[name]; w = int(np.argmax(e))
        print("  %-28s max error %.1e (at order %d); raw error at the smallest t: max %.1e; |limit - prediction/2| >= %.2f" % (name, e.max(), Mo[w], raws[name].max(), halves[name].min()))
    print("  per order, max error of the P1 limit: %s" % ", ".join("%d: %.0e" % (m, max(errs[keys[0][0]][Mo == m])) for m in range(1, 13)))
    print("[%.0f s]" % (time.time() - t0))
