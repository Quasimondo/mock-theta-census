# 25b, Priority 1: v209 Observation M84 (b) to |n| <= 1920 (twice the text), and Theorem 220 numerically.
#  M84 (b), k = 1: u_(2,1) has T(n) at n/6; u_(1,1) = 1/2 sqrt(v) sum_{n = 1 (48)} chi(n) T(n) K0(..) e(-n u/48),
#  u_(3,1) the same with n = 25 (48); chi(n) = +1 for n = 1, 25 and -1 for n = 49, 73 mod 96.
#  T(n): q^{1/24} sigma(q) = sum_{n>0} T(n) q^{n/24}, q^{-1/24} sigma*(q) = sum_{n<0} T(n) q^{|n|/24},
#  sigma = sum q^{n(n+1)/2}/(-q;q)_n, sigma* = 2 sum_{n>=1} (-1)^n q^{n^2}/(q;q^2)_n (Andrews-Dyson-Hickerson; v204).
#  Theorem 220: F_g(x) = sum_{m>0} c(m) e(mx) (Im x > 0), = -sum_{m<0} c(m) e(mx) (Im x < 0); at x0 the
#  expansions from above and below coincide. Test: F_g at x0 + eps e^{i theta} for several eps and theta above
#  and below; fit F = L + a (x - x0) + b (x - x0)^2 + c (x - x0)^3 by least squares (25 points per side) on each side; compare L and a.
import math, time
from fractions import Fraction
import numpy as np
import mpmath as mp
from blr209 import vector, combine, coeffs_class

def series_T(N):
    """T(n) for |n| <= 24 N + 1 via sigma, sigma* to q^N"""
    def mulpoly(a, b):
        r = [0] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j in range(N + 1 - i): r[i + j] += x * b[j]
        return r
    sig = [0] * (N + 1)
    m = 0
    while m * (m + 1) // 2 <= N:
        t = [0] * (N + 1); t[m * (m + 1) // 2] = 1
        for kk in range(1, m + 1):
            for nn in range(kk, N + 1): t[nn] -= t[nn - kk]       # divide by (1 + q^kk)
        sig = [a + b for a, b in zip(sig, t)]; m += 1
    sgs = [0] * (N + 1)
    m = 1
    while m * m <= N:
        t = [0] * (N + 1); t[m * m] = 2 * (-1)**m
        for kk in range(m):
            d = 2 * kk + 1
            for nn in range(d, N + 1): t[nn] += t[nn - d]         # divide by (1 - q^{2kk+1})
        sgs = [a + b for a, b in zip(sgs, t)]; m += 1
    T = {}
    for e in range(N + 1):
        T[24 * e + 1] = sig[e]
        if e >= 1: T[-(24 * e - 1)] = sgs[e]
    return T

if __name__ == "__main__":
    t0 = time.time()
    k = 1; p, pp = 4, 3; D = 16 * p * pp   # 192
    nmax = 1920
    I, II, III = vector(k, (nmax // 6 + 2) * D)
    T = series_T(nmax // 24 + 2)
    # u_(2,1): frequency n/6 -> N = 32 n
    bad = 0; cnt = 0
    for n, Tn in T.items():
        if abs(n) > nmax: continue
        c = I[(2, 1)].get(32 * n, 0); cnt += 1
        if c != Tn: bad += 1
    # sign check on all other frequencies of u_(2,1): must be of the form 32 n with n = 1 mod 24
    extra = [N for N in I[(2, 1)] if not (N % 32 == 0 and (N // 32) % 24 == 1) and abs(N) <= 32 * nmax]
    print("M84 (b): u_(2,1) coefficient at n/6 equals T(n) for %d of %d n with |n| <= %d; other frequencies present: %d" % (cnt - bad, cnt, nmax, len(extra)))
    for (al, res) in ((1, 1), (3, 25)):
        bad = 0; cnt = 0; sgnv = set()
        for n, Tn in T.items():
            if abs(n) > nmax or n % 48 != res: continue
            chi = 1 if n % 96 in (1, 25) else -1
            want = Fraction(chi * Tn, 2)
            got = I[(al, 1)].get(-4 * n, 0)       # frequency -n/48 -> N = -4 n
            cnt += 1
            if got != want:
                if got == -want: sgnv.add(-1)
                bad += 1
            else: sgnv.add(1)
        extra = [N for N in I[(al, 1)] if not (N % 4 == 0 and (-N // 4) % 48 == res) and abs(N) <= 4 * nmax]
        print("M84 (b): u_(%d,1) at -n/48 equals chi(n) T(n)/2 for %d of %d n = %d (48), |n| <= %d; other frequencies: %d" % (al, cnt - bad, cnt, res, nmax, len(extra)))
    print("  [%.0f s]" % (time.time() - t0), flush=True)

    # ---------------- Theorem 220 ----------------
    print("== Theorem 220: expansions at x0 from above and below ==")
    mp.mp.dps = 30
    for k in (1, 2, 3):
        p, pp = 2 * k + 2, 2 * k + 1; D = 16 * p * pp
        for (x0, c) in ((Fraction(0), 1), (Fraction(1, 2), 2), (Fraction(1, 3), 3)):
            # distance: the term x^-1 W F(-1/x) of the proof is e^{-2 pi m_min Im(-1/x)}-small with m_min = 1/(16pp')
            # only if eps << 2 pi/(16 pp' c^2); take e^{-35} at the farthest point (theta = pi/4)
            eps0 = 2 * math.pi * 0.7 / (35 * D * c**2)
            mmax = 40 / (2 * math.pi * eps0 * 0.4 * 0.7)     # e^{-2 pi m Im x} < e^{-40} at the nearest point used
            T = int(mmax * D) + D
            # u_(2k,1) (the form of F_2(k, 1), v204 Corollary 67) and v + w at (j, l) = (1, 1)
            cu = coeffs_class(k, 4 * k, 2, True, T)
            Va = coeffs_class(k, 1, 1, False, T); Vb = coeffs_class(k, 1, 2 * pp - 1, False, T)
            Ua = coeffs_class(k, 1, 1, True, T); Ub = coeffs_class(k, 1, 2 * pp - 1, True, T)
            vw = combine((1, Va), (-1, Vb), (1, Ua), (-(-1)**((pp - 1) // 2), Ub))
            funcs = {"u_(%d,1)" % (2 * k): cu, "v+w_(1,1)": vw}
            for name, coef in funcs.items():
                Ns = np.array(sorted(coef)); cs = np.array([float(coef[N]) for N in Ns]); ms = Ns / D
                pos = ms > 0; neg = ms < 0
                def F(x):
                    if x.imag > 0:
                        return np.sum(cs[pos] * np.exp(2j * np.pi * ms[pos] * x))
                    return -np.sum(cs[neg] * np.exp(2j * np.pi * ms[neg] * x))
                xs_up = [complex(float(x0), 0) + eps0 * s * np.exp(1j * th) for s in (0.4, 0.55, 0.7, 0.85, 1.0) for th in (np.pi / 4, 3 * np.pi / 8, np.pi / 2, 5 * np.pi / 8, 3 * np.pi / 4)]
                xs_dn = [complex(float(x0), 0) + eps0 * s * np.exp(-1j * th) for s in (0.4, 0.55, 0.7, 0.85, 1.0) for th in (np.pi / 4, 3 * np.pi / 8, np.pi / 2, 5 * np.pi / 8, 3 * np.pi / 4)]
                def fit(xs):
                    A = np.array([[1, (x - float(x0)), (x - float(x0))**2, (x - float(x0))**3] for x in xs]); b = np.array([F(x) for x in xs])
                    sol, res, rk, sv = np.linalg.lstsq(A, b, rcond=None)
                    return sol, np.max(np.abs(A @ sol - b))
                (su, ru), (sd, rd) = fit(xs_up), fit(xs_dn)
                print("  k = %d, x0 = %s, eps0 = %.1e, |m| <= %.0f, %-10s: L above %+.8f%+.8fi, below %+.8f%+.8fi, |diff| %.1e; slope above %+.4f%+.4fi, below %+.4f%+.4fi; fit residuals %.0e, %.0e"
                      % (k, x0, eps0, mmax, name, su[0].real, su[0].imag, sd[0].real, sd[0].imag, abs(su[0] - sd[0]), su[1].real, su[1].imag, sd[1].real, sd[1].imag, ru, rd), flush=True)
    print("[%.0f s]" % (time.time() - t0))
