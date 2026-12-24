# 25b, Priority 1: v209 (the second Bringmann-Lovejoy-Rolen family as a vector).
# Own code from the definitions of v209 (and v95 Section 1 for Zwegers' functions):
#   p = 2k + 2, p' = 2k + 1, Q(r) = p r1^2 - p' r2^2, B(r, s) = 2p r1 s1 - 2p' r2 s2, b = (1/(4p), 1/(4p')).
#   For a class x and r = x + (n, nu): X = 4p r1, Y = 4p' r2 (integers),
#   w(r) = [p'|X| > p|Y|] + 1/2 [p'|X| = p|Y|] + [|X| < |Y|] + 1/2 [|X| = |Y|];
#   U_x = e(-B(x, b)) Phi_{x,b},  V_x = Phi_{x,0},  Phi_{x,c}(tau) = sqrt(v) sum_r w(r) e(Q(r) u + B(r, c)) K0(2 pi |Q(r)| v),
#   so the coefficient of U_x at the frequency m is sum_{Q(r) = m} w(r) (-1)^{n - nu}  (e(B((n, nu), b)) = (-1)^{n - nu}),
#   and that of V_x is sum_{Q(r) = m} w(r). Frequencies are stored as integers N = 16 p p' m.
#   Blocks: I u_{al,be} = U_(al/(2p), be/(2p')), 0 <= al <= p-1, be odd <= 2k-1;
#           II v_{j,l} = V_{j,l} - V_{j,2p'-l}; III w_{j,l} = U_{j,l} - (-1)^{(p'-l)/2} U_{j,2p'-l}, j odd <= 2p-1, l odd <= 2k-1
#   (class (j/(4p), l/(4p'))).
# The overall sign of Zwegers' sgn(t2 - t1) is taken as +1 (it does not enter any test below except M84 (b),
# where the sign is reported).
import math, sys, time
from fractions import Fraction
from collections import defaultdict
import numpy as np
import mpmath as mp

def coeffs_class(k, X0, Y0, twisted, T):
    """coefficients (dict N -> value in (1/2)Z, as Fraction) of U (twisted=True) or V for the class with
    X = X0 mod 4p, Y = Y0 mod 4p' (X0 = 4p x1, Y0 = 4p' x2), all lattice points with |Q| <= T/(16pp')
    (numpy enumeration; the weight w is decided in integers)"""
    p, pp = 2 * k + 2, 2 * k + 1
    mX, mY = 4 * p, 4 * pp
    Xmax = math.isqrt(int(T * p // (pp * (p - pp)))) + 2
    Ymax = math.isqrt(int(T // (p - pp))) + 2
    acc = defaultdict(int)          # twice the coefficient, as an integer
    def add(X, Y, region):
        N = pp * X * X - p * Y * Y
        if region == 1:
            keep = (p * np.abs(Y) <= pp * np.abs(X)) & (N <= T)
            w2 = np.where(p * np.abs(Y) == pp * np.abs(X), 1, 2)
        else:
            keep = (np.abs(X) <= np.abs(Y)) & (-N <= T)
            w2 = np.where(np.abs(X) == np.abs(Y), 1, 2)
        X, Y, N, w2 = X[keep], Y[keep], N[keep], w2[keep]
        if twisted:
            n = (X - X0) // mX; nu = (Y - Y0) // mY
            w2 = w2 * np.where((n - nu) % 2 == 0, 1, -1)
        uN, inv = np.unique(N, return_inverse=True)
        sums = np.bincount(inv, weights=w2).astype(np.int64)
        for a, b in zip(uN.tolist(), sums.tolist()):
            acc[a] += b
    Xs = np.arange(-(Xmax // mX + 2) * mX + (X0 % mX), Xmax + mX, mX, dtype=np.int64)
    Xs = Xs[np.abs(Xs) <= Xmax]
    Yr = np.arange(-(Xmax // mY + 2) * mY + (Y0 % mY), Xmax + mY, mY, dtype=np.int64)
    for chunk in np.array_split(Xs, max(1, len(Xs) // 200)):
        XX, YY = np.meshgrid(chunk, Yr[np.abs(Yr) <= pp * Xmax // p + mY], indexing="ij")
        add(XX.ravel(), YY.ravel(), 1)
    Ys = np.arange(-(Ymax // mY + 2) * mY + (Y0 % mY), Ymax + mY, mY, dtype=np.int64)
    Ys = Ys[np.abs(Ys) <= Ymax]
    Xr = np.arange(-(Ymax // mX + 2) * mX + (X0 % mX), Ymax + mX, mX, dtype=np.int64)
    for chunk in np.array_split(Ys, max(1, len(Ys) // 200)):
        YY, XX = np.meshgrid(chunk, Xr, indexing="ij")
        add(XX.ravel(), YY.ravel(), 2)
    return {N: Fraction(v, 2) for N, v in acc.items() if v != 0}

def combine(*terms):
    out = defaultdict(Fraction)
    for c, d in terms:
        for N, v in d.items():
            out[N] += c * v
    return {N: v for N, v in out.items() if v != 0}

def vector(k, T):
    """the three blocks as dicts of coefficients"""
    p, pp = 2 * k + 2, 2 * k + 1
    I, II, III = {}, {}, {}
    for al in range(p):
        for be in range(1, 2 * k, 2):
            I[(al, be)] = coeffs_class(k, 2 * al, 2 * be, True, T)      # X0 = 4p * al/(2p) = 2 al, Y0 = 2 be
    for j in range(1, 2 * p, 2):
        for l in range(1, 2 * k, 2):
            Va = coeffs_class(k, j, l, False, T); Vb = coeffs_class(k, j, 2 * pp - l, False, T)
            Ua = coeffs_class(k, j, l, True, T); Ub = coeffs_class(k, j, 2 * pp - l, True, T)
            II[(j, l)] = combine((1, Va), (-1, Vb))
            III[(j, l)] = combine((1, Ua), (-(-1)**((pp - l) // 2), Ub))
    return I, II, III

def k0series(coef, D, tau):
    u, v = tau.real, tau.imag
    s = mp.mpc(0)
    for N, c in coef.items():
        m = mp.mpf(N) / D
        s += float(c) * mp.besselk(0, 2 * mp.pi * abs(m) * v) * mp.exp(2j * mp.pi * m * u)
    return mp.sqrt(v) * s

def check_219(k, taus):
    """Theorem 219 (a), (c), (d) at points tau: validates the construction (signs, weights, classes)"""
    p, pp = 2 * k + 2, 2 * k + 1
    D = 16 * p * pp
    I, II, III = vector(k, 12 * D)      # |m| <= 12 is plenty at Im tau ~ 1
    js = list(range(1, 2 * p, 2)); ls = list(range(1, 2 * k, 2)); bes = ls; als = list(range(p))
    worst = 0
    for tau in taus:
        tau = mp.mpc(tau); st = -1 / tau
        uv = {key: k0series(c, D, st) for key, c in I.items()}
        vv = {key: k0series(c, D, tau) for key, c in II.items()}
        for (al, be) in I:
            rhs = 2 / mp.sqrt(p * pp) * mp.fsum(mp.cos(mp.pi * al * j / (2 * p)) * mp.cos(mp.pi * be * l / (2 * pp)) * vv[(j, l)] for j in js for l in ls)
            worst = max(worst, abs(uv[(al, be)] - rhs))
        wv = {key: k0series(c, D, tau) for key, c in III.items()}
        ws = {key: k0series(c, D, st) for key, c in III.items()}
        for (j, l) in III:
            def K2(l1, l2):
                sg = (-1)**((pp - l1) // 2 + (l2 - 1) // 2)
                return mp.cos(mp.pi * l1 * l2 / (4 * pp)) - sg * mp.sin(mp.pi * l1 * l2 / (4 * pp))
            rhs = 2 / mp.sqrt(p * pp) * mp.fsum(mp.cos(mp.pi * j * j2 / (4 * p)) * K2(l, l2) * wv[(j2, l2)] for j2 in js for l2 in ls)
            worst = max(worst, abs(ws[(j, l)] - rhs))
        # (d): u(tau + 1) = e(Q(a)) u(tau)
        for (al, be), c in I.items():
            lhs = k0series(c, D, tau + 1); rhs = mp.exp(2j * mp.pi * (mp.mpf(al**2) / (4 * p) - mp.mpf(be**2) / (4 * pp))) * k0series(c, D, tau)
            worst = max(worst, abs(lhs - rhs))
    return worst

def rank_mod(rows, P=2**31 - 1):
    """rank of a list of dicts (column -> Fraction) modulo P"""
    cols = sorted(set(c for r in rows for c in r))
    idx = {c: i for i, c in enumerate(cols)}
    M = np.zeros((len(rows), len(cols)), dtype=np.int64)
    for i, r in enumerate(rows):
        for c, v in r.items():
            M[i, idx[c]] = (v.numerator % P) * pow(v.denominator, -1, P) % P
    rk = 0; ncol = M.shape[1]
    for c in range(ncol):
        piv = None
        for r in range(rk, M.shape[0]):
            if M[r, c] % P: piv = r; break
        if piv is None: continue
        M[[rk, piv]] = M[[piv, rk]]
        inv = pow(int(M[rk, c]), -1, P)
        M[rk] = (M[rk] * inv) % P
        nz = np.nonzero(M[:, c])[0]
        for r in nz:
            if r != rk:
                M[r] = (M[r] - M[r, c] * M[rk]) % P
        rk += 1
        if rk == M.shape[0]: break
    return rk

if __name__ == "__main__":
    mp.mp.dps = 20
    t0 = time.time()
    print("== Theorem 219 (a), (c), (d) on my K0-series (a check of the construction), tau = 0.3 + 0.9i, -0.4 + 1.1i ==")
    for k in (1, 2, 3):
        print("  k = %d: largest |lhs - rhs| = %s" % (k, mp.nstr(check_219(k, [0.3 + 0.9j, -0.4 + 1.1j]), 3)), flush=True)
    print("  [%.0f s]" % (time.time() - t0))

    print("== Corollary 72 (b): no u_{al,be} vanishes; Observation M84 (a): rank of the 6k(k+1) coefficient vectors ==")
    for k in range(1, 9):
        p, pp = 2 * k + 2, 2 * k + 1
        D = 16 * p * pp
        T = 4 * D if k <= 4 else (6 * D if k <= 6 else 16 * D)
        I, II, III = vector(k, T)
        zero_u = [key for key, c in I.items() if not c]
        first_nz = max(min(abs(N) for N in c) for c in I.values() if c) / D
        rows = list(I.values()) + [combine((1, II[key]), (1, III[key])) for key in II] + [combine((1, II[key]), (-1, III[key])) for key in II]
        line = "  k = %d: %d functions; u_{al,be} = 0 for %s; largest smallest |frequency| of a u: %s" % (k, len(rows), zero_u if zero_u else "none", Fraction(first_nz).limit_denominator(10**6))
        if True:
            rk = rank_mod(rows)
            line += "; rank of the coefficients with |Q| <= %d modulo 2^31-1: %d (needed %d)" % (T // D, rk, 6 * k * (k + 1))
        print(line + " [%.0f s]" % (time.time() - t0), flush=True)
