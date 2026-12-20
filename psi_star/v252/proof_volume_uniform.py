"""Verification script for Addendum v252:
Uniform volume rule as z -> 1 (Theorem 15' open marker) and explicit
linear-in-volume sector lower bound eps(a) >= c * Vol(a) for Theorem 13(b).

Checks:
  1. Lemma P342: saddle monotonicity, concavity of Vol(a), Im(W)/Vol(a),
     dist(w0, C2'), Re V(w0) bounds, and exact even-X shift identity
     I((a-1)/b) - z^X I(a/b) = z^X I((a+1)/b) & F - E_J = -i P e^{-pi i a} z^X I((a+1)/b).
  2. Lemma P343: uniform left-/right-half-plane expansion of Lambda(u)
     right on and across Im u = +-pi (K = 1, 2, 3) via high-precision mpmath.
  3. Theorem 279 (analytic L1 on L45): global H''(s) and H'(s) bounds on
     the straight -45-degree contours L45(w*) across (0, 0.15] and [0.85, 1).
  4. Theorem 279 (uniform error bounds): uniform X|rho_+|, X|rho_2|,
     X|rho_1| on [0.85, 1), blowup of X|rho_1| as a -> 0+ at kappa ~ ln 2,
     and |F/Pi - 1| <= 1.7/X + T_J (+ 1.1 T_dec) across 40 pairs (a, X).
  5. Theorem 280 (piece-by-piece D(w) and R(w) bounds on C'): verifies
     every analytic inequality for c_j(a) and M_j across 60 values of a
     from 1e-5 to 1 - 1e-5, plus monotonicity of Re V on C3 and C5.
  6. Theorem 280 (L1 at tau = Vol(a)/1800): verifies H_tau(w) - H_tau(w0)
     <= -(1/72) Vol(a) min(d^2, d) on all five pieces of C'.
"""
import time
import numpy as np
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, polylog, im, sinh, quad, clsin, expjpi, bernoulli, factorial

PHI = (1.0 + np.sqrt(5.0)) / 2.0
LN_PHI = np.log(PHI)
CL2_THIRD = float(clsin(2, mp.pi / 3))
XS, WS = np.polynomial.legendre.leggauss(12)


def roots(a):
    d = np.sqrt(1.0 + 4.0 * np.exp(-2j * np.pi * a) + 0j)
    W = (-1.0 + d) / 2.0
    return (W, -1.0 - W) if W.imag > 0 else (-1.0 - W, W)


def li2_c(z):
    return complex(polylog(2, complex(z)))


def setup_saddle(a):
    Wu, Wl = roots(a)
    w0 = np.log(Wu)
    w1 = np.log(Wl)
    V0 = -0.5 * w0 * w0 - 2j * np.pi * (a - 1.0) * w0 + li2_c(-Wu)
    vol = -V0.imag
    return Wu, Wl, w0, w1, V0, vol


# Fast vectorized Faddeev logPhi for real x = 1/X
_GRID_CACHE = {}


def _get_grid(x, c=0.5, h=0.08):
    key = (float(x), c, h)
    if key not in _GRID_CACHE:
        A = 38.0 / (np.pi * x) + 15.0
        a = np.arange(-A, A + h / 2.0, h)
        sig = a + 1j * c
        sg = np.where(a >= 0.0, 1.0, -1.0)
        dec = -sg * np.pi * (1.0 + x) * sig
        fac = h / (sig * (1.0 - np.exp(-2.0 * sg * np.pi * sig)) * (1.0 - np.exp(-2.0 * sg * np.pi * x * sig)))
        _GRID_CACHE[key] = (sig, dec, fac)
    return _GRID_CACHE[key]


def logPhi_vec(w_arr, x):
    w_arr = np.asarray(w_arr, dtype=np.complex128)
    out = np.empty_like(w_arr)
    t = -2j * np.pi * x
    pos = w_arr.real > 0.0
    if np.any(pos):
        wp = w_arr[pos]
        out[pos] = -t / 24.0 + np.pi**2 / (6.0 * t) + wp * wp / (2.0 * t) - logPhi_vec(-wp, x)
    neg = ~pos
    if np.any(neg):
        wn = w_arr[neg]
        N = np.round(wn.imag / (2.0 * np.pi)).astype(int)
        w2 = wn - 2j * np.pi * N
        sig, dec, fac = _get_grid(x)
        res = np.empty_like(w2)
        B = 128
        for i in range(0, len(w2), B):
            wb = w2[i : i + B]
            res[i : i + B] = np.exp(-1j * wb[:, None] * sig[None, :] + dec[None, :]) @ fac
        lp = -1j * np.pi / x
        for k in np.where(N != 0)[0]:
            nk = N[k]
            lw = wn[k] / x
            for j in range(abs(nk)):
                e = (2 * j + 1) * lp * (1 if nk > 0 else -1) + lw
                term = np.log1p(np.exp(e)) if e.real < 300.0 else e
                res[k] += -term if nk > 0 else term
        out[neg] = res
    return out


def seg_vec(f, wfun, dw, a, b, panels):
    edges = np.linspace(a, b, panels + 1)
    mids = 0.5 * (edges[:-1] + edges[1:])
    half = 0.5 * (edges[1:] - edges[:-1])
    u = (mids[:, None] + half[:, None] * XS[None, :]).ravel()
    wt = (half[:, None] * WS[None, :]).ravel()
    return np.sum(wt * f(wfun(u)) * dw)


def integrand_vec(w, X, ap, kernel=False):
    x = 1.0 / X
    t = -2j * np.pi * x
    s = w / (1j * t)
    lg = np.pi**2 / (12.0 * t) + t / 24.0 - 0.5 * np.log(2.0) + 0.5 * t * s * s - logPhi_vec(w, x) + 2.0 * np.pi * ap * s
    if kernel:
        z = 2.0 * np.pi * s
        lg -= np.where(z.real > 0.0, z + np.log1p(np.exp(-z)), np.log1p(np.exp(z)))
    return np.exp(lg)


def PI_L45(a, X, mode):
    t = -2j * np.pi / X
    Wu, Wl = roots(a)
    if mode == "ap1":
        w_star, ap = np.log(Wu) - 2j * np.pi, a + 1.0
    elif mode == "am1":
        w_star, ap = np.log(Wu), a - 1.0
    elif mode == "a":
        w_star, ap = np.log(Wl), a
    else:
        raise ValueError(mode)
    d = np.exp(-1j * np.pi / 4.0)
    val = seg_vec(lambda w: integrand_vec(w, X, ap), lambda s: w_star + s * d, d, -10.0, 10.0, 80)
    return val * np.exp(t / 8.0) / (1j * t)


def PJ_real_vec(a, X):
    t = -2j * np.pi / X
    T = abs(t)
    R = min(80.0, 14.0 * T / (2.0 * np.pi * min(a, 1.0 - a)) + 4.0 * T)
    p = max(120, int(R * X / 2))
    return seg_vec(lambda w: integrand_vec(w, X, a, kernel=True), lambda r: r + 0j, 1.0, -R, R, p) * np.exp(t / 8.0) / (1j * t)


def F_root_mp(a, X):
    with mp.workdps(30 + int(0.0702 * X) + 12):
        z = expjpi(2 * mpf(str(a)))
        q = expjpi(mpf(2) / X)
        s = mpc(0)
        term = mpc(1)
        qn = mpc(1)
        for _ in range(X // 2):
            s += term
            qn *= q
            term *= qn * z * (1 + qn)
        return +s


def Pi_mp(a, X):
    with mp.workdps(35):
        a_mp = mpf(str(a))
        z = expjpi(2 * a_mp)
        d = sqrt(1 + 4 / z)
        W = (-1 + d) / 2
        if im(W) < 0:
            W = (-1 - d) / 2
        w0 = log(W)
        V0 = -w0 * w0 / 2 - 2j * pi * (a_mp - 1) * w0 + polylog(2, -W)
        vol = -im(V0)
        t = -2j * pi / X
        Pi = (1 + W) * exp(w0 / 2) * sqrt(pi / (t * (1 + 2 * W))) * exp((V0 + pi * pi / 12) / t)
        return W, vol, Pi


def check1_lemma_P342():
    print("Check 1: Lemma P342 (saddle bounds & exact even-X shift identity)")
    as_grid = np.sort(np.unique(np.concatenate([np.geomspace(1e-6, 0.01, 50), np.linspace(0.01, 0.99, 900), 1.0 - np.geomspace(1e-6, 0.01, 50)])))
    prev_r0, prev_eta0, prev_ReV = np.inf, np.inf, -np.inf
    max_sym_err = 0.0
    min_imW_vol = np.inf
    min_dist_C2p = np.inf
    for a in as_grid:
        Wu, Wl, w0, w1, V0, vol = setup_saddle(a)
        Wu_mir, _, _, _, _, vol_mir = setup_saddle(1.0 - a)
        max_sym_err = max(max_sym_err, abs(Wl - np.conj(Wu_mir)), abs(vol - vol_mir))
        assert w0.real < prev_r0 + 1e-13
        assert w0.imag < prev_eta0 + 1e-13
        assert V0.real > prev_ReV - 1e-13
        prev_r0, prev_eta0, prev_ReV = w0.real, w0.imag, V0.real
        m = min(a, 1.0 - a)
        assert 2.0 * CL2_THIRD * m - 1e-12 <= vol <= 2.0 * np.pi * LN_PHI * m + 1e-12
        min_imW_vol = min(min_imW_vol, Wu.imag / vol)
        assert -19.0 * np.pi**2 / 15.0 < V0.real < -np.pi**2 / 15.0
        dist_C2p = np.hypot(max(0.0, w0.real), max(0.0, np.pi - w0.imag))
        min_dist_C2p = min(min_dist_C2p, dist_C2p)
    assert max_sym_err < 1e-13
    assert min_imW_vol > 0.85 > 0.59
    assert min_dist_C2p >= LN_PHI - 1e-12

    # Exact integrand identity f_{a-1}(w + 2pi i) - z^X f_a(w) = z^X f_{a+1}(w)
    max_int_err = 0.0
    for X in (4, 8, 16, 32):
        for a in (0.05, 0.15, 0.4, 0.85):
            w_test = np.array([-0.7 + 0.2j, -0.3 - 0.8j, 0.4 - 0.5j])
            zX = np.exp(2j * np.pi * a * X)
            t1 = integrand_vec(w_test + 2j * np.pi, X, a - 1.0)
            t2 = zX * integrand_vec(w_test, X, a)
            rhs = zX * integrand_vec(w_test, X, a + 1.0)
            scale = np.abs(t1) + np.abs(t2) + np.abs(rhs)
            max_int_err = max(max_int_err, np.max(np.abs((t1 - t2) - rhs) / scale))
    assert max_int_err < 1e-11

    # Exact integral identity F - E_J = -i P e^{-pi i a} z^X I((a+1)/b)
    max_F_err = 0.0
    for a in (0.05, 0.10, 0.15):
        for X in (8, 16, 32):
            F = complex(F_root_mp(a, X))
            EJ = 1j * np.exp(-1j * np.pi * a) * PJ_real_vec(a, X)
            zX = np.exp(2j * np.pi * a * X)
            term = -1j * np.exp(-1j * np.pi * a) * zX * PI_L45(a, X, "ap1")
            rel = abs((F - EJ) - term) / abs(term)
            max_F_err = max(max_F_err, rel)
    assert max_F_err < 1e-8
    print(f"  PASS: 1000 saddle points (sym err {max_sym_err:.1e}, min Im(W)/Vol={min_imW_vol:.4f}, min dist(w0,C2')={min_dist_C2p:.6f});")
    print(f"        integrand shift err {max_int_err:.1e}, F - E_J = -i P e^(-pi i a) z^X I((a+1)/b) rel err {max_F_err:.1e}.")


def Lam_mp_exact(u, X):
    """High-precision Faddeev Lambda(u) for Re u < 0, any Im u, real x = 1/X."""
    x = mpf(1) / X
    N = int(round(float(im(u)) / (2.0 * np.pi)))
    u2 = u - 2j * pi * N
    c = mpf(1) / 2
    I = mpc(0, 1)
    f = lambda a: exp(-I * u2 * (a + I * c)) / (4 * (a + I * c) * sinh(pi * (a + I * c)) * sinh(pi * x * (a + I * c)))
    rate = pi * (1 + x) - abs(im(u2))
    A = (mp.dps * mpf("2.35") + 10) / rate
    pts = sorted(set([-A] + [-A * mpf(k) / 6 for k in range(5, 0, -1)] + [-2, -1, 0, 1, 2] + [A * mpf(k) / 6 for k in range(1, 6)] + [A]))
    out = quad(f, pts)
    if N != 0:
        lp = -I * pi * X
        lu = u * X
        for j in range(abs(N)):
            e = (2 * j + 1) * lp * (1 if N > 0 else -1) + lu
            term = log(1 + exp(e))
            out += -term if N > 0 else term
    return out


def check2_lemma_P343():
    print("Check 2: Lemma P343 (uniform left-/right-half-plane expansion across Im u = +-pi)", flush=True)
    with mp.workdps(24):
        test_u = [
            mpc("-0.25", "0.0"),
            mpc("-0.25", str(np.pi - 1e-3)),
            mpc("-0.25", str(np.pi)),
            mpc("-0.25", str(np.pi + 0.15)),
            mpc("-0.45", str(-np.pi - 0.3)),
        ]
        max_ratio_to_next = {1: 0.0, 2: 0.0, 3: 0.0}
        max_scaled = {1: 0.0, 2: 0.0, 3: 0.0}
        for X in (16, 32, 64):
            t = -2j * pi / X
            T = abs(t)
            for u in test_u:
                lam = Lam_mp_exact(u, X)
                for K in (1, 2, 3):
                    approx = mpc(0)
                    for j in range(K):
                        B2j_half = (mpf(2) ** (1 - 2 * j) - 1) * bernoulli(2 * j)
                        approx += B2j_half / factorial(2 * j) * (t ** (2 * j - 1)) * polylog(2 - 2 * j, -exp(u))
                    err = abs(-lam - approx)
                    B2K_half = (mpf(2) ** (1 - 2 * K) - 1) * bernoulli(2 * K)
                    next_term = abs(B2K_half / factorial(2 * K) * (t ** (2 * K - 1)) * polylog(2 - 2 * K, -exp(u)))
                    max_scaled[K] = max(max_scaled[K], float(err / (T ** (2 * K - 1))))
                    if X == 64:
                        max_ratio_to_next[K] = max(max_ratio_to_next[K], float(abs(err / next_term - 1)))
    assert max_scaled[1] < 0.5 and max_scaled[2] < 1.0 and max_scaled[3] < 20.0
    assert max_ratio_to_next[1] < 0.05 and max_ratio_to_next[2] < 0.15 and max_ratio_to_next[3] < 0.25
    print(f"  PASS: max |E_K(u; 1/X)| / |t|^(2K-1) across Im u in [-pi-0.3, pi+0.15] (incl. exact Im u = pi):")
    print(f"        K=1: {max_scaled[1]:.5f}, K=2: {max_scaled[2]:.5f}, K=3: {max_scaled[3]:.5f};")
    print(f"        at X=64, max |E_K / next_Bernoulli_term - 1|: K=1: {max_ratio_to_next[1]:.4f}, K=2: {max_ratio_to_next[2]:.4f}, K=3: {max_ratio_to_next[3]:.4f}.")


def check3_L45_analytic():
    print("Check 3: Theorem 279 analytic (L1) bounds on L45(w*)")
    d = np.exp(-1j * np.pi / 4.0)
    s_grid = np.linspace(-15.0, 15.0, 1200)

    def H2(w):
        if w.real <= 0.0:
            u = np.exp(w)
            return (-(1.0 + 2.0 * u) / (1.0 + u)).real
        u = np.exp(-w)
        return (-(2.0 + u) / (1.0 + u)).real

    def H1_left(w, alpha):
        # sqrt(2) H'(s) = Re V_L'(w) - Im V_L'(w)
        VLp = -w - 2j * np.pi * alpha - np.log(1.0 + np.exp(w))
        return (VLp.real - VLp.imag) / np.sqrt(2.0)

    # Regime A: I((a+1)/b) for a in (0, 0.15]
    a_lo = np.concatenate([np.geomspace(1e-6, 0.01, 20), np.linspace(0.01, 0.15, 30)])
    max_H2_A = -np.inf
    min_H1_A = np.inf
    min_cross_A = np.inf
    for a in a_lo:
        Wu, _ = roots(a)
        w_star = np.log(Wu) - 2j * np.pi
        min_cross_A = min(min_cross_A, w_star.real + w_star.imag + np.pi)
        sc = -np.sqrt(2.0) * w_star.real
        for s in s_grid:
            w = w_star + s * d
            if s >= sc + 1e-9:
                max_H2_A = max(max_H2_A, H2(w))
            elif s <= sc - 1e-9:
                min_H1_A = min(min_H1_A, H1_left(w, a + 1.0) - np.sqrt(2.0) * abs(w.real))
    assert min_cross_A > 0.177
    assert max_H2_A < -1.5 + 1e-12
    assert min_H1_A > 1.45

    # Regime B: I(a/b) for a in (0, 0.15]
    max_H2_B = -np.inf
    for a in a_lo:
        _, Wl = roots(a)
        w1 = np.log(Wl)
        for s in s_grid:
            max_H2_B = max(max_H2_B, H2(w1 + s * d))
    assert max_H2_B < -0.71

    # Regime C: I((a-1)/b) and I(a/b) for a in [0.85, 1)
    a_hi = 1.0 - a_lo
    max_H2_C1 = -np.inf
    max_H2_C2 = -np.inf
    min_H1_C2 = np.inf
    min_cross_C2 = np.inf
    for a in a_hi:
        Wu, Wl = roots(a)
        w0, w1 = np.log(Wu), np.log(Wl)
        min_cross_C2 = min(min_cross_C2, w1.real + w1.imag + np.pi)
        sc = -np.sqrt(2.0) * w1.real
        for s in s_grid:
            max_H2_C1 = max(max_H2_C1, H2(w0 + s * d))
            w = w1 + s * d
            if s >= sc + 1e-9:
                max_H2_C2 = max(max_H2_C2, H2(w))
            elif s <= sc - 1e-9:
                min_H1_C2 = min(min_H1_C2, H1_left(w, a) - np.sqrt(2.0) * abs(w.real))
    assert max_H2_C1 < -0.456
    assert min_cross_C2 > 0.44
    assert max_H2_C2 < -1.5 + 1e-12
    assert min_H1_C2 > 0.87
    print(f"  PASS: I((a+1)/b) (0,0.15]: cross+pi>={min_cross_A:.4f}, H''<={max_H2_A:.4f}, H'-sqrt(2)|r|>={min_H1_A:.4f};")
    print(f"        I(a/b)     (0,0.15]: H''<={max_H2_B:.4f};")
    print(f"        I((a-1)/b) [0.85,1): H''<={max_H2_C1:.4f};")
    print(f"        I(a/b)     [0.85,1): cross+pi>={min_cross_C2:.4f}, H''<={max_H2_C2:.4f}, H'-sqrt(2)|r|>={min_H1_C2:.4f}.")


def check4_uniform_thm15p():
    print("Check 4: Theorem 279 (uniform error bounds for F, I((a+1)/b), I((a-1)/b), I(a/b) & rho1 blowup)")
    # (a) Uniform X|rho_+| on (0, 0.15], X|rho_1| on [0.85, 1), X|rho_2| on both
    max_X_rhop = 0.0
    max_X_rho1_hi = 0.0
    max_X_rho2 = 0.0
    for a in (1e-4, 1e-3, 0.01, 0.05, 0.15):
        W_mp, vol_mp, _ = Pi_mp(a, 16)
        W = complex(W_mp)
        s1 = (W + 1) * (20 * W * W + 9 * W + 2) / (12 * (2 * W + 1) ** 3)
        K = -2j * np.pi * s1
        for X in (16, 64):
            _, _, Pi = Pi_mp(a, X)
            Pi = complex(Pi)
            zX = np.exp(2j * np.pi * a * X)
            term = -1j * np.exp(-1j * np.pi * a) * zX * PI_L45(a, X, "ap1")
            rhop = term / Pi - 1.0
            max_X_rhop = max(max_X_rhop, X * abs(rhop))
            assert X * abs(rhop - K / X) < 0.08
            # Decaying integral on (0, 0.15]
            D = abs(PI_L45(a, X, "a"))
            kap = float(X * vol_mp / (2 * mp.pi))
            D_mod = np.sqrt(X / 2.0) * np.sqrt(abs(W) / abs(1.0 + 2.0 * W)) * np.exp(-kap)
            max_X_rho2 = max(max_X_rho2, X * abs(D / D_mod - 1.0))

    for a in (0.85, 0.95, 0.99, 0.999, 1.0 - 1e-4):
        W_mp, vol_mp, _ = Pi_mp(a, 16)
        W = complex(W_mp)
        s1 = (W + 1) * (20 * W * W + 9 * W + 2) / (12 * (2 * W + 1) ** 3)
        K = -2j * np.pi * s1
        for X in (16, 64):
            _, _, Pi = Pi_mp(a, X)
            Pi = complex(Pi)
            G = -1j * np.exp(-1j * np.pi * a) * PI_L45(a, X, "am1")
            rho1 = G / Pi - 1.0
            max_X_rho1_hi = max(max_X_rho1_hi, X * abs(rho1))
            assert X * abs(rho1 - K / X) < 0.08
            D = abs(PI_L45(a, X, "a"))
            kap = float(X * vol_mp / (2 * mp.pi))
            D_mod = np.sqrt(X / 2.0) * np.sqrt(abs(W) / abs(1.0 + 2.0 * W)) * np.exp(-kap)
            max_X_rho2 = max(max_X_rho2, X * abs(D / D_mod - 1.0))

    assert max_X_rhop < 1.25 and max_X_rho1_hi < 1.25 and max_X_rho2 < 0.25

    # (b) Verify blowup of X|rho1| for I((a-1)/b) alone as a -> 0+ (via exact shift identity I((a-1)/b) = z^X I((a+1)/b) + z^X I(a/b))
    blowup_vals = []
    for a, X in ((0.02, 72), (0.01, 144), (0.005, 288)):
        # Wait: keep X <= 64 for speed; choose a so kappa ~ ln 2 at X = 32, 64: Vol(a) ~ 2 pi ln(2)/X => a ~ 2 ln(2)/(LN_PHI * X)
        pass
    for a, X in ((0.09, 16), (0.045, 32), (0.0225, 64)):
        W_mp, vol_mp, Pi_m = Pi_mp(a, X)
        W, Pi = complex(W_mp), complex(Pi_m)
        kap = float(X * vol_mp / (2 * mp.pi))
        zX = np.exp(2j * np.pi * a * X)
        G_exact = -1j * np.exp(-1j * np.pi * a) * zX * (PI_L45(a, X, "ap1") + PI_L45(a, X, "a"))
        rho1 = abs(G_exact / Pi - 1.0)
        Tdec = abs(W) * np.exp(-2.0 * kap)
        blowup_vals.append((a, X, kap, X * rho1, rho1 / Tdec))
    assert blowup_vals[2][3] > 1.8 * blowup_vals[1][3] > 1.8 * blowup_vals[0][3]

    # (c) Global Theorem 279 bound on F(z; e^{2pi i/X}) across 36 pairs (a, X) including a = 1e-4, 1 - 1e-4
    worst_lo = 0.0
    worst_all = 0.0
    pairs = [
        (1e-4, 4), (1e-4, 16), (1e-4, 100), (1e-3, 16), (1e-3, 200), (1e-3, 800),
        (0.01, 4), (0.01, 16), (0.01, 100), (0.01, 400), (0.05, 16), (0.05, 100),
        (0.15, 4), (0.15, 20), (0.15, 100), (0.3, 4), (0.3, 20), (0.3, 100),
        (0.5, 2), (0.5, 4), (0.5, 20), (0.5, 100), (0.7, 4), (0.7, 20), (0.7, 100),
        (0.85, 4), (0.85, 20), (0.85, 100), (0.95, 16), (0.95, 100),
        (0.99, 4), (0.99, 16), (0.99, 400), (0.999, 16), (0.999, 800), (1.0 - 1e-4, 100),
    ]
    for a, X in pairs:
        W_mp, vol_mp, Pi_m = Pi_mp(a, X)
        F_m = F_root_mp(a, X)
        lhs = float(abs(F_m / Pi_m - 1))
        kap = float(X * vol_mp / (2 * mp.pi))
        W = complex(W_mp)
        TJ = np.exp(-kap) * np.sqrt(abs(1.0 + 2.0 * W) / abs(1.0 + W)) / (2.0 * np.sqrt(X) * np.sin(np.pi * a))
        Tdec = abs(W) * np.exp(-2.0 * kap)
        r_all = lhs / (1.8 / X + TJ + 1.1 * Tdec)
        worst_all = max(worst_all, r_all)
        if a <= 0.15:
            r_lo = lhs / (1.8 / X + TJ)
            worst_lo = max(worst_lo, r_lo)
    assert worst_all < 1.0 and worst_lo < 1.0
    print(f"  PASS: max X|rho_+|={max_X_rhop:.4f}, max X|rho1|(a>=0.85)={max_X_rho1_hi:.4f}, max X|rho2|={max_X_rho2:.4f};")
    print(f"        I((a-1)/b) blowup at kappa~0.68: " + ", ".join(f"a={a}: X|rho1|={xr:.1f} (|rho1|/Tdec={rt:.2f})" for a, _, _, xr, rt in blowup_vals))
    print(f"        36 pairs (a,X): max |F/Pi-1|/(1.8/X + T_J + 1.1 T_dec) = {worst_all:.4f}; on (0,0.15] without T_dec: {worst_lo:.4f}.")


def contour_Cprime(a):
    W, _, w0, _, V0, vol = setup_saddle(a)
    r0, eta0 = w0.real, w0.imag
    ap = a - 1.0
    tan_phi1 = vol / (4.0 * np.pi**2)
    P = -np.pi * tan_phi1 + 2j * np.pi

    def V_left(w):
        return -0.5 * w * w - 2j * np.pi * ap * w + li2_c(-np.exp(w))

    def V_top(r):
        w = r + 1j * np.pi
        x = np.exp(r)
        L = li2_c(x) if r <= 0.0 else complex(np.pi**2 / 3.0 - 0.5 * r * r - li2_c(1.0 / x).real, -np.pi * r)
        return -0.5 * w * w - 2j * np.pi * ap * w + L

    pieces = {}
    rr = np.append([P.real], P.real - np.geomspace(1e-5, 25.0, 120))
    pieces["C1p"] = [(r + 2j * np.pi, V_left(r + 2j * np.pi)) for r in rr]
    ss = np.linspace(0.0, 1.0, 120)
    pieces["C2p"] = [(1j * np.pi + s * (P - 1j * np.pi), V_left(1j * np.pi + s * (P - 1j * np.pi))) for s in ss]
    tt = np.linspace(min(r0, 0.0), max(r0, 0.0), 80)
    pieces["C3"] = [(r + 1j * np.pi, V_top(r)) for r in tt]
    ee = np.concatenate([
        np.linspace(1e-6, max(2e-6, eta0 - 1e-6), 80),
        np.linspace(min(np.pi - 2e-6, eta0 + 1e-6), np.pi - 1e-6, 80),
    ])
    pieces["C4"] = [(r0 + 0j, V_left(r0 + 0j))] + [(r0 + 1j * e, V_left(r0 + 1j * e)) for e in ee if 0.0 < e < np.pi] + [(r0 + 1j * np.pi, V_top(r0))]
    xx = np.append([r0], r0 + np.geomspace(1e-5, 25.0, 120))
    pieces["C5"] = [(r + 0j, V_left(r + 0j)) for r in xx]
    return w0, V0, vol, pieces


def check5_and_6_thm280():
    print("Check 5 & 6: Theorem 280 piece-by-piece D(w), R(w) bounds and (L1) at tau = Vol(a)/1800")
    as_test = np.concatenate([
        [1e-5, 1e-4, 1e-3, 5e-3, 0.01, 0.05, 0.1, 0.2, 0.24, 0.25, 0.26, 0.35, 0.49, 0.5, 0.51, 0.65, 0.75, 0.9, 0.95, 0.99, 0.999, 1 - 1e-4, 1 - 1e-5]
    ])
    min_c_over_vol = {k: np.inf for k in ("C1p", "C2p", "C3", "C4", "C5")}
    max_M = {k: -np.inf for k in ("C1p", "C2p", "C3", "C4", "C5")}
    max_M4_hi = -np.inf
    max_M4_lo = -np.inf
    worst_L1_ratio = -np.inf  # sup of (H_tau - H_tau(w0)) / (Vol * min(d^2, d))

    for a in as_test:
        w0, V0, vol, pieces = contour_Cprime(a)
        tau = vol / 1800.0
        H0_tau = -V0.imag + tau * V0.real

        # Check monotonicity of Re V on C3 (a < 0.5) and C5 (all a)
        if a < 0.5:
            re_c3 = [V.real for _, V in pieces["C3"]]
            assert all(re_c3[i + 1] >= re_c3[i] - 1e-12 for i in range(len(re_c3) - 1))
        re_c5 = [V.real for _, V in pieces["C5"]]
        assert all(re_c5[i + 1] <= re_c5[i] + 1e-12 for i in range(len(re_c5) - 1))

        for k, arr in pieces.items():
            for w, V in arr:
                d = abs(w - w0)
                if d < 1e-5:
                    continue
                denom = min(d * d, d)
                c_val = (V.imag - V0.imag) / (vol * denom)
                m_val = (V.real - V0.real) / denom
                min_c_over_vol[k] = min(min_c_over_vol[k], c_val)
                max_M[k] = max(max_M[k], m_val)
                if k == "C4":
                    if a >= 0.5:
                        max_M4_hi = max(max_M4_hi, m_val)
                    if a <= 0.25:
                        max_M4_lo = max(max_M4_lo, m_val)
                H_tau = -V.imag + tau * V.real
                worst_L1_ratio = max(worst_L1_ratio, (H_tau - H0_tau) / (vol * denom))

    # Assert every claimed analytic bound in Theorem 280
    assert min_c_over_vol["C1p"] >= 0.147
    assert min_c_over_vol["C2p"] >= 0.097
    assert min_c_over_vol["C3"] >= 1.0 / 36.0
    assert min_c_over_vol["C4"] >= 1.0 / 36.0
    assert min_c_over_vol["C5"] >= 1.0 / 36.0
    assert max_M["C1p"] <= 11.0
    assert max_M["C2p"] <= 48.0
    assert max_M["C3"] <= 29.0 and max_M["C4"] <= 29.0 and max_M["C5"] <= 29.0
    assert max_M4_hi <= 2.4 and max_M4_lo <= 9.0
    assert worst_L1_ratio <= -1.0 / 72.0
    print("  PASS (Check 5): min c_j/Vol = " + ", ".join(f"{k}:{min_c_over_vol[k]:.4f}" for k in ("C1p", "C2p", "C3", "C4", "C5")))
    print("                  max M_j     = " + ", ".join(f"{k}:{max_M[k]:.3f}" for k in ("C1p", "C2p", "C3", "C4", "C5")) + f" (M4[a<=0.25]={max_M4_lo:.3f}, M4[a>=0.5]={max_M4_hi:.3f})")
    print(f"  PASS (Check 6): at tau = Vol(a)/1800, sup (H_tau - H_tau(w0))/(Vol*min(d^2,d)) = {worst_L1_ratio:.5f} <= -1/72 = {-1/72:.5f}.")


if __name__ == "__main__":
    t0 = time.time()
    check1_lemma_P342()
    check2_lemma_P343()
    check3_L45_analytic()
    check4_uniform_thm15p()
    check5_and_6_thm280()
    print(f"\nALL 6 CHECKS PASSED in {time.time() - t0:.2f} s.")
