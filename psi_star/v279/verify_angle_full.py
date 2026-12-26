"""
Self-contained verification script for addendum v279:
The z-family at an angle inside the disc, completed for all 0 < a <= 1
and all 0 <= arg x < 90 deg (Lemmas P382-P385, Theorems 313-315, Corollary 147).

No imports from other addenda. Uses sympy, numpy, and mpmath.
"""

import time
import math
import numpy as np
import sympy as sp
import mpmath as mp

t_start = time.time()


# ---------------------------------------------------------------------------
# Helpers: saddles, Faddeev's Phi_b (product formula & strip integral), q-series
# ---------------------------------------------------------------------------

def W0_mp(a):
    """Growing saddle W0 of W^2 + W = e^{-2pi i a} with Im W0 > 0 on (0,1),
    continued to W0(0) = -phi and W0(1) = 1/phi."""
    a = mp.mpf(a)
    if a == 0:
        return -(1 + mp.sqrt(5)) / 2
    if a == 1:
        return (mp.sqrt(5) - 1) / 2
    z = mp.exp(-2j * mp.pi * a)
    r = mp.sqrt(1 + 4 * z)
    w1, w2 = (-1 + r) / 2, (-1 - r) / 2
    return w1 if mp.im(w1) > 0 else w2


def W1_mp(a):
    """Decaying saddle W1 of W^2 + W = e^{-2pi i a} with Im W1 < 0 on (0,1),
    continued to W1(0) = 1/phi and W1(1) = -phi."""
    a = mp.mpf(a)
    if a == 0:
        return (mp.sqrt(5) - 1) / 2
    if a == 1:
        return -(1 + mp.sqrt(5)) / 2
    z = mp.exp(-2j * mp.pi * a)
    r = mp.sqrt(1 + 4 * z)
    w1, w2 = (-1 + r) / 2, (-1 - r) / 2
    return w1 if mp.im(w1) < 0 else w2


def V_grow_mp(w, a):
    return -w**2 / 2 + 2j * mp.pi * (1 - a) * w + mp.polylog(2, -mp.exp(w))


def V_ker_mp(w, a):
    return -w**2 / 2 - 2j * mp.pi * a * w + mp.polylog(2, -mp.exp(w))


def T_grow_mp(a, x):
    """Leading growing saddle term T_grow(a, x)."""
    W = W0_mp(a)
    w0 = mp.log(W)
    V0 = V_grow_mp(w0, a)
    t = -2j * mp.pi * x
    return (1 + W) * mp.exp(w0 / 2) * mp.sqrt(mp.pi / (t * (1 + 2 * W))) * mp.exp((V0 + mp.pi**2 / 12) / t)


def T_ker_mp(a, x):
    """Leading kernel/decaying saddle term T_ker(a, x) for a in (0, 1)."""
    W = W1_mp(a)
    w1 = mp.log(W)
    V1 = V_ker_mp(w1, a)
    t = -2j * mp.pi * x
    b = mp.sqrt(x)
    P = (1 / mp.sqrt(2)) * (1 / b) * mp.exp(mp.pi**2 / (12 * t) + t / 6)
    return 1j * P * mp.exp(-1j * mp.pi * a) * (1 / (2 * mp.pi * b)) * mp.sqrt(2 * mp.pi * t * (1 + W) / (1 + 2 * W)) * mp.exp(V1 / t)


def c_coeffs_exact(z):
    """First 4 coefficients c_0, c_1, c_2, c_3 of formal trivial series F(z; t) of v33."""
    d = 1 - 2 * z
    c0 = 1 / d
    c1 = -3 * z / d**3
    c2 = z * (28 * z**2 + 28 * z + 1) / (2 * d**5)
    c3 = -z * (872 * z**4 + 1744 * z**3 + 528 * z**2 + 16 * z + 1) / (6 * d**7)
    # Wait: check c0..c3 via L Y = 1 below in Check 5!
    return [c0, c1, c2, c3]


def compute_ck_mp(z, K=4):
    """Compute exact c_0(z),...,c_{K-1}(z) from L Y = 1 (v33 / v276 Lemma P376)."""
    # Use sympy once and evaluate at z
    zs = sp.Symbol('z')
    y = [sp.Rational(1) / (1 - 2 * zs)]
    for k in range(1, K):
        # [t^k](L Y) = (1 - 2z) y_k - z sum_{j=1}^k ((-1)^j + (-2)^j)/j! * (D+1)^j y_{k-j} = 0
        rhs = sp.Integer(0)
        for j in range(1, k + 1):
            f = y[k - j]
            for _ in range(j):
                f = zs * sp.diff(f, zs) + f
            rhs += sp.Rational((-1)**j + (-2)**j, math.factorial(j)) * f
        y.append(sp.together(zs * rhs / (1 - 2 * zs)))
    return [mp.mpc(complex(expr.subs(zs, complex(z)))) for expr in y]


def phi_b_prod_mp(w, x):
    """Faddeev Phi_b(w/(2pi b)) via product formula (valid for Im x > 0)."""
    q = mp.exp(2j * mp.pi * x)
    p = mp.exp(-1j * mp.pi / x)
    return mp.qp(-mp.exp(1j * mp.pi * x + w), q) / mp.qp(-p * mp.exp(w / x), p**2)


def log_phi_b_strip_mp(w, x):
    """Faddeev log Phi_b(w/(2pi b)) via strip integral on Im sigma = +0.25 (Re x > 0, |Im w| < pi)."""
    # Shift R + i0 to Im sigma = c0 > 0; no pole between 0 and c0 if c0 < min(1, Im(i/x))
    c0 = mp.mpf('0.25')
    def integr(u):
        sig = u + 1j * c0
        return mp.exp(-1j * w * sig) / (4 * sig * mp.sinh(mp.pi * sig) * mp.sinh(mp.pi * x * sig))
    return mp.quad(integr, [-60, -15, -3, 0, 3, 15, 60])


def log_phi_b_prod_vec(w_arr, x):
    """Fast vectorized log Phi_b(w/(2pi b)) in complex128 for Im x > 0.
    Uses exact inversion for Re w > 0 and shift to |Im w| <= pi so products converge rapidly."""
    w = np.asarray(w_arr, dtype=np.complex128)
    t = -2j * np.pi * x
    q = np.exp(2j * np.pi * x)
    p = np.exp(-1j * np.pi / x)
    abs_q = abs(q)
    log_abs_q = -2.0 * np.pi * x.imag
    log_abs_p2 = -2.0 * np.pi * x.imag / (abs(x)**2)
    N_q = max(40, int(np.ceil(-42.0 / log_abs_q)))
    N_p = max(10, min(5000, int(np.ceil(-42.0 / log_abs_p2))))

    def eval_left_strip(wl):
        # Re wl <= 0, |Im wl| <= pi: |q^{n+1/2} e^wl| <= |q|^{n+1/2}, |p^{2n+1} e^{wl/x}|
        # Check max |p e^{wl/x}|: may exceed 1 if Im wl > 0, wait: |e^{wl/x}| = exp(Re(wl/x)).
        # Instead evaluate direct product in both q and p^2 with dynamic N_p if needed!
        res = np.zeros_like(wl)
        # Numerator: sum_{n>=0} log(1 + q^{n+1/2} e^{wl})
        ew = np.exp(wl)
        q_half = np.exp(1j * np.pi * x)
        qn = q_half
        for _ in range(N_q):
            term = qn * ew
            res += np.log1p(term)
            qn *= q
            if np.max(np.abs(term)) < 1e-16:
                break
        # Denominator: -sum_{n>=0} log(1 + p^{2n+1} e^{wl/x})
        # Use log-scale magnitude to avoid overflow/underflow of exp(wl/x) and p^{2n+1}
        log_ewx = wl / x
        log_p = -1j * np.pi / x
        max_re_ewx = float(np.max(log_ewx.real))
        n_lim = max(N_p, int(np.ceil((max(max_re_ewx, 0.0) + 42.0) / (-log_abs_p2))) + 5)
        for n in range(n_lim):
            expo_term = (2 * n + 1) * log_p + log_ewx
            if float(np.max(expo_term.real)) < -40.0:
                break
            term = np.exp(expo_term)
            res -= np.log(1.0 + term)
        return res

    # Reduce to Re w <= 0 using inversion: Lambda(w) = -t/24 + pi^2/(6t) + w^2/(2t) - Lambda(-w)
    out = np.zeros_like(w)
    mask_r = w.real > 0
    mask_l = ~mask_r
    if np.any(mask_l):
        out[mask_l] = eval_left_strip(w[mask_l])
    if np.any(mask_r):
        wr = w[mask_r]
        out[mask_r] = -t / 24.0 + (np.pi**2) / (6.0 * t) + wr**2 / (2.0 * t) - eval_left_strip(-wr)
    return out


def quad_state_integral_horiz(a_prime, x, y_level, Rmax=18.0, Npts=4000):
    """Compute I(a_prime/b) = (1/(2pi b)) int_{Im w = y_level} exp(-w^2/(2t) + a_prime*w/x - Lambda(w)) dw
    using composite trapezoidal rule on [-Rmax, Rmax]. Valid when Im x > 0 and |y_level| < pi."""
    t = -2j * np.pi * x
    b = np.sqrt(x)
    rs = np.linspace(-Rmax, Rmax, Npts + 1)
    h = rs[1] - rs[0]
    ws = rs + 1j * y_level
    lam = log_phi_b_prod_vec(ws, x)
    expo = -ws**2 / (2.0 * t) + a_prime * ws / x - lam
    # Shift by max real part for overflow safety
    m = np.max(expo.real)
    integrand = np.exp(expo - m)
    val = h * (np.sum(integrand) - 0.5 * (integrand[0] + integrand[-1]))
    return (1.0 / (2.0 * np.pi * b)) * val * np.exp(m)


def quad_state_integral_5piece(a_val, x, R_ext=12.0, N_seg=800):
    """Integrate G = -i P e^{-pi i a} I((a-1)/b) directly along the exact 5-piece contour C_{a, eps}
    of Lemma P383 (theta = 150 deg), using 1/Phi_b(w) = (1 + p e^{w/x}) / Phi_b(w - 2pi i) on Pieces 1-2."""
    eps = np.angle(x)
    t = -2j * np.pi * x
    b = np.sqrt(x)
    P = (1.0 / np.sqrt(2.0)) * (1.0 / b) * np.exp(np.pi**2 / (12.0 * t) + t / 6.0)
    W = complex(W0_mp(a_val))
    w0 = np.log(W)
    r0, y0 = w0.real, w0.imag
    d_vec = np.exp(1j * np.radians(150.0))
    s_top = 2.0 * (np.pi - y0)
    s_bot = -2.0 * y0
    w_top = w0 + s_top * d_vec
    w_bot = w0 + s_bot * d_vec
    r_top, r_bot = w_top.real, w_bot.real
    r_U = -np.pi * np.tan(eps)
    u_max = np.pi / np.cos(eps)
    ev = 1j * np.exp(1j * eps)
    log_p = -1j * np.pi / x

    # Evaluate log(integrand) = -w^2/(2t) + (a-1)w/x - Lambda(w) along each piece (oriented left -> right)
    # Piece 1: w = r + 2pi i, r from r_U - R_ext to r_U
    # Piece 2: w = i*pi + u*ev, u from u_max down to 0
    # Piece 3: w = r + i*(pi - 1e-11), r from 0 to r_top
    # Piece 4: w = w0 + s*d_vec, s from s_top down to s_bot
    # Piece 5: w = r, r from r_bot to r_bot + R_ext
    pieces = []
    # (w_arr, dw_ds_scalar, ds_step, above_strip)
    r1 = np.linspace(r_U - R_ext, r_U, N_seg + 1)
    pieces.append((r1 + 2j * np.pi, 1.0 + 0j, r1[1] - r1[0], True))
    u2 = np.linspace(u_max, 0.0, N_seg + 1)
    pieces.append((1j * np.pi + u2 * ev, ev, u2[1] - u2[0], True))
    r3 = np.linspace(0.0, r_top, N_seg + 1)
    pieces.append((r3 + 1j * (np.pi - 1e-11), 1.0 + 0j, r3[1] - r3[0], False))
    s4 = np.linspace(s_top, s_bot, 2 * N_seg + 1)
    pieces.append((w0 + s4 * d_vec, d_vec, s4[1] - s4[0], False))
    r5 = np.linspace(r_bot, r_bot + R_ext, N_seg + 1)
    pieces.append((r5 + 0j, 1.0 + 0j, r5[1] - r5[0], False))

    # First pass: compute log-integrands and find global max real part for overflow-free summation
    expos = []
    for ws, _, _, above in pieces:
        if above:
            lam_shift = log_phi_b_prod_vec(ws - 2j * np.pi, x)
            # 1/Phi_b(w) = (1 + p e^{w/x}) / Phi_b(w - 2pi i), with |p e^{w/x}| <= 1 on Pieces 1-2
            pw = np.exp(log_p + ws / x)
            lam = lam_shift - np.log1p(pw)
        else:
            lam = log_phi_b_prod_vec(ws, x)
        expos.append(-ws**2 / (2.0 * t) + (a_val - 1.0) * ws / x - lam)

    m = max(float(np.max(e.real)) for e in expos)
    total = 0j
    for (_, dws, ds, _), expo in zip(pieces, expos):
        vals = np.exp(expo - m)
        total += ds * dws * (np.sum(vals) - 0.5 * (vals[0] + vals[-1]))
    # Include prefactor -i * P * e^{-pi i a} / (2 pi b) in log-space to avoid underflow/overflow
    log_pref = np.log(-1j * (1.0 / np.sqrt(2.0)) / (2.0 * np.pi * x)) + np.pi**2 / (12.0 * t) + t / 6.0 - 1j * np.pi * a_val
    return mp.exp(mp.mpc(log_pref + m)) * mp.mpc(total)


def F_qseries_mp(a, x):
    """Direct q-series sum F(z; q) = sum_{n>=0} z^n q^{n(n+1)/2} (-q; q)_n for Im x > 0."""
    z = mp.exp(2j * mp.pi * a)
    q = mp.exp(2j * mp.pi * x)
    s = mp.mpc(1)
    poch = mp.mpc(1)
    qn = mp.mpc(1)
    zpow = mp.mpc(1)
    qtri = mp.mpc(1)
    for n in range(1, 20000):
        qn *= q
        poch *= (1 + qn)
        zpow *= z
        qtri *= qn
        term = zpow * qtri * poch
        s += term
        if n > 20 and abs(term) < mp.mpf('1e-26') * (abs(s) + 1):
            break
    return s


# ===========================================================================
# CHECK 1: Lemma P382 — Faddeev Phi_b bounds for 60 deg < arg x < 90 deg
# ===========================================================================
print("=== CHECK 1: Lemma P382 (Phi_b strip vs product, Lemma F, Lemma S at 70, 80, 85 deg) ===")
mp.mp.dps = 30

max_strip_err = 0.0
for eps_deg in [70.0, 80.0, 85.0]:
    eps = mp.radians(eps_deg)
    x = mp.mpf('0.04') * mp.exp(1j * eps)
    for w in [-0.7 + 1.2j, -0.2 - 2.1j, 0.5 + 0.8j]:
        lp_prod = mp.log(phi_b_prod_mp(w, x))
        lp_strip = log_phi_b_strip_mp(w, x)
        # compare exp to avoid 2pi i branch difference
        err = float(abs(mp.exp(lp_prod) - mp.exp(lp_strip)) / abs(mp.exp(lp_prod)))
        max_strip_err = max(max_strip_err, err)
print(f"  Strip integral vs product formula at 70, 80, 85 deg: max rel err = {max_strip_err:.3e}")
assert max_strip_err < 1e-18

# Lemma F: |Lambda(w) + Li_2(-e^w)/t| * e^{-Re w / 2} bounded uniformly on Re w <= 0, |Im w| <= pi
for eps_deg in [70.0, 80.0, 85.0]:
    eps = np.radians(eps_deg)
    ratios_F = []
    for r_x in [1 / 40.0, 1 / 80.0, 1 / 160.0]:
        x = r_x * np.exp(1j * eps)
        t = -2j * np.pi * x
        # sample Re w <= 0, |Im w| <= pi (slightly inside to avoid cut exactness issues in complex128)
        ws = np.array([u + 1j * v for u in [-8.0, -3.0, -1.0, -0.2, 0.0]
                       for v in [-np.pi + 1e-6, -2.0, 0.0, 2.0, np.pi - 1e-6]])
        lam = log_phi_b_prod_vec(ws, x)
        li2 = np.array([complex(mp.polylog(2, -mp.exp(w))) for w in ws])
        diff = np.abs(lam + li2 / t) * np.exp(-ws.real / 2.0)
        ratios_F.append(float(np.max(diff)))
    print(f"  Lemma F at eps={eps_deg:4.1f} deg (|x|=1/40, 1/80, 1/160): max C1 = {[round(v, 4) for v in ratios_F]}")
    assert max(ratios_F) < 2.0

# Lemma S (K=2): |-Lambda(w) - Li_2(-e^w)/t - B_2(1/2)*t*Li_0(-e^w)/2| / |t|^3 stays bounded
for eps_deg in [70.0, 80.0, 85.0]:
    eps = np.radians(eps_deg)
    c_S = []
    for r_x in [1 / 40.0, 1 / 80.0, 1 / 160.0]:
        x = r_x * np.exp(1j * eps)
        t = -2j * np.pi * x
        w = -0.3 + 1.5j
        lam = log_phi_b_prod_vec(np.array([w]), x)[0]
        li2 = complex(mp.polylog(2, -mp.exp(w)))
        li0 = -np.exp(w) / (1.0 + np.exp(w))
        # B_2(1/2) = -1/12, so B_2(1/2)/2! = -1/24
        rem = abs(-lam - li2 / t - (-1.0 / 24.0) * t * li0) / (abs(t)**3)
        c_S.append(float(rem))
    print(f"  Lemma S (K=2) at eps={eps_deg:4.1f} deg: rem/|t|^3 = {[round(v, 5) for v in c_S]}")
    assert max(c_S) < 0.1
print("  CHECK 1 PASSED.\n")


# ===========================================================================
# CHECK 2: Theorem 313 — Decaying integral K for 60 < eps < 90, uniform a -> 1 bound, p*T*K
# ===========================================================================
print("=== CHECK 2: Theorem 313 (K = T_ker at 75-85 deg, lower-edge bound on [1/2, 1], r_g vs r_k) ===")

# 2a. K = T_ker(1 + O(|x|)) at high angles
for a_val, eps_deg in [(0.03, 75.0), (0.08, 85.0), (0.30, 80.0), (0.70, 85.0)]:
    W1 = W1_mp(a_val)
    y1 = float(mp.im(mp.log(W1)))
    errs = []
    for r_x in [1 / 40.0, 1 / 80.0]:
        x = r_x * np.exp(1j * np.radians(eps_deg))
        t = -2j * np.pi * x
        b = np.sqrt(x)
        P = (1.0 / np.sqrt(2.0)) * (1.0 / b) * np.exp(np.pi**2 / (12.0 * t) + t / 6.0)
        I_val = quad_state_integral_horiz(a_val, x, y1, Rmax=16.0, Npts=3000)
        K_val = 1j * P * np.exp(-1j * np.pi * a_val) * I_val
        Tk = complex(T_ker_mp(a_val, x))
        q_t = (K_val / Tk - 1.0) / t
        errs.append((abs(K_val / Tk - 1.0), q_t))
    ratio_half = errs[0][0] / errs[1][0]
    print(f"  Thm 313(1) a={a_val:.2f}, eps={eps_deg:4.1f}: (K/T_ker-1)/t @ 1/40={errs[0][1]:.4f}, @ 1/80={errs[1][1]:.4f}, halving={ratio_half:.3f}")
    assert 1.85 < ratio_half < 2.15

# 2b. Lower-edge line w = r - i*pi+ for a in [1/2, 1]: verify algebraic bounds & actual |K|
max_re_excess = -1e9
min_im_val = 1e9
for a_val in np.linspace(0.5, 1.0, 21):
    for r in np.linspace(-15.0, 15.0, 61):
        w = r - 1j * (mp.pi - mp.mpf('1e-14'))
        Va = V_ker_mp(w, a_val) + mp.pi**2 / 12
        im_v = float(mp.im(Va))
        re_ex = float(mp.re(Va)) + 0.5 * r * r + (2.0 * a_val - 11.0 / 12.0) * (np.pi**2)
        min_im_val = min(min_im_val, im_v)
        max_re_excess = max(max_re_excess, re_ex)
print(f"  Thm 313(2) lower-edge inequalities on [0.5, 1] x [-15, 15]: min Im V_a = {min_im_val:+.3e}, max Re excess = {max_re_excess:+.3e}")
assert min_im_val >= -1e-10 and max_re_excess <= 1e-10

# Check actual |K| against exponential bound up to z = 1 at low angles (10, 25 deg) and high (80 deg)
# At a = 1, compare directly with v24 Prop M: I(1/b) = e^{-pi i/4} (2/sqrt(5)) sin(pi/5) q^{-1/60} p^{19/30}
for eps_deg in [10.0, 25.0, 80.0]:
    x = (1 / 40.0) * np.exp(1j * np.radians(eps_deg))
    t = -2j * np.pi * x
    b = np.sqrt(x)
    P = (1.0 / np.sqrt(2.0)) * (1.0 / b) * np.exp(np.pi**2 / (12.0 * t) + t / 6.0)
    I1_exact = (np.exp(-1j * np.pi / 4.0) * (2.0 / np.sqrt(5.0)) * np.sin(np.pi / 5.0)
                * np.exp(-2j * np.pi * x / 60.0) * np.exp(-1j * np.pi * (19.0 / 30.0) / x))
    # Integrate I(1/b) on y = -3.05 (just above -pi, since strip has no poles on Im w >= -pi!)
    I1_quad = quad_state_integral_horiz(1.0, x, -3.0, Rmax=18.0, Npts=4000)
    rel_err = abs(I1_quad - I1_exact) / abs(I1_exact)
    K1 = 1j * P * np.exp(-1j * np.pi) * I1_exact
    exp_bound = np.exp(-(2.0 - 11.0 / 12.0) * np.pi * np.sin(np.radians(eps_deg)) / (2.0 * abs(x))) / np.sqrt(abs(x) * np.sin(np.radians(eps_deg)))
    print(f"  Thm 313(2) a=1.00, eps={eps_deg:4.1f}: quad vs Prop M rel err = {rel_err:.2e}, |K|/bound = {abs(K1)/exp_bound:.3e}")
    assert rel_err < 1e-12 and abs(K1) < exp_bound

# 2c. Exact endpoints and disjointness {r_g >= 0} cap {r_k >= 0} = empty
re_k0 = float(mp.re(V_ker_mp(mp.log(W1_mp(0)), 0) + mp.pi**2 / 12))
re_k1 = float(mp.re(V_ker_mp(mp.log(W1_mp(1)) - 0j, 1) + mp.pi**2 / 12))
# Note at a=1, W1(1) = -phi, log(W1) = log(phi) - i*pi (approached from Im w > -pi)
w1_1 = mp.log((1 + mp.sqrt(5)) / 2) - 1j * (mp.pi - mp.mpf('1e-20'))
re_k1_exact = float(mp.re(V_ker_mp(w1_1, 1) + mp.pi**2 / 12))
assert abs(re_k0 - np.pi**2 / 60.0) < 1e-14
assert abs(re_k1_exact - (-71.0 * np.pi**2 / 60.0)) < 1e-14
# Grid check: whenever r_k >= 0, r_g < 0
both_nonneg = 0
for a_val in np.linspace(1e-4, 1 - 1e-4, 200):
    W0 = W0_mp(a_val)
    W1 = W1_mp(a_val)
    w0 = mp.log(W0)
    w1 = mp.log(W1)
    Vg = V_grow_mp(w0, a_val) + mp.pi**2 / 12
    Vk = V_ker_mp(w1, a_val) + mp.pi**2 / 12
    vol = float(-mp.im(Vg))
    reg, rek = float(mp.re(Vg)), float(mp.re(Vk))
    for eps_deg in np.linspace(0.5, 89.5, 90):
        s, c = np.sin(np.radians(eps_deg)), np.cos(np.radians(eps_deg))
        rg = c * vol + s * reg
        rk = -c * vol + s * rek
        if rg >= 0 and rk >= 0:
            both_nonneg += 1
print(f"  Thm 313(3) endpoints: pi^2/60 err={abs(re_k0-np.pi**2/60):.1e}, -71pi^2/60 err={abs(re_k1_exact+71*np.pi**2/60):.1e}, overlap count={both_nonneg}")
assert both_nonneg == 0
print("  CHECK 2 PASSED.\n")


# ===========================================================================
# CHECK 3: Lemma P383 & Theorem 314(1) — 5-piece pure-paper contour on (0, 0.14] x [0, 90)
# ===========================================================================
print("=== CHECK 3: Lemma P383 & Theorem 314(1) (5-piece pure-paper contour for a in (0, 0.14]) ===")

# 3a. Exact 30-digit constants at a = 0.14
W_014 = W0_mp('0.14')
w0_014 = mp.log(W_014)
r0_014 = mp.re(w0_014)
pi_m_eta_014 = mp.pi - mp.im(w0_014)
r_top_014 = r0_014 - mp.sqrt(3) * pi_m_eta_014
rat_top_014 = pi_m_eta_014 / r0_014
R0_014 = mp.exp(r0_014)
rat_bot_014 = R0_014 / mp.sqrt((2 * R0_014**2 - 1)**2 - R0_014**2)
inv_sqrt3 = 1 / mp.sqrt(3)
print(f"  At a=0.14: r0={mp.nstr(r0_014, 10)}, pi-eta0={mp.nstr(pi_m_eta_014, 10)}, r_top={mp.nstr(r_top_014, 10)}")
print(f"  rat_top={mp.nstr(rat_top_014, 8)} < 1/sqrt(3)={mp.nstr(inv_sqrt3, 8)}, rat_bot={mp.nstr(rat_bot_014, 8)} < 1/sqrt(3)")
assert r_top_014 > mp.mpf('0.02') and rat_top_014 < inv_sqrt3 and rat_bot_014 < inv_sqrt3

# 3b. Sample all 5 pieces of C_{a, eps} across a in (0, 0.14] and eps in [0, 85 deg]
d_vec = mp.exp(1j * mp.radians(150))
for a_val in [1e-4, 0.005, 0.02, 0.05, 0.10, 0.14]:
    W = W0_mp(a_val)
    w0 = mp.log(W)
    V0 = V_grow_mp(w0, a_val)
    r0, y0 = float(mp.re(w0)), float(mp.im(w0))
    s_top = 2.0 * (float(mp.pi) - y0)
    s_bot = -2.0 * y0
    w_top = w0 + s_top * d_vec
    w_bot = w0 + s_bot * d_vec
    r_top = float(mp.re(w_top))
    r_bot = float(mp.re(w_bot))

    worst_all = 1e9
    for eps_deg in [0.0, 5.0, 25.0, 60.0, 85.0]:
        eps = np.radians(eps_deg)
        rot = mp.exp(-1j * eps)
        ev = 1j * mp.exp(1j * eps)
        u_max = float(mp.pi) / np.cos(eps)
        r_U = -float(mp.pi) * np.tan(eps)

        def score(w):
            dist = float(abs(w - w0))
            m = min(dist * dist, dist)
            return float(mp.im(rot * (V_grow_mp(w, a_val) - V0))) / m

        # Piece 1: r + 2pi i, r <= r_U
        m1 = min(score(r + 2j * mp.pi) for r in np.linspace(r_U - 12.0, r_U, 25))
        # Piece 2: ray of zeros i*pi + u*i*e^{i eps}
        m2 = min(score(1j * mp.pi + u * ev - 1e-13j) for u in np.linspace(0.0, u_max, 25))
        # Piece 3: top edge r + i*pi-, 0 <= r <= r_top
        m3 = min(score(r + 1j * (float(mp.pi) - 1e-13)) for r in np.linspace(0.0, r_top, 20))
        # Piece 4: line w0 + s*d, s in [s_bot, s_top]
        ss = np.concatenate([np.linspace(s_bot, -1e-4, 25), np.linspace(1e-4 * s_top, s_top, 15)])
        m4 = min(score(w0 + s * d_vec) for s in ss)
        # Piece 5: real axis r >= r_bot
        m5 = min(score(r) for r in np.linspace(r_bot, r_bot + 12.0, 20))
        worst_all = min(worst_all, m1, m2, m3, m4, m5)
    print(f"  5-piece C_{{a,eps}} at a={a_val:6.4f} (eps=0..85 deg): min Im(e^{{-i eps}}D)/m = {worst_all:+.5e}")
    assert worst_all > 0

# 3c. Quadrature test of G = T_grow(1 + O(|x|)) directly on the 5-piece contour C_{a, eps}
for a_val, eps_deg in [(0.005, 70.0), (0.02, 25.0), (0.02, 85.0), (0.04, 15.0), (0.12, 75.0)]:
    errs = []
    for r_x in [1 / 40.0, 1 / 80.0]:
        x = r_x * np.exp(1j * np.radians(eps_deg))
        t = -2j * np.pi * x
        G_val = quad_state_integral_5piece(a_val, x)
        Tg = T_grow_mp(a_val, x)
        q_t = complex((G_val / Tg - 1) / t)
        errs.append((float(abs(G_val / Tg - 1)), q_t))
    ratio_half = errs[0][0] / errs[1][0]
    print(f"  Thm 314(1) a={a_val:.3f}, eps={eps_deg:4.1f}: (G/T_grow-1)/t @ 1/40={errs[0][1]:.4f}, @ 1/80={errs[1][1]:.4f}, halving={ratio_half:.3f}")
    assert 1.80 < ratio_half < 2.20
print("  CHECK 3 PASSED.\n")


# ===========================================================================
# CHECK 4: Lemma P384 & Theorem 314(2) — Horizontal-line pure-paper proof on [0.14, 1] x [60, 90)
# ===========================================================================
print("=== CHECK 4: Lemma P384 & Theorem 314(2) (Symbolic identities & horizontal line on [0.14, 1] x [60, 90)) ===")

# 4a. Exact sympy verification of all algebraic identities in Lemma P384
xs, us, ts = sp.symbols('x u t')
u_expr = (1 - xs - xs**2) / (2 * xs)
v2_expr = sp.simplify(xs - u_expr**2)
v2_fact = -(xs**2 - 3 * xs + 1) * (xs**2 + xs + 1) / (4 * xs**2)
assert sp.simplify(v2_expr - v2_fact) == 0

lam_s = (3 * xs**2 - xs + 1) / (4 * xs * (xs**2 - 1))
P_expr = sp.simplify(2 * xs * lam_s**2 + 3 * u_expr * lam_s + 1)
assert sp.simplify(P_expr - (xs**2 - xs + 3) / (2 * (xs**2 - 1)**2) * v2_expr) == 0

# p1(37/20 + t) > 0 for all t >= 0 (hence h(lam_*) < 0 for x >= 1.85)
p1 = (xs**2 - 1)**2 * (3 * xs**2 - xs + 1)**2 - 3 * (xs**2 - xs + 3)**2 * (-(xs**2 - 3 * xs + 1) * (xs**2 + xs + 1))
p1_t = sp.Poly(sp.expand(p1.subs(xs, sp.Rational(37, 20) + ts)), ts)
assert all(c > 0 for c in p1_t.all_coeffs())
print(f"  p1(37/20 + t): all {len(p1_t.all_coeffs())} coeffs > 0 (min = {float(min(p1_t.all_coeffs())):.2f})")

# p2 Bernstein on [1, 37/20]: all coeffs > 0 (hence lam_* > 1/sqrt(2x) for 1 < x <= 1.85)
p2 = (3 * xs**2 - xs + 1)**2 - 8 * xs * (xs**2 - 1)**2
p2_u = sp.Poly(sp.expand(sp.together(p2.subs(xs, (1 + sp.Rational(37, 20) * us) / (1 + us)) * (1 + us)**5)), us)
assert all(c > 0 for c in p2_u.all_coeffs())
print(f"  p2 Bernstein on [1, 37/20]: all {len(p2_u.all_coeffs())} coeffs > 0 (min = {float(min(p2_u.all_coeffs())):.4f})")

# p3 (h(1) > 0) and p4 (h'(1) > 0) exact SOS identities
p3 = sp.expand(3 * (xs**2 - xs + 3)**2 + (xs**2 - 3 * xs + 1) * (xs**2 + xs + 1))
p3_sos = 4 * (xs**2 - xs + 1)**2 + 8 * (xs - sp.Rational(3, 4))**2 + sp.Rational(39, 2)
assert sp.expand(p3 - p3_sos) == 0

p4 = sp.expand(3 * (5 * xs**2 - 3 * xs + 3)**2 + (xs**2 - 3 * xs + 1) * (xs**2 + xs + 1))
p4_sos = 4 * (4 * xs**2 - 3 * xs + 2)**2 + 12 * (xs**2 + sp.Rational(1, 6) * xs)**2 + sp.Rational(47, 3) * (xs - sp.Rational(12, 47))**2 + sp.Rational(516, 47)
assert sp.expand(p4 - p4_sos) == 0
print("  Exact SOS identities for p3 (h(1) > 0) and p4 (h'(1) > 0): EXACT 0 difference.")

# Cassini identity for |Z(lam)|^2
lam_sym = sp.Symbol('lam', positive=True)
Z2_exact = sp.expand(lam_sym**2 * xs * (1 + 2 * lam_sym * u_expr + lam_sym**2 * xs))
Z2_fact = sp.expand(lam_sym**2 * (lam_sym + (1 - lam_sym) * xs * (1 - lam_sym * xs)))
assert sp.simplify(Z2_exact - Z2_fact) == 0
print("  Cassini identity |Z(lam)|^2 = lam^2 (lam + (1-lam) x (1 - lam x)): EXACT 0 difference.")

# 4b. Exact 30-digit evaluation of f_{60}(lam_1(0.14)) < 0
s60, c60 = mp.sin(mp.pi / 3), mp.cos(mp.pi / 3)
u014, v014 = mp.re(W_014), mp.im(W_014)
R2_014 = u014**2 + v014**2
A_014, B_014, C_014 = 2 * s60 * R2_014, 3 * u014 * s60 - v014 * c60, s60
l1_014 = (-B_014 - mp.sqrt(B_014**2 - 4 * A_014 * C_014)) / (2 * A_014)
Z1_014 = l1_014 * (1 + l1_014 * W_014) / (1 + W_014)
darg_014 = mp.arg(1 + W_014) - mp.arg(1 + l1_014 * W_014)
if darg_014 < 0:
    darg_014 += 2 * mp.pi
f1_014 = s60 * mp.log(abs(Z1_014)) + c60 * darg_014
print(f"  f_{{60}}(lam_1(0.14)) = {mp.nstr(f1_014, 16)} < 0")
assert f1_014 < mp.mpf('-0.0119')

# 4c. Sample horizontal line w = r + i*eta_0 across [0.14, 1.00] x [60, 90]
min_h60 = 1e9
min_h90 = 1e9
for a_val in np.linspace(0.14, 1.00, 44):
    W = W0_mp(a_val)
    w0 = mp.log(W)
    V0 = V_grow_mp(w0, a_val)
    r0, y0 = float(mp.re(w0)), float(mp.im(w0))
    for s_val in np.concatenate([np.linspace(-10.0, -0.05, 30), np.linspace(0.05, 10.0, 30)]):
        D = V_grow_mp(r0 + s_val + 1j * y0, a_val) - V0
        m = min(s_val * s_val, abs(s_val))
        min_h60 = min(min_h60, float(mp.im(mp.exp(-1j * mp.pi / 3) * D)) / m)
        min_h90 = min(min_h90, float(-mp.re(D)) / m)
print(f"  Horizontal line on [0.14, 1.00]: min Im(e^{{-i 60}}D)/m = {min_h60:+.4f}, min (-Re D)/m = {min_h90:+.4f}")
assert min_h60 > 0.23 and min_h90 > 0.62

# 4d. Quadrature test of G = T_grow(1 + O(|x|)) on [0.15, 1.00] at 65, 75, 85 deg
for a_val, eps_deg in [(0.15, 65.0), (0.35, 75.0), (0.50, 85.0), (0.85, 80.0), (0.98, 75.0), (1.00, 85.0)]:
    W = W0_mp(a_val)
    y0 = float(mp.im(mp.log(W)))
    errs = []
    for r_x in [1 / 40.0, 1 / 80.0]:
        x = r_x * np.exp(1j * np.radians(eps_deg))
        t = -2j * np.pi * x
        b = np.sqrt(x)
        P = (1.0 / np.sqrt(2.0)) * (1.0 / b) * np.exp(np.pi**2 / (12.0 * t) + t / 6.0)
        I_val = quad_state_integral_horiz(a_val - 1.0, x, y0, Rmax=18.0, Npts=4000)
        G_val = -1j * P * np.exp(-1j * np.pi * a_val) * I_val
        Tg = complex(T_grow_mp(a_val, x))
        q_t = (G_val / Tg - 1.0) / t
        errs.append((abs(G_val / Tg - 1.0), q_t))
    ratio_half = errs[0][0] / errs[1][0]
    print(f"  Thm 314(2) a={a_val:.2f}, eps={eps_deg:4.1f}: (G/T_grow-1)/t @ 1/40={errs[0][1]:.4f}, @ 1/80={errs[1][1]:.4f}, halving={ratio_half:.3f}")
    assert 1.85 < ratio_half < 2.15
print("  CHECK 4 PASSED.\n")


# ===========================================================================
# CHECK 5: Lemma P385 & Corollary 147 — Direct q-series test of F(z; e^{2pi i x})
#          across ALL previously open regimes!
# ===========================================================================
print("=== CHECK 5: Lemma P385 (block A-2 on (0, 0.16]) & Corollary 147 (direct q-series F(z; q)) ===")

# 5a. Linear margins for v276 block A-2 (gamma = 83 deg, Option B) on a in (0, 0.16]
gam83 = mp.radians(83)
m_left = float(2 * mp.pi * mp.cos(gam83) - mp.log(2) * mp.sin(gam83))
m_right = float(-2 * mp.pi * mp.mpf('0.16') * mp.cos(gam83) + mp.log(2) * mp.sin(gam83))
print(f"  Lemma P385 (block A-2, gamma=83 deg, a in (0, 0.16]): left margin = {m_left:+.5f}, right margin = {m_right:+.5f}")
assert m_left > 0.077 and m_right > 0.565

# 5b. Direct q-series test of Corollary 147 against leading law + all-orders trivial sector
# Test points covering:
#   (i)  a < 0.05 (small & high angles): (0.01, 15), (0.01, 80), (0.03, 35), (0.03, 85)
#   (ii) z near 1 at angles < 40 deg:    (0.96, 15), (0.99, 20), (1.00, 15), (1.00, 30)
#   (iii) 60 < eps < 90 deg:             (0.12, 75), (0.25, 80), (0.50, 75), (0.50, 85), (0.85, 80), (1.00, 85)
test_cases = [
    # (a, eps_deg, r_x_list, label)
    (0.01, 15.0, [1 / 40.0, 1 / 80.0], "small a, low eps"),
    (0.01, 80.0, [1 / 40.0, 1 / 80.0], "small a, high eps (T_ker grows)"),
    (0.03, 35.0, [1 / 40.0, 1 / 80.0], "small a, mid eps"),
    (0.03, 85.0, [1 / 40.0, 1 / 80.0], "small a, 85 deg (T_ker grows)"),
    (0.96, 15.0, [1 / 40.0, 1 / 80.0], "near z=1, eps < 40 deg"),
    (0.99, 20.0, [1 / 40.0, 1 / 80.0], "near z=1, eps < 40 deg"),
    (1.00, 15.0, [1 / 40.0, 1 / 80.0], "z=1, eps=15 deg"),
    (1.00, 30.0, [1 / 40.0, 1 / 80.0], "z=1, eps=30 deg"),
    (0.12, 75.0, [1 / 40.0, 1 / 80.0], "gap a=0.12, 75 deg"),
    (0.25, 80.0, [1 / 40.0, 1 / 80.0], "mid a, 80 deg"),
    (0.50, 75.0, [1 / 40.0, 1 / 80.0], "a=1/2, 75 deg"),
    (0.50, 85.0, [1 / 40.0, 1 / 80.0], "a=1/2, 85 deg"),
    (0.85, 80.0, [1 / 40.0, 1 / 80.0], "high a, 80 deg"),
    (1.00, 85.0, [1 / 40.0, 1 / 80.0], "z=1, 85 deg"),
]

for a_val, eps_deg, r_list, label in test_cases:
    z = mp.exp(2j * mp.pi * mp.mpf(str(a_val)))
    cks = compute_ck_mp(z, K=3)
    res_list = []
    for r_x in r_list:
        x = mp.mpf(r_x) * mp.exp(1j * mp.radians(eps_deg))
        t = -2j * mp.pi * x
        F_val = F_qseries_mp(mp.mpf(str(a_val)), x)
        Tg = T_grow_mp(mp.mpf(str(a_val)), x)
        # Leading law (K=1 trivial term 1/(1-2z)) and higher-order trivial test (K=3)
        # Include T_ker on (0, 0.16] (where Theorem 315 uses J - I); for a > 0.16, K is deeply
        # exponentially small even at |x| = 1/40 so the two-term law holds immediately.
        if a_val <= 0.16:
            Tk = T_ker_mp(mp.mpf(str(a_val)), x)
            approx1 = Tg + Tk + cks[0]
            approx3 = Tg + Tk + cks[0] + cks[1] * t + cks[2] * t**2
            scale = abs(Tg) + abs(Tk) + 1
        else:
            Tk = mp.mpc(0)
            approx1 = Tg + cks[0]
            approx3 = Tg + cks[0] + cks[1] * t + cks[2] * t**2
            scale = abs(Tg) + 1
        err1 = float(abs(F_val - approx1) / (r_x * scale))
        err3 = float(abs(F_val - approx3) / scale)
        res_list.append((err1, err3, float(abs(F_val)), float(abs(Tg)), float(abs(Tk))))
    # Check that normalized O(|x|) error stays O(1) (and when trivial dominates, K=3 beats K=1)
    print(f"  a={a_val:4.2f}, eps={eps_deg:4.1f} ({label:30s}): |F|={res_list[1][2]:.2e}, err/(|x|*scale) = {res_list[0][0]:.3f} -> {res_list[1][0]:.3f}, K=3 rel={res_list[1][1]:.2e}")
    assert res_list[1][0] < 10.0
    if res_list[1][3] < 1e-4 and res_list[1][4] < 1e-4:
        assert res_list[1][1] < 0.2 * res_list[1][0] * r_list[1]

# Also verify exponential decay of T_ker at a = 0.12, eps = 75 deg at |x| = 1/400 (two-term law):
x_small = mp.mpf(1) / 400 * mp.exp(1j * mp.radians(75.0))
F_012 = F_qseries_mp(mp.mpf('0.12'), x_small)
z_012 = mp.exp(2j * mp.pi * mp.mpf('0.12'))
c0_012 = 1 / (1 - 2 * z_012)
c1_012 = -3 * z_012 / (1 - 2 * z_012)**3
t_012 = -2j * mp.pi * x_small
Tk_012 = T_ker_mp(mp.mpf('0.12'), x_small)
print(f"  a=0.12, eps=75.0 at |x|=1/400 (two-term check): |T_ker|={float(abs(Tk_012)):.3e}, |F - c0|/|x|={float(abs(F_012 - c0_012)*400):.3f} (2pi|c1|={float(2*mp.pi*abs(c1_012)):.3f}), |F - c0 - c1*t|={float(abs(F_012 - c0_012 - c1_012*t_012)):.3e}")
assert abs(Tk_012) < 5e-3 and abs(F_012 - c0_012) * 400 < 10.0 and abs(F_012 - c0_012 - c1_012 * t_012) < 5e-3

print("  CHECK 5 PASSED.\n")
print(f"ALL 5 CHECKS PASSED in {time.time() - t_start:.2f} s.")
