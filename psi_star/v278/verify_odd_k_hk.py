"""Self-contained verification script for addendum v278:
Volume rule at roots of unity e^{2*pi*i*h/k} for odd k and EVERY fixed integer h >= 1 (odd and even).

Checks:
  1. Lemma P380: Block multipliers for F(z; q_0) and W(T_0; p_0) at odd k (both odd and even h),
     and radial limit of F and W for Im(a) > h*log(2)/(2*pi*k).
  2. Theorem 310: Exact period-sum state-integral identity S_{h,k}(z) = i*P*e^{-pi*i*a}*[...]
     by direct quadrature of J(a/b), I((a-1)/b), I(a/b) for h = 1, 2, 3, 4, 5, 6 and odd k > h.
  3. Theorem 311: Odd-k volume rule S_{h,k}(z) = W_tilde_{[h]}(T_0; p_0)*Pi(z; h/k)*(1 + O(h/k))
     for odd and even h (h = 2, 3, 4, 5, 6) and growing odd k up to ~361, confirming
     (k/h)*(S_{h,k}/(W_tilde*Pi) - 1) -> K(a) (same complex first correction as h = 1!).
  4. Corollary 145 (the h = 3 exception): exact factorization W_tilde_{[3]}(T; p_0) = (1 - p_0^{-2}*T)(1 - 2*p_0*T),
     exact vanishing at a = u/(2*m_0) (e.g. a = 7/10) along m_0 | k, 3 !| k,
     cancellation of S_{3,k}(z) down to 3/(1 - 2z) + 3*c_1*t + 3*c_2*t^2 + O(k^{-3}), vs exponential growth for m_0 !| k.
  5. Lemma P381, Theorem 312, Corollary 146:
     - Exact symbolic verification of the mod-l congruences for l = 2 and odd l;
     - Exact norms N_tilde_r, M_tilde_r for r = 2, 3, 4;
     - Exact F_q-gcd certification of W_tilde_{[h]}(T; p_0) != 0 on |T| = 1 for ALL 1 <= h <= 2000, h != 3!
"""

import math
import time
import numpy as np
import mpmath as mp
import sympy as sp
import flint

mp.mp.dps = 30
t_start = time.time()


# ==============================================================================
# Self-contained Faddeev Phi_b and state integrals at real x0 = h/k in (0, 1]
# ==============================================================================
def faddeev_log_strip_vec(w0_arr, x):
    """Vectorized complex128 Lambda(w0) for |Im w0| <= pi and real x > 0."""
    xc = float(x)
    out = np.empty(len(w0_arr), dtype=np.complex128)
    h = 0.065
    for idx, wc in enumerate(w0_arr):
        margin = math.pi + math.pi * xc - abs(wc.imag)
        u_max = max(14.0, 42.0 / max(margin, 0.12))
        N = min(int(u_max / h) + 1, 3000)
        k = np.arange(-N, N + 1, dtype=np.float64)
        sig = k * h + 0.5j
        a = math.pi * sig
        b = math.pi * xc * sig
        sa = np.where(a.real >= 0, 1.0, -1.0)
        sb = np.where(b.real >= 0, 1.0, -1.0)
        log_den = sa * a + sb * b
        num = np.exp(-1j * wc * sig - log_den)
        fac = (1.0 - np.exp(-2.0 * sa * a)) * (1.0 - np.exp(-2.0 * sb * b)) * (sa * sb)
        out[idx] = np.sum(num / (sig * fac)) * h
    return out


def log_Phi_b_realx(w_arr, x):
    """log Phi_b(w/(2*pi*b)) for real x > 0 on an array of w values."""
    xc = float(x)
    tc = -2j * math.pi * xc
    pos = w_arr.real > 0
    w_neg = np.where(pos, -w_arr, w_arr)
    N_arr = np.rint(w_neg.imag / (2.0 * math.pi)).astype(np.int64)
    w0 = w_neg - 2j * math.pi * N_arr
    res_neg = faddeev_log_strip_vec(w0, xc)
    p = np.exp(-1j * math.pi / xc)
    for idx in range(len(w_neg)):
        N = int(N_arr[idx])
        if N != 0:
            wp = np.exp(w_neg[idx] / xc)
            if N > 0:
                for j in range(N):
                    res_neg[idx] -= np.log1p(p**(2 * j + 1) * wp)
            else:
                for j in range(-N):
                    res_neg[idx] += np.log1p(p**(-(2 * j + 1)) * wp)
    inv_term = -tc / 24.0 + math.pi**2 / (6.0 * tc) + w_arr * w_arr / (2.0 * tc)
    return np.where(pos, inv_term - res_neg, res_neg)


def state_I_realx(alpha, x, w_center, theta_deg=45.0, h_step=0.05, Rmax=12.0):
    """Compute I(alpha/b) = (1/(2*pi*b)) int_{w_center + e^{-i*theta} R} exp(-w^2/(2t) + alpha*w/x - Lambda(w)) dw."""
    xc = float(x)
    b = math.sqrt(xc)
    tc = -2j * math.pi * xc
    edir = np.exp(-1j * math.radians(theta_deg))
    N = int(Rmax / h_step) + 1
    r = np.arange(-N, N + 1, dtype=np.float64) * h_step
    w = complex(w_center) + r * edir
    lphi = log_Phi_b_realx(w, xc)
    expo = -w * w / (2.0 * tc) + float(alpha) * w / xc - lphi
    mx = np.max(expo.real)
    mask = expo.real > mx - 55.0
    tot = np.exp(mx) * np.sum(np.exp(expo[mask] - mx)) * (edir * h_step / (2.0 * math.pi * b))
    return mp.mpc(tot.real, tot.imag)


def state_J_realx(a, x, gamma_deg=30.0):
    """Compute J(a/b) on s = r*e^{-i*gamma} (so w = 2*pi*x*s) at real x > 0."""
    xc = float(x)
    b = math.sqrt(xc)
    tc = -2j * math.pi * xc
    gr = math.radians(gamma_deg)
    edir = np.exp(-1j * gr)
    h = min(0.06, 0.075 * math.cos(gr))
    Smax = max(20.0, min(50.0, 6.0 / math.sqrt(abs(tc))))
    N = int(Smax / h) + 1
    r = np.arange(-N, N + 1, dtype=np.float64) * h
    s = r * edir
    w = 1j * tc * s
    lphi = log_Phi_b_realx(w, xc)
    u2 = 2.0 * math.pi * s
    log_ker = np.where(u2.real <= 0, -np.log1p(np.exp(np.minimum(u2.real, 0.0) + 1j * u2.imag)),
                       -u2 - np.log1p(np.exp(np.minimum(-u2.real, 0.0) - 1j * u2.imag)))
    expo = 0.5 * tc * s * s + 2.0 * math.pi * float(a) * s - lphi + log_ker
    mx = np.max(expo.real)
    mask = expo.real > mx - 55.0
    # dy = b*ds
    tot = np.exp(mx) * np.sum(np.exp(expo[mask] - mx)) * (b * edir * h)
    return mp.mpc(tot.real, tot.imag)


def find_saddles(a):
    """Return growing saddle w0 (Im w0 in (0, 2*pi), W = e^{w0} with Im W > 0, W^2 + W = 1/z)
    and decaying saddle w1 (near Re w1 < 0, Im w1 in (-pi, 0), W1 = e^{w1} = -1 - W? Actually w1 = Log(W1)).
    """
    z = mp.exp(2j * mp.pi * a)
    s = mp.sqrt(1 + 4 / z)
    r1 = (-1 + s) / 2
    r2 = (-1 - s) / 2
    W = r1 if mp.im(r1) > 0 else r2
    W1 = r2 if mp.im(r1) > 0 else r1
    # Growing saddle of Q_{a-1}(w) = -w^2/2 - 2*pi*i*(a-1)*w + Li_2(-e^w):
    # w0 = log(W) with Im w0 in (0, pi)
    w0 = mp.log(W)
    if mp.im(w0) < 0:
        w0 += 2j * mp.pi
    # Decaying saddle of Q_a(w): w1 = log(W1) with Im w1 in (-pi, 0)
    w1 = mp.log(W1)
    if mp.im(w1) > 0:
        w1 -= 2j * mp.pi
    return W, w0, w1


def S_hk(z, h, k):
    q0 = mp.exp(2j * mp.pi * h / k)
    s = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(k):
        s += z**n * q0**(n * (n + 1) // 2) * poch
        poch *= (1 + q0**(n + 1))
    return s


def W_tilde(T, p, h):
    s = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(h):
        s += (-T)**n * p**(n * (n + 1)) * poch
        poch *= (1 - p**(2 * n + 1))
    return s


def Pi_val(a, x):
    W, w0, _ = find_saddles(a)
    t = -2j * mp.pi * x
    V = -w0**2 / 2 - 2j * mp.pi * (a - 1) * w0 + mp.polylog(2, -W)
    return (1 + W) * mp.sqrt(W) * mp.sqrt(mp.pi / (t * (1 + 2 * W))) * mp.exp((V + mp.pi**2 / 12) / t)


def K_first_corr(a):
    """Exact first correction K(a) of v248 Theorem 272 / v252 Theorem 279 (3):
    K(a) = -2*pi*i * (W + 1)*(20*W^2 + 9*W + 2) / (12*(2*W + 1)^3) ... check sign!
    Wait: in v248, Pi*(1 + K(a)*x), let's check against h=1 directly in Check 3!
    """
    W, _, _ = find_saddles(a)
    return -2j * mp.pi * (W + 1) * (20 * W**2 + 9 * W + 2) / (12 * (2 * W + 1)**3)


# ==============================================================================
# CHECK 1: Lemma P378 — Block multipliers & radial limits for Im(a) large
# ==============================================================================
print("=" * 78)
print("CHECK 1 (Lemma P380): Block multipliers & radial limits (odd & even h, odd k)")
print("=" * 78)
for h, k in [(1, 5), (2, 5), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)]:
    a = mp.mpc("0.31", "0.55")  # Im(a) > h*log(2)/(2*pi*k)
    z = mp.exp(2j * mp.pi * a)
    p0 = mp.exp(-1j * mp.pi * k / h)
    T0 = mp.exp(1j * mp.pi * (2 * a - 1) * k / h)
    # Full W(T0; p0) vs W_tilde/(1-2z^k)
    W_full = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(140):
        W_full += (-T0)**n * p0**(n * (n + 1)) * poch
        poch *= (1 - p0**(2 * n + 1))
    err_W = abs(W_full - W_tilde(T0, p0, h) / (1 - 2 * z**k))
    # Full W(p0^2*T0; p0) vs W_tilde(p0^2*T0; p0)/(1-2z^k)
    W_full2 = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(140):
        W_full2 += (-(p0**2 * T0))**n * p0**(n * (n + 1)) * poch
        poch *= (1 - p0**(2 * n + 1))
    err_W2 = abs(W_full2 - W_tilde(p0**2 * T0, p0, h) / (1 - 2 * z**k))
    # Full F(z; q0) vs S_{h,k}/(1-2z^k)
    q0 = mp.exp(2j * mp.pi * h / k)
    F_full = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(140):
        F_full += z**n * q0**(n * (n + 1) // 2) * poch
        poch *= (1 + q0**(n + 1))
    err_F = abs(F_full - S_hk(z, h, k) / (1 - 2 * z**k))
    print(f"  (h={h}, k={k}): |F - S/(1-2z^k)|={float(err_F):.2e}, |W - Wt/(1-2z^k)|={float(err_W):.2e}, |W2 - Wt2/(1-2z^k)|={float(err_W2):.2e}")
    assert max(err_F, err_W, err_W2) < 1e-24
print("CHECK 1 PASSED.\n")


# ==============================================================================
# CHECK 2: Theorem 309 — Exact state-integral identity by direct quadrature
# ==============================================================================
print("=" * 78)
print("CHECK 2 (Theorem 310): Exact period-sum identity by direct quadrature")
print("=" * 78)
quad_cases = [
    (1, 5, "0.33"),
    (2, 5, "0.27"),
    (2, 7, "0.61"),
    (3, 5, "0.41"),
    (3, 7, "0.23"),
    (4, 7, "0.52"),
    (4, 9, "0.37"),
    (5, 7, "0.45"),
    (6, 7, "0.31"),
    (6, 11, "0.68"),
]
max_rel_err = mp.mpf(0)
for h, k, a_str in quad_cases:
    a = mp.mpf(a_str)
    x0 = mp.mpf(h) / k
    b = mp.sqrt(x0)
    t = -2j * mp.pi * x0
    P = mp.exp(mp.pi**2 / (12 * t) + t / 6) / (mp.sqrt(2) * b)
    z = mp.exp(2j * mp.pi * a)
    p0 = mp.exp(-1j * mp.pi * k / h)
    T0 = mp.exp(1j * mp.pi * (2 * a - 1) * k / h)
    _, w0, w1 = find_saddles(a)
    val_J = state_J_realx(a, x0, gamma_deg=30.0)
    val_Ig = state_I_realx(a - 1, x0, w0, theta_deg=45.0, h_step=0.05, Rmax=22.0)
    val_Id = state_I_realx(a, x0, w1, theta_deg=45.0, h_step=0.05, Rmax=22.0)
    rhs = 1j * P * mp.exp(-1j * mp.pi * a) * (
        (1 - 2 * z**k) * val_J
        - val_Ig * W_tilde(T0, p0, h)
        + p0 * T0 * val_Id * W_tilde(p0**2 * T0, p0, h)
    )
    lhs = S_hk(z, h, k)
    rel = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
    max_rel_err = max(max_rel_err, rel)
    print(f"  (h={h}, k={k:2d}, a={a_str}): |S_{{h,k}}|={float(abs(lhs)):10.4f} | rel err = {float(rel):.3e}")
assert max_rel_err < 1e-12, f"Quadrature check failed: {max_rel_err}"
print("CHECK 2 PASSED.\n")


# ==============================================================================
# CHECK 3: Theorem 310 — Odd-k volume rule & h-independent complex first correction
# ==============================================================================
print("=" * 78)
print("CHECK 3 (Theorem 311): Volume rule for odd & even h and growing odd k")
print("=" * 78)
# Test (k/h)*(S_{h,k}/(W_tilde*Pi) - 1) -> K(a) at a = 0.30 and a = 0.62 for h = 1, 2, 3, 4, 5, 6!
for a_str in ["0.30", "0.62"]:
    a = mp.mpf(a_str)
    z = mp.exp(2j * mp.pi * a)
    Ka = K_first_corr(a)
    print(f"  a = {a_str}: K(a) = {complex(Ka):.6f} (|K| = {float(abs(Ka)):.6f})")
    for h in [1, 2, 3, 4, 5, 6]:
        # Pick two large odd k coprime to h: near 250*h/2 and 500*h/2 (say k ~ 251, 503, adjusted coprime to 2h)
        ks = []
        for target in [180, 360]:
            kc = target + 1
            while math.gcd(kc, 2 * h) != 1:
                kc += 2
            ks.append(kc)
        dists = []
        for k in ks:
            p0 = mp.exp(-1j * mp.pi * k / h)
            T0 = mp.exp(1j * mp.pi * (2 * a - 1) * k / h)
            wt = W_tilde(T0, p0, h)
            # Compute S_{h,k} in high precision (mp.dps = 30 -> up to ~10^25 safely, here Vol*k/(2pi h) <= 360*1/(2pi) ~ 57 => e^57 ~ 10^25! Use workdps(60))
            with mp.workdps(60):
                a60 = mp.mpf(a_str)
                z60 = mp.exp(2j * mp.pi * a60)
                sval = S_hk(z60, h, k)
                pval = Pi_val(a60, mp.mpf(h) / k)
                p0_60 = mp.exp(-1j * mp.pi * k / h)
                T0_60 = mp.exp(1j * mp.pi * (2 * a60 - 1) * k / h)
                wt60 = W_tilde(T0_60, p0_60, h)
                corr = (mp.mpf(k) / h) * (sval / (wt60 * pval) - 1)
                dists.append((k, float(abs(corr - K_first_corr(a60))), float(abs(wt60))))
        print(f"    h={h}: k={dists[0][0]} (|Wt|={dists[0][2]:.3f}) dist={dists[0][1]:.4f} -> k={dists[1][0]} (|Wt|={dists[1][2]:.3f}) dist={dists[1][1]:.4f}")
        assert dists[1][1] < dists[0][1] * 0.65 and dists[1][1] < 0.08
print("CHECK 3 PASSED.\n")


# ==============================================================================
# CHECK 4: Corollary 144 — The h = 3 exception & exact cancellation to trivial sector
# ==============================================================================
print("=" * 78)
print("CHECK 4 (Corollary 145): h = 3 exact factorization & infinite-subsequence cancellation")
print("=" * 78)
# Verify factorization algebraically in Q(p0)[T] where p0^2 - p0 + 1 = 0
T_sym, p_sym = sp.symbols("T p")
phi6 = sp.cyclotomic_poly(6, p_sym)
W3_expr = 1 - T_sym * p_sym**2 * (1 - p_sym) + T_sym**2 * p_sym**6 * (1 - p_sym) * (1 - p_sym**3)
# Note p_sym^{-2} = -p_sym mod phi6!
fac_expr = (1 + p_sym * T_sym) * (1 - 2 * p_sym * T_sym)
diff3 = sp.Poly(sp.expand(W3_expr - fac_expr), T_sym)
for coeff in diff3.all_coeffs():
    assert sp.rem(sp.Poly(coeff, p_sym), sp.Poly(phi6, p_sym)).is_zero
print("  Exact symbolic factorization W_tilde_{[3]}(T; p_0) = (1 - p_0^{-2} T)(1 - 2 p_0 T) verified.")

# Test at a = 7/10 (m_0 = 5, u = 7, u + m_0 = 12 divisible by 3, Vol(0.7) = 0.8038 -> fast convergence!)
a_ex = mp.mpf(7) / 10
z_ex = mp.exp(2j * mp.pi * a_ex)
c0 = 1 / (1 - 2 * z_ex)
c1 = -3 * z_ex / (1 - 2 * z_ex)**3
c2 = -z_ex * (16 * z_ex**2 + 36 * z_ex + 5) / (2 * (2 * z_ex - 1)**5)
print(f"  Testing a = 7/10 (Vol = 0.8038): |3/(1 - 2z)| = {float(abs(3*c0)):.6f}")
errs_c2 = []
for k in [115, 205, 325, 505, 655]:
    with mp.workdps(60):
        a60 = mp.mpf(7) / 10
        z60 = mp.exp(2j * mp.pi * a60)
        sval = S_hk(z60, 3, k)
        t60 = -2j * mp.pi * 3 / k
        c0_60 = 1 / (1 - 2 * z60)
        c1_60 = -3 * z60 / (1 - 2 * z60)**3
        c2_60 = -z60 * (16 * z60**2 + 36 * z60 + 5) / (2 * (2 * z60 - 1)**5)
        e0 = abs(sval - 3 * c0_60)
        e1 = abs(sval - 3 * (c0_60 + c1_60 * t60))
        rel_c2 = abs((sval - 3 * (c0_60 + c1_60 * t60)) / (3 * c2_60 * t60**2) - 1)
        errs_c2.append(float(rel_c2))
        print(f"    k={k:3d} (5|k): |S_{{3,k}}|={float(abs(sval)):.6f} | |S - 3c0|={float(e0):.3e} | |S - 3(c0+c1 t)|={float(e1):.3e} | |(rem/(3 c2 t^2))-1|={float(rel_c2):.4f}")
assert errs_c2[-1] < 0.05 and errs_c2[-1] < errs_c2[0] * 0.25
# Compare with k = 323 (5 !| k, gcd(323, 6) = 1):
with mp.workdps(60):
    a60 = mp.mpf(7) / 10
    z60 = mp.exp(2j * mp.pi * a60)
    s_grow = S_hk(z60, 3, 323)
    print(f"    k=323 (5!|k): |S_{{3,323}}| = {float(abs(s_grow)):.3e} (exponential growth!)")
    assert abs(s_grow) > 1e5
print("CHECK 4 PASSED.\n")


# ==============================================================================
# CHECK 5: Lemma P379, Theorem 311, Corollary 145 — Congruences, norms,
#          and exact F_q-gcd certification for ALL 1 <= h <= 2000, h != 3
# ==============================================================================
print("=" * 78)
print("CHECK 5 (Lemma P381, Theorem 312, Corollary 146): Congruences, norms, F_q cert")
print("=" * 78)


def W_tilde_sym(h, p_expr):
    s = sp.Integer(0)
    poch = sp.Integer(1)
    for n in range(h):
        s += (-T_sym)**n * p_expr**(n * (n + 1)) * poch
        poch *= (1 - p_expr**(2 * n + 1))
    return sp.expand(s)


# 5A: Exact congruences
for h, l, r in [(4, 2, 1), (6, 2, 3), (10, 2, 5), (5, 5, 1), (7, 7, 1), (10, 5, 2), (12, 3, 4), (15, 5, 3)]:
    if l == 2:
        phi = sp.cyclotomic_poly(r, p_sym)
        rhs = sum((-T_sym)**n * p_sym**(n * (n + 1)) * sp.prod(1 - p_sym**(2 * j + 1) for j in range(n)) for n in range((r + 1) // 2))
    else:
        phi = sp.cyclotomic_poly(2 * r, p_sym)
        a_pow = 0
        tmp = h
        while tmp % l == 0:
            tmp //= l
            a_pow += 1
        rhs = W_tilde_sym(r, p_sym) * (1 + 2 * T_sym**r)**(l**a_pow - 1)
    diff = sp.Poly(sp.expand(W_tilde_sym(h, p_sym) - rhs), T_sym)
    for coeff in diff.all_coeffs():
        assert sp.rem(sp.Poly(coeff, p_sym, modulus=l), sp.Poly(phi, p_sym, modulus=l)).is_zero
print("  5A: All 8 mod-l congruences (l = 2 and odd l) verified identically.")

# 5B: Exact norms N_tilde_r, M_tilde_r for r = 2, 3, 4
expected_norms = {
    2: ({}, {17: 1}),
    3: (0, {3: 4, 5: 2}),
    4: ({17: 2, 41: 2}, {3: 4, 73: 1, 89: 1, 3217: 1}),
}
for r in [2, 3, 4]:
    phi = sp.cyclotomic_poly(2 * r, p_sym)
    A = W_tilde_sym(r, p_sym)
    p_inv = -p_sym**(r - 1)
    B = sp.expand(T_sym**(r - 1) * W_tilde_sym(r, p_inv).subs(T_sym, 1 / T_sym))
    R = sp.resultant(sp.Poly(A, T_sym), sp.Poly(B, T_sym))
    R_red = sp.rem(sp.Poly(R, p_sym), sp.Poly(phi, p_sym)).as_expr()
    N_r = sp.resultant(sp.Poly(phi, p_sym), sp.Poly(R_red, p_sym)) if R_red != 0 else 0
    M = sp.resultant(sp.Poly(A, T_sym), sp.Poly(T_sym**r + 2, T_sym))
    M_red = sp.rem(sp.Poly(M, p_sym), sp.Poly(phi, p_sym)).as_expr()
    M_r = sp.resultant(sp.Poly(phi, p_sym), sp.Poly(M_red, p_sym)) if M_red != 0 else 0
    fN = sp.factorint(abs(int(N_r))) if N_r != 0 else 0
    fM = sp.factorint(abs(int(M_r))) if M_r != 0 else 0
    print(f"  5B: r={r}: N_tilde_r = {fN}, M_tilde_r = {fM}")
    assert (fN, fM) == expected_norms[r]

# 5C: Exact F_q-gcd certification for ALL 1 <= h <= 2000, h != 3!
t_cert = time.time()


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def primitive_root(q):
    phi = q - 1
    facs = set()
    tmp = phi
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            facs.add(d)
            tmp //= d
        d += 1
    if tmp > 1:
        facs.add(tmp)
    for g in range(2, q):
        if all(pow(g, phi // f, q) != 1 for f in facs):
            return g
    raise RuntimeError("No primitive root found")


def certify_h_Fq(h, max_primes=10):
    if h == 1:
        return True, 0, 0
    m = 2 * h
    q = m + 1
    tried = 0
    while tried < max_primes:
        while not is_prime(q):
            q += m
        tried += 1
        g = primitive_root(q)
        rho = pow(g, (q - 1) // m, q)
        assert pow(rho, h, q) == q - 1
        rho_inv = pow(rho, q - 2, q)
        cA = [0] * h
        cB = [0] * h
        pA, pB = 1, 1
        r2 = (rho * rho) % q
        r2i = (rho_inv * rho_inv) % q
        powA, powB = rho, rho_inv
        for n in range(h):
            sgn = 1 if (n % 2 == 0) else (q - 1)
            exp_n = (n * (n + 1)) % m
            cA[n] = (sgn * pow(rho, exp_n, q) * pA) % q
            cB[h - 1 - n] = (sgn * pow(rho_inv, exp_n, q) * pB) % q
            pA = (pA * (1 - powA)) % q
            pB = (pB * (1 - powB)) % q
            powA = (powA * r2) % q
            powB = (powB * r2i) % q
        # Verify neither leading coefficient vanished mod q
        assert cA[-1] != 0 and cB[-1] == 1
        G = flint.nmod_poly(cA, q).gcd(flint.nmod_poly(cB, q))
        if G.degree() == 0:
            return True, q, tried
        q += m
    return False, 0, tried


H_MAX = 2000
certified = 0
multi_prime = []
uncertified = []
for h in range(1, H_MAX + 1):
    if h == 3:
        continue
    ok, q_used, tries = certify_h_Fq(h)
    if ok:
        certified += 1
        if tries > 1:
            multi_prime.append((h, q_used, tries))
    else:
        uncertified.append(h)

print(f"  5C: Certified {certified}/{H_MAX - 1} values of h in [1, {H_MAX}] \\ {{3}} in {time.time() - t_cert:.2f}s.")
print(f"      Values needing >1 prime: {multi_prime}")
print(f"      Uncertified: {uncertified}")
assert certified == H_MAX - 1 and len(uncertified) == 0
print("CHECK 5 PASSED.\n")
print(f"ALL 5 CHECKS PASSED in {time.time() - t_start:.1f}s.")
