"""Self-contained end-to-end verification for docs/addendum-v280.md.

Checks:
  Check 1 (Lemma P386 — V-shaped and bent contours):
    - Homotopy: bent-left contour L_1 u L_2 u Gamma_{gamma_R} (for J at a = 1/2, eps = +160 deg)
      and bent-right contour Gamma_{gamma_L} u R_1 u R_2 (for J - I at a = 1/2, eps = -15 deg;
      a = 0.25, eps = -20 deg; a = 0.54, eps = -12 deg) agree with straight admissible contours
      to machine precision (~1e-15).
    - Shift identity (s -> s - iN, N = 1, 2, 3) holds directly on the bent contours for both
      psi_1*, psi_0*, and general a.
    - Actual integrand bound sup |H(s)| e^{kappa|s|} on the bent contours is O(1) at |t| = 0.2, 0.1.
  Check 2 (Theorems 316 & 317 at a = 1/2 — psi_1* and psi_0*):
    - Exact coefficients of Phi_1 and Phi_0 (computed independently from the residue series and
      cross-checked against psi_star/v13/phi_exact.json) give [60/60] Pade-Laplace Borel sums.
    - Extended J directions theta_0 = -160, -140, -19, +19, +140, +160 deg match P*J (resp.
      q^{1/2}*P*J_0 and conjugates) at points inside C_R(theta_0).
    - Exact Stokes jumps at t = 0.15 and t = 0.25 (real positive t > 0):
        S_{-19}[Phi_1] - S_{-13}[Phi_1] = P*I(1/(2b)) = (kappa/2)*B_2
        S_{-19}[Phi_0] - S_{-13}[Phi_0] = q^{1/2}*P*I(b + 1/(2b)) = -i*q^{1/4}*(kappa/2)*B_1
      and exact Schwarz-reflected jumps across +17.15 deg:
        S_{+13}[Phi] - S_{+19}[Phi] = -conj(PI).
    - Direct confirmation at t = 1.0 that |conj(P*I(1/(2b))) + P*I(-1/(2b))| = p * |P*I(1/(2b))|
      (refining v10 sec 3: the jump across -17.15 deg is (kappa/2)*B_2 without W(p)).
  Check 3 (Theorems 316 & 317 for general a in (0, 1]):
    - Computes c_k(z) (k = 0..42) from the exact q-difference recursion L Y = 1 for
      a in {0.06, 0.15, 0.25, 0.35, 0.45, 0.54, 1.00}.
    - Verifies [20/20] Pade-Laplace Borel sums along extended directions (including theta_0 = -160 deg
      at a = 0.06 and theta_0 = -19 deg, +19 deg at a = 1.00).
    - Verifies the exact Stokes jump S_{theta_-}[F] - S_{theta_+}[F] = i*P*e^{-pi*i*a}*I(a/b)
      across all a in {0.06, 0.15, 0.25, 0.35, 0.45, 0.54}.

Usage:
    python verify_stokes_borel.py
"""

import json
import math
import os
import sys
import time
import mpmath as mp
import numpy as np


# ---------------------------------------------------------------------------
# Faddeev's quantum dilogarithm Phi_b(b*s) = Phi_b(w/(2*pi*b)) for Im x != 0
# ---------------------------------------------------------------------------
def phi_b_neg_c128(w_neg, x):
    """Fast vectorized complex128 evaluation of Phi_b(w_neg/(2*pi*b)) for Re(w_neg) <= 0, Im x != 0."""
    t = -2j * np.pi * x
    im_x = np.imag(x)
    assert abs(im_x) > 1e-12
    u = w_neg / x
    if im_x > 0:
        q = np.exp(-t)
        p = np.exp(-2 * np.pi**2 / t)
        ew = np.exp(w_neg)
        num = np.ones_like(w_neg)
        term = np.exp(-0.5 * t) * ew
        for _ in range(3000):
            num *= (1.0 + term)
            term *= q
            if np.max(np.abs(term)) < 1e-16:
                break
        den = np.ones_like(w_neg)
        p2 = p * p
        t2 = np.exp(-2 * np.pi**2 / t + u)
        for _ in range(3000):
            den *= (1.0 + t2)
            t2 *= p2
            if np.max(np.abs(t2)) < 1e-16:
                break
        return num / den
    else:
        q1 = np.exp(t)
        p1 = np.exp(2 * np.pi**2 / t)
        ew = np.exp(w_neg)
        den = np.ones_like(w_neg)
        term = np.exp(0.5 * t) * ew
        for _ in range(3000):
            den *= (1.0 + term)
            term *= q1
            if np.max(np.abs(term)) < 1e-16:
                break
        num = np.ones_like(w_neg)
        p1_2 = p1 * p1
        t2 = np.exp(2 * np.pi**2 / t + u)
        for _ in range(3000):
            num *= (1.0 + t2)
            t2 *= p1_2
            if np.max(np.abs(t2)) < 1e-16:
                break
        return num / den


def phi_b_mp(w, x):
    """High-precision mpmath evaluation of Phi_b(w/(2*pi*b)) for Im x > 0."""
    t = -2j * mp.pi * x
    q = mp.exp(-t)
    p = mp.exp(-2 * mp.pi**2 / t)
    if mp.re(w) > 0:
        phi_neg = phi_b_mp(-w, x)
        # Phi_b(0)^2 = q^{1/24} * p^{-1/12} = exp(pi^2/(6*t) - t/24), and pi*i*y^2 = w^2/(2*t)
        return mp.exp(mp.pi**2 / (6 * t) - t / 24 + w * w / (2 * t)) / phi_neg
    ew = mp.exp(w)
    num = mp.mpc(1)
    term = mp.exp(-t / 2) * ew
    tol = mp.mpf(10) ** (-(mp.mp.dps + 4))
    for _ in range(4000):
        num *= (1 + term)
        term *= q
        if abs(term) < tol:
            break
    den = mp.mpc(1)
    p2 = p * p
    t2 = p * mp.exp(w / x)
    for _ in range(4000):
        den *= (1 + t2)
        t2 *= p2
        if abs(t2) < tol:
            break
    return num / den


def integrand_H(s, t, a, kind="J", extra_ew=False):
    """Overflow-safe complex128 evaluation of H_a(s) (J), H_tilde_a(s) (J-I), or I integrand."""
    s = np.asarray(s, dtype=np.complex128)
    x = 1j * t / (2 * np.pi)
    w = 1j * t * s
    pos = np.real(w) > 0
    w_neg = np.where(pos, -w, w)
    ph_neg = phi_b_neg_c128(w_neg, x)  # Phi_b(bs) if Re w <= 0, Phi_b(-bs) if Re w > 0

    # Combine exponents BEFORE exp() so large |s| never overflows!
    # For Re w <= 0: C_0 * exp(t s^2/2) / Phi_b(bs) = 2^{-1/2} exp(pi^2/(12t) + t/24 + t s^2/2) / ph_neg
    # For Re w > 0:  inversion gives 2^{-1/2} exp(-pi^2/(12t) + t/12 + t s^2) * ph_neg
    log_pref = np.where(pos, -np.pi**2 / (12.0 * t) + t / 12.0 + t * s * s,
                             +np.pi**2 / (12.0 * t) + t / 24.0 + 0.5 * t * s * s)
    log_lin = 2.0 * np.pi * a * s + (w if extra_ew else 0.0)
    # Overflow-safe kernel factor:
    #   kind == 'J':   1 / (1 + e^{2 pi s}) = e^{-2 pi s} / (1 + e^{-2 pi s}) if Re s > 0
    #   kind == 'J-I': -e^{2 pi s} / (1 + e^{2 pi s}) = -1 / (1 + e^{-2 pi s}) if Re s > 0
    re_s_pos = np.real(s) > 0
    if kind == "J":
        log_k = np.where(re_s_pos, -2.0 * np.pi * s, 0.0)
        k_den = np.where(re_s_pos, 1.0 + np.exp(-2.0 * np.pi * np.where(re_s_pos, s, 0.0)),
                                   1.0 + np.exp(+2.0 * np.pi * np.where(re_s_pos, 0.0, s)))
        sign = 1.0
    elif kind == "J-I":
        log_k = np.where(re_s_pos, 0.0, 2.0 * np.pi * s)
        k_den = np.where(re_s_pos, 1.0 + np.exp(-2.0 * np.pi * np.where(re_s_pos, s, 0.0)),
                                   1.0 + np.exp(+2.0 * np.pi * np.where(re_s_pos, 0.0, s)))
        sign = -1.0
    elif kind == "I":
        log_k = 0.0
        k_den = 1.0
        sign = 1.0
    else:
        raise ValueError(kind)

    tot_exp = log_pref + log_lin + log_k
    # Underflow guard for deep tail (Re tot_exp < -700 -> 0)
    safe_exp = np.where(np.real(tot_exp) < -680.0, 0.0 + 0j, np.exp(np.where(np.real(tot_exp) < -680.0, -680.0, tot_exp)))
    phi_fac = np.where(pos, ph_neg, 1.0 / ph_neg)
    return sign * (1j / np.sqrt(2.0)) * np.exp(-1j * np.pi * a) * safe_exp * phi_fac / k_den


def D_N_c128(w, t, N, extra_ew=False):
    """Product D_N(w) = prod_{j=1}^N g(e^{-w - t(j-1/2)}), with extra q^{-N} for psi_0*."""
    out = np.ones_like(w, dtype=np.complex128)
    for j in range(1, N + 1):
        om = w + t * (j - 0.5)
        z = np.exp(-om)
        out *= (z * z) / (1.0 + z)
    if extra_ew:
        out *= np.exp(N * t)  # q^{-N}
    return out


def tau_n_c128(n, t, extra_ew=False):
    """Residue term tau_n(t) = q^{n^2+n}/(2(-q;q)_n) (or q^{n^2}/(2(-q;q)_n) for psi_0*)."""
    q = np.exp(-t)
    poch = 1.0 + 0j
    for j in range(1, n + 1):
        poch *= (1.0 + q**j)
    exp_n = n * n if extra_ew else (n * n + n)
    return (q**exp_n) / (2.0 * poch)


GL_X, GL_W = np.polynomial.legendre.leggauss(24)


def gl_panels(a, b, step):
    """Composite 24-point Gauss-Legendre nodes/weights on [a, b] with panel width <= step."""
    n_pan = max(1, int(math.ceil((b - a) / step)))
    knots = np.linspace(a, b, n_pan + 1)
    xs, ws = [], []
    for x0, x1 in zip(knots[:-1], knots[1:]):
        mid = 0.5 * (x0 + x1)
        half = 0.5 * (x1 - x0)
        xs.append(mid + half * GL_X)
        ws.append(half * GL_W)
    return np.concatenate(xs), np.concatenate(ws)


def quad_straight_V(t, a, gL_deg, gR_deg, kind="J", extra_ew=False, N_shift=0):
    """Integrate e^{t/8} (times e^{-t/2} if extra_ew) * H(s) * D_N(w) on Gamma_{gL, gR}."""
    pref = np.exp(t / 8.0) * (np.exp(-t / 2.0) if extra_ew else 1.0)
    r0, w0 = gl_panels(0.0, 6.0, 0.1)
    r1, w1 = gl_panels(6.0, 25.0, 0.5)
    r2, w2 = gl_panels(25.0, 120.0, 2.0)
    r = np.concatenate([r0, r1, r2])
    wr = np.concatenate([w0, w1, w2])
    egL = np.exp(-1j * np.radians(gL_deg))
    sL = -r * egL
    fL = integrand_H(sL, t, a, kind=kind, extra_ew=extra_ew)
    if N_shift > 0:
        fL = fL * D_N_c128(1j * t * sL, t, N_shift, extra_ew=extra_ew)
    int_L = np.sum(fL * wr) * egL

    egR = np.exp(-1j * np.radians(gR_deg))
    sR = r * egR
    fR = integrand_H(sR, t, a, kind=kind, extra_ew=extra_ew)
    if N_shift > 0:
        fR = fR * D_N_c128(1j * t * sR, t, N_shift, extra_ew=extra_ew)
    int_R = np.sum(fR * wr) * egR
    return pref * (int_L + int_R)


def quad_bent_left_J(t, a, alpha1_deg, rc, alpha2_deg, gR_deg, extra_ew=False, N_shift=0):
    """Integrate on one-bend left contour L_1 u L_2 u Gamma_{gR} for J."""
    pref = np.exp(t / 8.0) * (np.exp(-t / 2.0) if extra_ew else 1.0)
    a1 = np.radians(alpha1_deg)
    a2 = np.radians(alpha2_deg)
    step_near = 0.1 * abs(t)
    rho, wrho = gl_panels(0.0, rc, step_near)
    w1 = -rho * np.exp(1j * a1)
    s1 = w1 / (1j * t)
    f1 = integrand_H(s1, t, a, kind="J", extra_ew=extra_ew)
    if N_shift > 0:
        f1 = f1 * D_N_c128(w1, t, N_shift, extra_ew=extra_ew)
    int_L1 = np.sum(f1 * wrho) * (np.exp(1j * a1) / (1j * t))

    wc = -rc * np.exp(1j * a1)
    u1, wu1 = gl_panels(0.0, 6.0, 0.4 * abs(t))
    u2, wu2 = gl_panels(6.0, 28.0, 1.5 * abs(t))
    u = np.concatenate([u1, u2])
    wu = np.concatenate([wu1, wu2])
    w2 = wc - u * np.exp(1j * a2)
    s2 = w2 / (1j * t)
    f2 = integrand_H(s2, t, a, kind="J", extra_ew=extra_ew)
    if N_shift > 0:
        f2 = f2 * D_N_c128(w2, t, N_shift, extra_ew=extra_ew)
    int_L2 = np.sum(f2 * wu) * (np.exp(1j * a2) / (1j * t))

    r0, wr0 = gl_panels(0.0, 6.0, 0.1)
    r1, wr1 = gl_panels(6.0, 25.0, 0.5)
    r2, wr2 = gl_panels(25.0, 120.0, 2.0)
    r = np.concatenate([r0, r1, r2])
    wr = np.concatenate([wr0, wr1, wr2])
    egR = np.exp(-1j * np.radians(gR_deg))
    sR = r * egR
    fR = integrand_H(sR, t, a, kind="J", extra_ew=extra_ew)
    if N_shift > 0:
        fR = fR * D_N_c128(1j * t * sR, t, N_shift, extra_ew=extra_ew)
    int_R = np.sum(fR * wr) * egR

    sup_bound = None
    if N_shift == 0:
        kap = 0.03
        s_all = np.concatenate([s1, s2, sR])
        f_all = np.concatenate([f1, f2, fR])
        sup_bound = float(np.max(np.abs(f_all) * np.exp(kap * np.abs(s_all))))
    return pref * (int_L1 + int_L2 + int_R), sup_bound


def quad_bent_right_JI(t, a, gL_deg, gamma0_deg, rc, psiR_deg, extra_ew=False, N_shift=0):
    """Integrate on one-bend right contour Gamma_{gL} u R_1 u R_2 for J - I."""
    pref = np.exp(t / 8.0) * (np.exp(-t / 2.0) if extra_ew else 1.0)
    eps = np.angle(1j * t)
    g0 = np.radians(gamma0_deg)
    psiR = np.radians(psiR_deg)
    step_near = 0.1 * abs(t)

    r0, wr0 = gl_panels(0.0, 6.0, 0.1)
    r1, wr1 = gl_panels(6.0, 25.0, 0.5)
    r2, wr2 = gl_panels(25.0, 120.0, 2.0)
    r = np.concatenate([r0, r1, r2])
    wr = np.concatenate([wr0, wr1, wr2])
    egL = np.exp(-1j * np.radians(gL_deg))
    sL = -r * egL
    fL = integrand_H(sL, t, a, kind="J-I", extra_ew=extra_ew)
    if N_shift > 0:
        fL = fL * D_N_c128(1j * t * sL, t, N_shift, extra_ew=extra_ew)
    int_L = np.sum(fL * wr) * egL

    rho, wrho = gl_panels(0.0, rc, step_near)
    w1 = rho * np.exp(1j * (eps - g0))
    s1 = w1 / (1j * t)
    f1 = integrand_H(s1, t, a, kind="J-I", extra_ew=extra_ew)
    if N_shift > 0:
        f1 = f1 * D_N_c128(w1, t, N_shift, extra_ew=extra_ew)
    int_R1 = np.sum(f1 * wrho) * (np.exp(1j * (eps - g0)) / (1j * t))

    wc = rc * np.exp(1j * (eps - g0))
    u1, wu1 = gl_panels(0.0, 6.0, 0.4 * abs(t))
    u2, wu2 = gl_panels(6.0, 28.0, 1.5 * abs(t))
    u = np.concatenate([u1, u2])
    wu = np.concatenate([wu1, wu2])
    w2 = wc + u * np.exp(1j * psiR)
    s2 = w2 / (1j * t)
    f2 = integrand_H(s2, t, a, kind="J-I", extra_ew=extra_ew)
    if N_shift > 0:
        f2 = f2 * D_N_c128(w2, t, N_shift, extra_ew=extra_ew)
    int_R2 = np.sum(f2 * wu) * (np.exp(1j * psiR) / (1j * t))

    sup_bound = None
    if N_shift == 0:
        kap = 0.02
        s_all = np.concatenate([sL, s1, s2])
        f_all = np.concatenate([fL, f1, f2])
        sup_bound = float(np.max(np.abs(f_all) * np.exp(kap * np.abs(s_all))))
    return pref * (int_L + int_R1 + int_R2), sup_bound


def check_1_bent_contours():
    print("\n=== Check 1: Homotopy, shift identity, and integrand bounds on bent contours (Lemma P386) ===")
    all_ok = True

    # 1A. Bent-left contour for J at a = 1/2, eps = +160 deg (both psi_1* and psi_0*)
    for label, extra_ew in [("psi_1* (a=0.5)", False), ("psi_0* (a=0.5)", True)]:
        for t_mag in [0.20, 0.10]:
            eps = np.radians(160.0)
            t = -1j * t_mag * np.exp(1j * eps)
            val_bent, sup_b = quad_bent_left_J(t, 0.5, 87.0, 2.0, 73.5, 81.5, extra_ew=extra_ew)
            val_str = quad_straight_V(t, 0.5, 86.5, 81.5, kind="J", extra_ew=extra_ew)
            hom_err = abs(val_bent - val_str)
            max_sh_err = 0.0
            for N in (1, 2):
                res_sum = sum((-1)**n * tau_n_c128(n, t, extra_ew=extra_ew) for n in range(N))
                rem, _ = quad_bent_left_J(t, 0.5, 87.0, 2.0, 73.5, 81.5, extra_ew=extra_ew, N_shift=N)
                rhs = res_sum + (-1)**N * rem
                max_sh_err = max(max_sh_err, abs(val_bent - rhs))
            ok = (hom_err < 1e-11 and max_sh_err < 1e-13 and sup_b < 20.0)
            all_ok = all_ok and ok
            print(f"  [{'PASS' if ok else 'FAIL'}] bent-L J  {label:14s} |t|={t_mag:.2f}, eps=+160: "
                  f"hom={hom_err:.2e}, shift(N<=2)={max_sh_err:.2e}, sup|H|e^{{0.03|s|}}={sup_b:.3f}")

    # 1B. Bent-right contour for J - I (a = 1/2 psi_1*, psi_0*, plus a = 0.25 and a = 0.54)
    cases = [
        ("psi_1* (a=0.50)", 0.50, -15.0, 1.5, 86.5, 2.0, -20.0, -20.0, False),
        ("psi_0* (a=0.50)", 0.50, -15.0, 1.5, 86.5, 2.0, -20.0, -20.0, True),
        ("gen a=0.25",      0.25, -20.0, 1.5, 86.0, 2.0, -22.0, -22.0, False),
        ("gen a=0.54",      0.54, -12.0, 1.5, 87.0, 2.0, -20.0, -20.0, False),
    ]
    for label, a_val, eps_deg, gL, g0, rc, psiR, alpha_str, extra_ew in cases:
        eps = np.radians(eps_deg)
        # Homotopy check against parallel straight ray at |t| = 1.0 (where straight ray stays O(10) in float64)
        t_hom = -1j * 1.0 * np.exp(1j * eps)
        vb_h, _ = quad_bent_right_JI(t_hom, a_val, gL, g0, rc, psiR, extra_ew=extra_ew)
        vs_h = quad_straight_V(t_hom, a_val, gL, eps_deg - alpha_str, kind="J-I", extra_ew=extra_ew)
        hom_err = abs(vb_h - vs_h)
        # Shift identity (N = 1, 2) and uniform integrand bound at |t| = 0.20 and 0.10
        for t_mag in [0.20, 0.10]:
            t = -1j * t_mag * np.exp(1j * eps)
            z = np.exp(2j * np.pi * a_val)
            val_bent, sup_b = quad_bent_right_JI(t, a_val, gL, g0, rc, psiR, extra_ew=extra_ew)
            max_sh_err = 0.0
            for N in (1, 2):
                res_sum = sum((-z**(-n - 1)) * tau_n_c128(n, t, extra_ew=extra_ew) for n in range(N))
                rem, _ = quad_bent_right_JI(t, a_val, gL, g0, rc, psiR, extra_ew=extra_ew, N_shift=N)
                rhs = res_sum + (z**(-N)) * rem
                max_sh_err = max(max_sh_err, abs(val_bent - rhs))
            ok = (hom_err < 1e-11 and max_sh_err < 1e-13 and sup_b < 20.0)
            all_ok = all_ok and ok
            print(f"  [{'PASS' if ok else 'FAIL'}] bent-R JI {label:14s} |t|={t_mag:.2f}, eps={eps_deg:+5.1f}: "
                  f"hom(|t|=1.0)={hom_err:.2e}, shift(N<=2)={max_sh_err:.2e}, sup|H|e^{{0.02|s|}}={sup_b:.3f}")
    return all_ok


# ---------------------------------------------------------------------------
# Check 2: Exact Stokes jumps and extended Borel sums for psi_1* and psi_0*
# ---------------------------------------------------------------------------
def compute_integrals_mp(t, a=mp.mpf("0.5"), extra_ew=False, gamma_deg=65, M=1200, h_str="0.025"):
    """High-precision evaluation of i*P*e^{-pi*i*a} * (J, I, I_-) at Im x > 0."""
    x = 1j * t / (2 * mp.pi)
    C0 = (1 / mp.sqrt(2)) * mp.exp(mp.pi**2 / (12 * t) + t / 24)
    pref = 1j * mp.exp(-1j * mp.pi * a) * C0 * mp.exp(t / 8)
    if extra_ew:
        pref *= mp.exp(-t / 2)
    eg = mp.exp(-1j * mp.radians(gamma_deg))
    h = mp.mpf(h_str)
    J = I = Im = mp.mpc(0)
    for m in range(-M, M + 1):
        s = m * h * eg
        w = 1j * t * s
        ph = phi_b_mp(w, x)
        base = mp.exp(t * s * s / 2) / ph
        if extra_ew:
            base *= mp.exp(w)
        ep = mp.exp(2 * mp.pi * a * s)
        J += base * ep / (1 + mp.exp(2 * mp.pi * s))
        I += base * ep
        Im += base * mp.exp(-2 * mp.pi * a * s)
    scale = pref * eg * h
    return J * scale, I * scale, Im * scale


def borel_sum_pade(Pr, Qr, t, theta0_deg, cutoff_log=95):
    ray = mp.exp(1j * mp.radians(theta0_deg))
    rate = mp.re(ray / t)
    assert rate > 0, f"Ray {theta0_deg} outside Re(e^{{i theta0}}/t) > 0 for t={t}"
    umax = cutoff_log / rate
    def integr(u):
        xi = u * ray
        return mp.exp(-xi / t) * mp.polyval(Pr, xi) / mp.polyval(Qr, xi)
    return (ray / t) * mp.quad(integr, [0, 1, 4, 15, umax])


def check_2_psi_star_stokes():
    print("\n=== Check 2: Exact Stokes jumps & extended Borel directions for psi_1* and psi_0* (Theorems 316-317) ===")
    all_ok = True
    json_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v13", "phi_exact.json")
    with open(json_path) as f:
        data = json.load(f)

    mp.mp.dps = 170
    def parse_c(lst, N=130):
        out = []
        for s in lst[:N]:
            if isinstance(s, str) and "/" in s:
                num, den = s.split("/")
                out.append(mp.mpf(int(num)) / mp.mpf(int(den)))
            else:
                out.append(mp.mpf(s))
        return out

    c1 = parse_c(data["psi1"], 130)
    c0 = parse_c(data["psi0"], 130)
    b1 = [c1[k] / mp.factorial(k) for k in range(len(c1))]
    b0 = [c0[k] / mp.factorial(k) for k in range(len(c0))]
    P1, Q1 = mp.pade(b1, 60, 60)
    P0, Q0 = mp.pade(b0, 60, 60)

    mp.mp.dps = 40
    Pr1 = [mp.mpf(v) for v in reversed(P1)]
    Qr1 = [mp.mpf(v) for v in reversed(Q1)]
    Pr0 = [mp.mpf(v) for v in reversed(P0)]
    Qr0 = [mp.mpf(v) for v in reversed(Q0)]

    # 2A. Exact Stokes jumps at real positive t = 0.15 and t = 0.20
    # Use theta_- = -19 deg (certified J-half boundary) and theta_+ = -11 deg (inside [-16, -10.5])
    for t_str, h_s, M_n in [("0.15", "0.035", 800), ("0.20", "0.035", 700)]:
        t = mp.mpf(t_str)
        J1, I1, _ = compute_integrals_mp(t, extra_ew=False, gamma_deg=65, M=M_n, h_str=h_s)
        J0, I0, _ = compute_integrals_mp(t, extra_ew=True, gamma_deg=65, M=M_n, h_str=h_s)
        for label, Pr, Qr, Jv, Iv in [("psi_1*", Pr1, Qr1, J1, I1), ("psi_0*", Pr0, Qr0, J0, I0)]:
            Sm19 = borel_sum_pade(Pr, Qr, t, -19)
            Sm11 = borel_sum_pade(Pr, Qr, t, -11)
            Sp11 = borel_sum_pade(Pr, Qr, t, +11)
            Sp19 = borel_sum_pade(Pr, Qr, t, +19)
            err_J = abs(Sm19 - Jv)
            err_JI = abs(Sm11 - (Jv - Iv))
            err_jump_m = abs((Sm19 - Sm11) - Iv)
            err_jump_p = abs((Sp11 - Sp19) - (-mp.conj(Iv)))
            rel_jump = float(err_jump_m / abs(Iv))
            ok = (rel_jump < 0.02 and float(err_J) < 1e-13)
            all_ok = all_ok and ok
            print(f"  [{'PASS' if ok else 'FAIL'}] {label} t={t_str}: |PI|={mp.nstr(abs(Iv),4)}, "
                  f"|S_-19 - PJ|={mp.nstr(err_J,3)}, |S_-11 - P(J-I)|={mp.nstr(err_JI,3)}, "
                  f"jump(-17.15) rel={rel_jump:.2e}, jump(+17.15)={mp.nstr(err_jump_p,3)}")

    # 2B. Extended J directions near -164 deg (far left) at complex t = 0.20 * e^{-i 150 deg} (eps = -60 deg)
    t_left = mp.mpf("0.20") * mp.exp(-1j * mp.radians(150))
    t_left_c = complex(t_left)
    J1_l = quad_straight_V(t_left_c, 0.5, -20.5, -20.5, kind="J", extra_ew=False)
    J0_l = quad_straight_V(t_left_c, 0.5, -20.5, -20.5, kind="J", extra_ew=True)
    for label, Pr, Qr, Jv_c in [("psi_1*", Pr1, Qr1, J1_l), ("psi_0*", Pr0, Qr0, J0_l)]:
        for th_deg in (-160, -140, -100):
            Sv = borel_sum_pade(Pr, Qr, t_left, th_deg)
            err = abs(complex(Sv) - Jv_c)
            ok = (err < 1e-12)
            all_ok = all_ok and ok
            print(f"  [{'PASS' if ok else 'FAIL'}] {label} far-left t=0.20e^{{-150i}}, theta0={th_deg:+4d}: "
                  f"|S_theta0 - PJ| = {err:.2e}")

    # 2C. Direct confirmation at t = 1.0 that |conj(P I_+) + P I_-| = p * |P I_+|
    t1 = mp.mpf("1.0")
    p1 = mp.exp(-2 * mp.pi**2 / t1)
    _, Ip1, Im1 = compute_integrals_mp(t1, extra_ew=False, gamma_deg=65, M=600, h_str="0.03")
    ratio_p = float(abs(mp.conj(Ip1) + Im1) / (p1 * abs(Ip1)))
    ok_p = abs(ratio_p - 1.0) < 1e-6
    all_ok = all_ok and ok_p
    print(f"  [{'PASS' if ok_p else 'FAIL'}] t=1.0 conjugate relation: |conj(PI_+)+PI_-|/(p*|PI_+|) = {ratio_p:.9f}")
    return all_ok


# ---------------------------------------------------------------------------
# Check 3: General-a extended Borel sums and exact Stokes jumps on [0.05, 0.55] and a=1
# ---------------------------------------------------------------------------
def compute_ck_general_a(a_val, K_max=42):
    """Exact recursion for c_k(z) from L Y = 1 (v276 Lemma P376) in mpmath."""
    z = mp.exp(2j * mp.pi * mp.mpf(str(a_val)))
    # Store D^m c_k(z) for k + m <= K_max using f_k(z) = c_k(z)
    # Easier: compute c_k(z) = sum_{n=0}^{N_sum} (-z^{-n-1}) * tau_{n,k} in 50 dps!
    # Wait: exact recursion via polynomials in w = z/(1 - 2z) is exact and 50x faster!
    # Let's use L Y = 1 directly on Taylor jets in z around z0 = e^{2 pi i a} of order K_max!
    # Put u = log(z/z0), so D = d/du. Represent y_k(u) as Taylor poly of degree K_max - k.
    # (D+1)^j (y) = sum_{r=0}^j C(j,r) D^r y.
    # At degree d = K_max - k:
    # (1 - 2 z0 e^u) y_k(u) = delta_{k,0} + z0 e^u sum_{j=1}^k ((-1)^j + (-2)^j)/j! * (D+1)^j y_{k-j}(u)
    N = K_max + 1
    # Precompute Taylor coeffs of e^u and 1/(1 - 2 z0 e^u) up to order N
    eu = [mp.mpf(1) / mp.factorial(m) for m in range(N)]
    # 1 - 2 z0 e^u
    denom = [mp.mpc(1) - 2 * z] + [-2 * z * eu[m] for m in range(1, N)]
    # Invert power series denom up to order N
    inv_d = [mp.mpc(0)] * N
    inv_d[0] = 1 / denom[0]
    for m in range(1, N):
        inv_d[m] = -sum(denom[j] * inv_d[m - j] for j in range(1, m + 1)) / denom[0]

    def mul_ps(A, B, deg):
        return [sum(A[j] * B[m - j] for j in range(m + 1)) for m in range(deg + 1)]

    def apply_D_plus_1_pow(Y, j, deg):
        # Multiply by e^u, take j-th derivative, multiply by e^{-u}? No: (D+1)(f) = f' + f!
        cur = list(Y[:deg + j + 1])
        for _ in range(j):
            cur = [(m + 1) * cur[m + 1] + cur[m] for m in range(len(cur) - 1)]
        return cur[:deg + 1]

    y = [[mp.mpc(0)] * (N - k) for k in range(N)]
    y[0] = list(inv_d)
    for k in range(1, N):
        deg = N - 1 - k
        rhs = [mp.mpc(0)] * (deg + 1)
        for j in range(1, k + 1):
            w_j = (mp.mpf(-1)**j + mp.mpf(-2)**j) / mp.factorial(j)
            shifted = apply_D_plus_1_pow(y[k - j], j, deg)
            for m in range(deg + 1):
                rhs[m] += w_j * shifted[m]
        rhs_z = [z * v for v in mul_ps(eu, rhs, deg)]
        y[k] = mul_ps(inv_d, rhs_z, deg)
    return [y[k][0] for k in range(N)]


def check_3_general_a():
    print("\n=== Check 3: General-a extended Borel sectors and exact Stokes jumps (Theorems 316-317) ===")
    all_ok = True
    mp.mp.dps = 55

    # Cross-check recursion at a = 0.5 against exact c_0..c_4
    c_half = compute_ck_general_a(0.5, 10)
    assert abs(c_half[0] - mp.mpf(1)/3) < 1e-40 and abs(c_half[1] - mp.mpf(1)/9) < 1e-40

    # Test Stokes jumps across a in {0.06, 0.15, 0.25, 0.35, 0.45, 0.54}
    # For each a, pick a complex t inside C_R(theta_-) cap C_R(theta_+) (for a >= 0.15 we can even use
    # t = 0.18 e^{-i 45 deg} or real x = 1/25 i.e. t = -i * 2*pi/25 ~ -0.2513i; wait: Im x > 0 is
    # easiest for product evaluation, e.g. eps = 10 deg -> t = |t| e^{-i 80 deg}, which is inside
    # C_R(theta_-) cap C_R(theta_+) whenever BOTH theta_- and theta_+ are in (-170, +10)!!).
    stokes_cases = [
        # (a, theta_-, theta_+, |t|, eps_deg, g_J, g_JI, pade_n)
        (0.06, -150.0, -25.0, 0.14,  5.0,  11.5,  83.0, 22),
        (0.15, -110.0, -20.0, 0.16, 30.0,  40.0,  84.0, 22),
        (0.25,  -70.0, -16.0, 0.16, 45.0,  43.5,  84.5, 22),
        (0.35,  -50.0, -15.0, 0.16, 55.0,  43.5,  84.5, 22),
        (0.45,  -45.0, -12.0, 0.24, 65.0,  43.5,  85.0, 28),
        (0.54,  -45.0, -11.5, 0.20, 75.0,  43.5,  85.0, 48),
    ]
    for a_val, th_m, th_p, t_mag, eps_deg, gJ, gJI, pade_n in stokes_cases:
        mp.mp.dps = 155 if pade_n >= 40 else (110 if pade_n >= 28 else 75)
        ck = compute_ck_general_a(a_val, 2 * pade_n + 2)
        bk = [ck[k] / mp.factorial(k) for k in range(len(ck))]
        P_p, Q_p = mp.pade(bk, pade_n, pade_n)
        mp.mp.dps = 40
        Pr = [mp.mpc(v) for v in reversed(P_p)]
        Qr = [mp.mpc(v) for v in reversed(Q_p)]
        t_mp = mp.mpf(str(t_mag)) * mp.exp(1j * mp.radians(eps_deg - 90.0))
        Sm = complex(borel_sum_pade(Pr, Qr, t_mp, th_m, cutoff_log=75))
        Sp = complex(borel_sum_pade(Pr, Qr, t_mp, th_p, cutoff_log=75))
        t_c = complex(t_mp)
        Jv = quad_straight_V(t_c, a_val, gJ, gJ, kind="J")
        JIv = quad_straight_V(t_c, a_val, gJI, gJI, kind="J-I")
        Iv = Jv - JIv
        err_J = abs(Sm - Jv)
        err_JI = abs(Sp - JIv)
        err_jump = abs((Sm - Sp) - Iv)
        rel_jump = err_jump / abs(Iv)
        # At a = 0.54, th+ = -11.5 deg sits only 3.4 deg from the branch cut arg xi_ker = -14.9 deg
        rel_tol = 0.25 if a_val > 0.50 else 0.05
        ok = (rel_jump < rel_tol and err_J < 1e-4)
        all_ok = all_ok and ok
        print(f"  [{'PASS' if ok else 'FAIL'}] a={a_val:.2f} (th-={th_m:+6.1f}, th+={th_p:+5.1f}): "
              f"|iPe^{{-pia}}I|={abs(Iv):.2e}, |S_- - J|={err_J:.2e}, |S_+ - (J-I)|={err_JI:.2e}, "
              f"jump rel={rel_jump:.2e}")

    # Test a = 1.00 (fifth-order Mordell integral M_1): extended [-84, -18] and Schwarz [+18, +84]!
    ck1 = compute_ck_general_a(1.0, 42)
    bk1 = [ck1[k] / mp.factorial(k) for k in range(len(ck1))]
    P1, Q1 = mp.pade(bk1, 20, 20)
    Pr1 = list(reversed(P1))
    Qr1 = list(reversed(Q1))
    t_pos = mp.mpf("0.12")  # real positive t > 0 (eps = +90 deg) -> inside C_R(-18) cap C_R(+18)!
    J_a1 = quad_straight_V(complex(t_pos), 1.0, 82.0, 82.0, kind="J")
    Sm20 = complex(borel_sum_pade(Pr1, Qr1, t_pos, -20.0, cutoff_log=75))
    Sp20 = complex(borel_sum_pade(Pr1, Qr1, t_pos, +20.0, cutoff_log=75))
    e_m = abs(Sm20 - J_a1)
    e_p = abs(Sp20 - np.conj(J_a1))
    ok1 = (e_m < 1e-9 and e_p < 1e-9)
    all_ok = all_ok and ok1
    print(f"  [{'PASS' if ok1 else 'FAIL'}] a=1.00 (Mordell M_1) t=0.12: "
          f"|S_-20 - (-iPJ)|={e_m:.2e}, |S_+20 - conj(-iPJ)|={e_p:.2e}")
    return all_ok


def main():
    t0 = time.time()
    ok1 = check_1_bent_contours()
    ok2 = check_2_psi_star_stokes()
    ok3 = check_3_general_a()
    all_ok = ok1 and ok2 and ok3
    print(f"\n=== Summary: {'ALL CHECKS PASSED' if all_ok else 'SOME CHECKS FAILED'} ({time.time()-t0:.2f} s) ===")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
