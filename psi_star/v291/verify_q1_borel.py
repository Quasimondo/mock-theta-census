#!/usr/bin/env python3
"""
Verification script for addendum v291:
  Exact Borel summability, global 360-degree continuation, exact half-turn
  involution, all-instanton Stokes jumps across both real half-axes,
  unconditional proof of Observation M86 and R_conv(B_1) = 2*pi^2/5,
  and the resurgent dual-factor law at q = 1.

Checks:
  1. Lemma P415: Single-integral representations, Proposition K' identities,
     clean-strip identity, left-half-plane Faddeev product formula, and exact
     half-turn involution J0t(e^{i*pi}*r) = J2(r), J2t(e^{i*pi}*r) = J0(r).
  2. Lemma P416: 128-bit python-flint Arb certification of the 5 straight-line
     descent patches for J0t on [-5, 176] deg and 5 patches for J2t on [-5, 186] deg.
  3. Theorem 340 (a): Exact Borel summability of S(tau) and S(-tau) against
     [40/40] Pade-Borel approximants across all four quadrants + optimal
     truncation Gevrey-1 remainder check.
  4. Theorem 340 (b): Exact all-instanton Stokes jumps across R_{>0} and R_{<0},
     median Borel sums on R_{>0}, and leading Stokes multipliers +/- 2i.
  5. Theorem 340 (c)-(d): Exact Cauchy dispersion formula for alpha_j, exact
     Cauchy-Borel integral for B_1(xi) on -2*pi^2/5 < Re(xi) < 8*pi^2/5,
     Observation M86 at j = 40, 60, 80, and Bessel-series ratio -> -1/8.
  6. Theorem 341 & Corollary 160: Exact resurgent dual-factor laws for
     O(e^{-tau}) and G(-1; e^{-tau}) on Im(tau) < 0 and Im(tau) > 0 near
     the imaginary axis.
"""

import os
import sys
import time
import numpy as np
import mpmath as mp
from flint import arb, acb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "v214"))
sys.path.insert(0, os.path.join(HERE, "..", "v290"))

from large_orders import engine as large_order_engine
from verify_borel_exact import make_faddeev_evaluator

mp.mp.dps = 35
PHI_G = (1 + mp.sqrt(5)) / 2
LOG_PHI = mp.log(PHI_G)
C0_CONST = mp.sqrt(2 / mp.sqrt(5))
E0_CONST = mp.pi ** 2 / 20


def G_q1(s, tau):
    """G(s; q) = sum_{m>=0} s^m q^{m(m+1)/2} / (q^2; q^2)_m, q = exp(-tau), Re(tau) > 0."""
    q = mp.exp(-tau)
    q2 = q * q
    tot = mp.mpc(0)
    term = mp.mpc(1)
    for m in range(1, 500):
        tot += term
        term *= s * (q ** m) / (1 - q2 ** m)
        if abs(term) < mp.mpf("1e-36") * max(1, abs(tot)):
            tot += term
            break
    return tot


def EO_q1_tau(tau):
    """E_0, O_0, E_2, O_2 of Proposition K' with non-principal powers exp(-pi^2*k/(2*tau))."""
    p2 = mp.exp(-2 * mp.pi ** 2 / tau)
    E0 = O0 = E2 = O2 = mp.mpc(0)
    den = mp.mpc(1)
    for n in range(250):
        if n > 0:
            den *= (1 - p2 ** n)
        c2 = (1j ** n) * mp.exp(-mp.pi ** 2 * (n * n) / (2 * tau)) / den
        c0 = (1j ** n) * mp.exp(-mp.pi ** 2 * (n * (n + 2)) / (2 * tau)) / den
        if n % 2 == 0:
            E2 += c2
            E0 += c0
        else:
            O2 += c2
            O0 += c0
        if abs(c2) < mp.mpf("1e-36") and n > 6:
            break
    return E0, O0, E2, O2


def ABC_series(P):
    """A(P), B(P), C(P) from Proposition K'."""
    A = B = C = mp.mpc(0)
    den_even = mp.mpc(1)
    den_odd = mp.mpc(1)
    for k in range(120):
        if k > 0:
            den_even *= (1 - P ** (2 * k - 1)) * (1 - P ** (2 * k))
        den_odd = den_even * (1 - P ** (2 * k + 1))
        sgn = mp.mpf(-1) ** k
        tA = sgn * (P ** (k * k)) / den_even
        tB = sgn * (P ** (k * (k + 2))) / den_odd
        tC = sgn * (P ** (k * (k + 1))) / den_odd
        A += tA
        B += tB
        C += tC
        if abs(tA) < mp.mpf("1e-36") and abs(tC) < mp.mpf("1e-36") and k > 4:
            break
    return A, B, C


def cut_plane_arg(tau):
    """Argument of tau in (-pi/2, 3*pi/2) on C \\ i R_{<=0}."""
    ang = mp.arg(tau)
    if ang < -mp.pi / 2:
        ang += 2 * mp.pi
    return ang


_FADDEEV_CACHE = {}


def get_faddeev_fn(b, target_bits=70):
    key = (mp.nstr(mp.re(b), 25), mp.nstr(mp.im(b), 25), target_bits)
    fn = _FADDEEV_CACHE.get(key)
    if fn is None:
        fn = make_faddeev_evaluator(b, target_bits=target_bits)
        _FADDEEV_CACHE[key] = fn
    return fn


def eval_strip_integral(kind, tau, th_deg, L=12.0, N=200, target_bits=70):
    """
    Evaluate J0t, J2t, or I0c on C \\ i R_{<=0} using the Faddeev strip integral.
    By Cauchy's theorem inside the pole-free strip S^theta, shifting the line to
    the strip centerline u = pi + lam * exp(i*theta) maximizes the pole margin
    (dist = pi * sin(theta)) and gives spectral trapezoidal accuracy.
    kind in ('J0t', 'J2t', 'I0c').
    """
    ang = cut_plane_arg(tau)
    b = mp.sqrt(abs(tau) / mp.pi) * mp.exp(1j * (ang / 2 - mp.pi / 4))
    phi_fn = get_faddeev_fn(b, target_bits=target_bits)
    tau_sqrt = mp.exp(1j * mp.pi / 4) * mp.sqrt(mp.pi) * b
    c0 = mp.exp(tau / 8) / (mp.sqrt(2 * mp.pi) * tau_sqrt)
    th = mp.radians(th_deg)
    eth = mp.exp(1j * th)
    u0 = mp.pi
    if kind == "J0t":
        a, pref = 2 * mp.pi, -c0
    elif kind == "J2t":
        a, pref = mp.pi, -1j * c0
    elif kind == "I0c":
        a, pref = mp.mpf(0), c0
    else:
        raise ValueError(kind)
    h = 2 * mp.mpf(L) / N
    s = mp.mpc(0)
    for k in range(-N // 2, N // 2 + 1):
        lam = k * h
        u = u0 + lam * eth
        x = (1j * (u - mp.pi) + tau) / (2 * mp.pi * b)
        val = mp.exp(-((u - a) ** 2) / (2 * tau) + 1j * u / 2) * phi_fn(x)
        w = mp.mpf("0.5") if abs(k) == N // 2 else mp.mpf(1)
        s += w * val
    return pref * s * eth * h


def get_alphas(N=82, dps=140):
    """Exact alpha_j = 2^j * a_j(1/2, 1/4; (sqrt(5)-1)/2) for 0 <= j <= N."""
    raw = large_order_engine(+1, N)
    with mp.workdps(dps):
        y = (mp.sqrt(5) - 1) / 2
        out = []
        for j, (u, v) in enumerate(raw):
            val = mp.mpf(u.numerator) / mp.mpf(u.denominator) + y * mp.mpf(v.numerator) / mp.mpf(v.denominator)
            out.append((mp.mpf(2) ** j) * val)
    return out


def build_pade_borel(alphas, deg=40):
    """[deg/deg] Pade approximant to B_1(xi) = sum_{j>=1} alpha_j/(j-1)! xi^{j-1}."""
    with mp.workdps(140):
        b_coeffs = [alphas[j] / mp.factorial(j - 1) for j in range(1, 2 * deg + 2)]
        p_poly, q_poly = mp.pade(b_coeffs, deg, deg)
        p_rev = [mp.mpf(c) for c in p_poly[::-1]]
        q_rev = [mp.mpf(c) for c in q_poly[::-1]]

    def B1_eval(xi):
        return mp.polyval(p_rev, xi) / mp.polyval(q_rev, xi)

    return B1_eval


def borel_laplace_sum(B_eval, tau, psi_deg, sign_exp=+1, R_max=35.0, n_panels=12):
    """
    Evaluate c0 * exp(sign_exp * pi^2/(20*tau)) * (1 + int_0^{inf e^{i*psi}} e^{-xi/tau} B(xi) dxi)
    using composite 32-point Gauss-Legendre along ray arg(xi) = psi_deg.
    """
    psi = mp.radians(psi_deg)
    epsi = mp.exp(1j * psi)
    xg, wg = np.polynomial.legendre.leggauss(32)
    # Geometric panel edges from 0 to R_max
    edges = [0.0] + [R_max * (0.5 ** k) for k in range(n_panels - 1, -1, -1)]
    tot = mp.mpc(0)
    for a_e, b_e in zip(edges[:-1], edges[1:]):
        mid = mp.mpf(a_e + b_e) / 2
        half = mp.mpf(b_e - a_e) / 2
        for xi_n, wi_n in zip(xg, wg):
            t = mid + half * mp.mpf(float(xi_n))
            w = half * mp.mpf(float(wi_n))
            xi = t * epsi
            tot += w * mp.exp(-xi / tau) * B_eval(xi)
    return C0_CONST * mp.exp(sign_exp * E0_CONST / tau) * (1 + epsi * tot)


# ==============================================================================
# CHECK 1: Lemma P415
# ==============================================================================
def check_1():
    print("\n=== CHECK 1: Lemma P415 (single integrals, LHP product, half-turn involution) ===")
    # 1a. Proposition K' determinant, A/B/C dictionary, and RHP single-integral matches
    max_det_err = mp.mpf(0)
    max_j0t_err = mp.mpf(0)
    max_j2t_err = mp.mpf(0)
    max_clean_err = mp.mpf(0)
    for phi_deg, th0, th2 in [(-30, 15, 15), (0, 20, 20), (45, 25, 25), (80, 40, 40)]:
        tau = mp.mpf("0.25") * mp.exp(1j * mp.radians(phi_deg))
        E0, O0, E2, O2 = EO_q1_tau(tau)
        P = mp.exp(-2 * mp.pi ** 2 / tau)
        A, B, C = ABC_series(P)
        p_half = mp.exp(-mp.pi ** 2 / (2 * tau))
        p_3half = mp.exp(-3 * mp.pi ** 2 / (2 * tau))
        det_err = max(
            abs(E0 * E2 - O0 * O2 - 1),
            abs(E2 - A),
            abs(O0 - 1j * p_3half * B),
            abs(O2 - 1j * p_half * C),
        )
        max_det_err = max(max_det_err, det_err)
        G1 = G_q1(1, tau)
        Gm1 = G_q1(-1, tau)
        J0t_ser = E0 * G1 + O0 * Gm1
        J2t_ser = E2 * Gm1 + O2 * G1
        J0t_int = eval_strip_integral("J0t", tau, th0, L=14.0, N=200)
        J2t_int = eval_strip_integral("J2t", tau, th2, L=14.0, N=200)
        max_j0t_err = max(max_j0t_err, abs(J0t_int / J0t_ser - 1))
        max_j2t_err = max(max_j2t_err, abs(J2t_int / J2t_ser - 1))
    # Clean-strip identity at tau = 0.25 * e^{150i} (th = 75 for all three along strip centerline u = pi + lam e^{i th}!)
    tau_c = mp.mpf("0.25") * mp.exp(1j * mp.radians(150))
    v0 = eval_strip_integral("J0t", tau_c, 75, L=13.0, N=200)
    v2 = eval_strip_integral("J2t", tau_c, 75, L=13.0, N=200)
    vc = eval_strip_integral("I0c", tau_c, 75, L=15.0, N=220)
    pmh = mp.exp(mp.pi ** 2 / (2 * tau_c))
    max_clean_err = abs((vc - (v0 + 1j * pmh * v2)) / vc)
    print(f"  1a. Prop K' det & A,B,C dictionary: max err = {float(max_det_err):.2e}")
    print(f"  1b. J0t strip integral vs Prop K' (phi=-30,0,45,80): max rel err = {float(max_j0t_err):.2e}")
    print(f"  1c. J2t strip integral vs Prop K' (phi=-30,0,45,80): max rel err = {float(max_j2t_err):.2e}")
    print(f"  1d. Clean-strip identity I0c = J0t + i p^(-1/2) J2t at phi=150: rel err = {float(max_clean_err):.2e}")
    assert max_det_err < mp.mpf("1e-28")
    assert max_j0t_err < mp.mpf("1e-15")
    assert max_j2t_err < mp.mpf("1e-15")
    assert max_clean_err < mp.mpf("1e-16")

    # 1e. LHP Faddeev product formula on Re(tau) < 0
    max_lhp_err = mp.mpf(0)
    for tau_lhp in [mp.mpf("-0.40"), mp.mpc("-0.35", "0.20"), mp.mpc("-0.35", "-0.20")]:
        ang = cut_plane_arg(tau_lhp)
        b = mp.sqrt(abs(tau_lhp) / mp.pi) * mp.exp(1j * (ang / 2 - mp.pi / 4))
        phi_fn = make_faddeev_evaluator(b, target_bits=70)
        r = -tau_lhp  # Re(r) > 0
        Qt = mp.exp(-2 * r)
        pt2 = mp.exp(-2 * mp.pi ** 2 / r)
        for u in [mp.mpc("1.5", "0.4"), mp.mpc("3.14", "-0.5"), mp.mpc("4.8", "0.2")]:
            x = (1j * (u - mp.pi) + tau_lhp) / (2 * mp.pi * b)
            lhs = phi_fn(x)
            num = mp.qp(Qt * mp.exp(1j * u), Qt)
            den = mp.qp(pt2 * mp.exp(mp.pi * u / r), pt2)
            rhs = num / den
            max_lhp_err = max(max_lhp_err, abs(lhs / rhs - 1))
    print(f"  1e. LHP Faddeev product formula (Re(tau)<0): max rel err = {float(max_lhp_err):.2e}")
    assert max_lhp_err < mp.mpf("1e-20")

    # 1f. Exact half-turn involution: J0t(e^{i*pi}*r) = J2(r) and J2t(e^{i*pi}*r) = J0(r)
    max_inv0_err = mp.mpf(0)
    max_inv2_err = mp.mpf(0)
    for r_mod, r_ang, th_j2t, th_j0t in [
        ("0.40", -30, 75, 70),
        ("0.45", 0, 95, None),
        ("0.40", 30, 105, None),
        ("0.35", 50, 120, None),
    ]:
        r = mp.mpf(r_mod) * mp.exp(1j * mp.radians(r_ang))
        E0, O0, E2, O2 = EO_q1_tau(r)
        G1 = G_q1(1, r)
        Gm1 = G_q1(-1, r)
        J0_r = E0 * G1 - O0 * Gm1
        J2_r = E2 * Gm1 - O2 * G1
        tau_neg = -r  # arg = 180 + r_ang in (90, 270)
        J2t_neg = eval_strip_integral("J2t", tau_neg, th_j2t, L=14.0, N=200)
        max_inv2_err = max(max_inv2_err, abs(J2t_neg / J0_r - 1))
        if th_j0t is not None:
            J0t_neg = eval_strip_integral("J0t", tau_neg, th_j0t, L=14.0, N=200)
            max_inv0_err = max(max_inv0_err, abs(J0t_neg / J2_r - 1))
        elif r_ang == 0:
            # At tau = -r < 0, centerline u = pi + lam e^{i*90 deg} works directly for J0t too!
            J0t_neg = eval_strip_integral("J0t", tau_neg, 90, L=14.0, N=200)
            max_inv0_err = max(max_inv0_err, abs(J0t_neg / J2_r - 1))
    print(f"  1f. Half-turn involution J2t(e^(i*pi)r) == J0(r): max rel err = {float(max_inv2_err):.2e}")
    print(f"  1g. Half-turn involution J0t(e^(i*pi)r) == J2(r): max rel err = {float(max_inv0_err):.2e}")
    assert max_inv2_err < mp.mpf("1e-14")
    assert max_inv0_err < mp.mpf("1e-14")


# ==============================================================================
# CHECK 2: Lemma P416 (128-bit Arb certification)
# ==============================================================================
def check_2():
    print("\n=== CHECK 2: Lemma P416 (128-bit Arb certification of 5 + 5 descent patches) ===")
    ctx.prec = 128
    UNIT = arb(0, 1)
    II = acb(0, 1)
    PI = arb.pi()
    phi_g = (1 + arb(5).sqrt()) / 2
    log_phi = phi_g.log()
    E0 = PI ** 2 / 20

    def lo(x):
        return x.mid() - x.rad()

    def ball(a, b):
        a, b = arb(a), arb(b)
        return (a + b) / 2 + UNIT * (b - a) / 2

    def certify_1d(fn, a, b, min_w=1e-9, depth=0):
        res = fn(ball(a, b))
        if lo(res) > 0:
            return True, 1
        if (b - a) < min_w or depth > 35:
            return False, 1
        m = (a + b) / 2
        ok1, c1 = certify_1d(fn, a, m, min_w, depth + 1)
        if not ok1:
            return False, c1
        ok2, c2 = certify_1d(fn, m, b, min_w, depth + 1)
        return ok2, c1 + c2

    def Phi_strip(kind, u):
        a = 2 * PI if kind == 0 else PI
        if lo(u.imag) >= 0:
            lam_val = (II * u).exp().polylog(2) / 2
        elif lo(-u.imag) >= 0:
            lam_val = (u - PI) ** 2 / 4 - PI ** 2 / 12 - (-II * u).exp().polylog(2) / 2
        else:
            # Only evaluate across Im(u) = 0 when Re(u) is rigorously inside (0, 2*pi);
            # otherwise return an indeterminate ball to force adaptive bisection.
            if not (lo(u.real) > 0 and lo(2 * PI - u.real) > 0):
                return acb(arb(0, float("inf")), arb(0, float("inf")))
            lam_val = (II * u).exp().polylog(2) / 2
        return -((u - a) ** 2) / 2 + lam_val

    def certify_patch(kind, th_deg, phi1_deg, phi2_deg, kap, lam0, lam1):
        th = PI * arb(str(th_deg)) / 180
        eth = (II * th).exp()
        sin_th, cos_th = th.sin(), th.cos()
        u_s = acb(2 * PI, log_phi) if kind == 0 else acb(PI, -log_phi)
        y_s = log_phi if kind == 0 else -log_phi
        E_s = E0 if kind == 0 else -E0
        if kind == 0:
            m_left = 2 * PI * sin_th - log_phi * cos_th
            m_right = log_phi * cos_th
        else:
            m_left = PI * sin_th + log_phi * cos_th
            m_right = PI * sin_th - log_phi * cos_th
        margin = min(float(lo(m_left)), float(lo(m_right)))
        assert margin > 0.02

        total_boxes = 0
        for phi_deg in (phi1_deg, phi2_deg):
            phi = PI * arb(str(phi_deg)) / 180
            assert lo((phi - th).cos()) > 0
            ephi = (-II * phi).exp()
            alpha = 2 * th - phi
            ca, sa = alpha.cos(), alpha.sin()

            def h_val(lam):
                u = u_s + lam * eth
                return ((E_s - Phi_strip(kind, u)) * ephi).real

            def h_p(lam):
                u = u_s + lam * eth
                a = 2 * PI if kind == 0 else PI
                if lo(u.imag) >= 0:
                    dPhi = -(u - a) - (II / 2) * (1 - (II * u).exp()).log()
                else:
                    assert lo(-u.imag) >= 0
                    dPhi = -(u - a) + (u - PI) / 2 + (II / 2) * (1 - (-II * u).exp()).log()
                return (-dPhi * eth * ephi).real

            def h_pp(lam):
                u = u_s + lam * eth
                X, Y = u.real, u.imag
                denom = 4 * (Y.cosh() - X.cos())
                return ca * (arb("0.75") + Y.sinh() / denom) - sa * X.sin() / denom

            kap_a = arb(str(kap))
            ok, c = certify_1d(lambda l: h_pp(l) - 2 * kap_a, -lam0, lam0)
            assert ok
            total_boxes += c

            for sa_l, sb_l, is_sq in [(-1.0, -lam0, True), (lam0, 1.0, True), (-lam1, -1.0, False), (1.0, lam1, False)]:
                if is_sq:
                    ok, c = certify_1d(lambda l: h_val(l) - kap_a * l * l, sa_l, sb_l)
                else:
                    ok, c = certify_1d(lambda l: h_val(l) - kap_a * abs(l), sa_l, sb_l)
                assert ok
                total_boxes += c

            assert lo(h_p(arb(lam1)) - kap_a) > 0
            assert lo(-h_p(arb(-lam1)) - kap_a) > 0

            Y0_pos = y_s + arb(lam1) * sin_th
            Y0_neg = -(y_s - arb(lam1) * sin_th)
            Y0 = min(lo(Y0_pos), lo(Y0_neg))
            assert Y0 > 0
            Y0_a = arb(Y0)
            coth_half = (Y0_a / 2).cosh() / (Y0_a / 2).sinh()
            conv_lo = ca * (arb("0.75") - arb("0.25") * coth_half) - abs(sa) / (4 * (Y0_a.cosh() - 1))
            assert lo(conv_lo) > 0
        return margin, total_boxes

    patches_J0t = [
        (12.0, -5.0, 45.0, 0.05, 0.3, 25.0),
        (35.0, 45.0, 100.0, 0.10, 0.3, 12.0),
        (60.0, 100.0, 145.0, 0.10, 0.3, 10.0),
        (80.0, 145.0, 166.0, 0.08, 0.3, 10.0),
        (87.0, 166.0, 176.0, 0.05, 0.3, 10.0),
    ]
    patches_J2t = [
        (12.0, -5.0, 35.0, 0.03, 0.3, 25.0),
        (30.0, 35.0, 90.0, 0.05, 0.3, 12.0),
        (60.0, 90.0, 145.0, 0.05, 0.3, 10.0),
        (80.0, 145.0, 166.0, 0.05, 0.3, 10.0),
        (98.0, 166.0, 186.0, 0.05, 0.3, 10.0),
    ]
    tot0 = 0
    for i, row in enumerate(patches_J0t, 1):
        m, b = certify_patch(0, *row)
        tot0 += b
        print(f"  J0t patch {i}: th={row[0]:4.1f}, [{row[1]:5.1f}, {row[2]:5.1f}], kap={row[3]:.2f}, margin={m:.3f}, boxes={b}")
    tot2 = 0
    for i, row in enumerate(patches_J2t, 1):
        m, b = certify_patch(2, *row)
        tot2 += b
        print(f"  J2t patch {i}: th={row[0]:4.1f}, [{row[1]:5.1f}, {row[2]:5.1f}], kap={row[3]:.2f}, margin={m:.3f}, boxes={b}")
    print(f"  Certified 5 J0t patches ({tot0} Arb boxes) + 5 J2t patches ({tot2} Arb boxes) = {tot0 + tot2} total.")


# ==============================================================================
# CHECK 3: Theorem 340 (a) — Exact Borel summability across all quadrants
# ==============================================================================
def check_3(alphas, B1_eval):
    print("\n=== CHECK 3: Theorem 340 (a) (exact Borel summability vs [40/40] Pade-Borel) ===")
    B2_eval = lambda xi: -B1_eval(-xi)
    # 3a. Upper half-plane Borel sums J0t, J2t on phi = 0, 45, 90, 135, 180 deg
    max_err_0 = mp.mpf(0)
    max_err_2 = mp.mpf(0)
    cases_upper = [
        # (phi_deg, psi_deg, |tau|, th_j0t, th_j2t)
        (0, 45, "0.20", None, None),
        (45, 45, "0.20", None, None),
        (90, 90, "0.20", 45, 45),
        (135, 135, "0.20", 67.5, 67.5),
        (180, 135, "0.20", None, None),
    ]
    for phi_deg, psi_deg, r_str, th0, th2 in cases_upper:
        tau = mp.mpf(r_str) * mp.exp(1j * mp.radians(phi_deg))
        if phi_deg < 89:
            E0, O0, E2, O2 = EO_q1_tau(tau)
            G1, Gm1 = G_q1(1, tau), G_q1(-1, tau)
            v0 = E0 * G1 + O0 * Gm1
            v2 = E2 * Gm1 + O2 * G1
        elif phi_deg > 91 and th0 is None:
            # Use exact half-turn involution J0t(e^{i*pi}r) = J2(r), J2t(e^{i*pi}r) = J0(r)
            r = -tau
            E0, O0, E2, O2 = EO_q1_tau(r)
            G1, Gm1 = G_q1(1, r), G_q1(-1, r)
            v0 = E2 * Gm1 - O2 * G1
            v2 = E0 * G1 - O0 * Gm1
        else:
            v0 = eval_strip_integral("J0t", tau, th0, L=11.0, N=220)
            v2 = eval_strip_integral("J2t", tau, th2, L=11.0, N=220)
        b0 = borel_laplace_sum(B1_eval, tau, psi_deg, sign_exp=+1)
        b2 = borel_laplace_sum(B2_eval, tau, psi_deg, sign_exp=-1)
        e0 = abs(v0 / b0 - 1)
        e2 = abs(v2 / b2 - 1)
        max_err_0 = max(max_err_0, e0)
        max_err_2 = max(max_err_2, e2)
        print(f"  phi={phi_deg:3d} deg (psi={psi_deg:3d} deg): |J0t/S1^B - 1|={float(e0):.2e}, |J2t/S2^B - 1|={float(e2):.2e}")
    assert max_err_0 < mp.mpf("1e-14")
    assert max_err_2 < mp.mpf("1e-14")

    # 3b. Lower half-plane Borel sums J0, J2 on phi = -45, -90, -135 deg
    max_err_lo = mp.mpf(0)
    for phi_deg, psi_deg in [(-45, -45), (-90, -90), (-135, -135)]:
        tau = mp.mpf("0.20") * mp.exp(1j * mp.radians(phi_deg))
        # J0(tau) = conj(J0t(conj(tau))), J2(tau) = conj(J2t(conj(tau)))
        tau_c = mp.conj(tau)
        if phi_deg == -45:
            E0, O0, E2, O2 = EO_q1_tau(tau)
            G1, Gm1 = G_q1(1, tau), G_q1(-1, tau)
            v0 = E0 * G1 - O0 * Gm1
            v2 = E2 * Gm1 - O2 * G1
        else:
            th_c = -phi_deg / 2.0
            v0 = mp.conj(eval_strip_integral("J0t", tau_c, th_c, L=11.0, N=220))
            v2 = mp.conj(eval_strip_integral("J2t", tau_c, th_c, L=11.0, N=220))
        b0 = borel_laplace_sum(B1_eval, tau, psi_deg, sign_exp=+1)
        b2 = borel_laplace_sum(B2_eval, tau, psi_deg, sign_exp=-1)
        e0 = abs(v0 / b0 - 1)
        e2 = abs(v2 / b2 - 1)
        max_err_lo = max(max_err_lo, e0, e2)
        print(f"  phi={phi_deg:4d} deg (psi={psi_deg:4d} deg): |J0/S1^B - 1|={float(e0):.2e}, |J2/S2^B - 1|={float(e2):.2e}")
    assert max_err_lo < mp.mpf("1e-14")

    # 3c. Optimal-truncation Gevrey-1 check at |tau| = 0.14 (J_opt = floor(2*pi^2/(5*0.14)) = 28)
    r_opt = mp.mpf("0.14")
    J_opt = int(2 * mp.pi ** 2 / (5 * r_opt))
    tau_opt = r_opt * mp.exp(1j * mp.radians(90))
    v0_opt = eval_strip_integral("J0t", tau_opt, 45, L=10.0, N=200)
    norm_opt = v0_opt / (C0_CONST * mp.exp(E0_CONST / tau_opt))
    p_sum = sum(alphas[j] * (tau_opt ** j) for j in range(J_opt))
    rem = abs(norm_opt - p_sum)
    term_J = abs(alphas[J_opt] * (tau_opt ** J_opt))
    ratio_opt = float(rem / term_J)
    print(f"  3c. Optimal truncation at |tau|=0.14, phi=90 deg (J={J_opt}): |rem|={float(rem):.2e}, |rem/term_J|={ratio_opt:.4f}")
    assert 0.5 < ratio_opt < 1.2


# ==============================================================================
# CHECK 4: Theorem 340 (b) — Exact all-instanton Stokes jumps across R_{>0} and R_{<0}
# ==============================================================================
def check_4(alphas):
    print("\n=== CHECK 4: Theorem 340 (b) (exact Stokes jumps across R_{>0} and R_{<0}) ===")
    max_pos_err = mp.mpf(0)
    max_neg_err = mp.mpf(0)
    max_med_err = mp.mpf(0)
    for r_str in ["0.25", "0.35", "0.50", "0.70"]:
        r = mp.mpf(r_str)
        E0, O0, E2, O2 = EO_q1_tau(r)
        G1, Gm1 = G_q1(1, r), G_q1(-1, r)
        P = mp.exp(-2 * mp.pi ** 2 / r)
        A, B, C = ABC_series(P)
        p_half = mp.exp(-mp.pi ** 2 / (2 * r))
        p_3half = mp.exp(-3 * mp.pi ** 2 / (2 * r))
        J0_r = E0 * G1 - O0 * Gm1
        J0t_r = E0 * G1 + O0 * Gm1
        J2_r = E2 * Gm1 - O2 * G1
        J2t_r = E2 * Gm1 + O2 * G1

        # Positive real axis jumps & median sums
        jmp1_pos = J0t_r - J0_r
        jmp2_pos = J2t_r - J2_r
        rhs1_pos = 2j * p_3half * B * Gm1
        rhs2_pos = 2j * p_half * C * G1
        max_pos_err = max(max_pos_err, abs(jmp1_pos / rhs1_pos - 1), abs(jmp2_pos / rhs2_pos - 1))
        med1 = (J0t_r + J0_r) / 2
        med2 = (J2t_r + J2_r) / 2
        max_med_err = max(max_med_err, abs(med1 / (E0 * G1) - 1), abs(med2 / (A * Gm1) - 1))

        # Negative real axis: compute J2t(-r) and J0t(-r) directly via strip centerline u = pi + i*lam
        tau_neg = -r
        L_neg = 16.0 if r >= mp.mpf("0.50") else 14.0
        J2t_neg = eval_strip_integral("J2t", tau_neg, 90, L=L_neg, N=220, target_bits=85)
        J0t_neg = eval_strip_integral("J0t", tau_neg, 90, L=L_neg, N=220, target_bits=85)
        J0_neg = mp.conj(J0t_neg)
        J2_neg = mp.conj(J2t_neg)

        jmp1_neg = J0_neg - J0t_neg
        jmp2_neg = J2_neg - J2t_neg
        err1_neg = abs(jmp1_neg / rhs2_pos - 1)
        max_neg_err = max(max_neg_err, err1_neg)
        if r >= mp.mpf("0.50"):
            # For r < 0.50, |jmp2_neg| ~ exp(-8*pi^2/(5r)) <= 1e-20 falls below target_bits=85 absolute noise
            err2_neg = abs(jmp2_neg / rhs1_pos - 1)
            max_neg_err = max(max_neg_err, err2_neg)
        # Leading Stokes multiplier ratio at xi = -2*pi^2/5
        S_trunc = sum(alphas[k] * (r ** k) for k in range(15))
        mult_neg = jmp1_neg / (C0_CONST * mp.exp(-E0_CONST / r) * mp.exp(-2 * mp.pi ** 2 / (5 * r)) * S_trunc)
        print(f"  r={r_str}: neg-axis Stokes multiplier (J0-J0t)/leading = {mp.nstr(mult_neg, 12)} (exact +2i)")
    print(f"  4a. Positive-axis all-instanton jump check: max rel err = {float(max_pos_err):.2e}")
    print(f"  4b. Positive-axis median Borel sum check:   max rel err = {float(max_med_err):.2e}")
    print(f"  4c. Negative-axis all-instanton jump check: max rel err = {float(max_neg_err):.2e}")
    assert max_pos_err < mp.mpf("1e-28")
    assert max_med_err < mp.mpf("1e-28")
    assert max_neg_err < mp.mpf("1e-10")


# ==============================================================================
# CHECK 5: Theorem 340 (c)-(d) — Cauchy dispersion, B_1(xi) integral, M86, Bessel
# ==============================================================================
def check_5(alphas):
    print("\n=== CHECK 5: Theorem 340 (c)-(d) (Cauchy dispersion, B_1 integral, M86, Bessel) ===")

    def eval_F_upper(tau):
        if mp.re(tau) > 0:
            E0, O0, _, _ = EO_q1_tau(tau)
            J0t = E0 * G_q1(1, tau) + O0 * G_q1(-1, tau)
        else:
            r = -tau
            _, _, E2, O2 = EO_q1_tau(r)
            J0t = E2 * G_q1(-1, r) - O2 * G_q1(1, r)
        return J0t / (C0_CONST * mp.exp(E0_CONST / tau))

    def eval_F_faddeev(tau):
        ang_deg = float(mp.degrees(cut_plane_arg(tau)))
        J0t = eval_strip_integral("J0t", tau, ang_deg / 2.0, L=12.0, N=220)
        return J0t / (C0_CONST * mp.exp(E0_CONST / tau))

    # Outer semicircle r0 = 0.35 (use Faddeev only on the narrow window |th - pi/2| <= 0.20)
    r0 = mp.mpf("0.35")
    xg24, wg24 = np.polynomial.legendre.leggauss(24)
    xg16, wg16 = np.polynomial.legendre.leggauss(16)
    circ_pts = []
    for a_t, b_t, use_fad, xgw in [
        (0.0, float(mp.pi / 2) - 0.20, False, (xg24, wg24)),
        (float(mp.pi / 2) - 0.20, float(mp.pi / 2) + 0.20, True, (xg16, wg16)),
        (float(mp.pi / 2) + 0.20, float(mp.pi), False, (xg24, wg24)),
    ]:
        mid = mp.mpf(a_t + b_t) / 2
        half = mp.mpf(b_t - a_t) / 2
        for xi_n, wi_n in zip(*xgw):
            th = mid + half * mp.mpf(float(xi_n))
            w = half * mp.mpf(float(wi_n))
            tau = r0 * mp.exp(1j * th)
            Fval = eval_F_faddeev(tau) if use_fad else eval_F_upper(tau)
            circ_pts.append((th, w, Fval))

    xg32, wg32 = np.polynomial.legendre.leggauss(32)
    neg_slit_pts = []
    pos_slit_pts = []
    u0 = float(1 / r0)
    for a_e, b_e in [(u0, 6.0), (6.0, 12.0), (12.0, 22.0), (22.0, 40.0)]:
        mid = mp.mpf(a_e + b_e) / 2
        half = mp.mpf(b_e - a_e) / 2
        for xi_n, wi_n in zip(xg32, wg32):
            u = mid + half * mp.mpf(float(xi_n))
            w = half * mp.mpf(float(wi_n))
            r = 1 / u
            _, O0, _, O2 = EO_q1_tau(r)
            jmp_neg = (2 * O2 * G_q1(1, r)) / (C0_CONST * mp.exp(-E0_CONST * u))
            jmp_pos = (2 * O0 * G_q1(-1, r)) / (C0_CONST * mp.exp(+E0_CONST * u))
            neg_slit_pts.append((u, w, jmp_neg))
            pos_slit_pts.append((u, w, jmp_pos))

    # 5a. Cauchy dispersion formula for alpha_j
    max_cauchy_err = mp.mpf(0)
    for j in [1, 2, 3, 5, 10, 15, 20]:
        c_term = (1 / mp.pi) * mp.re(sum(w * Fval * (r0 ** (-j)) * mp.exp(-1j * j * th) for th, w, Fval in circ_pts))
        n_term = (1 / (2 * mp.pi * 1j)) * sum(w * jmp * (u ** (j - 1)) / ((-1) ** j) for u, w, jmp in neg_slit_pts)
        p_term = (1 / (2 * mp.pi * 1j)) * sum(w * jmp * (u ** (j - 1)) for u, w, jmp in pos_slit_pts)
        tot = mp.re(c_term + n_term + p_term)
        err = abs((tot - alphas[j]) / alphas[j])
        max_cauchy_err = max(max_cauchy_err, err)
        print(f"  5a. alpha_{j:2d}: rel err = {float(err):.2e}")
    assert max_cauchy_err < mp.mpf("1e-9")

    # 5b. Exact Cauchy-Borel integral representation of B_1(xi) on -2*pi^2/5 < Re(xi) < 8*pi^2/5
    max_borel_int_err = mp.mpf(0)
    for xi in [mp.mpf("1.0"), mp.mpf("-1.0"), mp.mpf("2.5"), mp.mpc("0.5", "2.0")]:
        B_ser = sum(alphas[j] / mp.factorial(j - 1) * (xi ** (j - 1)) for j in range(1, 81))
        I_up = sum(w * Fval / (r0 * mp.exp(1j * th)) * mp.exp(xi / (r0 * mp.exp(1j * th))) for th, w, Fval in circ_pts)
        I_lo = mp.conj(sum(w * Fval / (r0 * mp.exp(1j * th)) * mp.exp(mp.conj(xi) / (r0 * mp.exp(1j * th))) for th, w, Fval in circ_pts))
        c_B = (I_up + I_lo) / (2 * mp.pi)
        n_B = -(1 / (2 * mp.pi * 1j)) * sum(w * jmp * mp.exp(-xi * u) for u, w, jmp in neg_slit_pts)
        p_B = +(1 / (2 * mp.pi * 1j)) * sum(w * jmp * mp.exp(+xi * u) for u, w, jmp in pos_slit_pts)
        B_int = c_B + n_B + p_B
        err = abs(B_int / B_ser - 1)
        max_borel_int_err = max(max_borel_int_err, err)
        print(f"  5b. B_1({xi}): |B_int/B_ser - 1| = {float(err):.2e}")
    assert max_borel_int_err < mp.mpf("1e-10")

    # 5c. Observation M86 at j = 40, 60, 80 + Bessel series ratio -> -1/8
    S_neg = -2 * mp.pi ** 2 / 5
    for j in [40, 60, 80]:
        K = j // 2
        pred = (1 / mp.pi) * sum(((-1) ** k) * alphas[k] * mp.gamma(j - k) / (S_neg ** (j - k)) for k in range(K))
        kappa_est = alphas[j] / (pred * mp.pi)
        err_k = abs(kappa_est - 1 / mp.pi) / (1 / mp.pi)
        print(f"  5c. M86 at j={j:2d} (K={K:2d}): |kappa - 1/pi|/(1/pi) = {float(err_k):.2e}")
        if j == 80:
            assert err_k < mp.mpf("1e-24")

    # Bessel ratio at n = 100, j = 79 -> 80
    n_test = mp.mpf(100)
    t79 = alphas[79] * ((E0_CONST / n_test) ** (mp.mpf(80) / 2)) * mp.besseli(80, 2 * mp.sqrt(E0_CONST * n_test))
    t80 = alphas[80] * ((E0_CONST / n_test) ** (mp.mpf(81) / 2)) * mp.besseli(81, 2 * mp.sqrt(E0_CONST * n_test))
    bessel_ratio = float(t80 / t79)
    print(f"  5d. Bessel series term ratio t_80/t_79 at n=100: {bessel_ratio:.6f} (limit E/S = -0.125000)")
    assert abs(bessel_ratio - (-0.125)) < 0.01


# ==============================================================================
# CHECK 6: Theorem 341 & Corollary 160 — Exact resurgent dual-factor laws
# ==============================================================================
def check_6(B1_eval):
    print("\n=== CHECK 6: Theorem 341 & Corollary 160 (resurgent dual-factor law on both sides) ===")
    B2_eval = lambda xi: -B1_eval(-xi)
    max_O_err = mp.mpf(0)
    max_Gm1_err = mp.mpf(0)
    for phi_deg, psi_deg, sgn in [(-80, -80, +1), (-86, -86, +1), (+80, +80, -1), (+86, +86, -1)]:
        tau = mp.mpf("0.18") * mp.exp(1j * mp.radians(phi_deg))
        P = mp.exp(-2 * mp.pi ** 2 / tau)
        A, B, C = ABC_series(P)
        E0, _, _, _ = EO_q1_tau(tau)
        p_half = mp.exp(-mp.pi ** 2 / (2 * tau))
        p_3half = mp.exp(-3 * mp.pi ** 2 / (2 * tau))
        S1B = borel_laplace_sum(B1_eval, tau, psi_deg, sign_exp=+1)
        S2B = borel_laplace_sum(B2_eval, tau, psi_deg, sign_exp=-1)
        O_pred = A * S1B + sgn * 1j * p_3half * B * S2B
        Gm1_pred = sgn * 1j * p_half * C * S1B + E0 * S2B
        O_exact = G_q1(1, tau)
        Gm1_exact = G_q1(-1, tau)
        eO = abs(O_pred / O_exact - 1)
        eG = abs(Gm1_pred / Gm1_exact - 1)
        max_O_err = max(max_O_err, eO)
        max_Gm1_err = max(max_Gm1_err, eG)
        print(f"  phi={phi_deg:+4d} deg (|P|={float(abs(P)):.2e}): |O_pred/O - 1|={float(eO):.2e}, |Gm1_pred/Gm1 - 1|={float(eG):.2e}")
    assert max_O_err < mp.mpf("1e-14")
    assert max_Gm1_err < mp.mpf("1e-14")


def main():
    t0 = time.time()
    print("Verification of addendum v291 (q = 1 exact Borel summability, Stokes jumps, M86, dual-factor law)")
    check_1()
    check_2()
    alphas = get_alphas(82)
    B1_eval = build_pade_borel(alphas, deg=40)
    check_3(alphas, B1_eval)
    check_4(alphas)
    check_5(alphas)
    check_6(B1_eval)
    dt = time.time() - t0
    print(f"\nALL CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
