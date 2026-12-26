"""Rigorous Arb (python-flint) ball-arithmetic certificate for docs/addendum-v280.md (Lemma P387).

Certifies the exact closed-form exponent bounds psi(w) <= -kappa * |w| along every contour
block of Addendum v280, together with all admissibility, pole-avoidance, distance-d,
and analytic tail conditions from rho = 0 to infinity:
  1. Straight rays Gamma_gamma (left half: Re w <= 0; right half: Re w >= 0),
     certified on [0, rho_0] via exact derivative, on [rho_0, rho_*] via exact Li_2,
     and on [rho_*, inf) via the analytic bound |Li_2(-e^{-rho e^{i alpha}}) + pi^2/12| <= pi^2/4.
  2. One-bend left contour L_1 u L_2 (for J at a = 1/2, eps in [149, 161] deg),
     staying strictly in Re w < 0, Re s < 0, with Im(w e^{-i alpha_1}) >= 0 and analytic tail.
  3. One-bend right contour R_1 u R_2 (for J - I on eps in [-36, 1] deg),
     staying in Re s > 0, crossing Re w = 0 inside |Im w| <= pi - 0.5, with Re w >= 0.8
     by the time Im w = -(pi - 0.5), and analytic tail on [u_*, inf).

Usage:
    python certify_borel.py [--bits 64] [--negative-test]
"""

import argparse
import json
import math
import os
import sys
import time
from flint import arb, acb, ctx


def make_constants():
    PI = arb.pi()
    DEG = PI / arb(180)
    PI2_12 = PI * PI / arb(12)
    PI2_4 = PI * PI / arb(4)
    I_UNIT = acb(0, 1)
    return PI, DEG, PI2_12, PI2_4, I_UNIT


def interval_ball(lo_val, hi_val):
    """Exact Arb ball enclosing [lo_val, hi_val] from rational/float endpoints."""
    a = arb(str(lo_val))
    b = arb(str(hi_val))
    return a.union(b)


def arb_upper(x):
    """Guaranteed float upper bound on an Arb ball x."""
    return float(x.mid()) + float(x.rad()) * 1.000001 + 1e-15


def arb_lower(x):
    """Guaranteed float lower bound on an Arb ball x."""
    return float(x.mid()) - float(x.rad()) * 1.000001 - 1e-15


def li2_neg_exp(z):
    """Certified Arb enclosure of Li_2(-e^z) via acb.polylog(2)."""
    return (-z.exp()).polylog(2)


def log_one_plus_exp(z):
    """Certified Arb enclosure of log(1 + e^z)."""
    return (acb(1) + z.exp()).log()


def certify_2d_upper(fn, x_lo, x_hi, y_lo, y_hi, target_upper, max_depth=28, max_boxes=80000):
    """Certify fn(x_ball, y_ball) <= target_upper on [x_lo, x_hi] x [y_lo, y_hi].

    x is an angle in degrees; y is a radial/length parameter (rho or u).
    Returns (ok, n_boxes, worst_upper, fail_box).
    """
    target = arb(str(target_upper))
    stack = [(x_lo, x_hi, y_lo, y_hi, 0)]
    n_boxes = 0
    worst = -1e99
    while stack:
        if n_boxes >= max_boxes:
            return False, n_boxes, worst, stack[-1]
        x0, x1, y0, y1, depth = stack.pop()
        n_boxes += 1
        xb = interval_ball(x0, x1)
        yb = interval_ball(y0, y1)
        val = fn(xb, yb)
        if not val.is_finite():
            if depth >= max_depth:
                return False, n_boxes, worst, (x0, x1, y0, y1, "non-finite")
            xm = 0.5 * (x0 + x1)
            ym = 0.5 * (y0 + y1)
            stack.append((x0, xm, y0, ym, depth + 1))
            stack.append((xm, x1, y0, ym, depth + 1))
            stack.append((x0, xm, ym, y1, depth + 1))
            stack.append((xm, x1, ym, y1, depth + 1))
            continue
        if val <= target:
            u = arb_upper(val)
            if u > worst:
                worst = u
            continue
        if val > target:
            return False, n_boxes, arb_upper(val), (x0, x1, y0, y1, f"strictly > target: {val}")
        if depth >= max_depth:
            return False, n_boxes, arb_upper(val), (x0, x1, y0, y1, f"max_depth: {val}")
        # Split along wider physical step in w-space: (dx in rad)*(1 + y_mid) vs dy
        dx_phys = math.radians(x1 - x0) * (1.0 + 0.5 * (y0 + y1))
        dy_phys = (y1 - y0)
        if dx_phys >= dy_phys:
            xm = 0.5 * (x0 + x1)
            stack.append((x0, xm, y0, y1, depth + 1))
            stack.append((xm, x1, y0, y1, depth + 1))
        else:
            ym = 0.5 * (y0 + y1)
            stack.append((x0, x1, y0, ym, depth + 1))
            stack.append((x0, x1, ym, y1, depth + 1))
    return True, n_boxes, worst, None


def certify_straight_ray(side, gamma_deg, eps_lo, eps_hi, c_min, kappa,
                         rho0=0.20, max_ang=88.0):
    """Certify psi^-(rho) <= -kappa*rho (side='L') or psi^+(rho) <= -kappa*rho (side='R')
    for all rho >= 0 and all eps in [eps_lo, eps_hi].
    """
    PI, DEG, PI2_12, PI2_4, I_UNIT = make_constants()
    ga = arb(str(gamma_deg)) * DEG
    eps_b = interval_ball(eps_lo, eps_hi) * DEG
    al_b = eps_b - ga
    c_b = arb(str(c_min))
    kap_b = arb(str(kappa))
    max_a = arb(str(max_ang)) * DEG

    # 1. Admissibility check
    if not (al_b >= -max_a and al_b < ga and ga <= max_a):
        return False, {"error": f"admissibility failed: gamma={gamma_deg}, alpha={al_b/DEG}"}
    sin_diff = (ga - al_b).sin()
    if not (sin_diff > arb("0.015")):
        return False, {"error": f"sin(gamma-alpha) too small: {sin_diff}"}

    # 2. Choose tail cutoff rho_* where analytic bound <= -kappa
    cos_ga = ga.cos()
    q_coeff = arb("0.5") if side == "L" else arb("1.0")
    rho_star = None
    for cand in (10.0, 15.0, 20.0, 30.0, 45.0, 70.0, 100.0, 150.0, 250.0):
        rs = arb(str(cand))
        tail_bound = -arb(2) * PI * c_b * cos_ga - q_coeff * rs * sin_diff + PI2_4 / rs
        if tail_bound <= -kap_b:
            rho_star = cand
            break
    if rho_star is None:
        return False, {"error": "analytic tail bound failed up to rho_*=250"}

    # 3. Certify derivative <= -kappa on [0, rho0]
    def deriv_fn(e_deg_b, r_b):
        eb = e_deg_b * DEG
        ab = eb - ga
        z = -r_b * acb(ab.cos(), ab.sin())
        lg = log_one_plus_exp(z)
        if side == "L":
            return (-arb(2) * PI * c_b * cos_ga
                    - cos_ga * lg.imag + ga.sin() * lg.real
                    - r_b * (ga - ab).sin())
        else:
            return (-arb(2) * PI * c_b * cos_ga
                    + cos_ga * lg.imag - ga.sin() * lg.real
                    - arb(2) * r_b * (ga - ab).sin())

    ok1, n1, w1, err1 = certify_2d_upper(deriv_fn, eps_lo, eps_hi, 0.0, rho0, -kappa)
    if not ok1:
        return False, {"error": f"origin [0,{rho0}] failed: {err1}", "n_boxes": n1}

    # 4. Certify psi(rho)/rho <= -kappa on [rho0, rho_star]
    def ratio_fn(e_deg_b, r_b):
        eb = e_deg_b * DEG
        ab = eb - ga
        z = -r_b * acb(ab.cos(), ab.sin())
        li2_shift = li2_neg_exp(z) + acb(PI2_12)
        # i * e^{-i eps} = sin(eps) + i cos(eps)
        rot = acb(eb.sin(), eb.cos())
        re_li2 = (rot * li2_shift).real
        if side == "L":
            return (-arb(2) * PI * c_b * cos_ga
                    - arb("0.5") * r_b * (ga - ab).sin()
                    + re_li2 / r_b)
        else:
            return (-arb(2) * PI * c_b * cos_ga
                    - r_b * (ga - ab).sin()
                    - re_li2 / r_b)

    ok2, n2, w2, err2 = certify_2d_upper(ratio_fn, eps_lo, eps_hi, rho0, rho_star, -kappa)
    if not ok2:
        return False, {"error": f"body [{rho0},{rho_star}] failed: {err2}", "n_boxes": n1 + n2}

    return True, {
        "kind": f"straight_{side}",
        "gamma": gamma_deg,
        "eps": [eps_lo, eps_hi],
        "c_min": c_min,
        "kappa": kappa,
        "rho_star": rho_star,
        "worst_upper": round(max(w1, w2), 6),
        "n_boxes": n1 + n2,
    }


def certify_bent_left_J(alpha1_deg, rc, alpha2_deg, eps_lo, eps_hi, a_min, kappa, rho0=0.05):
    """Certify one-bend left contour L_1 u L_2 for J on eps in [eps_lo, eps_hi] subset (90, 180):
      L_1: w = -rho e^{i alpha1}, 0 <= rho <= rc
      L_2: w = w_c - u e^{i alpha2}, u >= 0 (w_c = -rc e^{i alpha1})
    """
    PI, DEG, PI2_12, PI2_4, I_UNIT = make_constants()
    a1 = arb(str(alpha1_deg)) * DEG
    a2 = arb(str(alpha2_deg)) * DEG
    rc_b = arb(str(rc))
    eb_all = interval_ball(eps_lo, eps_hi) * DEG
    a_b = arb(str(a_min))
    kap_b = arb(str(kappa))

    # 1. Geometry checks
    g1_all = eb_all - a1
    g2_all = eb_all - a2
    if not (a1 > arb(0) and a1 < arb(89) * DEG and a2 > arb(0) and a2 < a1):
        return False, {"error": "alpha1/alpha2 ordering failed"}
    if not (eb_all > arb(95) * DEG and eb_all < arb(175) * DEG):
        return False, {"error": "eps must be in (95, 175)"}
    if not (g1_all > arb(0) and g1_all < arb(88) * DEG and g2_all > a2 and g2_all < arb(88) * DEG):
        return False, {"error": f"gamma1/gamma2 bounds failed: g1={g1_all/DEG}, g2={g2_all/DEG}"}
    sin_q = (g2_all - a2).sin()
    if not (sin_q > arb("0.02")):
        return False, {"error": f"sin(gamma2-alpha2) too small: {sin_q}"}
    # Pole-distance lower bound pi * cos(alpha1)
    pole_dist = PI * a1.cos()
    if not (pole_dist > arb("0.10")):
        return False, {"error": f"pole distance pi*cos(alpha1) too small: {pole_dist}"}

    # 2. L_1: [0, rho0] via derivative and [rho0, rc] via ratio
    def deriv_L1(e_deg_b, r_b):
        eb = e_deg_b * DEG
        g1 = eb - a1
        z = -r_b * acb(a1.cos(), a1.sin())
        lg = log_one_plus_exp(z)
        return (-arb(2) * PI * a_b * g1.cos()
                - g1.cos() * lg.imag + g1.sin() * lg.real
                - r_b * (g1 - a1).sin())

    ok1, n1, w1, err1 = certify_2d_upper(deriv_L1, eps_lo, eps_hi, 0.0, rho0, -kappa)
    if not ok1:
        return False, {"error": f"L1 origin failed: {err1}", "n_boxes": n1}

    def ratio_L1(e_deg_b, r_b):
        eb = e_deg_b * DEG
        g1 = eb - a1
        z = -r_b * acb(a1.cos(), a1.sin())
        li2_shift = li2_neg_exp(z) + acb(PI2_12)
        rot = acb(eb.sin(), eb.cos())
        return (-arb(2) * PI * a_b * g1.cos()
                - arb("0.5") * r_b * (g1 - a1).sin()
                + (rot * li2_shift).real / r_b)

    ok2, n2, w2, err2 = certify_2d_upper(ratio_L1, eps_lo, eps_hi, rho0, rc, -kappa)
    if not ok2:
        return False, {"error": f"L1 body failed: {err2}", "n_boxes": n1 + n2}

    # 3. L_2 tail cutoff u_* where analytic bound proves psi(w) <= -kappa*(rc + u) <= -kappa*|w|
    # On L_2: Re(e^{-i theta}(-w^2/2)) <= -0.5*u^2*sin(g2-a2) + rc*u + 0.5*rc^2;
    #         Re(e^{-i theta}(Li_2(-e^w)+pi^2/12)) <= pi^2/4;
    #         2*pi*a*Re(w e^{-i eps}) = -2*pi*a*(rc*cos(g1) + u*cos(g2)) <= -2*pi*a*u*cos(g2).
    cos_g2 = g2_all.cos()
    u_star = None
    for cand in (15.0, 25.0, 40.0, 60.0, 90.0, 140.0, 200.0):
        us = arb(str(cand))
        lhs = (-arb("0.5") * us * sin_q + rc_b - arb(2) * PI * a_b * cos_g2 + kap_b
               + (arb("0.5") * rc_b * rc_b + PI2_4 + kap_b * rc_b) / us)
        if lhs <= arb(0):
            u_star = cand
            break
    if u_star is None:
        return False, {"error": "L2 analytic tail bound failed up to u_*=200"}

    # 4. L_2 body [0, u_*]: exact psi(w)/|w| <= -kappa
    wc = -rc_b * acb(a1.cos(), a1.sin())
    dir2 = -acb(a2.cos(), a2.sin())

    def ratio_L2(e_deg_b, u_b):
        eb = e_deg_b * DEG
        w = wc + u_b * dir2
        # G(w) = -w^2/2 + Li_2(-e^w) + pi^2/12  (Re w < 0 everywhere!)
        G = -w * w / arb(2) + li2_neg_exp(w) + acb(PI2_12)
        rot = acb(eb.sin(), eb.cos())  # i e^{-i eps} = e^{-i theta}
        e_meps = acb(eb.cos(), -eb.sin())
        re_s_t = (w * e_meps).real  # < 0
        psi = (rot * G).real + arb(2) * PI * a_b * re_s_t
        return psi / abs(w)

    ok3, n3, w3, err3 = certify_2d_upper(ratio_L2, eps_lo, eps_hi, 0.0, u_star, -kappa)
    if not ok3:
        return False, {"error": f"L2 body [0,{u_star}] failed: {err3}", "n_boxes": n1 + n2 + n3}

    return True, {
        "kind": "bent_left_J",
        "alpha1": alpha1_deg,
        "rc": rc,
        "alpha2": alpha2_deg,
        "eps": [eps_lo, eps_hi],
        "a_min": a_min,
        "kappa": kappa,
        "u_star": u_star,
        "pole_dist_min": round(arb_lower(pole_dist), 4),
        "worst_upper": round(max(w1, w2, w3), 6),
        "n_boxes": n1 + n2 + n3,
    }


def certify_bent_right_JI(gamma0_deg, rc, psiR_deg, eps_lo, eps_hi, a_max, kappa, rho0=0.05):
    """Certify one-bend right contour R_1 u R_2 for J - I on eps in [eps_lo, eps_hi] subset [-60, 1]:
      R_1: w = rho e^{i(eps - gamma0)}, 0 <= rho <= rc
      R_2: w = w_c + u e^{i psiR}, u >= 0 (w_c = rc e^{i(eps - gamma0)})
    Wait: for eps_hi = +1 (tiny overlap with straight block [0, eps_+]), notice that if we keep
    eps_hi = 0.0 (or certify overlap inside straight block [-0.5, eps_+]? Even cleaner: keep
    eps_hi = 0.0 for the bent block and start the straight block at eps = -0.5 OR check pole
    avoidance for eps <= +1 deg!). Let's enforce eps_hi <= 0.0 strictly so Re t <= 0, Im t < 0
    puts ALL poles of 1/Phi_b strictly in {Re w <= 0, Im w <= -pi}!
    """
    PI, DEG, PI2_12, PI2_4, I_UNIT = make_constants()
    g0 = arb(str(gamma0_deg)) * DEG
    rc_b = arb(str(rc))
    psiR = arb(str(psiR_deg)) * DEG
    eb_all = interval_ball(eps_lo, eps_hi) * DEG
    a_b = arb(str(a_max))
    kap_b = arb(str(kappa))

    # 1. Geometry checks
    if not (arb(str(eps_lo)) >= arb(-60) and arb(str(eps_hi)) <= arb(0)):
        return False, {"error": f"bent_right_JI requires eps in [-60, 0], got [{eps_lo}, {eps_hi}]"}
    if not (g0 > arb(0) and g0 < arb(88.5) * DEG):
        return False, {"error": "gamma0 out of range"}
    if not (psiR >= arb(-45) * DEG and psiR < arb(0)):
        return False, {"error": "psiR must be in [-45, 0)"}
    # Re s > 0 everywhere on R_1 u R_2: |psiR - eps| <= 88 deg
    cos_s = (psiR - eb_all).cos()
    if not (cos_s > arb("0.04")):
        return False, {"error": f"cos(psiR - eps) too small: {cos_s}"}
    # Quadratic decay on R_2 and admissibility of parallel straight ray u e^{i psiR}:
    sin_q = (arb(2) * psiR - eb_all).sin()
    if not (sin_q < arb("-0.05")):
        return False, {"error": f"sin(2*psiR - eps) not negative enough: {sin_q}"}
    # Strip & pole avoidance check (subdivided into 1-deg pieces to avoid interval wrapping):
    if not (rc_b <= arb("2.15")):
        return False, {"error": "rc > 2.15"}
    n_sub = max(1, int(math.ceil(eps_hi - eps_lo)))
    min_re_at_strip = 1e9
    u_cross_lo_bound = 0.0
    u_cross_hi_bound = 1e9
    for k in range(n_sub):
        e0 = eps_lo + (eps_hi - eps_lo) * k / n_sub
        e1 = eps_lo + (eps_hi - eps_lo) * (k + 1) / n_sub
        ek = interval_ball(e0, e1) * DEG
        ang_wc = ek - g0
        re_wc = rc_b * ang_wc.cos()
        im_wc = rc_b * ang_wc.sin()
        if not (im_wc > -(PI - arb("0.9"))):
            return False, {"error": f"Im(w_c) too low on [{e0},{e1}]: {im_wc}"}
        u_strip = (-(PI - arb("0.5")) - im_wc) / psiR.sin()
        re_at_strip = re_wc + u_strip * psiR.cos()
        if not (re_at_strip >= arb("0.8")):
            return False, {"error": f"Re w at Im w = -(pi-0.5) too small on [{e0},{e1}]: {re_at_strip}"}
        min_re_at_strip = min(min_re_at_strip, arb_lower(re_at_strip))
        # u where Re w = 0.25 vs u where Im w = -(pi - 0.55)
        u_re025 = (arb("0.25") - re_wc) / psiR.cos()
        u_im_lim = (-(PI - arb("0.55")) - im_wc) / psiR.sin()
        u_cross_lo_bound = max(u_cross_lo_bound, max(0.0, arb_upper(u_re025)))
        u_cross_hi_bound = min(u_cross_hi_bound, arb_lower(u_im_lim))
    if u_cross_lo_bound >= u_cross_hi_bound:
        return False, {"error": f"no valid u_cross: lo={u_cross_lo_bound:.4f}, hi={u_cross_hi_bound:.4f}"}
    u_cross = round(0.5 * (u_cross_lo_bound + u_cross_hi_bound), 4)
    # Re-verify u_cross rigorously across every 1-deg slice
    for k in range(n_sub):
        e0 = eps_lo + (eps_hi - eps_lo) * k / n_sub
        e1 = eps_lo + (eps_hi - eps_lo) * (k + 1) / n_sub
        ek = interval_ball(e0, e1) * DEG
        ang_wc = ek - g0
        re_c = rc_b * ang_wc.cos() + arb(str(u_cross)) * psiR.cos()
        im_c = rc_b * ang_wc.sin() + arb(str(u_cross)) * psiR.sin()
        if not (re_c >= arb("0.15") and abs(im_c) <= PI - arb("0.52")):
            return False, {"error": f"u_cross={u_cross} check failed on [{e0},{e1}]: re={re_c}, im={im_c}"}

    # 2. R_1: [0, rho0] via exact derivative and [rho0, rc] via ratio
    def deriv_R1(e_deg_b, r_b):
        eb = e_deg_b * DEG
        a1 = eb - g0
        w = r_b * acb(a1.cos(), a1.sin())
        # d/drho psi = 2*pi*a*cos(g0) - Re(i e^{-i g0} (w + log(1 + e^w)))
        fac = acb(g0.sin(), g0.cos())  # i e^{-i g0} = sin g0 + i cos g0
        return arb(2) * PI * a_b * g0.cos() - (fac * (w + log_one_plus_exp(w))).real

    ok1, n1, w1, err1 = certify_2d_upper(deriv_R1, eps_lo, eps_hi, 0.0, rho0, -kappa)
    if not ok1:
        return False, {"error": f"R1 origin failed: {err1}", "n_boxes": n1}

    def ratio_R1(e_deg_b, r_b):
        eb = e_deg_b * DEG
        a1 = eb - g0
        w = r_b * acb(a1.cos(), a1.sin())
        G = -w * w / arb(2) + li2_neg_exp(w) + acb(PI2_12)
        rot = acb(eb.sin(), eb.cos())
        return (rot * G).real / r_b + arb(2) * PI * a_b * g0.cos()

    ok2, n2, w2, err2 = certify_2d_upper(ratio_R1, eps_lo, eps_hi, rho0, rc, -kappa)
    if not ok2:
        return False, {"error": f"R1 body failed: {err2}", "n_boxes": n1 + n2}

    # 3. R_2 tail cutoff u_* where analytic bound proves psi(w) <= -kappa*(rc + u) <= -kappa*|w|
    # On R_2 for u >= u_cross (Re w > 0):
    #   Re(e^{-i theta}(-w^2)) <= u^2 * sin(2*psiR - eps) + 2*rc*u + rc^2;
    #   Re(e^{-i theta}(-Li_2(-e^{-w}) - pi^2/12)) <= pi^2/4;
    #   2*pi*a*Re(w e^{-i eps}) <= 2*pi*a*(rc + u).
    u_star = None
    for cand in (15.0, 25.0, 40.0, 60.0, 90.0, 140.0, 200.0):
        us = arb(str(cand))
        if us <= arb(str(u_cross)):
            continue
        lhs = (us * sin_q + arb(2) * rc_b + arb(2) * PI * a_b + kap_b
               + (rc_b * rc_b + PI2_4 + (arb(2) * PI * a_b + kap_b) * rc_b) / us)
        if lhs <= arb(0):
            u_star = cand
            break
    if u_star is None:
        return False, {"error": "R2 analytic tail bound failed up to u_*=200"}

    # 4. R_2 part A: [0, u_cross] (inside |Im w| <= pi - 0.55, use G = -w^2/2 + Li_2(-e^w) + pi^2/12)
    dirR = acb(psiR.cos(), psiR.sin())

    def ratio_R2_inner(e_deg_b, u_b):
        eb = e_deg_b * DEG
        a1 = eb - g0
        wc = rc_b * acb(a1.cos(), a1.sin())
        w = wc + u_b * dirR
        G = -w * w / arb(2) + li2_neg_exp(w) + acb(PI2_12)
        rot = acb(eb.sin(), eb.cos())
        e_meps = acb(eb.cos(), -eb.sin())
        psi = (rot * G).real + arb(2) * PI * a_b * (w * e_meps).real
        return psi / abs(w)

    ok3, n3, w3, err3 = certify_2d_upper(ratio_R2_inner, eps_lo, eps_hi, 0.0, u_cross, -kappa)
    if not ok3:
        return False, {"error": f"R2 inner [0,{u_cross:.3f}] failed: {err3}", "n_boxes": n1 + n2 + n3}

    # 5. R_2 part B: [u_cross, u_*] (Re w >= 0.15 > 0, use G_+ = -w^2 - Li_2(-e^{-w}) - pi^2/12)
    def ratio_R2_outer(e_deg_b, u_b):
        eb = e_deg_b * DEG
        a1 = eb - g0
        wc = rc_b * acb(a1.cos(), a1.sin())
        w = wc + u_b * dirR
        G = -w * w - li2_neg_exp(-w) - acb(PI2_12)
        rot = acb(eb.sin(), eb.cos())
        e_meps = acb(eb.cos(), -eb.sin())
        psi = (rot * G).real + arb(2) * PI * a_b * (w * e_meps).real
        return psi / abs(w)

    ok4, n4, w4, err4 = certify_2d_upper(ratio_R2_outer, eps_lo, eps_hi, u_cross, u_star, -kappa)
    if not ok4:
        return False, {"error": f"R2 outer [{u_cross:.3f},{u_star}] failed: {err4}",
                       "n_boxes": n1 + n2 + n3 + n4}

    return True, {
        "kind": "bent_right_JI",
        "gamma0": gamma0_deg,
        "rc": rc,
        "psiR": psiR_deg,
        "eps": [eps_lo, eps_hi],
        "a_max": a_max,
        "kappa": kappa,
        "u_cross": round(u_cross, 4),
        "u_star": u_star,
        "re_at_strip_min": round(min_re_at_strip, 4),
        "worst_upper": round(max(w1, w2, w3, w4), 6),
        "n_boxes": n1 + n2 + n3 + n4,
    }


def build_atlas():
    """Return the complete atlas of patches for Addendum v280.

    Each patch specifies:
      - name, func ('J' or 'J-I'), a_range [a_lo, a_hi], eps_range [eps_lo, eps_hi], kappa
      - left_blocks: list of straight_L or bent_left_J specs covering eps_range with overlaps
      - right_blocks: list of straight_R or bent_right_JI specs covering eps_range with overlaps
    Notice that for J - I, the bent-right block covers [eps_lo, 0] and the straight-right block
    covers [-0.5, eps_hi]? Wait: let's check if the straight-right block for J-I works at eps = -0.5
    or if we simply overlap at eps = 0 (wait: for analytic continuation across eps = 0 we need an
    OPEN overlap interval!).
    Wait: can the straight-right block for J - I start at eps = -0.5 (gamma_R = 87, alpha_R = -87.5)?
    YES! At eps = -0.5, gamma_R = 87 -> alpha_R = -87.5, which is STRICTLY ADMISSIBLE (-88 < -87.5 < 87 < 88)!
    That gives a genuine open overlap interval [-0.5, 0.0] where BOTH the bent-right contour AND
    the straight V-contour are valid simultaneously!
    """
    patches = [
        # === Dedicated a = 1/2 super-patches (simultaneously psi_1* and psi_0*) ===
        {
            "name": "J-half",
            "func": "J",
            "a_range": [0.50, 0.50],
            "eps_range": [-164.0, 161.0],
            "kappa": 0.03,
            "left_blocks": [
                ("straight_L", -76.5, -164.0, -155.0),
                ("straight_L", -68.5, -156.0, -139.0),
                ("straight_L", -52.5, -140.0, -107.0),
                ("straight_L", -20.5, -108.0,  -43.0),
                ("straight_L",  43.5,  -44.0,   85.0),
                ("straight_L",  76.5,   82.0,  151.0),
                ("bent_left_J", 87.0, 2.0, 73.5, 149.5, 161.0),
            ],
            "right_blocks": [
                ("straight_R", -76.5, -164.0, -155.0),
                ("straight_R", -68.5, -156.0, -139.0),
                ("straight_R", -52.5, -140.0, -107.0),
                ("straight_R", -20.5, -108.0,  -43.0),
                ("straight_R",  43.5,  -44.0,   85.0),
                ("straight_R",  76.5,   82.0,  151.0),
                ("straight_R",  81.5,  149.5,  161.0),
            ],
        },
        {
            "name": "JI-half",
            "func": "J-I",
            "a_range": [0.50, 0.50],
            "eps_range": [-16.0, 169.5],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L",   1.5,  -16.0,    2.0),
                ("straight_L",  85.0,   -1.0,  168.0),
                ("straight_L",  85.5,  166.0,  169.5),
            ],
            "right_blocks": [
                ("bent_right_JI", 86.5, 2.0, -20.0, -16.0, 0.0),
                ("straight_R",    86.5, -0.5,   5.0),
                ("straight_R",    87.0,  2.0, 169.5),
            ],
        },
        # === General-a J patches covering [0.05, 1.00] ===
        {
            "name": "J-1",
            "func": "J",
            "a_range": [0.05, 0.12],
            "eps_range": [-169.0, 42.0],
            "kappa": 0.02,
            "left_blocks": [
                ("straight_L", -81.5, -169.0, -165.0),
                ("straight_L", -78.5, -166.0, -159.0),
                ("straight_L", -72.5, -160.0, -147.0),
                ("straight_L", -60.5, -148.0, -123.0),
                ("straight_L", -36.5, -124.0,  -75.0),
                ("straight_L",  11.5,  -76.0,   21.0),
                ("straight_L",  22.0,   18.0,   42.0),
            ],
            "right_blocks": [
                ("straight_R", -81.5, -169.0, -165.0),
                ("straight_R", -78.5, -166.0, -159.0),
                ("straight_R", -72.5, -160.0, -147.0),
                ("straight_R", -60.5, -148.0, -123.0),
                ("straight_R", -36.5, -124.0,  -75.0),
                ("straight_R",  11.5,  -76.0,   21.0),
                ("straight_R",  22.0,   18.0,   42.0),
            ],
        },
        {
            "name": "J-2",
            "func": "J",
            "a_range": [0.10, 0.22],
            "eps_range": [-167.0, 78.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L", -79.5, -167.0, -161.0),
                ("straight_L", -74.5, -162.0, -151.0),
                ("straight_L", -64.5, -152.0, -131.0),
                ("straight_L", -44.5, -132.0,  -91.0),
                ("straight_L",  -4.5,  -92.0,  -11.0),
                ("straight_L",  40.0,  -14.0,   78.0),
            ],
            "right_blocks": [
                ("straight_R", -79.5, -167.0, -161.0),
                ("straight_R", -74.5, -162.0, -151.0),
                ("straight_R", -64.5, -152.0, -131.0),
                ("straight_R", -44.5, -132.0,  -91.0),
                ("straight_R",  -4.5,  -92.0,  -11.0),
                ("straight_R",  40.0,  -14.0,   78.0),
            ],
        },
        {
            "name": "J-3",
            "func": "J",
            "a_range": [0.20, 0.40],
            "eps_range": [-164.0, 114.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L", -76.5, -164.0, -155.0),
                ("straight_L", -68.5, -156.0, -139.0),
                ("straight_L", -52.5, -140.0, -107.0),
                ("straight_L", -20.5, -108.0,  -43.0),
                ("straight_L",  43.5,  -44.0,   85.0),
                ("straight_L",  58.0,   82.0,  114.0),
            ],
            "right_blocks": [
                ("straight_R", -76.5, -164.0, -155.0),
                ("straight_R", -68.5, -156.0, -139.0),
                ("straight_R", -52.5, -140.0, -107.0),
                ("straight_R", -20.5, -108.0,  -43.0),
                ("straight_R",  43.5,  -44.0,   85.0),
                ("straight_R",  58.0,   82.0,  114.0),
            ],
        },
        {
            "name": "J-4",
            "func": "J",
            "a_range": [0.35, 0.68],
            "eps_range": [-156.0, 138.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L", -68.5, -156.0, -139.0),
                ("straight_L", -52.5, -140.0, -107.0),
                ("straight_L", -20.5, -108.0,  -43.0),
                ("straight_L",  43.5,  -44.0,   85.0),
                ("straight_L",  70.0,   82.0,  138.0),
            ],
            "right_blocks": [
                ("straight_R", -68.5, -156.0, -139.0),
                ("straight_R", -52.5, -140.0, -107.0),
                ("straight_R", -20.5, -108.0,  -43.0),
                ("straight_R",  43.5,  -44.0,   85.0),
                ("straight_R",  70.0,   82.0,  138.0),
            ],
        },
        {
            "name": "J-5",
            "func": "J",
            "a_range": [0.64, 0.88],
            "eps_range": [-128.0, 154.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L", -40.5, -128.0,  -83.0),
                ("straight_L",   3.5,  -84.0,    5.0),
                ("straight_L",  78.0,    2.0,  154.0),
            ],
            "right_blocks": [
                ("straight_R", -40.5, -128.0,  -83.0),
                ("straight_R",   3.5,  -84.0,    5.0),
                ("straight_R",  78.0,    2.0,  154.0),
            ],
        },
        {
            "name": "J-6",
            "func": "J",
            "a_range": [0.85, 1.00],
            "eps_range": [-84.0, 162.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L",   3.5,  -84.0,    5.0),
                ("straight_L",  82.0,    2.0,  162.0),
            ],
            "right_blocks": [
                ("straight_R",   3.5,  -84.0,    5.0),
                ("straight_R",  82.0,    2.0,  162.0),
            ],
        },
        # === General-a J-I patches covering (0, 0.55] ===
        {
            "name": "JI-1",
            "func": "J-I",
            "a_range": [0.00, 0.15],
            "eps_range": [-30.0, 164.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L",   1.5,  -30.0,    2.0),
                ("straight_L",  83.0,   -1.0,  164.0),
            ],
            "right_blocks": [
                ("bent_right_JI", 85.5, 1.8, -28.0, -30.0, -14.0),
                ("bent_right_JI", 84.5, 2.0, -20.0, -16.0,   0.0),
                ("straight_R",    83.5, -0.5, 164.0),
            ],
        },
        {
            "name": "JI-2",
            "func": "J-I",
            "a_range": [0.12, 0.30],
            "eps_range": [-23.0, 166.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L",   1.5,  -23.0,    2.0),
                ("straight_L",  84.0,   -1.0,   90.0),
                ("straight_L",  84.0,   85.0,  166.0),
            ],
            "right_blocks": [
                ("bent_right_JI", 86.0, 2.0, -22.0, -23.0, 0.0),
                ("straight_R",    85.0, -0.5, 166.0),
            ],
        },
        {
            "name": "JI-3",
            "func": "J-I",
            "a_range": [0.28, 0.44],
            "eps_range": [-18.0, 167.0],
            "kappa": 0.025,
            "left_blocks": [
                ("straight_L",   1.5,  -18.0,    2.0),
                ("straight_L",  84.5,   -1.0,  167.0),
            ],
            "right_blocks": [
                ("bent_right_JI", 86.0, 2.0, -20.0, -18.0, 0.0),
                ("straight_R",    86.5, -0.5, 167.0),
            ],
        },
        {
            "name": "JI-4",
            "func": "J-I",
            "a_range": [0.42, 0.55],
            "eps_range": [-13.0, 168.5],
            "kappa": 0.02,
            "left_blocks": [
                ("straight_L",   1.5,  -13.0,    2.0),
                ("straight_L",  85.0,   -1.0,  168.5),
            ],
            "right_blocks": [
                ("bent_right_JI", 87.0, 2.0, -20.0, -13.0, 0.0),
                ("straight_R",    86.5, -0.5,   5.0),
                ("straight_R",    87.0,  2.0, 168.5),
            ],
        },
    ]
    return patches


def check_cover(intervals, lo, hi, min_overlap=0.25):
    """Verify sorted intervals cover [lo, hi] with strict overlaps >= min_overlap."""
    ivs = sorted(intervals, key=lambda x: x[0])
    if ivs[0][0] > lo + 1e-12:
        return False, f"start gap: {ivs[0][0]} > {lo}"
    cur_end = ivs[0][1]
    for a, b in ivs[1:]:
        if a > cur_end - min_overlap + 1e-12:
            return False, f"overlap < {min_overlap}: prev_end={cur_end}, next_start={a}"
        if b > cur_end:
            cur_end = b
    if cur_end < hi - 1e-12:
        return False, f"end gap: {cur_end} < {hi}"
    return True, "ok"


def run_certificate(bits=64, write_json=True):
    ctx.prec = bits
    t0 = time.time()
    patches = build_atlas()
    results = []
    total_boxes = 0
    all_ok = True

    print(f"=== Arb ball-arithmetic certificate (precision = {bits} bits) ===")
    for p in patches:
        a_lo, a_hi = p["a_range"]
        e_lo, e_hi = p["eps_range"]
        kap = p["kappa"]
        if p["func"] == "J":
            cL_min = a_lo
            cR_min = 1.0 - a_hi
        else:
            cL_min = 1.0 + a_lo
            cR_min = -a_hi

        L_out = []
        R_out = []
        L_ivs = []
        R_ivs = []
        p_ok = True
        p_boxes = 0
        worst_all = -1e99

        for blk in p["left_blocks"]:
            kind = blk[0]
            if kind == "straight_L":
                _, g, b0, b1 = blk
                ok, info = certify_straight_ray("L", g, b0, b1, cL_min, kap)
                L_ivs.append((b0, b1))
            elif kind == "bent_left_J":
                _, a1, rc, a2, b0, b1 = blk
                ok, info = certify_bent_left_J(a1, rc, a2, b0, b1, a_lo, kap)
                L_ivs.append((b0, b1))
            else:
                raise ValueError(kind)
            if not ok:
                p_ok = False
                print(f"  FAIL {p['name']} L {blk}: {info}")
            else:
                p_boxes += info["n_boxes"]
                worst_all = max(worst_all, info["worst_upper"])
            L_out.append(info)

        for blk in p["right_blocks"]:
            kind = blk[0]
            if kind == "straight_R":
                _, g, b0, b1 = blk
                ok, info = certify_straight_ray("R", g, b0, b1, cR_min, kap)
                R_ivs.append((b0, b1))
            elif kind == "bent_right_JI":
                _, g0, rc, psiR, b0, b1 = blk
                ok, info = certify_bent_right_JI(g0, rc, psiR, b0, b1, a_hi, kap)
                R_ivs.append((b0, b1))
            else:
                raise ValueError(kind)
            if not ok:
                p_ok = False
                print(f"  FAIL {p['name']} R {blk}: {info}")
            else:
                p_boxes += info["n_boxes"]
                worst_all = max(worst_all, info["worst_upper"])
            R_out.append(info)

        covL, msgL = check_cover(L_ivs, e_lo, e_hi)
        covR, msgR = check_cover(R_ivs, e_lo, e_hi)
        if not (covL and covR):
            p_ok = False
            print(f"  FAIL {p['name']} coverage: L={msgL}, R={msgR}")

        total_boxes += p_boxes
        all_ok = all_ok and p_ok
        th_lo = e_lo
        th_hi = e_hi - 180.0
        status = "PASS" if p_ok else "FAIL"
        print(f"  [{status}] {p['name']:7s} ({p['func']:3s}, a in [{a_lo:.2f},{a_hi:.2f}]): "
              f"eps in [{e_lo:+6.1f}, {e_hi:+5.1f}] -> theta0 in [{th_lo:+6.1f}, {th_hi:+5.1f}] "
              f"(w={e_hi-e_lo-180:5.1f} deg) | kappa={kap:.3f}, worst={worst_all:+.4f}, boxes={p_boxes}")
        results.append({
            "name": p["name"],
            "func": p["func"],
            "a_range": p["a_range"],
            "eps_range": p["eps_range"],
            "theta0_range": [th_lo, th_hi],
            "kappa": kap,
            "worst_upper": round(worst_all, 6),
            "n_boxes": p_boxes,
            "ok": p_ok,
            "left_blocks": L_out,
            "right_blocks": R_out,
        })

    elapsed = time.time() - t0
    print(f"Total: {len(results)} patches, {total_boxes} Arb boxes, {elapsed:.2f} s -> "
          f"{'ALL CERTIFIED' if all_ok else 'FAILED'}")

    if write_json and all_ok:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
        with open(out_path, "w") as f:
            json.dump({"bits": bits, "total_boxes": total_boxes, "elapsed_s": round(elapsed, 2),
                       "patches": results}, f, indent=2)
        print(f"Certificate written to {out_path}")
    return all_ok


def run_negative_tests(bits=64):
    """Deliberately feed invalid claims to verify the certifier rejects them."""
    ctx.prec = bits
    print("\n=== Negative control tests (each MUST be rejected) ===")
    tests = [
        ("straight_L with impossible kappa=2.00 on J-half [-164,-155]",
         certify_straight_ray("L", -76.5, -164.0, -155.0, 0.50, 2.00)),
        ("bent_left_J with impossible kappa=0.15 on [149.5, 161.0]",
         certify_bent_left_J(87.0, 2.0, 73.5, 149.5, 161.0, 0.50, 0.15)),
        ("bent_right_JI pushed past Stokes wall to eps=-18.5 deg at a=0.50",
         certify_bent_right_JI(86.5, 2.0, -20.0, -18.5, 0.0, 0.50, 0.025)),
        ("bent_right_JI violating eps <= 0 (pole-free hypothesis)",
         certify_bent_right_JI(86.5, 2.0, -20.0, -16.0, 2.0, 0.50, 0.025)),
    ]
    all_rejected = True
    for label, (ok, info) in tests:
        if ok:
            print(f"  [UNEXPECTED PASS] {label}")
            all_rejected = False
        else:
            print(f"  [REJECTED as expected] {label} -> {info.get('error', '')[:80]}")
    return all_rejected


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--bits", type=int, default=64)
    ap.add_argument("--no-write", action="store_true")
    ap.add_argument("--negative-test", action="store_true")
    args = ap.parse_args()
    ok = run_certificate(bits=args.bits, write_json=(not args.no_write))
    if args.negative_test:
        ok = ok and run_negative_tests(bits=args.bits)
    sys.exit(0 if ok else 1)
