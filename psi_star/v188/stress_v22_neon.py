#!/usr/bin/env python3
"""
Standalone adversarial stress test — Round 22 (Gemini Neon (high), 11 Dec 2026)
Scope: Rank-2 double-sum census completion, addenda v176–v188 (all 68 results):
  v176: Lemma P170, Theorems 175–177, Corollary 41, Observation M52
  v177: Lemma P171, Theorems 178–180, Corollary 42, Observation M53
  v178: Lemma P172, Theorems 181–182, Corollary 43, Observation M54
  v179: Lemma P173, Theorems 183–184, Corollaries 44–45, Observation M55
  v180: Lemmas P174–P175, Theorems 185–187, Corollary 46, Observation M56
  v181: Theorems 188–189, Corollary 47, Observation M57
  v182: Lemma P176, Observation M58, Theorems 190–191, Corollary 48, Observation M59
  v183: Lemma P177, Observations M60–M62
  v184: Lemma P178, Observations M63–M66
  v185: Lemmas P179–P181, Observations M67–M69
  v186: Lemma P182, Theorem 192, Observations M70–M71
  v187: Lemma P183, Theorems 193–194, Observations M72–M74
  v188: Observations M75–M77

Zero imports from any addendum or check script.
Reads only census2/cands2.json, census2/results/{report2.json,stage*.jsonl},
and cross-checks psi_star/v184/values_d3711.json & psi_star/v188/values_d3711_large.json
against independently computed values.
"""

import argparse
import cmath
import json
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import cypari
import flint
from flint import acb, acb_mat, acb_poly, arb, arb_poly, ctx as fctx, fmpz_poly, fmpz_series
import mpmath as mp
import numpy as np
import scipy.special as sp
import snappy
import sympy as sym

ROOT = Path(__file__).resolve().parents[2]
CENSUS_DIR = ROOT / "census2"

# ---------------------------------------------------------------------------
# Shared data loaders and low-level helpers
# ---------------------------------------------------------------------------

_CACHE = {}


def load_census():
    """Load all 916 sign-twist functions (no coupling factor), report2, and stageA..D cells."""
    if "census" in _CACHE:
        return _CACHE["census"]
    cands = json.loads((CENSUS_DIR / "cands2.json").read_text())
    st = [
        c for c in cands
        if c["cp"] == "" and c["f1"] in ("(-q)", "1/(-q)") and c["f2"] in ("(-q)", "1/(-q)")
    ]
    assert len(st) == 916, f"Expected 916 sign-twist functions, got {len(st)}"
    by_id = {c["id"]: c for c in st}

    report = json.loads((CENSUS_DIR / "results" / "report2.json").read_text())
    cls_of = {}
    for cat, entries in report.items():
        for row in entries:
            if isinstance(row, dict) and "id" in row:
                cls_of[int(row["id"])] = cat
            elif isinstance(row, str) and row.startswith("d"):
                cls_of[int(row[1:])] = cat

    cells = defaultdict(list)
    for stage in ("stageA.jsonl", "stageB.jsonl", "stageC.jsonl", "stageD.jsonl"):
        p = CENSUS_DIR / "results" / stage
        if not p.exists():
            continue
        with p.open() as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                name = rec.get("name", "")
                if name.startswith("d"):
                    fid = int(name[1:])
                    if fid in by_id:
                        cells[fid].append((stage, rec))

    res = (st, by_id, cls_of, cells)
    _CACHE["census"] = res
    return res


def arb_to_float(x):
    return float(x.mid())


def acb_to_complex(z):
    return complex(float(z.real.mid()), float(z.imag.mid()))


def arb_to_mpf(x, digits=60):
    return mp.mpf(x.str(digits, radius=False))


def acb_to_mpc(z, digits=60):
    return mp.mpc(z.real.str(digits, radius=False), z.imag.str(digits, radius=False))


def richardson2(v1, v2, v3):
    """Two Richardson extrapolation steps for step sizes h, h/2, h/4 (O(h) + O(h^2))."""
    r1 = 2 * v2 - v1
    r2 = 2 * v3 - v2
    return (4 * r2 - r1) / 3


def y_c_real(c, dps=50):
    """Positive real root y_c of y^c (1 + y) = 1."""
    with mp.workdps(dps):
        y = mp.mpf("0.6")
        for _ in range(40):
            f = y**c * (1 + y) - 1
            df = c * y**(c - 1) * (1 + y) + y**c
            y -= f / df
        return y


def B_mp(u):
    return mp.polylog(2, -mp.exp(-u)) + mp.pi**2 / 12


def A_mp(u):
    return mp.pi**2 / 6 - mp.polylog(2, mp.exp(-u))


def k_c_mp(c, v):
    return -c * v**2 / 2 + B_mp(v)


def phi_gold(dps=50):
    with mp.workdps(dps):
        return (1 + mp.sqrt(5)) / 2


def assert_ser_eq(a, b, N, msg=""):
    """Exact coefficient-by-coefficient equality of flint fmpz_series up to q^(N-1)."""
    for i in range(N):
        ai = int(a[i])
        bi = int(b[i])
        assert ai == bi, f"{msg}: mismatch at q^{i}: {ai} != {bi}"


def zetapow_arb(h, N, k):
    """Exact acb for e(h*k/N) = exp(2*pi*i * (h*k mod N) / N) at current fctx.prec."""
    r = (h * k) % N
    if r == 0:
        return acb(1, 0)
    if 2 * r == N:
        return acb(-1, 0)
    if 4 * r == N:
        return acb(0, 1)
    if 4 * r == 3 * N:
        return acb(0, -1)
    ang = arb.pi() * (2 * r) / N
    return acb(ang.cos(), ang.sin())


def build_zeta_table(h, N):
    return [zetapow_arb(h, N, k) for k in range(N)]


def neg_q_poch_arb(q, n_max):
    """List [(-q; q)_0, ..., (-q; q)_{n_max}] for arb/acb q."""
    out = [q * 0 + 1]
    qp = q * 0 + 1
    for _ in range(1, n_max + 1):
        qp = qp * q
        out.append(out[-1] * (1 + qp))
    return out


def neg_q_poch_root_arb(h, N, t_arb, n_max):
    """Safe ball-arithmetic (-q; q)_k for q = e(h/N) * exp(-t), avoiding rotational ball blowup via log-sum."""
    zt = build_zeta_table(h, N)
    em = (-t_arb).exp()
    out = [acb(1, 0)]
    er = arb(1)
    if N <= 2:
        for k in range(1, n_max + 1):
            er = er * em
            z = zt[k % N]
            fac = acb(1 + z.real * er, z.imag * er)
            out.append(out[-1] * fac)
    else:
        acc_log = acb(0, 0)
        for k in range(1, n_max + 1):
            er = er * em
            z = zt[k % N]
            fac = acb(1 + z.real * er, z.imag * er)
            acc_log = acc_log + fac.log()
            out.append(acc_log.exp())
    return out


def neg_zeta_poch_arb(h, N, n_max):
    """Exact ball (-zeta; zeta)_k for k = 0..n_max."""
    zt = build_zeta_table(h, N)
    out = [acb(1, 0)]
    for k in range(1, n_max + 1):
        out.append(out[-1] * (1 + zt[k % N]))
    return out


def neg_zeta_poch_c(zeta, n_max):
    """Complex128 (-zeta; zeta)_k for k = 0..n_max."""
    out = [1.0 + 0.0j]
    zp = 1.0 + 0.0j
    for _ in range(1, n_max + 1):
        zp *= zeta
        out.append(out[-1] * (1.0 + zp))
    return out


def lambda_table_even(h, N, e_min, e_max, dps=60):
    """Compute lambda_e(zeta) = lim Phi(e)/E for even e in [e_min, e_max] at primitive even root e(h/N).
    Uses v168/v169 definition:
      For e >= 0 even: Lambda_e = sum_{c=0}^{N-1} zeta^{c^2 + e*c/2} * x^{2c + e/2} / (-zeta*x; zeta)_c,
      x = phi^{-1/N}, and recurrence Lambda_e + Lambda_{e+2} = -zeta^{1+e/2} * Lambda_{e+4}
      Wait: Phi(e) = sum_{g>=0} q^{g^2 + e*g/2} / (-q)_g satisfies
        Phi(e) - Phi(e+2) = sum q^{g^2 + eg/2}(1 - q^g)/(-q)_g? No:
        (1 + q^g) term(g) = q^{2g-1 + e/2} ... let's use exact identity:
        Phi(e) + Phi(e+2) = 2 + sum_{g>=1} q^{g^2 + eg/2}(1+q^g)/(-q)_g
                          = 2 + sum_{g>=1} q^{g^2 + eg/2}/(-q)_{g-1}
                          = 2 + sum_{k>=0} q^{(k+1)^2 + e(k+1)/2}/(-q)_k
                          = 2 + q^{1 + e/2} * Phi(e+4).
      In the limit /E: lambda_e + lambda_{e+2} = zeta^{1 + e/2} * lambda_{e+4}!
    """
    assert N % 2 == 0 and math.gcd(h, N) == 1
    with mp.workdps(dps):
        phi = (1 + mp.sqrt(5)) / 2
        x = phi ** (-mp.mpf(1) / N)
        zeta = mp.exp(2j * mp.pi * h / N)

        def direct_lam(e):
            # valid for all e >= 0 even; in fact formula holds for all even e? Check:
            # At e >= 0: sum_{c=0}^{N-1} zeta^{c^2 + e*c/2} * x^{2c + e/2} / (-zeta*x; zeta)_c
            # Wait: check if direct formula satisfies lambda_e + lambda_{e+2} = zeta^{1+e/2} lambda_{e+4}
            s = mp.mpc(0)
            poch = mp.mpc(1)
            for c in range(N):
                if c > 0:
                    poch *= (1 + zeta**c * x)
                s += zeta ** (c * c + (e * c) // 2) * (x ** (2 * c + mp.mpf(e) / 2)) / poch
            return s

        # Compute for e >= 0 up to max(e_max, 4) directly, and propagate downwards via recurrence
        top = max(e_max, 4)
        if top % 2 != 0:
            top += 1
        bot = min(e_min, 0)
        if bot % 2 != 0:
            bot -= 1
        lam = {}
        for e in range(0, top + 1, 2):
            lam[e] = direct_lam(e)
        # Verify recurrence on e >= 0
        for e in range(0, top - 3, 2):
            err = abs(lam[e] + lam[e + 2] - zeta ** (1 + e // 2) * lam[e + 4])
            assert err < mp.mpf(10) ** (-(dps - 15)), f"Recurrence failed at N={N}, e={e}: {err}"
        for e in range(-2, bot - 1, -2):
            lam[e] = zeta ** (1 + e // 2) * lam[e + 4] - lam[e + 2]
        # Signed lambda^-_e = phi^{1/2} * lambda_{e+N}
        # Need lambda_{e+N} up to top + N
        for e in range(top + 2, top + N + 1, 2):
            lam[e] = direct_lam(e)
        lam_minus = {}
        rtphi = mp.sqrt(phi)
        for e in range(bot, top + 1, 2):
            lam_minus[e] = rtphi * lam[e + N]
        return lam, lam_minus


def f_deg_odd(c, h, N, prec=200):
    """Exact regularised value f^o(e(h/N)) for odd N in flint.acb (Lemma P155 of v159)."""
    assert N % 2 == 1 and math.gcd(h, N) == 1
    fctx.prec = prec
    zt = build_zeta_table(h, N)
    poch = neg_zeta_poch_arb(h, N, N - 1)
    a, b, cc, d, e = c["a"], c["b"], c["c"], c["d"], c["e"]
    s1, s2 = c["s1"], c["s2"]
    f1, f2 = c["f1"], c["f2"]
    g1 = arb(1) / (1 - (2 * s1 if f1 == "(-q)" else arb(s1) / 2))
    g2 = arb(1) / (1 - (2 * s2 if f2 == "(-q)" else arb(s2) / 2))
    inv_poch = [acb(1) / p for p in poch]
    w1 = [
        (poch[r] if f1 == "(-q)" else inv_poch[r])
        * (1 if (s1 == 1 or r % 2 == 0) else -1)
        * zt[((a * r * r + d * r) // 2) % N]
        for r in range(N)
    ]
    w2 = [
        (poch[s] if f2 == "(-q)" else inv_poch[s])
        * (1 if (s2 == 1 or s % 2 == 0) else -1)
        * zt[((cc * s * s + e * s) // 2) % N]
        for s in range(N)
    ]
    tot = acb(0)
    for r in range(N):
        inner = acb(0)
        for s in range(N):
            inner += w2[s] * zt[(b * r * s) % N]
        tot += w1[r] * inner
    return tot * g1 * g2


# ---------------------------------------------------------------------------
# Section 1: v176 (6 results: P170, Thm 175, Thm 176, Thm 177, Cor 41, M52)
# ---------------------------------------------------------------------------

def run_sec_1():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 1 (v176): Lemma P170, Theorems 175–177, Cor 41, Obs M52")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()

    # --- Lemma P170 ---
    # (b) Direct quadrature of integral phi_theta(e^{-y}) dy = theta^2 / 4 at 40 dps
    with mp.workdps(40):
        max_int_err = mp.mpf(0)
        for th_frac in [mp.mpf("0.1"), mp.pi / 4, mp.pi / 2, 2 * mp.pi / 3, 3 * mp.pi / 4]:
            # int_0^1 (log(1+X) - Re log(1 + X e^{-i theta})) dX/X = pi^2/12 + Re Li_2(-e^{-i theta}) = theta^2/4
            li_val = mp.pi**2 / 12 + mp.re(mp.polylog(2, -mp.exp(-1j * th_frac)))
            q_val = mp.quad(
                lambda X: (mp.log(1 + X) - mp.log(abs(1 + X * mp.exp(-1j * th_frac)))) / X,
                [0, 1],
            )
            e1 = abs(li_val - th_frac**2 / 4)
            e2 = abs(q_val - th_frac**2 / 4)
            max_int_err = max(max_int_err, e1, e2)
        assert max_int_err < mp.mpf("1e-30"), f"P170(b) integral err {max_int_err}"
        print(f"  [P170(b)] integral phi_theta = theta^2/4 (incl. 3pi/4): max err = {float(max_int_err):.2e}")

        # (d) Residue integral 1/2 int_{-inf}^{inf} r^{-1/2+i tau}/cosh(pi tau) dtau = 1/(1+r)
        max_d_err = mp.mpf(0)
        for r_val in [mp.mpf("0.05"), mp.mpf("0.3"), mp.mpf("1.0"), mp.mpf("2.0"),
                      mp.mpf("5.5"), mp.mpf("17.0"), mp.mpf("50.0")]:
            val = mp.mpf("0.5") * mp.quad(
                lambda tau: mp.exp((-mp.mpf("0.5") + 1j * tau) * mp.log(r_val)) / mp.cosh(mp.pi * tau),
                [-25, 0, 25],
            )
            err = abs(val - 1 / (1 + r_val))
            max_d_err = max(max_d_err, err)
        assert max_d_err < mp.mpf("1e-25"), f"P170(d) err {max_d_err}"
        print(f"  [P170(d)] 1/2 int r^(-1/2+i*tau)/cosh(pi*tau) = 1/(1+r) (r in [0.05,50]): max err = {float(max_d_err):.2e}")

    # (b) Grid bound on P(s) = (-q)_inf / (-q^{s+1}; q)_inf, pushing theta up to 3pi/4
    def build_euler_qexp_poly(t_str, prec=220):
        t_f = float(t_str)
        # 1/(q;q)_inf ~ exp(pi^2/(6t)); give extra bits for cancellation in (-z;q)_inf
        need_prec = max(prec, int(math.pi**2 / (3.0 * t_f) / math.log(2)) + 240)
        fctx.prec = need_prec
        t_a = arb(t_str)
        q_a = (-t_a).exp()
        kmax = int(math.sqrt(2.0 * (need_prec * 0.72 + math.pi**2 / (6.0 * t_f) + 60) / t_f)) + 30
        inv_qq = [arb(1)]
        qp = arb(1)
        for k in range(1, kmax + 1):
            qp = qp * q_a
            inv_qq.append(inv_qq[-1] / (1 - qp))
        coeffs = [acb(((-t_a * (k * (k - 1) // 2)).exp()) * inv_qq[k], 0) for k in range(kmax + 1)]
        poly = acb_poly(coeffs)
        neg_q_inf = poly(acb(q_a, 0))  # (-q; q)_inf
        return poly, neg_q_inf, need_prec

    max_diff_p170b = -1e9
    poly_01, nqi_01, p_01 = build_euler_qexp_poly("0.01", prec=200)
    fctx.prec = p_01
    t_01 = arb("0.01")
    th1 = arb.pi() * 3 / 4
    C_log = float((arb(2).log() + abs((th1 / 2).cos().log()) * arb("0.5")).mid())
    for sig in [-0.5, 0.0, 2.0, 20.0, 100.0, 400.0]:
        for th_mul in [0.0, 0.25, 0.5, 2 / 3, 0.75]:
            th = float(th_mul * math.pi)
            tau = th / 0.01
            s_a = acb(str(sig), str(tau))
            z = (-t_01 * (s_a + 1)).exp()
            P_val = nqi_01 / poly_01(z)
            lp = float(abs(P_val).log().mid())
            u_plus = max(0.0, 0.01 * sig)
            bnd = (float(B_mp(u_plus)) + th * th / 4.0) / 0.01 + C_log
            diff = lp - bnd
            if diff > max_diff_p170b:
                max_diff_p170b = diff
    assert max_diff_p170b < 0, f"P170(b) bound exceeded: {max_diff_p170b}"
    print(f"  [P170(b)] grid log|P(s)| - ((B(u+)+th^2/4)/t + C_log): max diff = {max_diff_p170b:.4f} < 0")

    # (c) log P(s) = s log 2 + O(t) uniformly for |s| <= 5, Re s >= -0.5
    ratios_c = []
    euler_cache = {ts: build_euler_qexp_poly(ts, prec=200) for ts in ("0.01", "0.005", "0.0025")}
    for s_re, s_im in [("-0.5", "0"), ("-0.5", "4.5"), ("3.0", "-3.5"), ("5.0", "0")]:
        rs = []
        for t_str in ("0.01", "0.005", "0.0025"):
            poly_t, nqi_t, pt = euler_cache[t_str]
            fctx.prec = pt
            tv = arb(t_str)
            s_pt = acb(s_re, s_im)
            P_val = nqi_t / poly_t((-tv * (s_pt + 1)).exp())
            rel = abs(P_val / (acb(2) ** s_pt) - 1) / tv
            rs.append(float(rel.mid()))
        ratios_c.append(rs)
        assert rs[-1] < 1.2 * rs[0] + 1e-6, f"P170(c) ratio grew: {rs}"
    print(f"  [P170(c)] |P(s)/2^s - 1|/t across 4 pts (t=0.01..0.0025): max = {max(r[-1] for r in ratios_c):.3f}")

    # --- Theorem 175 & Observation M52(a) ---
    # Certified 50-digit C-level flint quadrature for L_n AND Arb ball arithmetic for I_n!
    def M_v_val(a, b, v):
        if -b * v + math.log(2) <= 0:
            return 0.0
        lo, hi = 0.0, max(1.0, (abs(b * v) + math.log(2)) / a + 2.0)
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            g = -a * mid - b * v + math.log(1.0 + math.exp(-mid))
            if g > 0:
                lo = mid
            else:
                hi = mid
        u = 0.5 * (lo + hi)
        return float(-a * u * u / 2 - b * v * u + float(B_mp(u)))

    def compute_In_arb_q1(a, b, d, n, t_str, prec=350):
        fctx.prec = prec
        t = arb(t_str)
        q = (-t).exp()
        v = float(t_str) * n
        m_peak = max(0.0, (math.log(2) - b * v) / (a * float(t_str)))
        m_max = int(m_peak + math.sqrt(2.0 * (prec * 0.72 + 100) / (a * float(t_str)))) + 40
        poch = neg_q_poch_arb(q, m_max)
        s = arb(0)
        max_term = 0.0
        for m in range(m_max + 1):
            exp_val = (a * m * m + d * m) * arb("0.5") + b * m * n
            term = (-t * exp_val).exp() * poch[m]
            tm = abs(arb_to_float(term))
            if tm > max_term:
                max_term = tm
            if m % 2 == 1:
                s -= term
            else:
                s += term
        assert abs(arb_to_float(term)) < 1e-45, f"Truncation too small for In: {arb_to_float(term)}"
        return s, max_term

    def compute_Ln_hp(a, b, d, n, t_str, prec=260):
        poly_t, nqi_t, pt = build_euler_qexp_poly(t_str, prec=prec)
        fctx.prec = pt
        t = arb(t_str)
        pi_a = arb.pi()
        th0 = pi_a / (a + arb("0.5"))
        tau0 = th0 / t
        # Step 0.028 -> trapezoidal error ~ e^{-pi/0.028} < 10^-48, resolving all T_n down to 10^-39!
        N_s = max(80, int(float(tau0.mid()) / 0.028))
        dh = tau0 / N_s

        def eval_gn_over_cosh(tau_a):
            s = acb(arb("-0.5"), tau_a)
            z = (-t * (s + 1)).exp()
            P_val = nqi_t / poly_t(z)
            expo = -t * ((a * s * s + d * s) * arb("0.5") + b * n * s)
            return (expo.exp() * P_val).real / (pi_a * tau_a).cosh()

        acc = arb("0.5") * eval_gn_over_cosh(arb(0))
        for k in range(1, N_s):
            acc += eval_gn_over_cosh(dh * k)
        acc += arb("0.5") * eval_gn_over_cosh(tau0)
        return acc * dh

    m52a_samples = [
        (2, -1, 0, 6, "0.05", 0.26688196, 0.27029090),
        (1, 1, 1, 10, "0.05", 0.46041821, 0.45186276),
        (3, 2, 1, 4, "0.05", 0.43343814, 0.42723356),
        (2, -1, 0, 15, "0.02", 0.26897917, 0.27029090),
        (3, -1, 1, 12, "0.02", None, None),  # new adversarial sample
    ]
    for a, b, d, n, t_str, exp_In, exp_lim in m52a_samples:
        In_arb, max_tm = compute_In_arb_q1(a, b, d, n, t_str, prec=420)
        Ln_arb = compute_Ln_hp(a, b, d, n, t_str, prec=320)
        fctx.prec = 320
        diff = float(abs(In_arb - Ln_arb).mid())
        In_f = float(In_arb.mid())
        v = float(t_str) * n
        lim_val = 1.0 / (1.0 + 2.0 * math.exp(-b * v))
        Mv = M_v_val(a, b, v)
        bnd = math.exp((Mv - math.pi**2 / (2 * a + 1)) / float(t_str)) / float(t_str)
        if exp_In is not None:
            assert abs(In_f - exp_In) < 2e-8, f"In mismatch: {In_f} vs {exp_In}"
            assert abs(lim_val - exp_lim) < 2e-8, f"lim mismatch: {lim_val} vs {exp_lim}"
        assert diff < 5 * bnd, f"Thm 175 bound failed for {(a,b,d,n,t_str)}: {diff} vs {bnd}"
        tag = "table" if exp_In is not None else "NEW adv"
        print(f"  [Thm 175 / M52(a) {tag}] ({a},{b},{d}) n={n} t={t_str}: |I_n-L_n|={diff:.2e} <= bnd={bnd:.2e} (max term {max_tm:.1e})")

    # --- Corollary 41 counts & hypotheses ---
    fam_176 = [c for c in st if c["f1"] == "(-q)" and c["f2"] == "(-q)" and c["s1"] == -1 and c["s2"] == 1]
    fam_177 = [c for c in st if c["f1"] == "(-q)" and c["f2"] == "1/(-q)" and c["s1"] == -1]
    fam_300 = [c for c in st if c["f1"] == "1/(-q)" and c["f2"] == "1/(-q)"]
    fam_228 = [c for c in st if c not in fam_176 and c not in fam_177 and c not in fam_300]
    assert len(fam_176) == 194 and len(fam_177) == 194 and len(fam_300) == 300 and len(fam_228) == 228
    assert all(c["s2"] == 1 for c in fam_177)
    forms_176 = sorted(set((c["a"], c["b"], c["c"]) for c in fam_176))
    forms_177 = sorted(set((c["a"], c["b"], c["c"]) for c in fam_177))
    assert forms_176 == forms_177 and len(forms_176) == 19
    margins_176 = []
    margins_177 = []
    for a, b, cc in forms_176:
        rhs = math.pi**2 / (2 * a + 1)
        lhs1 = (math.log(2) ** 2) * (a + cc - 2 * b) / (2 * (a * cc - b * b))
        lhs2 = (math.log(2) ** 2) * cc / (2 * (a * cc - b * b))
        margins_176.append((rhs - lhs1, (a, b, cc), lhs1))
        margins_177.append((rhs - lhs2, (a, b, cc), lhs2))
    m1_min = min(margins_176)
    m2_min = min(margins_177)
    assert m1_min[0] > 0.68 and m1_min[1] == (3, -1, 1)
    assert m2_min[0] > 1.16 and m2_min[1] == (3, 2, 2)
    neither_176 = [c for c in fam_176 if cls_of.get(c["id"]) == "neither"]
    assert len(neither_176) == 166 and all(c["c"] in (2, 3) for c in neither_176)
    total_neither = [c for c in st if cls_of.get(c["id"]) == "neither"]
    assert len(total_neither) == 361
    print(f"  [Cor 41] 300+228+194+194=916, 19 forms, min margins {m1_min[0]:.3f} at {m1_min[1]} and {m2_min[0]:.3f} at {m2_min[1]}; 166/361 neither")

    # --- Theorems 176 & 177 & Observation M52(b), (c): ALL 194 + 194 functions in Arb ---
    t_list = ["0.02", "0.01", "0.005"]
    abd_set = sorted(set((c["a"], c["b"], c["d"]) for c in fam_176 + fam_177))
    assert len(abd_set) == 25
    max_v_for_ab = {}
    for c_rec in fam_176:
        ab = (c_rec["a"], c_rec["b"])
        v_need = {1: 1.65, 2: 1.20, 3: 1.00}[c_rec["c"]]
        max_v_for_ab[ab] = max(max_v_for_ab.get(ab, 0.0), v_need)
    for c_rec in fam_177:
        ab = (c_rec["a"], c_rec["b"])
        max_v_for_ab[ab] = max(max_v_for_ab.get(ab, 0.0), 0.70)

    In_table = {}
    for t_str in t_list:
        t_f = float(t_str)
        for (a, b, d) in abd_set:
            v_hi = max_v_for_ab[(a, b)]
            n_hi = max(85, int(v_hi / t_f) + 25)
            Mv = M_v_val(a, b, v_hi)
            prec_bits = max(256, int(Mv / t_f / math.log(2)) + 160)
            fctx.prec = prec_bits
            t_a = arb(t_str)
            q_a = (-t_a).exp()
            m_peak = max(0.0, (math.log(2) - min(0, b) * v_hi) / (a * t_f))
            m_hi = int(m_peak + math.sqrt(2.0 * (80.0 + Mv / t_f) / (a * t_f))) + 35
            poch = neg_q_poch_arb(q_a, m_hi)
            base = [
                ((-t_a * ((a * m * m + d * m) * arb("0.5"))).exp() * poch[m]) * (-1 if m % 2 else 1)
                for m in range(m_hi + 1)
            ]
            p_base = arb_poly(base)
            In_table[(a, b, d, t_str)] = [p_base((-t_a * (b * n)).exp()) for n in range(n_hi + 1)]

    # Check Theorem 176 on all 194 functions
    y_vals = {cc: float(y_c_real(cc, 40)) for cc in (1, 2, 3)}
    k_vals = {cc: float(k_c_mp(cc, -mp.log(y_c_real(cc, 40)))) for cc in (1, 2, 3)}
    fctx.prec = 256
    poch_t = {}
    for t_str in t_list:
        t_a = arb(t_str)
        q_a = (-t_a).exp()
        poch_t[t_str] = neg_q_poch_arb(q_a, 400)

    max_err_176 = 0.0
    max_kappa_err_176 = 0.0
    row_errs = defaultdict(float)
    for c_rec in fam_176:
        a, b, cc, d, e = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"]
        rats = []
        for t_str in t_list:
            In_arr = In_table[(a, b, d, t_str)]
            t_a = arb(t_str)
            p_arr = poch_t[t_str]
            f_val = arb(0)
            psi_val = arb(0)
            for n in range(len(In_arr)):
                beta = (-t_a * ((cc * n * n + e * n) * arb("0.5"))).exp() * p_arr[n]
                psi_val += beta
                f_val += beta * In_arr[n]
            rats.append(arb_to_float(f_val / psi_val))
        ext = richardson2(*rats)
        target = 1.0 / (1.0 + 2.0 * (y_vals[cc] ** b))
        err = abs(ext - target)
        max_err_176 = max(max_err_176, err)
        row_errs[(cc, b)] = max(row_errs[(cc, b)], err)
        # Check census exponent at q=1
        for _, rec in cells[c_rec["id"]]:
            if rec["m"] == 1:
                kerr = abs(rec["kappa"] - k_vals[cc] / (4 * math.pi**2))
                max_kappa_err_176 = max(max_kappa_err_176, kerr)
    assert max_err_176 < 2.5e-4, f"Thm 176 max err {max_err_176}"
    assert max_kappa_err_176 < 1e-9, f"Thm 176 kappa err {max_kappa_err_176}"
    # Verify exact constants 1/phi^3 and 1/sqrt(5) for c=1
    phi_f = float(phi_gold(40))
    assert abs(1.0 / (1.0 + 2.0 * y_vals[1] ** (-1)) - 1.0 / phi_f**3) < 1e-15
    assert abs(1.0 / (1.0 + 2.0 * y_vals[1] ** 1) - 1.0 / math.sqrt(5)) < 1e-15
    print(f"  [Thm 176 / M52(b)] all 194 funcs: max abs err = {max_err_176:.2e}, max census kappa err = {max_kappa_err_176:.2e}")

    # Check Theorem 177 on all 194 functions + 5 table rows + synthetic s2 = -1
    max_err_177 = 0.0
    max_raw_005 = 0.0
    slopes_005 = []
    table_177 = {
        67: (0.640428, 0.652474, 0.659252, 0.666534),
        900: (0.644211, 0.655139, 0.660824, 0.666654),
        1475: (0.650047, 0.657775, 0.662049, 0.666595),
        2979: (0.628791, 0.646608, 0.656305, 0.666528),
        4217: (0.635245, 0.649495, 0.657613, 0.666392),
    }
    for c_rec in fam_177:
        a, b, cc, d, e = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"]
        vals = []
        for t_str in t_list:
            In_arr = In_table[(a, b, d, t_str)]
            t_a = arb(t_str)
            p_arr = poch_t[t_str]
            f_val = arb(0)
            for n in range(min(len(In_arr), 110)):
                gam = (-t_a * ((cc * n * n + e * n) * arb("0.5"))).exp() / p_arr[n]
                f_val += gam * In_arr[n]
            vals.append(arb_to_float(f_val))
        ext = richardson2(*vals)
        max_err_177 = max(max_err_177, abs(ext - 2.0 / 3.0))
        max_raw_005 = max(max_raw_005, abs(vals[2] - 2.0 / 3.0))
        slopes_005.append((vals[2] - 2.0 / 3.0) / 0.005)
        if c_rec["id"] in table_177:
            exp_t = table_177[c_rec["id"]]
            for got, want in zip(vals + [ext], exp_t):
                assert abs(got - want) < 2e-6, f"M52(c) d{c_rec['id']} mismatch: {got} vs {want}"
    assert max_err_177 < 9e-4 and max_raw_005 <= 0.0225, f"max_err_177={max_err_177}, max_raw_005={max_raw_005}"
    assert -4.5 <= min(slopes_005) and max(slopes_005) <= 0.8
    # Synthetic adversarial s2 = -1 check -> limit (1/3)/(1 + 1/2) = 2/9
    s2m_vals = []
    for t_str in t_list:
        In_arr = In_table[(2, -1, 0, t_str)]
        t_a = arb(t_str)
        p_arr = poch_t[t_str]
        fv = arb(0)
        for n in range(min(len(In_arr), 110)):
            gam = (-t_a * ((1 * n * n + 1 * n) * arb("0.5"))).exp() / p_arr[n]
            fv += (-gam if n % 2 else gam) * In_arr[n]
        s2m_vals.append(arb_to_float(fv))
    ext_s2m = richardson2(*s2m_vals)
    assert abs(ext_s2m - 2.0 / 9.0) < 5e-4, f"s2=-1 err {ext_s2m} vs 2/9"
    print(f"  [Thm 177 / M52(c)] all 194 funcs: max ext err = {max_err_177:.2e}, max|f-2/3|(0.005)={max_raw_005:.4f}, slope in [{min(slopes_005):.2f},{max(slopes_005):.2f}]; synthetic s2=-1 -> {ext_s2m:.6f} (2/9={2/9:.6f})")
    print(f"  Section 1 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 2: v177 (6 results: P171, Thm 178, Thm 179, Thm 180, Cor 42, M53)
# ---------------------------------------------------------------------------

def run_sec_2():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 2 (v177): Lemma P171, Theorems 178–180, Cor 42, Obs M53")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()
    fam_179 = [c for c in st if c["f1"] == "(-q)" and c["f2"] == "1/(-q)" and c["s1"] == -1]
    fam_180 = [c for c in st if c["f1"] == "(-q)" and c["f2"] == "(-q)" and c["s1"] == -1 and c["s2"] == 1]
    assert len(fam_179) == 194 and len(fam_180) == 194

    # Corollary 42: 1,115 census cells of fam_179 at odd orders 1..13 all have |kappa| < 4e-5
    odd_cells_179 = []
    for c_rec in fam_179:
        for _, rec in cells[c_rec["id"]]:
            if rec["m"] % 2 == 1:
                odd_cells_179.append(rec["kappa"])
    assert len(odd_cells_179) == 1115, f"Expected 1115 cells, got {len(odd_cells_179)}"
    assert max(abs(k) for k in odd_cells_179) < 4e-5
    print(f"  [Cor 42] 1,115 census cells of fam_179 at odd orders: max |kappa| = {max(abs(k) for k in odd_cells_179):.2e}")

    # --- Lemma P171 ---
    # Real-base Euler q-exponential split: (-w q^{r+1}; q)_inf = prod_{c=1}^N (-w q^{r+c}; e^{-Nt})_inf
    def build_root_euler_ctx(h, N, t_num_str, t_den=1, prec=200):
        Nt_f = (float(t_num_str) / t_den) * N
        need_prec = max(prec, int(math.pi**2 / (3.0 * Nt_f) / math.log(2)) + 260)
        fctx.prec = need_prec
        t_a = arb(t_num_str) / t_den
        Nt_a = t_a * N
        Q = (-Nt_a).exp()
        kmax = int(math.sqrt(2.0 * (need_prec * 0.72 + math.pi**2 / (6.0 * Nt_f) + 50) / Nt_f)) + 30
        inv_QQ = [arb(1)]
        Qp = arb(1)
        for k in range(1, kmax + 1):
            Qp = Qp * Q
            inv_QQ.append(inv_QQ[-1] / (1 - Qp))
        coeffs = [acb(((-Nt_a * (k * (k - 1) // 2)).exp()) * inv_QQ[k], 0) for k in range(kmax + 1)]
        poly = acb_poly(coeffs)
        zt = build_zeta_table(h, N)
        nqi = acb(1)
        q_c = [zt[c % N] * (-t_a * c).exp() for c in range(2 * N + 2)]
        for c in range(1, N + 1):
            nqi = nqi * poly(q_c[c])
        return poly, nqi, zt, q_c, t_a, need_prec

    def eval_Pr_arb(ctx_e, N, r, k_acb):
        poly, nqi, zt, q_c, t_a, _ = ctx_e
        z_fac = (-t_a * N * k_acb).exp()
        den = acb(1)
        for c in range(1, N + 1):
            den = den * poly(z_fac * q_c[r + c])
        return nqi / den

    # (a)/(b) Integer check + grid bound at e(1/3), e(2/5)
    for (h, N) in [(1, 3), (2, 5)]:
        ctx_e = build_root_euler_ctx(h, N, "0.02", N * N, prec=200)
        _, _, _, _, t_a, pr = ctx_e
        fctx.prec = pr
        poch_d = neg_q_poch_root_arb(h, N, t_a, 3 * N)
        for r in range(N):
            for k_int in (0, 1, 2):
                val = eval_Pr_arb(ctx_e, N, r, acb(k_int, 0))
                want = poch_d[N * k_int + r]
                assert float(abs(val - want) / abs(want)) < 1e-35
        max_ex = -1e9
        for kap in [-0.5, 0.0, 2.0, 10.0]:
            for th_mul in [0.0, 0.3, 0.6, 0.8]:
                Th = th_mul * math.pi
                tau_a = arb(str(Th)) / (t_a * (N * N))
                val = eval_Pr_arb(ctx_e, N, 1, acb(arb(str(kap)), tau_a))
                U_plus = max(0.0, 0.02 * kap)
                ex = float(abs(val).log().mid()) - (float(B_mp(U_plus)) + Th * Th / 4.0) / 0.02
                if ex > max_ex:
                    max_ex = ex
        assert max_ex < 2.0, f"P171(b) excess too large: {max_ex}"

    # (c) (P_r(k)/((-zeta;zeta)_r 2^k) - 1)/t bounded as t falls by 16x
    for (h, N, r, k_re, k_im) in [(1, 3, 1, "-0.5", "0.7"), (2, 5, 3, "1.2", "-0.6")]:
        rs = []
        for t_str in ("0.008", "0.002", "0.0005"):
            ctx_e = build_root_euler_ctx(h, N, t_str, 1, prec=200)
            _, _, _, _, tv, pr = ctx_e
            fctx.prec = pr
            k_pt = acb(k_re, k_im)
            pz = neg_zeta_poch_arb(h, N, r)[r]
            tgt = pz * (acb(2) ** k_pt)
            val = eval_Pr_arb(ctx_e, N, r, k_pt)
            rs.append(float((abs(val / tgt - 1) / tv).mid()))
        assert rs[-1] < 1.15 * rs[0], f"P171(c) grew: {rs}"
    print(f"  [P171] integer identity (<1e-35), (b) grid excess={max_ex:.3f}, (c) O(t) ratios={rs[-1]:.2f} OK")

    # --- Theorem 178 & Observation M53(a) ---
    def M_v_val(a, b, V):
        if -b * V + math.log(2) <= 0:
            return 0.0
        lo, hi = 0.0, max(1.0, (abs(b * V) + math.log(2)) / a + 2.0)
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if -a * mid - b * V + math.log(1.0 + math.exp(-mid)) > 0:
                lo = mid
            else:
                hi = mid
        u = 0.5 * (lo + hi)
        return float(-a * u * u / 2 - b * V * u + float(B_mp(u)))

    def compute_In_odd_arb(a, b, d, n, h, N, N2t_str, prec=320):
        fctx.prec = prec
        N2t = arb(N2t_str)
        t = N2t / (N * N)
        zt = build_zeta_table(h, N)
        V = float(N2t_str) * n / N
        u_peak = max(0.0, (math.log(2) - b * V) / a)
        m_peak = u_peak / (N * float(N2t_str) / (N * N))
        m_max = int(m_peak + math.sqrt(2.0 * (prec * 0.72 + 100) / (a * float(N2t_str) / (N * N)))) + 2 * N + 30
        poch = neg_q_poch_root_arb(h, N, t, m_max)
        s = acb(0)
        for m in range(m_max + 1):
            E1 = (a * m * m + d * m) // 2
            ph = zt[(E1 + b * m * n) % N]
            re_fac = (-t * (E1 + b * m * n)).exp()
            term = ph * poch[m] * re_fac
            if m % 2 == 1:
                s -= term
            else:
                s += term
        return s

    def compute_Ln_odd_arb(a, b, d, n, h, N, N2t_str, prec=200):
        ctx_e = build_root_euler_ctx(h, N, N2t_str, N * N, prec=prec)
        poly, nqi, zt, q_c, t, pr = ctx_e
        fctx.prec = pr
        N2t = arb(N2t_str)
        pi_a = arb.pi()
        Th0 = pi_a / (a + arb("0.5"))
        tau0 = Th0 / N2t
        tau_cut_a = min(tau0, arb(48))
        N_s = max(60, int(float(tau_cut_a.mid()) / 0.05))
        dh = tau_cut_a / N_s
        # Precompute r-dependent phase factors
        r_ph = [zt[((a * r * r + d * r) // 2 + b * r * n) % N] * (-1 if r % 2 else 1) for r in range(N)]

        def integrand(tau_a):
            k = acb(arb("-0.5"), tau_a)
            z_fac = (-t * N * k).exp()
            # Evaluate poly(z_fac * q_c[i]) for i = 1..2N-1 once!
            pvals = [None] + [poly(z_fac * q_c[i]) for i in range(1, 2 * N)]
            tot = acb(0)
            for r in range(N):
                den = acb(1)
                for c in range(1, N + 1):
                    den = den * pvals[r + c]
                Pr = nqi / den
                m = k * N + r
                E1_m = (a * m * m + d * m) * arb("0.5")
                tot += r_ph[r] * (-t * (E1_m + b * m * n)).exp() * Pr
            return tot / (pi_a * tau_a).cosh()

        acc = arb("0.5") * (integrand(-tau_cut_a) + integrand(tau_cut_a))
        for idx in range(-N_s + 1, N_s):
            acc += integrand(dh * idx)
        return acc * dh * arb("0.5")

    m53a_samples = [
        (2, -1, 0, 4, 1, 3, "0.1", complex(-0.035338, -0.578606), complex(-0.021065, -0.563704), 9.6e-7),
        (1, 1, 1, 7, 1, 3, "0.1", complex(0.038252, 0.021026), complex(0.042359, 0.023205), 9.5e-13),
        (2, 1, 0, 3, 2, 5, "0.1", None, None, None),
    ]
    for a, b, d, n, h, N, N2t_s, exp_In, exp_lim, exp_bnd in m53a_samples:
        In_a = compute_In_odd_arb(a, b, d, n, h, N, N2t_s, prec=320)
        Ln_a = compute_Ln_odd_arb(a, b, d, n, h, N, N2t_s, prec=200)
        fctx.prec = 200
        diff = float(abs(In_a - Ln_a).mid())
        v = float(N2t_s) * n / (N * N)
        zeta = cmath.exp(2j * math.pi * h / N)
        poch = neg_zeta_poch_c(zeta, N - 1)
        An = sum(
            ((-1) ** r) * (zeta ** (((a * r * r + d * r) // 2 + b * r * n) % N)) * math.exp(-b * v * r) * poch[r]
            for r in range(N)
        )
        lim = An / (1.0 + 2.0 * math.exp(-b * N * v))
        Mv = M_v_val(a, b, N * v)
        bnd = math.exp((Mv - math.pi**2 / (2 * a + 1)) / float(N2t_s)) / (float(N2t_s) / (N * N))
        if exp_In is not None:
            assert abs(acb_to_complex(In_a) - exp_In) < 2e-6
            assert abs(lim - exp_lim) < 2e-6
        assert diff < bnd, f"Thm 178 bound failed: {diff} vs {bnd}"
        print(f"  [Thm 178 / M53(a)] e({h}/{N}) ({a},{b},{d}) n={n}: |I_n-L_n|={diff:.2e} < bnd={bnd:.2e}")

    # Check I_5 - limit at N^2 t = 0.02, 0.005 for (2,-1,0) at e(1/3)
    for N2t_s, exp_d in [("0.02", 7.2e-4), ("0.005", 1.8e-4)]:
        In_a = compute_In_odd_arb(2, -1, 0, 5, 1, 3, N2t_s, prec=380)
        v = float(N2t_s) * 5 / 9.0
        zeta = cmath.exp(2j * math.pi / 3)
        poch = neg_zeta_poch_c(zeta, 2)
        An = sum(((-1) ** r) * (zeta ** (((2 * r * r) // 2 - r * 5) % 3)) * math.exp(v * r) * poch[r] for r in range(3))
        lim = An / (1 + 2 * math.exp(3 * v))
        got_d = abs(acb_to_complex(In_a) - lim)
        assert abs(got_d - exp_d) < 3e-5, f"I_5 err mismatch: {got_d} vs {exp_d}"

    # --- Fast cached I_n(a,b,d; n, h, N, N2t) using C-level arb_poly! ---
    def precompute_In_odd(abd_list, h, N, N2t_list, max_V_for_ab):
        cache = {}
        for N2t_s in N2t_list:
            N2t_f = float(N2t_s)
            t_f = N2t_f / (N * N)
            for (a, b, d) in abd_list:
                V_hi = max_V_for_ab[(a, b)]
                n_hi = max(55 * N, int(V_hi / (N * t_f)) + 2 * N + 20)
                Mv = M_v_val(a, b, V_hi)
                prec_bits = max(256, int(Mv / N2t_f / math.log(2)) + 150)
                fctx.prec = prec_bits
                N2t_a = arb(N2t_s)
                t_a = N2t_a / (N * N)
                u_pk = max(0.0, (math.log(2) - min(0, b) * V_hi) / a)
                m_hi = int((u_pk + math.sqrt(2.0 * (70.0 + Mv / N2t_f) * N2t_f / a)) / (N * t_f)) + 2 * N + 30
                k_hi = m_hi // N
                poch = neg_q_poch_root_arb(h, N, t_a, (k_hi + 1) * N)
                zt = build_zeta_table(h, N)
                re_polys = []
                im_polys = []
                for r in range(N):
                    rp = []
                    ip = []
                    for k in range(k_hi + 1):
                        m = N * k + r
                        E1 = (a * m * m + d * m) // 2
                        sgn = -1 if m % 2 else 1
                        val = poch[m] * ((-t_a * E1).exp() * sgn)
                        rp.append(val.real)
                        ip.append(val.imag)
                    re_polys.append(arb_poly(rp))
                    im_polys.append(arb_poly(ip))
                arr = []
                for n in range(n_hi + 1):
                    rho = (-t_a * (b * n)).exp()
                    rhoN = (-t_a * (b * n * N)).exp()
                    rho_p = arb(1)
                    tot = acb(0)
                    for r in range(N):
                        ar = re_polys[r](rhoN)
                        ai = im_polys[r](rhoN)
                        ph = zt[((a * r * r + d * r) // 2 + b * r * n) % N]
                        tot += acb(ar, ai) * ph * rho_p
                        rho_p = rho_p * rho
                    arr.append(acb_to_complex(tot))
                cache[(a, b, d, h, N, N2t_s)] = arr
        return cache

    # --- Theorem 179 & M53(b): 194 funcs at e(1/3), e(1/5); 36 at e(2/5), e(1/7) ---
    N2t_3 = ["0.02", "0.01", "0.005"]
    abd_all = sorted(set((c["a"], c["b"], c["d"]) for c in fam_179 + fam_180))
    max_V_both = {}
    for c_rec in fam_180:
        ab = (c_rec["a"], c_rec["b"])
        v_need = {1: 1.55, 2: 1.15, 3: 0.95}[c_rec["c"]]
        max_V_both[ab] = max(max_V_both.get(ab, 0.0), v_need)
    for c_rec in fam_179:
        ab = (c_rec["a"], c_rec["b"])
        max_V_both[ab] = max(max_V_both.get(ab, 0.0), 0.55)

    # e(1/3): all 194 for Thm 179 AND all 194 for Thm 180!
    cache_3 = precompute_In_odd(abd_all, 1, 3, N2t_3, max_V_both)

    def eval_f_179(c_rec, h, N, N2t_s, In_arr):
        cc, e = c_rec["c"], c_rec["e"]
        t_f = float(N2t_s) / (N * N)
        zeta = cmath.exp(2j * math.pi * h / N)
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        poch = 1.0 + 0.0j
        tot = 0.0j
        n_lim = min(len(In_arr), 45 * N)
        for n in range(n_lim):
            if n > 0:
                poch *= 1.0 + zt[n % N] * math.exp(-t_f * n)
            E2 = (cc * n * n + e * n) // 2
            gam = zt[E2 % N] * math.exp(-t_f * E2) / poch
            tot += gam * In_arr[n]
        return tot

    max_err_179_3 = 0.0
    d900_ext_3 = None
    for c_rec in fam_179:
        a, b, d = c_rec["a"], c_rec["b"], c_rec["d"]
        vals = [eval_f_179(c_rec, 1, 3, s, cache_3[(a, b, d, 1, 3, s)]) for s in N2t_3]
        ext = richardson2(*vals)
        fo = acb_to_complex(f_deg_odd(c_rec, 1, 3, prec=160))
        err = abs(ext - fo) / max(1.0, abs(fo))
        max_err_179_3 = max(max_err_179_3, err)
        if c_rec["id"] == 900:
            d900_ext_3 = (fo, ext)
            assert abs(fo - complex(3.0, 1.0 / math.sqrt(3))) < 1e-12
    assert max_err_179_3 < 1.5e-3, f"Thm 179 e(1/3) err {max_err_179_3}"

    # e(1/5): all 194 of fam_179 (only need V up to 0.55 -> fast!)
    max_V_179 = {(c["a"], c["b"]): 0.55 for c in fam_179}
    cache_5 = precompute_In_odd(abd_all, 1, 5, N2t_3, max_V_179)
    max_err_179_5 = 0.0
    for c_rec in fam_179:
        a, b, d = c_rec["a"], c_rec["b"], c_rec["d"]
        vals = [eval_f_179(c_rec, 1, 5, s, cache_5[(a, b, d, 1, 5, s)]) for s in N2t_3]
        ext = richardson2(*vals)
        fo = acb_to_complex(f_deg_odd(c_rec, 1, 5, prec=160))
        max_err_179_5 = max(max_err_179_5, abs(ext - fo) / max(1.0, abs(fo)))
    assert max_err_179_5 < 1.9e-3, f"Thm 179 e(1/5) err {max_err_179_5}"

    # 36 functions at e(2/5) and e(1/7)
    cls_36 = {(2, -1, 1), (1, 1, 2), (3, 2, 3), (1, -1, 3)}
    fam_36 = [c for c in fam_179 if (c["a"], c["b"], c["c"]) in cls_36]
    assert len(fam_36) == 36
    abd_36 = sorted(set((c["a"], c["b"], c["d"]) for c in fam_36))
    errs_36 = {}
    for (h, N, lim_err) in [(2, 5, 1.4e-3), (1, 7, 2.3e-3)]:
        cc_sub = precompute_In_odd(abd_36, h, N, N2t_3, max_V_179)
        me = 0.0
        for c_rec in fam_36:
            a, b, d = c_rec["a"], c_rec["b"], c_rec["d"]
            vals = [eval_f_179(c_rec, h, N, s, cc_sub[(a, b, d, h, N, s)]) for s in N2t_3]
            ext = richardson2(*vals)
            fo = acb_to_complex(f_deg_odd(c_rec, h, N, prec=160))
            me = max(me, abs(ext - fo) / max(1.0, abs(fo)))
        assert me < lim_err, f"Thm 179 e({h}/{N}) err {me}"
        errs_36[(h, N)] = me
    print(f"  [Thm 179 / M53(b)] max rel ext errs: e(1/3)={max_err_179_3:.2e} (194), e(1/5)={max_err_179_5:.2e} (194), e(2/5)={errs_36[(2,5)]:.2e} (36), e(1/7)={errs_36[(1,7)]:.2e} (36)")

    # --- Theorem 180 & M53(c) ---
    y_vals = {cc: float(y_c_real(cc, 40)) for cc in (1, 2, 3)}

    def omega_minus_c(c_rec, h, N):
        a, b, cc, d, e = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"]
        yc = y_vals[cc]
        x = yc ** (1.0 / N)
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        poch_z = neg_zeta_poch_c(zt[1 % N], N - 1)
        poch_zx = [1.0 + 0.0j]
        for s in range(1, N):
            poch_zx.append(poch_zx[-1] * (1.0 + zt[s % N] * x))
        outer = 0.0j
        for s in range(N):
            E2 = (cc * s * s + e * s) // 2
            inner = 0.0j
            for r in range(N):
                E1 = (a * r * r + d * r) // 2
                inner += ((-1) ** r) * zt[(E1 + b * r * s) % N] * (x ** (b * r)) * poch_z[r]
            outer += zt[E2 % N] * (x ** (cc * s)) * poch_zx[s] * inner
        return outer / (1.0 + 2.0 * (yc ** b))

    def eval_ratio_180(c_rec, h, N, N2t_s, In_arr):
        cc, e = c_rec["c"], c_rec["e"]
        t_f = float(N2t_s) / (N * N)
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        # Scale by log modulus to avoid overflow
        n_lim = len(In_arr)
        log_b = [0.0j] * n_lim
        lp = 0.0j
        max_re = -1e300
        for n in range(n_lim):
            if n > 0:
                lp += cmath.log(1.0 + zt[n % N] * math.exp(-t_f * n))
            E2 = (cc * n * n + e * n) // 2
            # phase = zt[E2 % N], real log = -t_f * E2 + lp
            val = -t_f * E2 + lp
            log_b[n] = val
            if val.real > max_re:
                max_re = val.real
        f_sc = 0.0j
        Eb_sc = 0.0j
        for n in range(n_lim):
            if log_b[n].real < max_re - 45.0:
                continue
            E2 = (cc * n * n + e * n) // 2
            bn = zt[E2 % N] * cmath.exp(log_b[n] - max_re)
            f_sc += bn * In_arr[n]
            if n % N == 0:
                Eb_sc += bn
        log_Eb = max_re + math.log(abs(Eb_sc))
        return f_sc / Eb_sc, float(N2t_s) * log_Eb

    max_err_180_3 = 0.0
    d69_logs = None
    for c_rec in fam_180:
        a, b, d = c_rec["a"], c_rec["b"], c_rec["d"]
        rats = []
        logs = []
        for s in N2t_3:
            r_v, lg = eval_ratio_180(c_rec, 1, 3, s, cache_3[(a, b, d, 1, 3, s)])
            rats.append(r_v)
            logs.append(lg)
        ext = richardson2(*rats)
        om = omega_minus_c(c_rec, 1, 3)
        max_err_180_3 = max(max_err_180_3, abs(ext - om) / abs(om))
        if c_rec["id"] == 69:
            d69_logs = logs
    assert max_err_180_3 < 1.6e-3, f"Thm 180 e(1/3) err {max_err_180_3}"
    assert all(abs(g - w) < 2e-4 for g, w in zip(d69_logs, [0.1451, 0.1245, 0.1125]))

    # 35 functions at e(2/5)
    cls_35 = {(2, -1, 2), (1, 1, 3), (3, 2, 2), (2, 1, 1)}
    fam_35 = [c for c in fam_180 if (c["a"], c["b"], c["c"]) in cls_35]
    assert len(fam_35) == 35
    abd_35 = sorted(set((c["a"], c["b"], c["d"]) for c in fam_35))
    cache_25 = precompute_In_odd(abd_35, 2, 5, N2t_3, max_V_both)
    max_err_180_25 = 0.0
    d702_logs = None
    for c_rec in fam_35:
        a, b, d = c_rec["a"], c_rec["b"], c_rec["d"]
        rats = []
        logs = []
        for s in N2t_3:
            r_v, lg = eval_ratio_180(c_rec, 2, 5, s, cache_25[(a, b, d, 2, 5, s)])
            rats.append(r_v)
            logs.append(lg)
        ext = richardson2(*rats)
        om = omega_minus_c(c_rec, 2, 5)
        max_err_180_25 = max(max_err_180_25, abs(ext - om) / abs(om))
        if c_rec["id"] == 702:
            d702_logs = logs
    assert max_err_180_25 < 1.1e-3, f"Thm 180 e(2/5) err {max_err_180_25}"
    assert all(abs(g - w) < 2e-4 for g, w in zip(d702_logs, [0.1142, 0.0951, 0.0838]))

    # EXTENSION: Omega^-(zeta) != 0 across all 194 functions for ALL primitive odd N <= 21 (extending N <= 15!)
    min_om_15 = (1e9, None)
    min_om_21 = (1e9, None)
    cnt_21 = 0
    for N in range(1, 22, 2):
        for h in range(1, N + 1):
            if math.gcd(h, N) != 1:
                continue
            for c_rec in fam_180:
                val = abs(omega_minus_c(c_rec, h, N))
                cnt_21 += 1
                if N <= 15 and val < min_om_15[0]:
                    min_om_15 = (val, (c_rec["id"], h, N))
                if val < min_om_21[0]:
                    min_om_21 = (val, (c_rec["id"], h, N))
    assert abs(min_om_15[0] - 0.1448) < 1e-3 and min_om_15[1][0] == 4219
    assert min_om_21[0] > 0.01, f"Near-zero Omega^- at N<=21: {min_om_21}"
    print(f"  [Thm 180 / M53(c)] e(1/3) max err={max_err_180_3:.2e} (194), e(2/5) max err={max_err_180_25:.2e} (35)")
    print(f"  [M53(c) EXT] Omega^- != 0 for all 194 funcs & odd N<=21 ({cnt_21} vals): min(N<=15)={min_om_15[0]:.4f} (d{min_om_15[1][0]}), min(N<=21)={min_om_21[0]:.4f} (d{min_om_21[1][0]} at e({min_om_21[1][1]}/{min_om_21[1][2]}))")
    print(f"  Section 2 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 3: v178 (5 results: P172, Thm 181, Thm 182, Cor 43, M54)
# ---------------------------------------------------------------------------

def compute_Ig_alt_arb(alpha, delta, sigma, b, g, h, N, N2t_str, prec=320):
    """I_g = sum_{h_idx>=0} sigma^h q^{(alpha h^2 + delta h)/2 + b g h} / (-q)_h at q = e(h/N) e^{-t}."""
    fctx.prec = prec
    N2t = arb(N2t_str)
    t = N2t / (N * N)
    # Peak of -alpha U^2/2 - b V U + A(U) where A(U) <= pi^2/6
    V = float(N2t_str) * g / N
    u_pk = max(0.0, (-b * V + 1.5) / alpha)
    h_max = int((u_pk + math.sqrt(2.0 * (80.0 + 3.0 / float(N2t_str)) * float(N2t_str) / alpha)) / (N * float(N2t_str) / (N * N))) + 2 * N + 40
    # Bound h_max sensibly: at U = 5, -alpha U^2/2 <= -12.5, e^{-12.5/0.01} << 10^{-500}
    h_cap = int(max(4.5, abs(b * V) / alpha + 3.5) / (float(N2t_str) / N)) + 2 * N + 30
    h_max = min(h_max, h_cap)
    poch = neg_q_poch_root_arb(h, N, t, h_max)
    zt = build_zeta_table(h, N)
    s = acb(0)
    for m in range(h_max + 1):
        E1 = (alpha * m * m + delta * m) // 2 + b * g * m
        term = zt[E1 % N] * ((-t * E1).exp()) / poch[m]
        if sigma == -1 and m % 2 == 1:
            s -= term
        else:
            s += term
    return s


def c_j_term_arb(alpha, delta, sigma, b, g, j, h, N, N2t_str, prec=320):
    """c_j(g) = 2 sigma^j q^{((alpha-1)j^2 - (delta-1)j)/2 - b j g} (-q)_{j-1}."""
    fctx.prec = prec
    t = arb(N2t_str) / (N * N)
    poch = neg_q_poch_root_arb(h, N, t, j - 1)
    zt = build_zeta_table(h, N)
    E = ((alpha - 1) * j * j - (delta - 1) * j) // 2 - b * j * g
    sgn = 2 * (sigma ** j)
    return zt[E % N] * ((-t * E).exp() * sgn) * poch[j - 1]


def run_sec_3():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 3 (v178): Lemma P172, Theorems 181–182, Cor 43, Obs M54")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()

    # Identify the 15 classes / 144 functions: two 1/(-q), one quad coeff odd, other == 2
    fam_182 = [
        c for c in st
        if c["f1"] == "1/(-q)" and c["f2"] == "1/(-q)"
        and ((c["a"] % 2 == 1 and c["c"] == 2) or (c["c"] % 2 == 1 and c["a"] == 2))
    ]
    cls_182 = sorted(set((c["a"], c["b"], c["c"], c["s1"], c["s2"]) for c in fam_182))
    assert len(cls_182) == 15 and len(fam_182) == 144
    even_cells_182 = []
    for c_rec in fam_182:
        assert cls_of.get(c_rec["id"]) == "R type"
        for _, rec in cells[c_rec["id"]]:
            if rec["m"] % 2 == 0:
                even_cells_182.append(rec["kappa"])
    assert len(even_cells_182) == 186
    assert max(abs(k - 1 / 60) for k in even_cells_182) < 1e-4
    print(f"  [Cor 43] 15 classes, 144 R-type functions, 186 even-order census cells all 1/60 (max err {max(abs(k-1/60) for k in even_cells_182):.2e})")

    # --- Lemma P172 ---
    # (a) Exact power-series recurrence Phi^-(eps) + Phi^-(eps+2) = 2 - q^{1+eps/2} Phi^-(eps+4) to q^150
    fctx.cap = 160
    q_s = fmpz_series([0, 1])
    poch_s = [fmpz_series([1])]
    qp = fmpz_series([1])
    for g in range(1, 20):
        qp = qp * q_s
        poch_s.append(poch_s[-1] * (1 + qp))

    def phi_minus_ser(eps):
        s = fmpz_series([0])
        for g in range(18):
            exp_g = g * g + (eps * g) // 2
            if exp_g < 0:
                continue
            if exp_g >= 155:
                break
            term = (q_s ** exp_g) / poch_s[g]
            if g % 2 == 1:
                s -= term
            else:
                s += term
        return s

    for eps in (0, 2, 4, 6):
        lhs = phi_minus_ser(eps) + phi_minus_ser(eps + 2)
        rhs = fmpz_series([2]) - (q_s ** (1 + eps // 2)) * phi_minus_ser(eps + 4)
        assert_ser_eq(lhs, rhs, 150, f"P172(a) recurrence eps={eps}")

    # (a) Numerical limit Phi^-(eps)/E -> phi^{1/2} lambda_{eps+N} at -1, i, e(1/6) for eps=-4..4
    for (h, N) in [(1, 2), (1, 4), (1, 6)]:
        lam, lam_m = lambda_table_even(h, N, -4, 4, dps=40)
        fctx.prec = 480
        rats_by_eps = {eps: [] for eps in range(-4, 5, 2)}
        for N2t_s in ["0.04", "0.02", "0.01"]:
            t_a = arb(N2t_s) / (N * N)
            gmax = int(2.8 / (float(N2t_s) / N)) + 2 * N + 20
            poch = neg_q_poch_root_arb(h, N, t_a, gmax)
            zt = build_zeta_table(h, N)
            E_val = acb(0)
            for b_idx in range(0, gmax // N + 1):
                g = N * b_idx
                E_val += zt[(g * g) % N] * ((-t_a * (g * g)).exp()) / poch[g]
            for eps in range(-4, 5, 2):
                pm = acb(0)
                for g in range(gmax + 1):
                    E_g = g * g + (eps * g) // 2
                    term = zt[E_g % N] * ((-t_a * E_g).exp()) / poch[g]
                    if g % 2 == 1:
                        pm -= term
                    else:
                        pm += term
                rats_by_eps[eps].append(acb_to_complex(pm / E_val))
        for eps in range(-4, 5, 2):
            ext = richardson2(*rats_by_eps[eps])
            tgt = complex(lam_m[eps])
            assert abs(ext - tgt) / abs(tgt) < 3e-4, f"P172(a) N={N} eps={eps}: {ext} vs {tgt}"

    # (b) & (d) D_r(k) = (-e^{-Ntk} q^{r+1}; q)_inf / (-q; q)_inf via real-base Q=e^{-Nt} Euler q-exp!
    def build_even_euler_ctx(h, N, t_num_str, t_den=1, prec=200):
        Nt_f = (float(t_num_str) / t_den) * N
        need_prec = max(prec, int(math.pi**2 / (3.0 * Nt_f) / math.log(2)) + 260)
        fctx.prec = need_prec
        t_a = arb(t_num_str) / t_den
        Nt_a = t_a * N
        Q = (-Nt_a).exp()
        kmax = int(math.sqrt(2.0 * (need_prec * 0.72 + math.pi**2 / (6.0 * Nt_f) + 50) / Nt_f)) + 30
        inv_QQ = [arb(1)]
        Qp = arb(1)
        for k in range(1, kmax + 1):
            Qp = Qp * Q
            inv_QQ.append(inv_QQ[-1] / (1 - Qp))
        coeffs = [acb(((-Nt_a * (k * (k - 1) // 2)).exp()) * inv_QQ[k], 0) for k in range(kmax + 1)]
        poly = acb_poly(coeffs)
        zt = build_zeta_table(h, N)
        q_c = [zt[c % N] * (-t_a * c).exp() for c in range(2 * N + 2)]
        nqi = acb(1)
        for c in range(1, N + 1):
            nqi = nqi * poly(q_c[c])
        return poly, nqi, zt, q_c, t_a, need_prec

    def eval_Dr_arb(ctx_e, N, r, k_acb):
        poly, nqi, zt, q_c, t_a, _ = ctx_e
        z_fac = (-t_a * N * k_acb).exp()
        num = acb(1)
        for c in range(1, N + 1):
            num = num * poly(z_fac * q_c[r + c])
        return num / nqi

    for (h, N) in [(1, 2), (1, 4)]:
        ctx_e = build_even_euler_ctx(h, N, "0.04", N * N, prec=200)
        _, _, zt, _, t_a, pr = ctx_e
        fctx.prec = pr
        poch_d = neg_q_poch_root_arb(h, N, t_a, 3 * N)
        for r in range(N):
            for k_int in range(-2, 3):
                m = N * k_int + r
                val = eval_Dr_arb(ctx_e, N, r, acb(k_int, 0))
                if m >= 0:
                    want = acb(1) / poch_d[m]
                else:
                    j = -m
                    E_j = -j * (j - 1) // 2
                    want = zt[E_j % N] * ((-t_a * E_j).exp() * 2) * poch_d[j - 1]
                assert float(abs(val - want) / abs(want)) < 1e-35
    max_ex_d = -1e9
    for (h, N) in [(1, 2), (1, 4)]:
        ctx_e = build_even_euler_ctx(h, N, "0.02", N * N, prec=200)
        _, _, _, _, t_a, pr = ctx_e
        fctx.prec = pr
        t_f = 0.02 / (N * N)
        for J in (1, 2, 3):
            for th_mul in [0.0, 0.25, 0.5, 0.9]:
                Th = th_mul * math.pi
                tau_a = arb(str(Th)) / arb("0.02")
                val = eval_Dr_arb(ctx_e, N, 0, acb(arb(str(-J - 0.5)), tau_a))
                tau_f = Th / 0.02
                bnd_log = (J - 1) * math.log(t_f) + J * math.log(1 + abs(tau_f)) + (math.pi * Th / 2 - Th * Th / 4) / 0.02
                ex = float(abs(val).log().mid()) - bnd_log
                if ex > max_ex_d:
                    max_ex_d = ex
    assert max_ex_d < 10.0, f"P172(d) excess {max_ex_d}"
    print(f"  [P172] (a) recurrence to q^150 & limits at -1,i,e(1/6), (b) exact (<1e-35), (d) line max log excess={max_ex_d:.2f} OK")

    # --- Theorem 181 & Observation M54(a) ---
    m54a_samples = [
        (1, 2, 1, 1, 1, 1, 3, [(4.5e-2, 2.8e-3, 2.9e-4), (2.1e-2, 6.5e-4, 3.3e-5), (1.0e-2, 1.6e-4, 3.9e-6)]),
        (1, 2, 3, 1, -1, -1, 2, [(3.6e-2, 1.5e-3, 2.2e-4), (1.9e-2, 5.3e-4, 2.3e-5), (9.8e-3, 1.4e-4, 3.3e-6)]),
        (1, 4, 1, 3, -1, -1, 5, [(3.8e-2, 2.2e-3, 2.0e-4), (2.0e-2, 5.7e-4, 2.8e-5), (9.9e-3, 1.5e-4, 3.6e-6)]),
        (1, 4, 3, -1, 1, 2, 1, [(3.9e-2, 1.8e-3, 8.1e-5), (2.0e-2, 5.5e-4, 2.4e-5), (9.9e-3, 1.4e-4, 3.4e-6)]),
    ]
    for h, N, alpha, delta, sigma, b, g, exp_rows in m54a_samples:
        for N2t_s, exp_t in zip(["0.04", "0.02", "0.01"], exp_rows):
            Ig = compute_Ig_alt_arb(alpha, delta, sigma, b, g, h, N, N2t_s, prec=360)
            c_sum = acb(0)
            for J in (1, 2, 3):
                for j in range((J - 1) * N + 1, J * N + 1):
                    c_sum += c_j_term_arb(alpha, delta, sigma, b, g, j, h, N, N2t_s, prec=360)
                rem = abs(acb_to_complex(Ig + c_sum))
                assert abs(rem - exp_t[J - 1]) / exp_t[J - 1] < 0.08, f"M54(a) mismatch: {rem} vs {exp_t[J-1]}"
    print("  [Thm 181 / M54(a)] all 4 samples x 3 N^2t x 3 J match table digits and O(t^J) scaling")

    # --- Theorem 182 & M54(b), (c) ---
    def Cf_even(c_rec, h, N, lam, lam_m):
        M = N // 2
        if c_rec["a"] % 2 == 1:
            alpha, delta, sigma, eps, sp_, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["e"], c_rec["s2"], c_rec["b"]
        else:
            alpha, delta, sigma, eps, sp_, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["d"], c_rec["s1"], c_rec["b"]
        zeta = mp.exp(2j * mp.pi * h / N)
        poch = [mp.mpc(1)]
        for j in range(1, M):
            poch.append(poch[-1] * (1 + zeta**j))
        lmap = lam if sp_ == 1 else lam_m
        s = mp.mpc(0)
        for j in range(1, M + 1):
            E = ((alpha - 1) * j * j - (delta - 1) * j) // 2
            s += (sigma ** j) * (zeta ** (E % N)) * poch[j - 1] * lmap[eps - 2 * b * j]
        return -2 * s

    lam_m1, lamm_m1 = lambda_table_even(1, 2, -20, 20, dps=40)
    lam0_m1 = lam_m1[0]
    phi_f = float(phi_gold(40))

    t_m1_list = ["0.01", "0.005", "0.0025"]
    adsb_set = set()
    for c_rec in fam_182:
        if c_rec["a"] % 2 == 1:
            adsb_set.add((c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["b"]))
        else:
            adsb_set.add((c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["b"]))

    Ig_m1_cache = {}
    f0_m1 = {}
    poch_m1 = {}
    fctx.prec = 380
    for t_s in t_m1_list:
        t_f = float(t_s)
        t_a = arb(t_s)
        q_a = -((-t_a).exp())
        g_max = int(2.6 / t_f) + 30
        h_max = int(3.2 / t_f) + 30
        p_arr = neg_q_poch_arb(q_a, max(g_max, h_max))
        poch_m1[t_s] = p_arr
        f0v = arb(0)
        for g in range(g_max + 1):
            f0v += ((-t_a * (g * g)).exp() * (-1 if g % 2 else 1)) / p_arr[g]
        f0_m1[t_s] = f0v
        for (alpha, delta, sigma, b) in adsb_set:
            even_c = []
            odd_c = []
            for h_i in range(h_max + 1):
                E1 = (alpha * h_i * h_i + delta * h_i) // 2
                sgn = (sigma ** h_i) * (-1 if E1 % 2 else 1)
                val = ((-t_a * E1).exp() * sgn) / p_arr[h_i]
                if h_i % 2 == 0:
                    even_c.append(val)
                else:
                    odd_c.append(val)
            pe = arb_poly(even_c)
            po = arb_poly(odd_c)
            arr = []
            for g in range(g_max + 1):
                r = (-t_a * (b * g)).exp()
                r2 = r * r
                sgn_odd = -1 if (b * g) % 2 else 1
                arr.append(pe(r2) + po(r2) * r * sgn_odd)
            Ig_m1_cache[(alpha, delta, sigma, b, t_s)] = arr

    max_rel_182 = 0.0
    cls_errs_182 = defaultdict(float)
    for c_rec in fam_182:
        if c_rec["a"] % 2 == 1:
            alpha, delta, sigma, eps, sp_, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["e"], c_rec["s2"], c_rec["b"]
        else:
            alpha, delta, sigma, eps, sp_, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["d"], c_rec["s1"], c_rec["b"]
        rats = []
        for t_s in t_m1_list:
            t_a = arb(t_s)
            p_arr = poch_m1[t_s]
            Ig_arr = Ig_m1_cache[(alpha, delta, sigma, b, t_s)]
            fv = arb(0)
            for g in range(len(Ig_arr)):
                Eg = g * g + (eps * g) // 2
                sgn = (sp_ ** g) * (-1 if Eg % 2 else 1)
                Tg = ((-t_a * Eg).exp() * sgn) / p_arr[g]
                fv += Tg * Ig_arr[g]
            rats.append(arb_to_float(fv / f0_m1[t_s]))
        ext = richardson2(*rats)
        tgt = float(mp.re(Cf_even(c_rec, 1, 2, lam_m1, lamm_m1) / lam0_m1))
        rel = abs(ext - tgt) / abs(tgt)
        max_rel_182 = max(max_rel_182, rel)
        cls_key = (c_rec["a"], c_rec["b"], c_rec["c"], c_rec["s1"], c_rec["s2"])
        cls_errs_182[cls_key] = max(cls_errs_182[cls_key], rel)
        exp_pow = math.log(abs(tgt) / 2.0) / math.log(phi_f)
        if sp_ == 1:
            assert abs(exp_pow - round(exp_pow)) < 1e-12
        else:
            assert abs((exp_pow - 0.5) - round(exp_pow - 0.5)) < 1e-12
    assert max_rel_182 < 4.5e-4, f"Thm 182 max rel err {max_rel_182}"

    # 6 functions at zeta = i
    lam_i, lamm_i = lambda_table_even(1, 4, -20, 20, dps=40)
    max_rel_i = 0.0
    for fid in (259, 53, 2973, 3511, 1660, 1054):
        c_rec = by_id[fid]
        if c_rec["a"] % 2 == 1:
            alpha, delta, sigma, eps, sp_, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["e"], c_rec["s2"], c_rec["b"]
        else:
            alpha, delta, sigma, eps, sp_, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["d"], c_rec["s1"], c_rec["b"]
        rats = []
        for N2t_s in ["0.04", "0.02", "0.01"]:
            fctx.prec = 520 if (alpha == 1 and b < 0) else 420
            t_a = arb(N2t_s) / 16
            g_max = int(2.4 / (float(N2t_s) / 4)) + 30
            h_max = int((5.2 if (alpha == 1 and b < 0) else 3.0) / (float(N2t_s) / 4)) + 30
            poch = neg_q_poch_root_arb(1, 4, t_a, max(g_max, h_max))
            zt = build_zeta_table(1, 4)
            re_p = [[] for _ in range(4)]
            im_p = [[] for _ in range(4)]
            for hi in range(h_max + 1):
                E1 = (alpha * hi * hi + delta * hi) // 2
                val = (zt[E1 % 4] / poch[hi]) * ((-t_a * E1).exp() * (sigma ** hi))
                re_p[hi % 4].append(val.real)
                im_p[hi % 4].append(val.imag)
            r_polys = [arb_poly(p) for p in re_p]
            i_polys = [arb_poly(p) for p in im_p]
            E_val = acb(0)
            f_val = acb(0)
            for g in range(g_max + 1):
                if g % 4 == 0:
                    E_val += zt[(g * g) % 4] * ((-t_a * (g * g)).exp()) / poch[g]
                rho = (-t_a * (b * g)).exp()
                rho4 = (-t_a * (4 * b * g)).exp()
                Ig = acb(0)
                rp = arb(1)
                for r in range(4):
                    Ig += acb(r_polys[r](rho4), i_polys[r](rho4)) * zt[(b * g * r) % 4] * rp
                    rp = rp * rho
                Eg = g * g + (eps * g) // 2
                Tg = (zt[Eg % 4] / poch[g]) * ((-t_a * Eg).exp() * (sp_ ** g))
                f_val += Tg * Ig
            rats.append(acb_to_complex(f_val / E_val))
        ext = richardson2(*rats)
        tgt = complex(Cf_even(c_rec, 1, 4, lam_i, lamm_i))
        max_rel_i = max(max_rel_i, abs(ext - tgt) / abs(tgt))
    assert max_rel_i < 1.7e-4, f"Thm 182 at i err {max_rel_i}"

    # EXTENSION M54(c): C_f(zeta) != 0 for all 144 funcs across all primitive even N <= 28 (extending N <= 20!)
    min_cf_20 = (1e9, None)
    min_cf_28 = (1e9, None)
    cnt_cf = 0
    for N in range(2, 29, 2):
        for h in range(1, N + 1):
            if math.gcd(h, N) != 1:
                continue
            lam, lam_m = lambda_table_even(h, N, -2 * N - 10, 2 * N + 12, dps=30)
            for c_rec in fam_182:
                val = float(abs(Cf_even(c_rec, h, N, lam, lam_m)))
                cnt_cf += 1
                if N <= 20 and val < min_cf_20[0]:
                    min_cf_20 = (val, (c_rec["id"], h, N))
                if val < min_cf_28[0]:
                    min_cf_28 = (val, (c_rec["id"], h, N))
    assert abs(min_cf_20[0] - 1.8366) < 2e-3 and min_cf_20[1] == (966, 1, 2)
    assert min_cf_28[0] > 0.5, f"Near-zero C_f at N<=28: {min_cf_28}"
    print(f"  [Thm 182 / M54(b)] all 144 at -1: max rel err={max_rel_182:.2e}; 6 at i: max rel err={max_rel_i:.2e}")
    print(f"  [M54(c) EXT] C_f != 0 for all 144 funcs & even N<=28 ({cnt_cf} vals): min(N<=20)={min_cf_20[0]:.4f} (d966 at -1), min(N<=28)={min_cf_28[0]:.4f} (d{min_cf_28[1][0]} at e({min_cf_28[1][1]}/{min_cf_28[1][2]}))")
    print(f"  Section 3 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 4: v179 (6 results: P173, Thm 183, Thm 184, Cor 44, Cor 45, M55)
# ---------------------------------------------------------------------------

def certified_R_grid(theta_val, L=4.0, h=0.004):
    """Certified upper bounds for R(U; theta) = pi^2/6 - Re Li_2(e^{-U - i theta}) on U = k*h, k=0..L/h.
    Uses flint.acb.polylog at 100-bit ball arithmetic and returns numpy upper bounds (mid + rad + 1e-12).
    """
    fctx.prec = 100
    n_pts = int(round(L / h)) + 1
    pi2_6 = arb.pi() ** 2 / 6
    th_a = arb(theta_val) if isinstance(theta_val, (int, float, str)) else theta_val
    e_mth = acb((-th_a).cos(), (-th_a).sin())
    up = np.empty(n_pts, dtype=np.float64)
    mid = np.empty(n_pts, dtype=np.float64)
    for k in range(n_pts):
        u = arb(k) * arb(str(h))
        z = e_mth * (-u).exp()
        if k == 0 and float(th_a.mid()) == 0.0:
            val = arb(0)
        else:
            val = pi2_6 - acb(2).polylog(z).real  # Wait: check acb.polylog arg order!
        # Let's check arg order below — actually use mpmath with 30 dps? Wait: let's test flint polylog!
        up[k] = float(val.mid()) + float(val.rad()) + 1e-12
        mid[k] = float(val.mid())
    return up, mid


def certified_R_grid_arb(theta_mode, L=4.0, h_str="0.004"):
    """Certified upper bounds for R(U; theta) on U = k*h using flint.acb(z).polylog(2) or mpmath fallback."""
    fctx.prec = 110
    h = float(h_str)
    n_pts = int(round(L / h)) + 1
    pi_a = arb.pi()
    pi2_6 = pi_a * pi_a / 6
    if theta_mode == "0":
        th_a = arb(0)
    elif theta_mode == "pi/5":
        th_a = pi_a / 5
    elif theta_mode == "pi":
        th_a = pi_a
    else:
        raise ValueError(theta_mode)
    e_mth = acb((-th_a).cos(), (-th_a).sin())
    h_a = arb(h_str)
    # Check flint acb.polylog signature once: acb.polylog(s, z) -> acb(2).polylog(z) or acb(z).polylog(2)?
    # Verify: Li_2(1/2) = pi^2/12 - (log 2)^2/2 = 0.582240526...
    test_v = float(acb("0.5").polylog(2).real.mid()) if hasattr(acb("0.5"), "polylog") else 0.0
    use_z_first = abs(test_v - 0.582240526465) < 1e-9
    up = np.empty(n_pts, dtype=np.float64)
    lo = np.empty(n_pts, dtype=np.float64)
    mid = np.empty(n_pts, dtype=np.float64)
    for k in range(n_pts):
        u = arb(k) * h_a
        if k == 0 and theta_mode == "0":
            val = arb(0)
        elif k == 0 and theta_mode == "pi":
            val = pi_a * pi_a / 4
        elif k == 0 and theta_mode == "pi/5":
            val = pi_a * pi_a * 9 / 100
        else:
            z = e_mth * (-u).exp()
            li = z.polylog(2).real if use_z_first else acb(2).polylog(z).real
            val = pi2_6 - li
        m_v = float(val.mid())
        r_v = float(val.rad())
        up[k] = m_v + r_v + 1e-12
        lo[k] = m_v - r_v - 1e-12
        mid[k] = m_v
    return up, lo, mid


def run_sec_4():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 4 (v179): Lemma P173, Theorems 183–184, Cor 44–45, Obs M55")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()

    # --- Lemma P173 & Corollary 45: Certified Arb cell bounds on [0, 4]^2 (10^6 cells) ---
    h = 0.004
    L = 4.0
    R0_up, R0_lo, R0_mid = certified_R_grid_arb("0", L=L, h_str="0.004")
    R5_up, R5_lo, R5_mid = certified_R_grid_arb("pi/5", L=L, h_str="0.004")
    Rp_up, Rp_lo, Rp_mid = certified_R_grid_arb("pi", L=L, h_str="0.004")
    # Verify monotonicity of R0 (inc), R5 (inc), Rp (dec) on the entire grid
    assert np.all(np.diff(R0_mid) > 0)
    assert np.all(np.diff(R5_mid) > 0)
    assert np.all(np.diff(Rp_mid) < 0)

    u_grid = np.arange(len(R0_up)) * h
    u_lo = u_grid[:-1]
    u_hi = u_grid[1:]

    # W(1) = -pi^2/4 exact; W(3) by 1D cells
    th3 = math.pi / 5.0
    const_W3 = 1.5 * th3**2 - math.pi * th3
    W3_cells = -1.5 * u_lo**2 + R5_up[1:] + const_W3
    W3_bnd = float(np.max(W3_cells)) + 1e-9
    W3_out = -1.5 * L**2 + math.pi**2 / 6 + const_W3
    assert W3_bnd <= -0.4470 and abs(W3_bnd - (-0.4477)) < 2e-4 and W3_out < -1.5

    def bound_2d(qa, b, qc, R1_up, R1_mid, R1_inc, R2_up, R2_mid, R2_inc, const_add):
        R1_c = R1_up[1:] if R1_inc else R1_up[:-1]
        R2_c = R2_up[1:] if R2_inc else R2_up[:-1]
        # Vectorized over u_lo[:, None], u_lo[None, :] (1000 x 1000 = 10^6 cells!)
        if b < 0:
            bil = (-b) * np.outer(u_hi, u_hi)
        else:
            bil = (-b) * np.outer(u_lo, u_lo)
        mat = (-qa * u_lo**2 + R1_c)[:, None] + (-qc * u_lo**2 + R2_c)[None, :] + bil + const_add
        bnd = float(np.max(mat)) + 1e-9
        # Grid values
        gmat = (-qa * u_grid**2 + R1_mid)[:, None] + (-qc * u_grid**2 + R2_mid)[None, :] - b * np.outer(u_grid, u_grid) + const_add
        gval = float(np.max(gmat))
        # Outside [0, L]^2: smaller eigenvalue of [[qa, b/2], [b/2, qc]]
        lam_min = 0.5 * ((qa + qc) - math.sqrt((qa - qc)**2 + b * b))
        out_bnd = -lam_min * L**2 + float(np.max(R1_up)) + float(np.max(R2_up)) + const_add
        return bnd, gval, out_bnd

    th1 = math.pi
    p173_cases = [
        ("S_HH (1,-1,3)", 0.5, -1, 1.5, Rp_up, Rp_mid, False, R5_up, R5_mid, True,
         0.5 * th1**2 + th1 * th3 + 1.5 * th3**2 - math.pi * (th1 + th3), -0.9405, -0.9433),
        ("S_HH (1, 1,3)", 0.5, 1, 1.5, Rp_up, Rp_mid, False, R5_up, R5_mid, True,
         0.5 * th1**2 + th1 * th3 + 1.5 * th3**2 - math.pi * (th1 + th3), -0.9412, -0.9433),
        ("S_HH (3,-1,3)", 1.5, -1, 1.5, R5_up, R5_mid, True, R5_up, R5_mid, True,
         1.5 * th3**2 + th3**2 + 1.5 * th3**2 - 2 * math.pi * th3, -0.4516, -0.4579),
        ("S_HH (3, 1,3)", 1.5, 1, 1.5, R5_up, R5_mid, True, R5_up, R5_mid, True,
         1.5 * th3**2 + th3**2 + 1.5 * th3**2 - 2 * math.pi * th3, -0.5239, -0.5281),
        ("S_HH (3, 2,3)", 1.5, 2, 1.5, R5_up, R5_mid, True, R5_up, R5_mid, True,
         1.5 * th3**2 + 2 * th3**2 + 1.5 * th3**2 - 2 * math.pi * th3, -0.1428, -0.1469),
        ("S_v178 a=3,b=-1", 1.5, -1, 1.0, R5_up, R5_mid, True, R0_up, R0_mid, True,
         1.5 * th3**2 - math.pi * th3, 0.3581, 0.3490),
        ("S_v178 a=3,b= 1", 1.5, 1, 1.0, R5_up, R5_mid, True, R0_up, R0_mid, True,
         1.5 * th3**2 - math.pi * th3, 0.1703, 0.1645),
        ("S_v178 a=3,b= 2", 1.5, 2, 1.0, R5_up, R5_mid, True, R0_up, R0_mid, True,
         1.5 * th3**2 - math.pi * th3, 0.1703, 0.1645),
    ]
    for name, qa, b, qc, r1u, r1m, r1i, r2u, r2m, r2i, ca, exp_b, exp_g in p173_cases:
        bnd, gval, ob = bound_2d(qa, b, qc, r1u, r1m, r1i, r2u, r2m, r2i, ca)
        assert abs(bnd - exp_b) < 3e-4, f"{name}: bnd {bnd} vs {exp_b}"
        assert abs(gval - exp_g) < 3e-4, f"{name}: gval {gval} vs {exp_g}"
        assert ob < -1.5, f"{name}: outside bound {ob}"
        if name.startswith("S_HH"):
            assert bnd < 0
        else:
            assert bnd < math.pi**2 / 15
    print(f"  [P173 / Cor 45] Certified Arb 10^6-cell bounds: W(3)<={W3_bnd:.4f}, all 5 S_HH<0, S_v178<=0.3581 < pi^2/15=0.6580 OK")

    # --- Corollary 44 counts & cells ---
    fam_184 = [
        c for c in st
        if c["f1"] == "1/(-q)" and c["f2"] == "1/(-q)" and c["a"] % 2 == 1 and c["c"] % 2 == 1
    ]
    cls_184 = sorted(set((c["a"], c["b"], c["c"], c["s1"], c["s2"]) for c in fam_184))
    assert len(cls_184) == 12 and len(fam_184) == 126
    assert all(c["d"] % 2 == 1 and c["e"] % 2 == 1 for c in fam_184)
    cells_184 = [rec["kappa"] for c_rec in fam_184 for _, rec in cells[c_rec["id"]]]
    assert len(cells_184) == 2436 and max(abs(k) for k in cells_184) < 1e-5
    print(f"  [Cor 44] 12 classes, 126 functions, 2,436 census cells all |kappa|<1e-5 (max {max(abs(k) for k in cells_184):.2e})")

    # --- Theorem 183, Theorem 184, Observation M55(a), (b) ---
    def eval_twoalt_arb(a, d, s1, c_, e, s2, b, h, N, N2t_s, prec=460):
        fctx.prec = prec
        N2t_f = float(N2t_s)
        t_a = arb(N2t_s) / (N * N)
        mmax = int(3.2 * N / N2t_f) + 55
        poch = neg_q_poch_root_arb(h, N, t_a, mmax)
        zt = build_zeta_table(h, N)
        # Split inner sum over n by n mod N, Horner in rho^N!
        re_p = [[] for _ in range(N)]
        im_p = [[] for _ in range(N)]
        for n in range(mmax + 1):
            E2 = (c_ * n * n + e * n) // 2
            val = (zt[E2 % N] / poch[n]) * ((-t_a * E2).exp() * (s2 ** n))
            re_p[n % N].append(val.real)
            im_p[n % N].append(val.imag)
        r_polys = [arb_poly(p) for p in re_p]
        i_polys = [arb_poly(p) for p in im_p]
        tot = acb(0)
        for m in range(mmax + 1):
            rho = (-t_a * (b * m)).exp()
            rhoN = (-t_a * (b * m * N)).exp()
            inner = acb(0)
            rp = arb(1)
            for r in range(N):
                inner += acb(r_polys[r](rhoN), i_polys[r](rhoN)) * zt[(b * m * r) % N] * rp
                rp = rp * rho
            E1 = (a * m * m + d * m) // 2
            outer = (zt[E1 % N] / poch[m]) * ((-t_a * E1).exp() * (s1 ** m))
            tot += outer * inner
        return tot

    def eval_cjj_sum_arb(a, d, s1, c_, e, s2, b, h, N, N2t_s, Jmax, prec=460):
        """Return dict {J: sum_{1<=j,j'<=J*N} c_{j,j'}} for J in Jmax list using C-level arb_poly."""
        fctx.prec = prec
        t_a = arb(N2t_s) / (N * N)
        top = max(Jmax) * N
        poch = neg_q_poch_root_arb(h, N, t_a, top)
        zt = build_zeta_table(h, N)
        w1 = [
            zt[(((a - 1) * j * j - (d - 1) * j) // 2) % N]
            * ((-t_a * (((a - 1) * j * j - (d - 1) * j) // 2)).exp() * (s1 ** j))
            * poch[j - 1]
            for j in range(1, top + 1)
        ]
        w2 = [
            zt[(((c_ - 1) * j * j - (e - 1) * j) // 2) % N]
            * ((-t_a * (((c_ - 1) * j * j - (e - 1) * j) // 2)).exp() * (s2 ** j))
            * poch[j - 1]
            for j in range(1, top + 1)
        ]
        out = {}
        for J in Jmax:
            lim = J * N
            re_p = [[] for _ in range(N)]
            im_p = [[] for _ in range(N)]
            for j2 in range(1, lim + 1):
                # j2 = N*k + r where r in 1..N (store at index r % N with shift)
                # Simpler: j2 = N*k + r, r = j2 % N, exponent b*j1*(N*k + r)
                r = j2 % N
                k = j2 // N
                # Ensure list has index k
                while len(re_p[r]) <= k:
                    re_p[r].append(arb(0))
                    im_p[r].append(arb(0))
                re_p[r][k] = w2[j2 - 1].real
                im_p[r][k] = w2[j2 - 1].imag
            r_polys = [arb_poly(p) for p in re_p]
            i_polys = [arb_poly(p) for p in im_p]
            s = acb(0)
            for j1 in range(1, lim + 1):
                rho = (-t_a * (b * j1)).exp()
                rhoN = (-t_a * (b * j1 * N)).exp()
                inner = acb(0)
                rp = arb(1)
                for r in range(N):
                    inner += acb(r_polys[r](rhoN), i_polys[r](rhoN)) * zt[(b * j1 * r) % N] * rp
                    rp = rp * rho
                s += w1[j1 - 1] * inner
            out[J] = s * 4
        return out

    m55a_samples = [
        (1, 1, 1, 3, 1, 1, 1, 1, 2, (0.99, 1.96, 2.90, 6.0e-19)),
        (3, 1, -1, 3, 3, 1, 2, 1, 2, (0.98, 1.91, 2.66, 1.5e-13)),
        (3, -1, 1, 3, 1, 1, -1, 1, 2, (0.99, 1.93, 2.84, 3.2e-18)),
        (3, -1, 1, 1, 1, 1, -1, 1, 4, (1.01, 1.99, 2.95, 2.2e-18)),
        (3, 1, 1, 3, 5, 1, 1, 1, 4, (0.98, 1.93, 2.83, 3.5e-18)),
        (1, 3, -1, 3, -1, 1, -1, 1, 6, (1.01, 2.00, 2.96, 7.5e-18)),
    ]
    for a, d, s1, c_, e, s2, b, h, N, exp_info in m55a_samples:
        rems = {J: [] for J in (1, 2, 3, 60)}
        for N2t_s in ["0.04", "0.02", "0.01"]:
            prec = 420 + int(6 / float(N2t_s))
            fv = eval_twoalt_arb(a, d, s1, c_, e, s2, b, h, N, N2t_s, prec=prec)
            csums = eval_cjj_sum_arb(a, d, s1, c_, e, s2, b, h, N, N2t_s, [1, 2, 3, 60], prec=prec)
            for J in (1, 2, 3, 60):
                rems[J].append(abs(acb_to_complex(fv - csums[J])))
        for idx, J in enumerate((1, 2, 3)):
            ord_got = math.log(rems[J][1] / rems[J][2]) / math.log(2)
            assert abs(ord_got - exp_info[idx]) < 0.05, f"M55(a) order {ord_got} vs {exp_info[idx]}"
        assert abs(math.log10(rems[60][2]) - math.log10(exp_info[3])) < 0.15, f"60N rem {rems[60][2]} vs {exp_info[3]}"
    print("  [Thm 183 / M55(a,b)] all 6 two-var samples (J=1,2,3 + 60N terms) match table orders and 10^-13..10^-19 remainders")

    # One-variable sigma(q) + exact q^300 identity + exact finite-sum identity in Q(zeta_N) for N <= 60!
    fctx.cap = 310
    q_s = fmpz_series([0, 1])
    sig_lhs = fmpz_series([0])
    sig_rhs = fmpz_series([1])
    p_plus = fmpz_series([1])
    p_minus = fmpz_series([1])
    qp = fmpz_series([1])
    for n in range(30):
        if n > 0:
            qp = qp * q_s
            p_plus = p_plus * (1 + qp)
        exp_n = n * (n + 1) // 2
        if exp_n < 305:
            sig_lhs += (q_s ** exp_n) / p_plus
    qp = fmpz_series([1])
    for n in range(305):
        term = (q_s ** (n + 1)) * p_minus
        if n % 2 == 1:
            sig_rhs -= term
        else:
            sig_rhs += term
        qp = qp * q_s
        p_minus = p_minus * (1 - qp)
    assert_ser_eq(sig_lhs, sig_rhs, 300, "sigma(q) = 1 + sum (-1)^n q^{n+1}(q)_n")

    x_sym = sym.Symbol("x")
    for N in range(2, 61, 2):
        M = N // 2
        cyc = sym.Poly(sym.cyclotomic_poly(N, x_sym), x_sym, domain=sym.ZZ)
        phi_fmpz = fmpz_poly([int(c) for c in reversed(cyc.all_coeffs())])
        xp = fmpz_poly([0, 1]) % phi_fmpz
        lhs_p = fmpz_poly([0])
        poch = fmpz_poly([1])
        xpow = fmpz_poly([1])
        for j in range(M):
            lhs_p = (lhs_p + poch) % phi_fmpz
            xpow = (xpow * xp) % phi_fmpz
            poch = (poch * (1 + xpow)) % phi_fmpz
        lhs_p = (lhs_p * (-2)) % phi_fmpz
        rhs_p = fmpz_poly([1])
        poch = fmpz_poly([1])
        xpow = fmpz_poly([1])
        for n in range(N):
            xpow = (xpow * xp) % phi_fmpz
            term = (xpow * poch) % phi_fmpz
            if n % 2 == 1:
                rhs_p = (rhs_p - term) % phi_fmpz
            else:
                rhs_p = (rhs_p + term) % phi_fmpz
            poch = (poch * (1 - xpow)) % phi_fmpz
        assert (lhs_p - rhs_p) % phi_fmpz == 0, f"sigma finite sum failed at N={N}"
    print("  [Thm 184 Rem 2 EXT] sigma(q) identity exact to q^300 & finite-sum identity exact in Q(zeta_N) for all even N<=60")

    # All 126 functions at q = -e^{-0.0025} (N^2 t = 0.01) using C-level arb_poly!
    fctx.prec = 420
    t_a = arb("0.0025")
    q_a = -((-t_a).exp())
    poch_0025 = neg_q_poch_arb(q_a, 700)
    max_diff_36 = 0.0
    max_diff_f0 = 0.0
    n_pos4 = 0
    for c_rec in fam_184:
        a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
        mmax = 620
        even_c = []
        odd_c = []
        for n in range(mmax + 1):
            E2 = (cc * n * n + e * n) // 2
            val = ((-t_a * E2).exp() * (s2 ** n) * (-1 if E2 % 2 else 1)) / poch_0025[n]
            if n % 2 == 0:
                even_c.append(val)
            else:
                odd_c.append(val)
        pe = arb_poly(even_c)
        po = arb_poly(odd_c)
        fv = arb(0)
        for m in range(mmax + 1):
            r = (-t_a * (b * m)).exp()
            r2 = r * r
            inner = pe(r2) + po(r2) * r * (-1 if (b * m) % 2 else 1)
            E1 = (a * m * m + d * m) // 2
            outer = ((-t_a * E1).exp() * (s1 ** m) * (-1 if E1 % 2 else 1)) / poch_0025[m]
            fv += outer * inner
        s36 = arb(0)
        for j1 in range(1, 7):
            E1 = ((a - 1) * j1 * j1 - (d - 1) * j1) // 2
            for j2 in range(1, 7):
                E2 = ((cc - 1) * j2 * j2 - (e - 1) * j2) // 2
                E12 = E1 + b * j1 * j2 + E2
                s36 += ((-t_a * E12).exp() * (s1 ** j1) * (s2 ** j2) * (-1 if E12 % 2 else 1)) * poch_0025[j1 - 1] * poch_0025[j2 - 1]
        s36 *= 4
        fb_m1 = 4 * s1 * s2 * ((-1) ** ((a + cc - d - e) // 2 + b))
        if fb_m1 == 4:
            n_pos4 += 1
        max_diff_36 = max(max_diff_36, abs(arb_to_float(fv - s36)))
        max_diff_f0 = max(max_diff_f0, abs(arb_to_float(fv) - fb_m1))
    assert n_pos4 == 62 and max_diff_36 < 1.6e-5 and max_diff_f0 < 0.093
    print(f"  [Thm 184 / M55(b)] all 126 at q=-e^-0.0025: 62 +4 / 64 -4, max|f-36terms|={max_diff_36:.2e}, max|f-f^b|={max_diff_f0:.4f}")

    # 8 functions at other roots (N^2 t = 0.02)
    other_8 = [
        (517, 1, 4, complex(-12, 8)),
        (2901, 3, 4, complex(8, 4)),
        (3844, 1, 4, complex(-4, -8)),
        (4697, 1, 4, complex(4, 16)),
        (4644, 1, 6, complex(2, 10 * math.sqrt(3))),
        (785, 5, 6, complex(-26, 2 * math.sqrt(3))),
        (4372, 3, 8, complex(-3.799, -20.770)),
        (3896, 1, 10, complex(-42.180, 58.860)),
    ]
    for fid, h, N, exp_fb in other_8:
        c_rec = by_id[fid]
        a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
        M = N // 2
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        pz = neg_zeta_poch_c(zt[1 % N], M - 1)
        fb = 0.0j
        for j1 in range(1, M + 1):
            for j2 in range(1, M + 1):
                E = ((a - 1) * j1 * j1 - (d - 1) * j1) // 2 + b * j1 * j2 + ((cc - 1) * j2 * j2 - (e - 1) * j2) // 2
                fb += (s1 ** j1) * (s2 ** j2) * zt[E % N] * pz[j1 - 1] * pz[j2 - 1]
        fb *= 4
        assert abs(fb - exp_fb) < 2e-3, f"f^b d{fid} mismatch: {fb} vs {exp_fb}"
        fv = eval_twoalt_arb(a, d, s1, cc, e, s2, b, h, N, "0.02", prec=420)
        csums = eval_cjj_sum_arb(a, d, s1, cc, e, s2, b, h, N, "0.02", [3], prec=420)
        assert abs(acb_to_complex(fv - csums[3])) < 2e-3
    print("  [M55(b)] all 8 functions at other even roots (N=4,6,8,10) match f^b and J=3 remainders")

    # EXTENSION M55(c): f^b(zeta) != 0 for all 126 funcs & all primitive even N <= 28 (extending N <= 20!)
    min_fb_20 = (1e9, None)
    min_fb_28 = (1e9, None)
    cnt_20 = 0
    cnt_28 = 0
    for N in range(2, 29, 2):
        M = N // 2
        for h in range(1, N + 1):
            if math.gcd(h, N) != 1:
                continue
            zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
            pz = neg_zeta_poch_c(zt[1 % N], M - 1)
            for c_rec in fam_184:
                a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
                w1 = [(s1 ** j) * zt[(((a - 1) * j * j - (d - 1) * j) // 2) % N] * pz[j - 1] for j in range(1, M + 1)]
                w2 = [(s2 ** j) * zt[(((cc - 1) * j * j - (e - 1) * j) // 2) % N] * pz[j - 1] for j in range(1, M + 1)]
                fb = 0.0j
                for j1 in range(1, M + 1):
                    inn = 0.0j
                    for j2 in range(1, M + 1):
                        inn += w2[j2 - 1] * zt[(b * j1 * j2) % N]
                    fb += w1[j1 - 1] * inn
                val = 4.0 * abs(fb)
                cnt_28 += 1
                if N <= 20:
                    cnt_20 += 1
                    if val < min_fb_20[0]:
                        min_fb_20 = (val, (c_rec["id"], h, N))
                if val < min_fb_28[0]:
                    min_fb_28 = (val, (c_rec["id"], h, N))
    assert cnt_20 == 5670 and abs(min_fb_20[0] - 1.657) < 2e-3
    assert min_fb_28[0] > 0.1, f"Near-zero f^b at N<=28: {min_fb_28}"
    print(f"  [M55(c) EXT] f^b != 0 for all 126 funcs & even N<=28 ({cnt_28} vals; {cnt_20} for N<=20): min(N<=20)={min_fb_20[0]:.4f}, min(N<=28)={min_fb_28[0]:.4f} (d{min_fb_28[1][0]} at e({min_fb_28[1][1]}/{min_fb_28[1][2]}))")

    # M55(d): exact coefficients below q^1000 for all 126 functions (grouped by m for O(mn_lim) series mults!)
    fctx.cap = 1000
    q_s = fmpz_series([0, 1])
    inv_poch = [fmpz_series([1])]
    qp = fmpz_series([1])
    for k in range(1, 56):
        qp = qp * q_s
        inv_poch.append(inv_poch[-1] / (1 + qp))
    max_coeffs = []
    for c_rec in fam_184:
        a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
        lam_min = 0.5 * ((a + cc) - math.sqrt((a - cc)**2 + 4 * b * b))
        mn_lim = min(55, int(math.sqrt(2.0 * 1050 / lam_min)) + 5)
        tot = fmpz_series([0])
        for m in range(mn_lim):
            sm = s1 ** m
            inner = fmpz_series([0])
            has_any = False
            for n in range(mn_lim):
                E = (a * m * m + 2 * b * m * n + cc * n * n + d * m + e * n) // 2
                if E >= 1000 or E < 0:
                    continue
                has_any = True
                term = (q_s ** E) * inv_poch[n]
                if sm * (s2 ** n) < 0:
                    inner -= term
                else:
                    inner += term
            if has_any:
                tot += inner * inv_poch[m]
        mc = max(abs(int(tot[k])) for k in range(1000))
        max_coeffs.append((mc, c_rec["id"]))
    lo_c = min(max_coeffs)
    hi_c = max(max_coeffs)
    assert 6.0e5 < lo_c[0] < 6.5e5 and lo_c[1] == 489
    assert 1.0e10 < hi_c[0] < 1.2e10 and hi_c[1] == 4495
    print(f"  [M55(d)] all 126 exact to q^1000: max|coeff| in [{lo_c[0]:.2e} (d{lo_c[1]}), {hi_c[0]:.2e} (d{hi_c[1]})]")
    print(f"  Section 4 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 5: v180 (7 results: P174, P175, Thm 185–187, Cor 46, M56)
# ---------------------------------------------------------------------------

def run_sec_5():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 5 (v180): Lemmas P174–P175, Theorems 185–187, Cor 46, Obs M56")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()

    # --- Corollary 46 counts & census cells ---
    has_negq = [c for c in st if c["f1"] == "(-q)" or c["f2"] == "(-q)"]
    assert len(has_negq) == 616
    cls_62 = sorted(set((c["a"], c["b"], c["c"], c["s1"], c["s2"], c["f1"], c["f2"]) for c in has_negq))
    assert len(cls_62) == 62

    def classify_v180(c_rec):
        if c_rec["f1"] == "(-q)" and c_rec["f2"] == "(-q)":
            return "B"
        # One (-q), one 1/(-q)
        other_quad = c_rec["c"] if c_rec["f1"] == "(-q)" else c_rec["a"]
        return "A" if other_quad % 2 == 1 else "C"

    case_A = [c for c in has_negq if classify_v180(c) == "A"]
    case_B = [c for c in has_negq if classify_v180(c) == "B"]
    case_C = [c for c in has_negq if classify_v180(c) == "C"]
    case_C_signed = [
        c for c in case_C
        if (c["f1"] == "1/(-q)" and c["s1"] == -1) or (c["f2"] == "1/(-q)" and c["s2"] == -1)
    ]
    assert len(case_A) == 272 and len(case_B) == 200 and len(case_C) == 144 and len(case_C_signed) == 66
    # Census cells at even order
    probed_A = [c for c in case_A if any(rec["m"] % 2 == 0 for _, rec in cells[c["id"]])]
    cells_A = [rec["kappa"] for c in case_A for _, rec in cells[c["id"]] if rec["m"] % 2 == 0]
    probed_C = [c for c in case_C if any(rec["m"] % 2 == 0 for _, rec in cells[c["id"]])]
    cells_C = [rec["kappa"] for c in case_C for _, rec in cells[c["id"]] if rec["m"] % 2 == 0]
    cells_B = [rec["kappa"] for c in case_B for _, rec in cells[c["id"]] if rec["m"] % 2 == 0]
    assert len(probed_A) == 128 and len(cells_A) == 1536 and max(abs(k) for k in cells_A) < 1e-4
    assert len(probed_C) == 66 and len(cells_C) == 126 and max(abs(k - 1 / 60) for k in cells_C) < 1e-4
    assert len(cells_B) == 0
    print(f"  [Cor 46] 62 classes / 616 funcs: A=272 (128 probed, 1536 cells=0), B=200 (0 probed), C=144 (66 signed; 126 cells=1/60); 916=598+288+30")

    # --- Lemma P174 ---
    # (a) log|(-q)_g| + A(N t g)/(N^2 t) + 1/2 log t bounded above as t falls by 16x (N=2,4,6,8)
    #     and without t^{-1/2} grows like t^{-1/4} (N=4) and t^{-1/3} (N=6)!
    for N in (2, 4, 6, 8):
        max_with = []
        max_without = []
        for t_s in ("0.016", "0.004", "0.001"):
            t_f = float(t_s)
            zt = [cmath.exp(2j * math.pi * (k % N) / N) for k in range(N)]
            g_lim = min(6000, int(4.0 / (N * t_f)) + 20)
            lp = 0.0
            mw = -1e9
            mwo = -1e9
            for g in range(g_lim + 1):
                if g > 0:
                    lp += math.log(abs(1.0 + zt[g % N] * math.exp(-t_f * g)))
                V = N * t_f * g
                AV = math.pi**2 / 6.0 - float(sp.spence(1.0 - math.exp(-V))) if V > 0 else 0.0
                val_wo = lp + AV / (N * N * t_f)
                val_w = val_wo + 0.5 * math.log(t_f)
                if val_w > mw:
                    mw = val_w
                if val_wo > mwo:
                    mwo = val_wo
            max_with.append(mw)
            max_without.append(mwo)
        assert max_with[-1] <= max_with[0] + 0.15, f"P174(a) N={N} grew with t^-1/2: {max_with}"
        if N == 4:
            # 16x fall -> (1/4)*log(16) = log(2) = 0.693
            assert abs((max_without[-1] - max_without[0]) - math.log(2)) < 0.05
        if N == 6:
            # 16x fall -> (1/3)*log(16) = 0.924
            assert abs((max_without[-1] - max_without[0]) - math.log(16) / 3.0) < 0.05

    # (b) (-zeta; zeta)_g == 0 iff g >= M for all even N <= 30
    for N in range(2, 31, 2):
        M = N // 2
        pz = neg_zeta_poch_c(cmath.exp(2j * math.pi / N), N)
        assert all(abs(pz[g]) > 1e-6 for g in range(M))
        assert all(abs(pz[g]) < 1e-12 for g in range(M, N + 1))

    # (c) sum_{g>=G} e^{-a t g^2/2 + C1 t g} |(-q)_g| / t^{G/N - 1/2} falls like t^{1/2}
    for N in (2, 4, 6):
        for mult in (1, 2, 3):
            G = mult * N
            qs = []
            for t_f in (0.001, 0.00025, 0.0000625):
                zt = [cmath.exp(2j * math.pi * (k % N) / N) for k in range(N)]
                g_lim = min(4000, int(6.0 / math.sqrt(t_f)) + G + 50)
                lp = 0.0
                s = 0.0
                for g in range(g_lim + 1):
                    if g > 0:
                        lp += math.log(abs(1.0 + zt[g % N] * math.exp(-t_f * g)))
                    if g >= G:
                        s += math.exp(-0.5 * t_f * g * g + 0.5 * t_f * g + lp)
                qs.append(s / (t_f ** (G / N - 0.5)))
            # Each 4x drop in t should divide quotient by ~2 (confirming O(t^{G/N}))
            assert qs[1] < 0.62 * qs[0] and qs[2] < 0.55 * qs[1], f"P174(c) N={N} G={G}: {qs}"
    print("  [P174] (a) bounded w/ t^-1/2 & grows as t^-1/4, t^-1/3 w/o it (N=4,6), (b) exact N<=30, (c) falls ~t^(1/2) OK")

    # --- Lemma P175: certified Arb 10^6-cell bounds for (a_g, -1, 3), a_g = 1, 2, 3 ---
    forms_A = sorted(set(
        (c["a"], c["b"], c["c"]) if c["f1"] == "(-q)" else (c["c"], c["b"], c["a"])
        for c in case_A
    ))
    assert len(forms_A) == 12
    h_step = 0.004
    L = 4.0
    R0_up, R0_lo, R0_mid = certified_R_grid_arb("0", L=L, h_str="0.004")
    R5_up, R5_lo, R5_mid = certified_R_grid_arb("pi/5", L=L, h_str="0.004")
    u_grid = np.arange(len(R0_up)) * h_step
    u_lo = u_grid[:-1]
    u_hi = u_grid[1:]
    th3 = math.pi / 5.0
    ca3 = 1.5 * th3**2 - math.pi * th3
    for a_g in (1, 2, 3):
        # -3 u^2/2 - a_g v^2/2 + (u+h)(v+h) - A(v) + R(u+h; pi/5) + ca3
        # Note -A(v) is decreasing so upper bound on [v, v+h] is -R0_lo[v]!
        mat = (-1.5 * u_lo**2 + R5_up[1:])[:, None] + (-0.5 * a_g * u_lo**2 - R0_lo[:-1])[None, :] + np.outer(u_hi, u_hi) + ca3
        bnd = float(np.max(mat)) + 1e-9
        gmat = (-1.5 * u_grid**2 + R5_mid)[:, None] + (-0.5 * a_g * u_grid**2 - R0_mid)[None, :] + np.outer(u_grid, u_grid) + ca3
        gval = float(np.max(gmat))
        assert abs(bnd - (-0.4470)) < 3e-4 and abs(gval - (-0.4498)) < 3e-4 and bnd < -0.446
    print("  [P175] all 12 case A forms verified; certified Arb 10^6-cell bounds S_F <= -0.4470 (grid -0.4498) for (a_g,-1,3)")

    # --- Theorems 185 & 186 & Observation M56(a) ---
    def eval_caseA_arb(a_g, d_g, s_g, alpha, delta, sigma, b, h, N, N2t_s, prec=420):
        fctx.prec = prec
        N2t_f = float(N2t_s)
        t_a = arb(N2t_s) / (N * N)
        gmax = int(2.6 * N / N2t_f) + 45
        hmax = int(3.2 * N / N2t_f) + 55
        poch = neg_q_poch_root_arb(h, N, t_a, max(gmax, hmax))
        zt = build_zeta_table(h, N)
        re_p = [[] for _ in range(N)]
        im_p = [[] for _ in range(N)]
        for hi in range(hmax + 1):
            E1 = (alpha * hi * hi + delta * hi) // 2
            val = (zt[E1 % N] / poch[hi]) * ((-t_a * E1).exp() * (sigma ** hi))
            re_p[hi % N].append(val.real)
            im_p[hi % N].append(val.imag)
        r_polys = [arb_poly(p) for p in re_p]
        i_polys = [arb_poly(p) for p in im_p]
        tot = acb(0)
        for g in range(gmax + 1):
            rho = (-t_a * (b * g)).exp()
            rhoN = (-t_a * (b * g * N)).exp()
            Ig = acb(0)
            rp = arb(1)
            for r in range(N):
                Ig += acb(r_polys[r](rhoN), i_polys[r](rhoN)) * zt[(b * g * r) % N] * rp
                rp = rp * rho
            Eg = (a_g * g * g + d_g * g) // 2
            Tg = zt[Eg % N] * ((-t_a * Eg).exp() * (s_g ** g)) * poch[g]
            tot += Tg * Ig
        return tot

    def eval_caseA_finite_arb(a_g, d_g, s_g, alpha, delta, sigma, b, h, N, N2t_s, Jlist, prec=420):
        fctx.prec = prec
        t_a = arb(N2t_s) / (N * N)
        top = max(Jlist) * N
        poch = neg_q_poch_root_arb(h, N, t_a, top)
        zt = build_zeta_table(h, N)
        out = {}
        for J in Jlist:
            lim = J * N
            s = acb(0)
            for g in range(lim):
                Eg = (a_g * g * g + d_g * g) // 2
                Tg = zt[Eg % N] * ((-t_a * Eg).exp() * (s_g ** g)) * poch[g]
                for j in range(1, lim + 1):
                    Ej = ((alpha - 1) * j * j - (delta - 1) * j) // 2 - b * j * g
                    cj = zt[Ej % N] * ((-t_a * Ej).exp() * (2 * (sigma ** j))) * poch[j - 1]
                    s += Tg * cj
            out[J] = -s
        return out

    def eval_caseB_arb(a, d, s1, cc, e, s2, b, h, N, N2t_s, Jlist, prec=420):
        fctx.prec = prec
        N2t_f = float(N2t_s)
        t_a = arb(N2t_s) / (N * N)
        mmax = int(2.6 * N / N2t_f) + 45
        poch = neg_q_poch_root_arb(h, N, t_a, max(mmax, max(Jlist) * N))
        zt = build_zeta_table(h, N)
        re_p = [[] for _ in range(N)]
        im_p = [[] for _ in range(N)]
        for n in range(mmax + 1):
            E2 = (cc * n * n + e * n) // 2
            val = zt[E2 % N] * ((-t_a * E2).exp() * (s2 ** n)) * poch[n]
            re_p[n % N].append(val.real)
            im_p[n % N].append(val.imag)
        r_polys = [arb_poly(p) for p in re_p]
        i_polys = [arb_poly(p) for p in im_p]
        fv = acb(0)
        for m in range(mmax + 1):
            rho = (-t_a * (b * m)).exp()
            rhoN = (-t_a * (b * m * N)).exp()
            inn = acb(0)
            rp = arb(1)
            for r in range(N):
                inn += acb(r_polys[r](rhoN), i_polys[r](rhoN)) * zt[(b * m * r) % N] * rp
                rp = rp * rho
            E1 = (a * m * m + d * m) // 2
            fv += zt[E1 % N] * ((-t_a * E1).exp() * (s1 ** m)) * poch[m] * inn
        fsums = {}
        for J in Jlist:
            lim = J * N
            s = acb(0)
            for m in range(lim):
                for n in range(lim):
                    E = (a * m * m + d * m) // 2 + b * m * n + (cc * n * n + e * n) // 2
                    s += zt[E % N] * ((-t_a * E).exp() * (s1 ** m) * (s2 ** n)) * poch[m] * poch[n]
            fsums[J] = s
        return fv, fsums

    m56a_A = [
        (2, 0, -1, 3, 1, 1, 1, 1, 2, (0.98, 1.93, 2.84)),
        (2, 2, -1, 1, 1, 1, -1, 1, 2, (1.02, 2.00, 2.96)),
        (3, -1, 1, 3, 1, -1, -1, 1, 2, (1.90, 1.91, 3.69)),
        (1, 1, 1, 3, 1, 1, -1, 1, 4, (1.86, 1.91, 4.67)),
        (2, 0, -1, 3, 3, 1, 2, 1, 4, (1.00, 1.96, 2.88)),
        (1, 3, 1, 3, -1, -1, 1, 1, 6, (1.88, 1.91, 3.97)),
    ]
    for ag, dg, sg, al, dl, si, b, h, N, exp_o in m56a_A:
        rems = {J: [] for J in (1, 2, 3)}
        for N2t_s in ["0.04", "0.02", "0.01"]:
            fv = eval_caseA_arb(ag, dg, sg, al, dl, si, b, h, N, N2t_s, prec=420)
            fs = eval_caseA_finite_arb(ag, dg, sg, al, dl, si, b, h, N, N2t_s, [1, 2, 3], prec=420)
            for J in (1, 2, 3):
                rems[J].append(abs(acb_to_complex(fv - fs[J])))
        for idx, J in enumerate((1, 2, 3)):
            og = math.log(rems[J][1] / rems[J][2]) / math.log(2)
            assert abs(og - exp_o[idx]) < 0.08, f"M56(a) A order {og} vs {exp_o[idx]}"

    m56a_B = [
        (2, 1, -1, 3, 1, 1, -1, 1, 2, (0.96, 1.89, 2.77)),
        (3, 1, -1, 3, -1, 1, 2, 1, 4, (0.94, 1.84, 2.70)),
        (1, 1, -1, 2, 0, 1, 1, 1, 6, (1.88, 1.91, 4.92)),
    ]
    for a, d, s1, cc, e, s2, b, h, N, exp_o in m56a_B:
        rems = {J: [] for J in (1, 2, 3)}
        for N2t_s in ["0.04", "0.02", "0.01"]:
            fv, fs = eval_caseB_arb(a, d, s1, cc, e, s2, b, h, N, N2t_s, [1, 2, 3], prec=420)
            for J in (1, 2, 3):
                rems[J].append(abs(acb_to_complex(fv - fs[J])))
        for idx, J in enumerate((1, 2, 3)):
            og = math.log(rems[J][1] / rems[J][2]) / math.log(2)
            assert abs(og - exp_o[idx]) < 0.08, f"M56(a) B order {og} vs {exp_o[idx]}"
    print("  [Thm 185 & 186 / M56(a)] all 9 samples (6 case A + 3 case B) match table orders")

    # M56(b): ALL 272 case A & ALL 200 case B at q = -e^{-0.005} (N^2 t = 0.02)
    fctx.prec = 380
    t_a = arb("0.005")
    q_a = -((-t_a).exp())
    poch_005 = neg_q_poch_arb(q_a, 420)
    # Cache I_g for case A by (alpha, delta, sigma, b)
    Ig_A_cache = {}
    adsb_A = set()
    for c_rec in case_A:
        if c_rec["f1"] == "(-q)":
            adsb_A.add((c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["b"]))
        else:
            adsb_A.add((c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["b"]))
    g_lim_A = 260
    h_lim_A = 360
    for (al, dl, si, b) in adsb_A:
        ec = []
        oc = []
        for hi in range(h_lim_A + 1):
            E1 = (al * hi * hi + dl * hi) // 2
            val = ((-t_a * E1).exp() * (si ** hi) * (-1 if E1 % 2 else 1)) / poch_005[hi]
            (ec if hi % 2 == 0 else oc).append(val)
        pe = arb_poly(ec)
        po = arb_poly(oc)
        arr = []
        for g in range(g_lim_A + 1):
            r = (-t_a * (b * g)).exp()
            r2 = r * r
            arr.append(pe(r2) + po(r2) * r * (-1 if (b * g) % 2 else 1))
        Ig_A_cache[(al, dl, si, b)] = arr

    max_diff_A = 0.0
    n_pos2_A = 0
    for c_rec in case_A:
        if c_rec["f1"] == "(-q)":
            ag, dg, sg, al, dl, si, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["b"]
        else:
            ag, dg, sg, al, dl, si, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["b"]
        Ig_arr = Ig_A_cache[(al, dl, si, b)]
        fv = arb(0)
        for g in range(g_lim_A + 1):
            Eg = (ag * g * g + dg * g) // 2
            Tg = ((-t_a * Eg).exp() * (sg ** g) * (-1 if Eg % 2 else 1)) * poch_005[g]
            fv += Tg * Ig_arr[g]
        fsum = arb(0)
        for g in range(6):
            Eg = (ag * g * g + dg * g) // 2
            Tg = ((-t_a * Eg).exp() * (sg ** g) * (-1 if Eg % 2 else 1)) * poch_005[g]
            for j in range(1, 7):
                Ej = ((al - 1) * j * j - (dl - 1) * j) // 2 - b * j * g
                cj = ((-t_a * Ej).exp() * (2 * (si ** j)) * (-1 if Ej % 2 else 1)) * poch_005[j - 1]
                fsum -= Tg * cj
        max_diff_A = max(max_diff_A, abs(arb_to_float(fv - fsum)))
        lim_m1 = -2 * si * ((-1) ** ((al - dl) // 2))
        if lim_m1 == 2:
            n_pos2_A += 1
    assert n_pos2_A == 136 and max_diff_A < 6.2e-5

    max_diff_B = 0.0
    for c_rec in case_B:
        a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
        mmax = 260
        ec = []
        oc = []
        for n in range(mmax + 1):
            E2 = (cc * n * n + e * n) // 2
            val = ((-t_a * E2).exp() * (s2 ** n) * (-1 if E2 % 2 else 1)) * poch_005[n]
            (ec if n % 2 == 0 else oc).append(val)
        pe = arb_poly(ec)
        po = arb_poly(oc)
        fv = arb(0)
        for m in range(mmax + 1):
            r = (-t_a * (b * m)).exp()
            r2 = r * r
            inn = pe(r2) + po(r2) * r * (-1 if (b * m) % 2 else 1)
            E1 = (a * m * m + d * m) // 2
            fv += ((-t_a * E1).exp() * (s1 ** m) * (-1 if E1 % 2 else 1)) * poch_005[m] * inn
        fsum = arb(0)
        for m in range(6):
            for n in range(6):
                E = (a * m * m + d * m) // 2 + b * m * n + (cc * n * n + e * n) // 2
                fsum += ((-t_a * E).exp() * (s1 ** m) * (s2 ** n) * (-1 if E % 2 else 1)) * poch_005[m] * poch_005[n]
        max_diff_B = max(max_diff_B, abs(arb_to_float(fv - fsum)))
    assert max_diff_B < 2.7e-5
    print(f"  [M56(b)] at q=-e^-0.005: all 272 A max|f-sum|={max_diff_A:.2e} (136 +2), all 200 B max|f-sum|={max_diff_B:.2e}")

    # --- Theorem 187 & all 144 case C functions at q = -e^{-t} + 4 at zeta = i ---
    lam_m1, lamm_m1 = lambda_table_even(1, 2, -16, 16, dps=40)
    lam0_m1 = lam_m1[0]
    phi_f = float(phi_gold(40))
    assert abs(float(mp.re(lamm_m1[0] / lam0_m1)) - (-phi_f ** 1.5)) < 1e-12
    assert abs(float(mp.re(lamm_m1[2] / lam0_m1)) - (phi_f ** (-0.5))) < 1e-12
    assert abs(float(mp.re(lamm_m1[4] / lam0_m1)) - (-phi_f ** 0.5)) < 1e-12

    # Compute all 144 case C at q = -e^{-t}, t = 0.01, 0.005, 0.0025
    t_C_list = ["0.01", "0.005", "0.0025"]
    fctx.prec = 360
    # Cache Phi^{sigma'}(eps) at each t_s for eps in [-4, 16] even
    phi_C_cache = {}
    f0_C = {}
    poch_C = {}
    for t_s in t_C_list:
        t_a = arb(t_s)
        q_a = -((-t_a).exp())
        gmax = int(2.6 / float(t_s)) + 30
        p_arr = neg_q_poch_arb(q_a, gmax)
        poch_C[t_s] = p_arr
        for sp_ in (1, -1):
            for eps_val in range(-40, 80, 2):
                # Lazy compute on demand? Better: precompute only needed!
                pass
        f0v = arb(0)
        for h_i in range(gmax + 1):
            f0v += ((-t_a * (h_i * h_i)).exp() * (-1 if h_i % 2 else 1)) / p_arr[h_i]
        f0_C[t_s] = f0v

    def eval_caseC_m1(c_rec, t_s):
        if c_rec["f1"] == "(-q)":
            ag, dg, sg, eps, sp_, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["e"], c_rec["s2"], c_rec["b"]
        else:
            ag, dg, sg, eps, sp_, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["d"], c_rec["s1"], c_rec["b"]
        t_a = arb(t_s)
        p_arr = poch_C[t_s]
        gmax = min(len(p_arr) - 1, int(2.2 / float(t_s)) + 25)
        hmax = len(p_arr) - 1
        # Inner sum over h: split by parity
        ec = []
        oc = []
        for hi in range(hmax + 1):
            Eh = hi * hi + (eps * hi) // 2
            val = ((-t_a * Eh).exp() * (sp_ ** hi) * (-1 if Eh % 2 else 1)) / p_arr[hi]
            (ec if hi % 2 == 0 else oc).append(val)
        pe = arb_poly(ec)
        po = arb_poly(oc)
        fv = arb(0)
        for g in range(gmax + 1):
            r = (-t_a * (b * g)).exp()
            r2 = r * r
            inn = pe(r2) + po(r2) * r * (-1 if (b * g) % 2 else 1)
            Eg = (ag * g * g + dg * g) // 2
            fv += ((-t_a * Eg).exp() * (sg ** g) * (-1 if Eg % 2 else 1)) * p_arr[g] * inn
        return arb_to_float(fv / f0_C[t_s])

    max_rel_C = 0.0
    for c_rec in case_C:
        eps = c_rec["e"] if c_rec["f1"] == "(-q)" else c_rec["d"]
        sp_ = c_rec["s2"] if c_rec["f1"] == "(-q)" else c_rec["s1"]
        rats = [eval_caseC_m1(c_rec, ts) for ts in t_C_list]
        ext = richardson2(*rats)
        tgt = float(mp.re((lam_m1[eps] if sp_ == 1 else lamm_m1[eps]) / lam0_m1))
        max_rel_C = max(max_rel_C, abs(ext - tgt) / abs(tgt))
    assert max_rel_C < 2.3e-4, f"Case C max rel err {max_rel_C}"

    # 4 signed case C functions at zeta = i
    lam_i, lamm_i = lambda_table_even(1, 4, -20, 20, dps=40)
    max_rel_Ci = 0.0
    for c_rec in case_C_signed[:4]:
        ag, dg, sg, eps, sp_, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["d"], c_rec["s1"], c_rec["b"]
        if c_rec["f1"] == "(-q)":
            ag, dg, sg, eps, sp_, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["e"], c_rec["s2"], c_rec["b"]
        rats = []
        for N2t_s in ["0.04", "0.02", "0.01"]:
            fctx.prec = 420
            t_a = arb(N2t_s) / 16
            gmax = int(2.2 / (float(N2t_s) / 4)) + 25
            hmax = int(2.6 / (float(N2t_s) / 4)) + 25
            poch = neg_q_poch_root_arb(1, 4, t_a, max(gmax, hmax))
            zt = build_zeta_table(1, 4)
            re_p = [[] for _ in range(4)]
            im_p = [[] for _ in range(4)]
            for hi in range(hmax + 1):
                Eh = hi * hi + (eps * hi) // 2
                val = (zt[Eh % 4] / poch[hi]) * ((-t_a * Eh).exp() * (sp_ ** hi))
                re_p[hi % 4].append(val.real)
                im_p[hi % 4].append(val.imag)
            r_polys = [arb_poly(p) for p in re_p]
            i_polys = [arb_poly(p) for p in im_p]
            Ev = acb(0)
            for hi in range(0, hmax + 1, 4):
                Ev += zt[(hi * hi) % 4] * ((-t_a * (hi * hi)).exp()) / poch[hi]
            fv = acb(0)
            for g in range(gmax + 1):
                rho = (-t_a * (b * g)).exp()
                rho4 = (-t_a * (4 * b * g)).exp()
                inn = acb(0)
                rp = arb(1)
                for r in range(4):
                    inn += acb(r_polys[r](rho4), i_polys[r](rho4)) * zt[(b * g * r) % 4] * rp
                    rp = rp * rho
                Eg = (ag * g * g + dg * g) // 2
                fv += zt[Eg % 4] * ((-t_a * Eg).exp() * (sg ** g)) * poch[g] * inn
            rats.append(acb_to_complex(fv / Ev))
        ext = richardson2(*rats)
        zeta = 1j
        pz = [1, 1 + 1j]
        tgt = sum(
            (sg ** g) * (zeta ** (((ag * g * g + dg * g) // 2) % 4)) * pz[g] * complex(lamm_i[eps + 2 * b * g])
            for g in range(2)
        )
        max_rel_Ci = max(max_rel_Ci, abs(ext - tgt) / abs(tgt))
    assert max_rel_Ci < 1.5e-4, f"Case C at i err {max_rel_Ci}"
    print(f"  [Thm 187 / M56(b)] all 144 C at -1 max rel err={max_rel_C:.2e}; 4 signed C at i max rel err={max_rel_Ci:.2e}")

    # EXTENSION M56(c): non-vanishing for ALL A (272), B (200), signed C (66) across ALL primitive even N <= 24 (extending N <= 20!)
    min_A_20, min_A_24 = (1e9, None), (1e9, None)
    min_B_20, min_B_24 = (1e9, None), (1e9, None)
    min_C_20, min_C_24 = (1e9, None), (1e9, None)
    cnt_A_20 = 0
    for N in range(2, 25, 2):
        M = N // 2
        for h in range(1, N + 1):
            if math.gcd(h, N) != 1:
                continue
            zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
            pz = neg_zeta_poch_c(zt[1 % N], M - 1)
            lam, lam_m = lambda_table_even(h, N, -2 * N - 10, 2 * N + 12, dps=25)
            # Case A
            for c_rec in case_A:
                if c_rec["f1"] == "(-q)":
                    ag, dg, sg, al, dl, si, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["b"]
                else:
                    ag, dg, sg, al, dl, si, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["b"]
                w1 = [(sg ** g) * zt[(((ag * g * g + dg * g) // 2)) % N] * pz[g] for g in range(M)]
                w2 = [(si ** j) * zt[(((al - 1) * j * j - (dl - 1) * j) // 2) % N] * pz[j - 1] for j in range(1, M + 1)]
                val = 2.0 * abs(sum(w1[g] * sum(w2[j - 1] * zt[(-b * j * g) % N] for j in range(1, M + 1)) for g in range(M)))
                if N <= 20:
                    cnt_A_20 += 1
                    if val < min_A_20[0]:
                        min_A_20 = (val, (c_rec["id"], h, N))
                if val < min_A_24[0]:
                    min_A_24 = (val, (c_rec["id"], h, N))
            # Case B
            for c_rec in case_B:
                a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
                w1 = [(s1 ** m) * zt[(((a * m * m + d * m) // 2)) % N] * pz[m] for m in range(M)]
                w2 = [(s2 ** n) * zt[(((cc * n * n + e * n) // 2)) % N] * pz[n] for n in range(M)]
                val = abs(sum(w1[m] * sum(w2[n] * zt[(b * m * n) % N] for n in range(M)) for m in range(M)))
                if N <= 20 and val < min_B_20[0]:
                    min_B_20 = (val, (c_rec["id"], h, N))
                if val < min_B_24[0]:
                    min_B_24 = (val, (c_rec["id"], h, N))
            # Case C (signed 66)
            for c_rec in case_C_signed:
                if c_rec["f1"] == "(-q)":
                    ag, dg, sg, eps, b = c_rec["a"], c_rec["d"], c_rec["s1"], c_rec["e"], c_rec["b"]
                else:
                    ag, dg, sg, eps, b = c_rec["c"], c_rec["e"], c_rec["s2"], c_rec["d"], c_rec["b"]
                val = abs(sum((sg ** g) * zt[(((ag * g * g + dg * g) // 2)) % N] * pz[g] * complex(lam_m[eps + 2 * b * g]) for g in range(M)))
                if N <= 20 and val < min_C_20[0]:
                    min_C_20 = (val, (c_rec["id"], h, N))
                if val < min_C_24[0]:
                    min_C_24 = (val, (c_rec["id"], h, N))
    assert cnt_A_20 == 12240
    assert abs(min_A_20[0] - 0.758) < 2e-3 and abs(min_B_20[0] - 0.350) < 2e-3 and abs(min_C_20[0] - 1.335) < 2e-3
    assert min_A_24[0] > 0.05 and min_B_24[0] > 0.05 and min_C_24[0] > 0.1
    print(f"  [M56(c) EXT] N<=24 non-zero: A min={min_A_24[0]:.4f} (N<=20:{min_A_20[0]:.3f}), B min={min_B_24[0]:.4f} (N<=20:{min_B_20[0]:.3f}), C_signed min={min_C_24[0]:.4f} (N<=20:{min_C_20[0]:.3f})")
    print(f"  Section 5 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 6: v181 (4 results: Thm 188, Thm 189, Cor 47, M57)
# ---------------------------------------------------------------------------

def run_sec_6():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 6 (v181): Theorems 188–189, Corollary 47, Observation M57")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()

    # Partition of 916 at odd order
    g_300 = [c for c in st if c["f1"] == "1/(-q)" and c["f2"] == "1/(-q)"]
    g_194_bnd = [c for c in st if c["f1"] == "(-q)" and c["f2"] == "1/(-q)" and c["s1"] == -1]
    g_194_s2q = [c for c in st if c["f1"] == "(-q)" and c["f2"] == "(-q)" and c["s1"] == -1]
    g_222 = [
        c for c in st
        if (c["f1"] == "1/(-q)" and c["f2"] == "(-q)" and c["s2"] == 1)
        or (c["f1"] == "(-q)" and c["f2"] == "1/(-q)" and c["s1"] == 1)
    ]
    g_6 = [c for c in st if c["f1"] == "(-q)" and c["f2"] == "(-q)" and c["s1"] == 1 and c["s2"] == 1]
    assert len(g_300) == 300 and len(g_194_bnd) == 194 and len(g_222) == 222 and len(g_194_s2q) == 194 and len(g_6) == 6
    assert len(g_300) + len(g_194_bnd) + len(g_222) + len(g_194_s2q) + len(g_6) == 916

    # Normalize Theorem 188 params: m has 1/(-q) with (a, d, s), n has (-q) with (c, e, +1)
    def norm_188(c_rec):
        if c_rec["f1"] == "1/(-q)":
            return c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"]
        else:
            return c_rec["c"], c_rec["b"], c_rec["a"], c_rec["e"], c_rec["d"], c_rec["s2"]

    y_vals = {cc: float(y_c_real(cc, 40)) for cc in (1, 2, 3)}
    v_vals = {cc: -math.log(y_vals[cc]) for cc in (1, 2, 3)}
    forms_188 = sorted(set((norm_188(c)[0], norm_188(c)[1], norm_188(c)[2]) for c in g_222))
    assert len(forms_188) == 19
    for a, b, cc in forms_188:
        assert b >= 0 or ((a - 0.5) * cc >= b * b and abs(b) * v_vals[cc] < math.log(2))
    print("  [Cor 47] exact odd-order split 300+194+222+194+6=916; all 19 forms satisfy Thm 188 hypothesis")

    def omega_plus_c(c_rec, h, N):
        a, b, cc, d, e, s = norm_188(c_rec)
        yc = y_vals[cc]
        x = yc ** (1.0 / N)
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        pz = neg_zeta_poch_c(zt[1 % N], N - 1)
        pzx = [1.0 + 0.0j]
        for nu in range(1, N):
            pzx.append(pzx[-1] * (1.0 + zt[nu % N] * x))
        outer = 0.0j
        for nu in range(N):
            E2 = (cc * nu * nu + e * nu) // 2
            inn = 0.0j
            for r in range(N):
                E1 = (a * r * r + d * r) // 2
                inn += (s ** r) * zt[(E1 + b * r * nu) % N] * (x ** (b * r)) / pz[r]
            outer += zt[E2 % N] * (x ** (cc * nu)) * pzx[nu] * inn
        return outer / (1.0 - s * (yc ** b) / 2.0)

    def eval_188_c128(c_rec, h, N, N2t_f):
        """Fast complex128 with exact phases and log-scaling of beta_n (zero overflow/blowup)."""
        a, b, cc, d, e, s = norm_188(c_rec)
        t_f = N2t_f / (N * N)
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        V_hi = {1: 1.55, 2: 1.15, 3: 0.95}[cc]
        n_hi = int(V_hi / (N * t_f)) + 2 * N + 25
        # Log(-q)_n for n = 0..n_hi
        log_b = [0.0j] * (n_hi + 1)
        lp = 0.0j
        max_re = -1e300
        for n in range(n_hi + 1):
            if n > 0:
                lp += cmath.log(1.0 + zt[n % N] * math.exp(-t_f * n))
            E2 = (cc * n * n + e * n) // 2
            val = -t_f * E2 + lp
            log_b[n] = val
            if val.real > max_re:
                max_re = val.real
        # m_lim for I_n (decays like exp(-rho * m / N))
        rho_dec = 0.48 if b >= 0 else max(0.10, math.log(2) - abs(b) * v_vals[cc])
        m_hi = min(4000, int(45.0 * N / rho_dec) + 2 * N + 30)
        # Precompute 1/(-q)_m * exp(-t E1) * s^m * zt[E1 % N] in log-scaled form
        lp_m = [0.0j] * (m_hi + 1)
        lm = 0.0j
        for m in range(m_hi + 1):
            if m > 0:
                lm += cmath.log(1.0 + zt[m % N] * math.exp(-t_f * m))
            E1 = (a * m * m + d * m) // 2
            lp_m[m] = -t_f * E1 - lm
        # Only sum over n with log_b[n].real >= max_re - 40
        f_sc = 0.0j
        Eb_sc = 0.0j
        for n in range(n_hi + 1):
            if log_b[n].real < max_re - 40.0:
                continue
            E2 = (cc * n * n + e * n) // 2
            bn = zt[E2 % N] * cmath.exp(log_b[n] - max_re)
            if n % N == 0:
                Eb_sc += bn
            # Inner sum I_n: cut when terms < 1e-18 of peak
            bm_t = -t_f * b * n
            # Find peak of inner sum
            inn_max = max(lp_m[m].real + bm_t * m for m in range(0, min(m_hi + 1, 60 * N), max(1, N)))
            In_v = 0.0j
            for m in range(m_hi + 1):
                re_v = lp_m[m].real + bm_t * m
                if re_v < inn_max - 42.0:
                    if m > 10 * N:
                        break
                    continue
                E1 = (a * m * m + d * m) // 2
                In_v += (s ** m) * zt[(E1 + b * m * n) % N] * cmath.exp(lp_m[m] + bm_t * m)
            f_sc += bn * In_v
        return f_sc / Eb_sc, N2t_f * (max_re + math.log(abs(Eb_sc)))

    # (a) At e(1/3): 208 fast functions + 14 slow (b=-1, s=+1) functions
    slow_14 = [c for c in g_222 if norm_188(c)[1] == -1 and norm_188(c)[5] == 1]
    fast_208 = [c for c in g_222 if c not in slow_14]
    assert len(slow_14) == 14 and len(fast_208) == 208

    max_err_208 = 0.0
    d63_logs = None
    for c_rec in fast_208:
        vals = [eval_188_c128(c_rec, 1, 3, x) for x in (0.02, 0.01, 0.005)]
        ext = richardson2(vals[0][0], vals[1][0], vals[2][0])
        om = omega_plus_c(c_rec, 1, 3)
        max_err_208 = max(max_err_208, abs(ext - om) / abs(om))
        if c_rec["id"] == 63:
            d63_logs = [v[1] for v in vals]
    assert max_err_208 < 2.0e-3, f"208 fast err {max_err_208}"
    assert all(abs(g - w) < 2e-4 for g, w in zip(d63_logs, [0.1451, 0.1245, 0.1125]))

    max_err_14 = 0.0
    for c_rec in slow_14:
        vals = [eval_188_c128(c_rec, 1, 3, x)[0] for x in (0.008, 0.004, 0.002)]
        ext = richardson2(*vals)
        om = omega_plus_c(c_rec, 1, 3)
        max_err_14 = max(max_err_14, abs(ext - om) / abs(om))
    assert max_err_14 < 1.05e-2, f"14 slow err {max_err_14}"

    # d451 down to N^2 t = 0.001
    d451_vals = [eval_188_c128(by_id[451], 1, 3, x)[0] for x in (0.004, 0.002, 0.001)]
    d451_om = omega_plus_c(by_id[451], 1, 3)
    d451_err = abs(richardson2(*d451_vals) - d451_om) / abs(d451_om)
    assert d451_err < 2.6e-3, f"d451 err {d451_err}"

    # (b) q = 1 (all 208 fast), 21 classes at e(2/5), 3 at e(1/7), and exact Omega^+ == Omega_v172 on 6 funcs
    max_err_q1 = 0.0
    for c_rec in fast_208:
        vals = [eval_188_c128(c_rec, 1, 1, x)[0] for x in (0.02, 0.01, 0.005)]
        ext = richardson2(*vals)
        om = omega_plus_c(c_rec, 1, 1)
        max_err_q1 = max(max_err_q1, abs(ext - om) / abs(om))
    assert max_err_q1 < 2.0e-4

    seen_cls = set()
    reps_21 = []
    for c_rec in fast_208:
        key = (c_rec["a"], c_rec["b"], c_rec["c"], c_rec["s1"], c_rec["s2"], c_rec["f1"])
        if key not in seen_cls:
            seen_cls.add(key)
            reps_21.append(c_rec)
    max_err_25 = 0.0
    for c_rec in reps_21:
        vals = [eval_188_c128(c_rec, 2, 5, x)[0] for x in (0.02, 0.01, 0.005)]
        ext = richardson2(*vals)
        om = omega_plus_c(c_rec, 2, 5)
        max_err_25 = max(max_err_25, abs(ext - om) / abs(om))
    assert max_err_25 < 1.5e-3

    max_err_17 = 0.0
    for c_rec in reps_21[:3]:
        vals = [eval_188_c128(c_rec, 1, 7, x)[0] for x in (0.02, 0.01, 0.005)]
        ext = richardson2(*vals)
        om = omega_plus_c(c_rec, 1, 7)
        max_err_17 = max(max_err_17, abs(ext - om) / abs(om))
    assert max_err_17 < 1.3e-3
    print(f"  [Thm 188 / M57(a,b)] e(1/3): 208 max err={max_err_208:.2e}, 14 slow={max_err_14:.2e}, d451={d451_err:.2e}; q=1:{max_err_q1:.2e}, e(2/5):{max_err_25:.2e}, e(1/7):{max_err_17:.2e}")

    # --- Theorem 189 & M57(c): all 6 (2,-1,2;+,+) functions ---
    phi_f = float(phi_gold(40))
    assert abs(-math.log(phi_f)**2 + 2 * float(B_mp(math.log(phi_f))) - math.pi**2 / 30) < 1e-14

    def xi_plus_c(c_rec, h, N):
        a, b, cc, d, e = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"]
        x = phi_f ** (-1.0 / N)
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        pzx = [1.0 + 0.0j]
        for r in range(1, N):
            pzx.append(pzx[-1] * (1.0 + zt[r % N] * x))
        tot = 0.0j
        for r in range(N):
            E1 = (a * r * r + d * r) // 2
            for nu in range(N):
                E2 = (cc * nu * nu + e * nu) // 2
                tot += zt[(E1 + b * r * nu + E2) % N] * (x ** (a * r + b * nu + b * r + cc * nu)) * pzx[r] * pzx[nu]
        return tot

    def eval_189_c128(c_rec, h, N, N2t_f):
        a, b, cc, d, e = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"]
        t_f = N2t_f / (N * N)
        zt = [cmath.exp(2j * math.pi * (h * k % N) / N) for k in range(N)]
        m_hi = int(1.6 / (N * t_f)) + 2 * N + 20
        lp = [0.0j] * (m_hi + 1)
        acc = 0.0j
        for m in range(m_hi + 1):
            if m > 0:
                acc += cmath.log(1.0 + zt[m % N] * math.exp(-t_f * m))
            lp[m] = acc
        # Peak near U=V=log(phi) ~ 0.481 -> m ~ 0.481 / (N t)
        m_pk = int(math.log(phi_f) / (N * t_f))
        max_re = -t_f * ((a * m_pk * m_pk + 2 * b * m_pk * m_pk + cc * m_pk * m_pk + (d + e) * m_pk) / 2.0) + 2 * lp[m_pk].real
        f_sc = 0.0j
        Et_sc = 0.0j
        for m in range(m_hi + 1):
            E1 = (a * m * m + d * m) // 2
            for n in range(m_hi + 1):
                E = E1 + b * m * n + (cc * n * n + e * n) // 2
                re_v = -t_f * E + lp[m].real + lp[n].real
                if re_v < max_re - 42.0:
                    continue
                term = zt[E % N] * cmath.exp(re_v - max_re + 1j * (lp[m].imag + lp[n].imag))
                f_sc += term
                if m % N == 0 and n % N == 0:
                    Et_sc += term
        return f_sc / Et_sc, N2t_f * (max_re + math.log(abs(Et_sc)))

    max_err_189_3 = 0.0
    d1152_logs = None
    for c_rec in g_6:
        vals = [eval_189_c128(c_rec, 1, 3, x) for x in (0.02, 0.01, 0.005)]
        ext = richardson2(vals[0][0], vals[1][0], vals[2][0])
        xi = xi_plus_c(c_rec, 1, 3)
        max_err_189_3 = max(max_err_189_3, abs(ext - xi) / abs(xi))
        if c_rec["id"] == 1152:
            d1152_logs = [v[1] for v in vals]
    assert max_err_189_3 < 6e-7
    assert all(abs(g - w) < 2e-4 for g, w in zip(d1152_logs, [0.4270, 0.3849, 0.3604]))

    max_err_189_25 = 0.0
    for c_rec in g_6[:2]:
        vals = [eval_189_c128(c_rec, 2, 5, x)[0] for x in (0.02, 0.01, 0.005)]
        ext = richardson2(*vals)
        xi = xi_plus_c(c_rec, 2, 5)
        max_err_189_25 = max(max_err_189_25, abs(ext - xi) / abs(xi))
    assert max_err_189_25 < 1e-4

    # EXTENSION M57(d): Omega^+ != 0 (all 222) and Xi^+ != 0 (all 6) for ALL odd N <= 21 (extending N <= 15!)
    min_op_15, min_op_21 = (1e9, None), (1e9, None)
    min_xp_15, min_xp_21 = (1e9, None), (1e9, None)
    cnt_op_15 = 0
    cnt_op_21 = 0
    for N in range(1, 22, 2):
        for h in range(1, N + 1):
            if math.gcd(h, N) != 1:
                continue
            for c_rec in g_222:
                val = abs(omega_plus_c(c_rec, h, N))
                cnt_op_21 += 1
                if N <= 15:
                    cnt_op_15 += 1
                    if val < min_op_15[0]:
                        min_op_15 = (val, (c_rec["id"], h, N))
                if val < min_op_21[0]:
                    min_op_21 = (val, (c_rec["id"], h, N))
            for c_rec in g_6:
                val = abs(xi_plus_c(c_rec, h, N))
                if N <= 15 and val < min_xp_15[0]:
                    min_xp_15 = (val, (c_rec["id"], h, N))
                if val < min_xp_21[0]:
                    min_xp_21 = (val, (c_rec["id"], h, N))
    assert cnt_op_15 == 10878 and abs(min_op_15[0] - 0.0839) < 1e-3 and min_op_15[1][0] == 3596
    assert abs(min_xp_15[0] - 0.4982) < 1e-3 and min_xp_15[1][0] == 1152
    assert min_op_21[0] > 0.01 and min_xp_21[0] > 0.05
    print(f"  [Thm 189 / M57(c)] all 6 at e(1/3) max err={max_err_189_3:.2e}, 2 at e(2/5) max err={max_err_189_25:.2e}")
    print(f"  [M57(d) EXT] odd N<=21 ({cnt_op_21} Omega^+ vals): min Omega^+={min_op_21[0]:.4f} (N<=15:{min_op_15[0]:.4f} d3596), min Xi^+={min_xp_21[0]:.4f} (N<=15:{min_xp_15[0]:.4f} d1152)")
    print(f"  Section 6 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 7: v182 (6 results: P176, M58, Thm 190–191, Cor 48, M59)
# ---------------------------------------------------------------------------

def run_sec_7():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 7 (v182): Lemma P176, Obs M58, Thms 190–191, Cor 48, Obs M59")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()

    # --- Lemma P176 (a)-(d) exact power series to q^450 (extending q^300!) ---
    CAP = 460
    fctx.cap = CAP
    q_s = fmpz_series([0, 1])
    poch_s = [fmpz_series([1])]
    qp = fmpz_series([1])
    for k in range(1, 55):
        qp = qp * q_s
        poch_s.append(poch_s[-1] * (1 + qp))

    def G_ser(d, e):
        tot = fmpz_series([0])
        for m in range(38):
            inn = fmpz_series([0])
            any_t = False
            for n in range(38):
                E = m * m - m * n + n * n + (d * m + e * n) // 2
                if 0 <= E < CAP:
                    inn += (q_s ** E) * poch_s[n]
                    any_t = True
            if any_t:
                tot += inn * poch_s[m]
        return tot

    def Psi_ser(e):
        tot = fmpz_series([0])
        for n in range(30):
            E = n * n + (e * n) // 2
            if 0 <= E < CAP:
                tot += (q_s ** E) * poch_s[n]
        return tot

    def Ad_ser(d, j):
        tot = fmpz_series([0])
        for n in range(28):
            E = n * n + (d + j) * n
            if 0 <= E < CAP:
                tot += (q_s ** E) * poch_s[n] * poch_s[n + d]
        return tot

    # (a) G(d, e) = Psi(e) + q^{1+d/2} G(d+4, e-2) + q^{2+d/2} G(d+6, e-2)
    for (d, e) in [(0, 2), (2, 2), (0, 4)]:
        lhs = G_ser(d, e)
        rhs = Psi_ser(e) + (q_s ** (1 + d // 2)) * G_ser(d + 4, e - 2) + (q_s ** (2 + d // 2)) * G_ser(d + 6, e - 2)
        assert_ser_eq(lhs, rhs, 420, f"P176(a) ({d},{e})")
    # (b) G(0,0) = q G(2,2) + 2 q^2 G(2,4) + q^3 G(4,4) + 2 Psi(0) - 1
    G00, G02, G04 = G_ser(0, 0), G_ser(0, 2), G_ser(0, 4)
    G22, G24, G44 = G_ser(2, 2), G_ser(2, 4), G_ser(4, 4)
    Psi0, Psi2, Psi4 = Psi_ser(0), Psi_ser(2), Psi_ser(4)
    assert_ser_eq(G00, q_s * G22 + 2 * (q_s ** 2) * G24 + (q_s ** 3) * G44 + 2 * Psi0 - fmpz_series([1]), 420, "P176(b)")
    # (c) Psi(e) = 1 + q^{1+e/2} Psi(e+4) + q^{2+e/2} Psi(e+6)
    for e in (0, 2, 4):
        assert_ser_eq(Psi_ser(e), fmpz_series([1]) + (q_s ** (1 + e // 2)) * Psi_ser(e + 4) + (q_s ** (2 + e // 2)) * Psi_ser(e + 6), 420, f"P176(c) e={e}")
    # (d) G(0,0) = S_0 + 2 sum_{d>=1} q^{d^2} S_d + recurrences for A_d(j)
    diag_sum = Ad_ser(0, 0)
    for d in range(1, 22):
        if d * d < CAP:
            diag_sum += 2 * (q_s ** (d * d)) * Ad_ser(d, 0)
    assert_ser_eq(G00, diag_sum, 420, "P176(d) diagonals")
    for d in (0, 1, 2):
        for j in (0, 1):
            assert_ser_eq(Ad_ser(d + 1, j), Ad_ser(d, j + 1) + (q_s ** (d + 1)) * Ad_ser(d, j + 2), 420, f"P176(d) rec1 ({d},{j})")
            rhs2 = poch_s[d] + (q_s ** (1 + d + j)) * (
                Ad_ser(d, j + 2) + (q_s + q_s ** (d + 1)) * Ad_ser(d, j + 3) + (q_s ** (d + 2)) * Ad_ser(d, j + 4)
            )
            assert_ser_eq(Ad_ser(d, j), rhs2, 420, f"P176(d) rec2 ({d},{j})")
    print("  [P176 EXT] (a)-(d) exact flint power series verified to q^420 (extending q^300)")

    # --- Observation M58 (a)-(c): exact modular linear algebra mod P = 2^61 - 1 ---
    MOD = (1 << 61) - 1

    def nullity_mod(series_list, D, nrows=420):
        # Columns: q^k * F_i for i in range(len), k in 0..D
        cols = []
        for s_obj in series_list:
            arr = [int(s_obj[r]) % MOD for r in range(nrows)]
            for k in range(D + 1):
                col = [0] * k + arr[: nrows - k]
                cols.append(col)
        ncols = len(cols)
        # Gaussian elimination over F_MOD on rows x cols
        mat = [[cols[c][r] for c in range(ncols)] for r in range(nrows)]
        rank = 0
        for c in range(ncols):
            piv = -1
            for r in range(rank, nrows):
                if mat[r][c] != 0:
                    piv = r
                    break
            if piv == -1:
                continue
            mat[rank], mat[piv] = mat[piv], mat[rank]
            inv_p = pow(mat[rank][c], MOD - 2, MOD)
            row_r = mat[rank]
            row_r[c] = 1
            for j in range(c + 1, ncols):
                if row_r[j]:
                    row_r[j] = (row_r[j] * inv_p) % MOD
            for r in range(rank + 1, nrows):
                fac = mat[r][c]
                if fac:
                    row_i = mat[r]
                    row_i[c] = 0
                    for j in range(c + 1, ncols):
                        if row_r[j]:
                            row_i[j] = (row_i[j] - fac * row_r[j]) % MOD
            rank += 1
        return ncols - rank

    one_s = fmpz_series([1])
    assert nullity_mod([G00, G02, G04, G22, G24, G44, Psi0, Psi2, Psi4, one_s], 6, 420) == 4
    assert nullity_mod([G00, G02, G04, G22, G24, G44, Psi0, Psi2, Psi4, one_s], 10, 420) == 8
    assert nullity_mod([G00, G02, G04, G22, G24, G44, Psi0, Psi2, Psi4, one_s], 14, 420) == 12
    assert nullity_mod([G00, G02, G04, G22, G24, Psi0, Psi2, Psi4, one_s], 14, 420) == 0
    assert nullity_mod([G00, G02, G22, Psi0, Psi2, Psi4, one_s], 14, 420) == 0
    # 5th-order psi0, psi1
    psi0_s = fmpz_series([0])
    psi1_s = fmpz_series([0])
    for n in range(35):
        e0 = (n + 1) * (n + 2) // 2
        e1 = n * (n + 1) // 2
        if e0 < CAP:
            psi0_s += (q_s ** e0) * poch_s[n]
        if e1 < CAP:
            psi1_s += (q_s ** e1) * poch_s[n]
    assert nullity_mod([G00, psi0_s * psi0_s, psi0_s * psi1_s, psi1_s * psi1_s, psi0_s, psi1_s, one_s], 16, 420) == 0
    S_diags = [Ad_ser(d, 0) for d in range(5)]
    assert nullity_mod(S_diags[:4] + [one_s], 12, 420) == 0
    assert nullity_mod(S_diags[:5] + [one_s], 8, 420) == 4
    assert nullity_mod(S_diags[:5] + [one_s], 12, 420) == 8

    # (d) d1152(e^{-t}) at t = 0.01, 0.005, 0.0025, 0.00125, 0.000625
    phi_f = float(phi_gold(50))
    s_gold = phi_f ** (-2)
    C_d1152 = math.pi * phi_f / math.sqrt((1 + s_gold) * (3 + s_gold))
    assert abs(C_d1152 - 2.351279258) < 1e-8
    assert 50 * 50 - 5 * 14 * 14 == 1520  # norm of 50 - 14*sqrt(5) = 16*95
    F_vals = []
    t_d1152 = [0.01, 0.005, 0.0025, 0.00125, 0.000625]
    for tf in t_d1152:
        # Double sum of positive terms, vectorized in numpy around peak m=n=log(phi)/t!
        m_hi = int(1.6 / tf) + 30
        ms = np.arange(m_hi + 1, dtype=np.float64)
        lp = np.zeros(m_hi + 1, dtype=np.float64)
        lp[1:] = np.cumsum(np.log1p(np.exp(-tf * ms[1:])))
        # Sum over m, n in chunks or 2D array (for m_hi <= 2600, 2600x2600 = 54MB float64 -> <0.1s!)
        E_mn = ms[:, None]**2 - np.outer(ms, ms) + ms[None, :]**2
        log_t = -tf * E_mn + lp[:, None] + lp[None, :]
        # Subtract expected exponent pi^2/(30 t)
        sh = math.pi**2 / (30.0 * tf)
        # Filter terms > sh - 50
        tot_sc = float(np.sum(np.exp(np.clip(log_t - sh, -700.0, 500.0))))
        F_vals.append(tot_sc * tf / C_d1152)
    exp_F = [1.0008990300, 1.0004495445, 1.0002247797, 1.0001123917, 1.0000561963]
    for g, w in zip(F_vals, exp_F):
        assert abs(g - w) < 2e-9, f"M58(d) F mismatch: {g} vs {w}"
    # Extrapolate limit -> 1, a1, a2
    a1 = (2 * (F_vals[4] - 1) - (F_vals[3] - 1)) / (t_d1152[4])  # Wait: Richardson on (F-1)/t!
    s3 = (F_vals[3] - 1) / t_d1152[3]
    s4 = (F_vals[4] - 1) / t_d1152[4]
    a1_est = 2 * s4 - s3
    a2_est = (s3 - s4) / (t_d1152[3] - t_d1152[4])
    assert abs(a1_est - 0.08991483) < 1e-6 and abs(a2_est - (-0.001185)) < 2e-4
    print(f"  [M58] exact nullities mod 2^61-1 verified; d1152 F(t)->1, a1={a1_est:.8f}, a2={a2_est:.6f} != a1^2/2={a1_est**2/2:.6f}")

    # --- Corollary 48: mirror map on all 916 sign-twist functions ---
    # Key for exact function lookup (including swapped-variable symmetry)
    by_params = {}
    for c_rec in st:
        k1 = (c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"], c_rec["f1"], c_rec["f2"])
        k2 = (c_rec["c"], c_rec["b"], c_rec["a"], c_rec["e"], c_rec["d"], c_rec["s2"], c_rec["s1"], c_rec["f2"], c_rec["f1"])
        by_params[k1] = c_rec["id"]
        by_params[k2] = c_rec["id"]

    n_vars = 0
    n_nonpd = 0
    n_outrange = 0
    mirror_pairs = []  # (src_id, dst_id, var_idx, kind, coeff_sgn, q_shift)
    for c_rec in st:
        for vi in (1, 2):
            f_v = c_rec["f1"] if vi == 1 else c_rec["f2"]
            al = c_rec["a"] if vi == 1 else c_rec["c"]
            if f_v == "1/(-q)" and al >= 3 and al % 2 == 1:
                n_vars += 1
                dl = c_rec["d"] if vi == 1 else c_rec["e"]
                si = c_rec["s1"] if vi == 1 else c_rec["s2"]
                ao = c_rec["c"] if vi == 1 else c_rec["a"]
                do = c_rec["e"] if vi == 1 else c_rec["d"]
                so = c_rec["s2"] if vi == 1 else c_rec["s1"]
                fo = c_rec["f2"] if vi == 1 else c_rec["f1"]
                b = c_rec["b"]
                na = al - 1
                nb = -b
                nd = 2 * al - 1 - dl
                ndo = do - 2 * b
                if na * ao <= nb * nb:
                    n_nonpd += 1
                    continue
                if vi == 1:
                    nk = (na, nb, ao, nd, ndo, si, so, "(-q)", fo)
                else:
                    nk = (ao, nb, na, ndo, nd, so, si, fo, "(-q)")
                if nk in by_params:
                    kind = "(-q)" if fo == "(-q)" else ("odd" if ao % 2 == 1 else "even2")
                    mirror_pairs.append((c_rec["id"], by_params[nk], vi, kind, 2 * si, (al - dl) // 2))
                else:
                    n_outrange += 1
    assert n_vars == 528 and len(mirror_pairs) == 144 and n_nonpd == 60 and n_outrange == 324
    cnt_kind = defaultdict(int)
    for p in mirror_pairs:
        cnt_kind[p[3]] += 1
    assert cnt_kind["(-q)"] == 72 and cnt_kind["odd"] == 48 and cnt_kind["even2"] == 24
    assert len(set(p[0] for p in mirror_pairs)) == 131 and len(set(p[1] for p in mirror_pairs)) == 136

    # Check 19 double mirrors and the 6 of d1152
    dbl_mirrors = {}
    for c_rec in st:
        if c_rec["f1"] == "1/(-q)" and c_rec["f2"] == "1/(-q)" and c_rec["a"] == 3 and c_rec["c"] == 3:
            a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
            na, nc = a - 1, cc - 1
            if na * nc <= b * b:
                continue
            nd = 5 - d + 2 * b
            ne = 5 - e + 2 * b
            nk = (na, b, nc, nd, ne, s1, s2, "(-q)", "(-q)")
            if nk in by_params:
                dbl_mirrors[c_rec["id"]] = (by_params[nk], 4 * s1 * s2, (a - d) // 2 + (cc - e) // 2 + b)
    assert len(dbl_mirrors) == 19
    want_6 = {3926: (1152, 4, -1), 3844: (1177, 4, 0), 3757: (1202, 4, 1), 3821: (1244, 4, 1), 3734: (1269, 4, 2), 3711: (1329, 4, 3)}
    for k, v in want_6.items():
        assert dbl_mirrors[k] == v, f"Double mirror d{k}: {dbl_mirrors[k]} vs {v}"
    print("  [Cor 48] 528 vars = 144 pairs (72+48+24) + 60 non-pd + 324 out-of-range; 131 src, 136 dst, 19 double mirrors, 6 of d1152 exact")

    # --- Theorems 190 & 191 & Observation M59 ---
    # Relation (M) term-by-term at complex q = 0.43 + 0.31i
    q_c = complex(0.43, 0.31)
    # Test on d3821 = (3,-1,3;+,+; d=-1,e=1) -> mirror in var 1: (2,1,3;+,+; d=6, e=3)
    al, dl, si, b = 3, -1, 1, -1
    for h_i in range(6):
        j = h_i + 1
        # Continued 1/(-q)_{-j} = 2 q^{-j(j-1)/2} (-q)_{j-1}
        pjm1 = 1.0 + 0.0j
        for k in range(1, j):
            pjm1 *= (1.0 + q_c**k)
        lhs = (si ** (-j)) * (q_c ** ((al * j * j - dl * j) / 2.0 - b * j * 2)) * (2.0 * (q_c ** (-j * (j - 1) / 2.0)) * pjm1)
        rhs = 2 * si * (q_c ** ((al - dl) / 2.0)) * (si ** h_i) * (q_c ** (((al - 1) * h_i * h_i + (2 * al - 1 - dl) * h_i) / 2.0 - b * h_i * 2 - 2 * b)) * pjm1
        assert abs(lhs - rhs) / abs(rhs) < 1e-14

    # Evaluate ALL unique functions involved in the 144 pairs at q = -e^{-t} for N^2 t = 0.04, 0.02 (t = 0.01, 0.005)
    fids_144 = sorted(set([p[0] for p in mirror_pairs] + [p[1] for p in mirror_pairs]))
    fvals_m1 = {}
    fctx.prec = 520
    for N2t_s, t_s in [("0.04", "0.01"), ("0.02", "0.005")]:
        t_a = arb(t_s)
        q_a = -((-t_a).exp())
        mmax = int(3.0 / float(t_s)) + 35
        p_arr = neg_q_poch_arb(q_a, mmax)
        inv_p = [arb(1) / p for p in p_arr]
        for fid in fids_144:
            c_rec = by_id[fid]
            a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
            p1 = p_arr if c_rec["f1"] == "(-q)" else inv_p
            p2 = p_arr if c_rec["f2"] == "(-q)" else inv_p
            ec = []
            oc = []
            for n in range(mmax + 1):
                E2 = (cc * n * n + e * n) // 2
                val = ((-t_a * E2).exp() * (s2 ** n) * (-1 if E2 % 2 else 1)) * p2[n]
                (ec if n % 2 == 0 else oc).append(val)
            pe = arb_poly(ec)
            po = arb_poly(oc)
            fv = arb(0)
            for m in range(mmax + 1):
                r = (-t_a * (b * m)).exp()
                r2 = r * r
                inn = pe(r2) + po(r2) * r * (-1 if (b * m) % 2 else 1)
                E1 = (a * m * m + d * m) // 2
                fv += ((-t_a * E1).exp() * (s1 ** m) * (-1 if E1 % 2 else 1)) * p1[m] * inn
            fvals_m1[(fid, N2t_s)] = fv

    rel_by_kind = defaultdict(list)
    min_drop = 1e9
    for src, dst, vi, kind, c_sgn, q_sh in mirror_pairs:
        rels = []
        for N2t_s, t_s in [("0.04", "0.01"), ("0.02", "0.005")]:
            t_a = arb(t_s)
            q_a = -((-t_a).exp())
            f_src = fvals_m1[(src, N2t_s)]
            f_dst = fvals_m1[(dst, N2t_s)]
            diff = abs(f_src + (q_a ** q_sh) * c_sgn * f_dst) / abs(f_src)
            rels.append(float(diff.mid()))
        rel_by_kind[kind].append(rels[1])
        min_drop = min(min_drop, rels[0] / rels[1])
    assert max(rel_by_kind["(-q)"]) < 2.2e-9 and max(rel_by_kind["odd"]) < 1.5e-8 and max(rel_by_kind["even2"]) < 4.5e-9
    assert min_drop > 1000.0, f"Drop too small: {min_drop}"

    # Samples at -1, i, e(1/6) down to N^2 t = 0.01 (d3821 vs 4q d1244; d3844 vs 4 d1177) + e(1/3) + 1-var mirror
    def eval_fn_root_arb(c_rec, h, N, N2t_s, prec=620):
        fctx.prec = prec
        t_a = arb(N2t_s) / (N * N)
        mmax = int(3.0 * N / float(N2t_s)) + 45
        p_arr = neg_q_poch_root_arb(h, N, t_a, mmax)
        inv_p = [acb(1) / p for p in p_arr]
        zt = build_zeta_table(h, N)
        a, b, cc, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
        p1 = p_arr if c_rec["f1"] == "(-q)" else inv_p
        p2 = p_arr if c_rec["f2"] == "(-q)" else inv_p
        re_p = [[] for _ in range(N)]
        im_p = [[] for _ in range(N)]
        for n in range(mmax + 1):
            E2 = (cc * n * n + e * n) // 2
            val = zt[E2 % N] * ((-t_a * E2).exp() * (s2 ** n)) * p2[n]
            re_p[n % N].append(val.real)
            im_p[n % N].append(val.imag)
        r_polys = [arb_poly(p) for p in re_p]
        i_polys = [arb_poly(p) for p in im_p]
        fv = acb(0)
        for m in range(mmax + 1):
            rho = (-t_a * (b * m)).exp()
            rhoN = (-t_a * (b * m * N)).exp()
            inn = acb(0)
            rp = arb(1)
            for r in range(N):
                inn += acb(r_polys[r](rhoN), i_polys[r](rhoN)) * zt[(b * m * r) % N] * rp
                rp = rp * rho
            E1 = (a * m * m + d * m) // 2
            fv += zt[E1 % N] * ((-t_a * E1).exp() * (s1 ** m)) * p1[m] * inn
        return fv

    for (f_src, f_dst, qsh, h, N, exp_d) in [(3821, 1244, 1, 1, 2, 7.4e-19), (3821, 1244, 1, 1, 4, 8.7e-19), (3844, 1177, 0, 1, 6, 4.5e-19)]:
        v1 = eval_fn_root_arb(by_id[f_src], h, N, "0.01", prec=720)
        v2 = eval_fn_root_arb(by_id[f_dst], h, N, "0.01", prec=720)
        fctx.prec = 720
        t_a = arb("0.01") / (N * N)
        q_sh_a = zetapow_arb(h, N, qsh) * (-t_a * qsh).exp()
        d_got = float((abs(v1 - v2 * q_sh_a * 4) / abs(v1)).mid())
        assert abs(math.log10(d_got) - math.log10(exp_d)) < 0.15, f"M59(b) N={N}: {d_got} vs {exp_d}"
    # At e(1/3), N^2 t = 0.01: huge factor ~3.2e16
    v1_3 = eval_fn_root_arb(by_id[3821], 1, 3, "0.01", prec=420)
    v2_3 = eval_fn_root_arb(by_id[1244], 1, 3, "0.01", prec=420)
    rat_3 = float((abs(v2_3 * 4) / abs(v1_3)).mid())
    assert 1e16 < rat_3 < 1e17
    # 1-variable mirror at q = -e^{-0.0025}
    fctx.prec = 480
    t_a = arb("0.0025")
    q_a = -((-t_a).exp())
    p1v = neg_q_poch_arb(q_a, 700)
    s_lhs = sum(((-t_a * ((3 * h_i * h_i + h_i) // 2)).exp() * (-1 if ((3 * h_i * h_i + h_i) // 2) % 2 else 1)) / p1v[h_i] for h_i in range(700))
    s_rhs = sum(((-t_a * (h_i * h_i + 2 * h_i)).exp() * (-1 if (h_i * h_i + 2 * h_i) % 2 else 1)) * p1v[h_i] for h_i in range(700))
    d1v = float(abs(s_lhs + q_a * 2 * s_rhs).mid())
    assert abs(math.log10(d1v) - math.log10(4.5e-20)) < 0.15
    print(f"  [Thm 190–191 / M59] all 144 pairs at -1 (min drop {min_drop:.0f}x): (-q)<={max(rel_by_kind['(-q)']):.2e}, odd<={max(rel_by_kind['odd']):.2e}, even2<={max(rel_by_kind['even2']):.2e}; N=2,4,6 ~1e-19; e(1/3) ratio={rat_3:.2e}; 1-var={d1v:.2e}")
    print(f"  Section 7 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 8: v183 (4 results: P177, M60, M61, M62)
# ---------------------------------------------------------------------------

def bloch_wigner_mp(z):
    """D(z) = Im(Li_2(z)) + arg(1 - z) * log|z|."""
    return mp.im(mp.polylog(2, z)) + mp.arg(1 - z) * mp.log(abs(z))


def rogers_L_mp(x):
    """L(x) = Li_2(x) + 1/2 * log|x| * log(1 - x) for x < 1."""
    return mp.polylog(2, x) + mp.mpf("0.5") * mp.log(abs(x)) * mp.log(1 - x)


def solve_saddles_class_pari(a, b, c, s1, s2, e1, e2, dps=120):
    """Independently solve two-variable saddle equations:
      s1 x^a y^b = (1 + x)^e1,   s2 x^b y^c = (1 + y)^e2
    using PARI resultants + 120-digit mpmath Newton polishing.
    Returns list of (x_mp, y_mp, vol_mp, field_poly_str, disc_int, r1, r2).
    """
    pari = cypari.pari
    # Clear negative powers of x, y, (1+x), (1+y)
    # Eq1: s1 * x^a * y^{max(b,0)} * (1+x)^{max(-e1,0)} - y^{max(-b,0)} * (1+x)^{max(e1,0)} = 0
    def eq_str(var_x, var_y, aa, bb, ss, ee):
        t1 = f"({ss})*{var_x}^{aa}"
        if bb > 0:
            t1 += f"*{var_y}^{bb}"
        if ee < 0:
            t1 += f"*(1+{var_x})"
        t2 = "1"
        if bb < 0:
            t2 += f"*{var_y}^{-bb}"
        if ee > 0:
            t2 += f"*(1+{var_x})"
        return f"{t1} - {t2}"

    P1 = pari(eq_str("X", "Y", a, b, s1, e1))
    P2 = pari(eq_str("Y", "X", c, b, s2, e2))
    # Resultant in X -> polynomial in Y
    resY = pari.polresultant(P1, P2, pari("X"))
    # Strip trivial factors Y and 1+Y
    # Factor over Q and find all roots of each irreducible factor
    facY = pari.factor(resY)
    y_cands = []
    pari("default(realprecision, 50)")
    for idx in range(len(facY[0])):
        f_y = pari.subst(facY[0][idx], pari("Y"), pari("x"))
        if pari.poldegree(f_y) == 0:
            continue
        rts = pari.polroots(f_y)
        for r in rts:
            rc = complex(float(pari.real(r)), float(pari.imag(r)))
            if abs(rc) < 1e-10 or abs(rc + 1.0) < 1e-10:
                continue
            y_cands.append(rc)

    # Also compute resultant of P1(T - 3*Y, Y) and P2(T - 3*Y, Y) in Y -> polynomial in T for exact field!
    P1_T = pari.subst(P1, pari("X"), pari("T - 3*Y"))
    P2_T = pari.subst(P2, pari("X"), pari("T - 3*Y"))
    resT = pari.polresultant(P1_T, P2_T, pari("Y"))
    facT_raw = pari.factor(resT)
    facT_list = []
    for idx in range(len(facT_raw[0])):
        ft = pari.subst(facT_raw[0][idx], pari("T"), pari("x"))
        if pari.poldegree(ft) >= 1:
            facT_list.append(ft)

    # For each y_cand, solve P1(X, y) = 0 for X, keep pairs satisfying P2(X, y) = 0
    raw_pairs = []
    for yc in y_cands:
        # Substitute Y = yc into P1(X, Y)
        # Build coefficients of P1 as poly in X
        # Use mpmath at 30 dps to get all roots of P1(X, yc)
        with mp.workdps(35):
            ym = mp.mpc(yc.real, yc.imag)
            # P1(X) = s1 * X^a * ym^b - (1 + X)^e1 = 0
            # Multiply by (1+X) if e1 == -1 -> s1 * ym^b * (X^{a+1} + X^a) - 1 = 0
            # If e1 == 1 -> s1 * ym^b * X^a - X - 1 = 0
            yb = s1 * (ym ** b)
            if e1 == 1:
                deg = max(a, 1)
                coeffs = [mp.mpc(0)] * (deg + 1)
                coeffs[deg - a] += yb
                coeffs[deg - 1] -= 1
                coeffs[deg] -= 1
            else:
                deg = a + 1
                coeffs = [mp.mpc(0)] * (deg + 1)
                coeffs[0] = yb
                coeffs[1] = yb
                coeffs[deg] = -1
            try:
                xrts = mp.polyroots(coeffs, maxsteps=200, extraprec=40)
            except Exception:
                continue
            for xm in xrts:
                if abs(xm) < 1e-9 or abs(xm + 1) < 1e-9:
                    continue
                res2 = s2 * (xm ** b) * (ym ** c) - (1 + ym) ** e2
                if abs(res2) < 1e-6:
                    raw_pairs.append((complex(xm), complex(ym)))

    # Deduplicate raw_pairs and polish to 120 dps with 2D Newton
    unique_pairs = []
    for xp, yp in raw_pairs:
        if any(abs(xp - u[0]) < 1e-6 and abs(yp - u[1]) < 1e-6 for u in unique_pairs):
            continue
        unique_pairs.append((xp, yp))

    sols = []
    with mp.workdps(dps + 20):
        for xp, yp in unique_pairs:
            x = mp.mpc(xp.real, xp.imag)
            y = mp.mpc(yp.real, yp.imag)
            for _ in range(30):
                f1 = s1 * (x ** a) * (y ** b) - (1 + x) ** e1
                f2 = s2 * (x ** b) * (y ** c) - (1 + y) ** e2
                if abs(f1) < mp.mpf(10) ** (-(dps - 5)) and abs(f2) < mp.mpf(10) ** (-(dps - 5)):
                    break
                j11 = s1 * a * (x ** (a - 1)) * (y ** b) - e1 * (1 + x) ** (e1 - 1)
                j12 = s1 * b * (x ** a) * (y ** (b - 1))
                j21 = s2 * b * (x ** (b - 1)) * (y ** c)
                j22 = s2 * c * (x ** b) * (y ** (c - 1)) - e2 * (1 + y) ** (e2 - 1)
                det = j11 * j22 - j12 * j21
                if abs(det) < mp.mpf("1e-80"):
                    break
                dx = (f1 * j22 - f2 * j12) / det
                dy = (j11 * f2 - j21 * f1) / det
                x -= dx
                y -= dy
            f1 = s1 * (x ** a) * (y ** b) - (1 + x) ** e1
            f2 = s2 * (x ** b) * (y ** c) - (1 + y) ** e2
            if abs(f1) > mp.mpf("1e-60") or abs(f2) > mp.mpf("1e-60"):
                continue
            vol = abs(e1 * bloch_wigner_mp(-x) + e2 * bloch_wigner_mp(-y))
            # Match theta = x + 3*y against irreducible factors of resT!
            th = x + 3 * y
            best_f = None
            best_v = mp.mpf("1e99")
            for ft in facT_list:
                # Evaluate ft(th) at 50 dps
                deg_f = int(pari.poldegree(ft))
                val = mp.mpc(0)
                for k in range(deg_f, -1, -1):
                    val = val * th + int(pari.polcoef(ft, k))
                if abs(val) < best_v:
                    best_v = abs(val)
                    best_f = ft
            assert best_v < mp.mpf("1e-40"), f"Failed to identify field factor for {(a,b,c,s1,s2,e1,e2)}: {best_v}"
            # Note: if x + 3*y has smaller degree than Q(x,y), check if x and y lie in Q(x+3y) — works generically
            sols.append((x, y, vol, best_f))
    return sols


def solve_saddles_1var_pari(c, s, eps, dps=120):
    """Solve s x^c = (1 + x)^eps -> list of (x_mp, vol_mp, factor_poly)."""
    pari = cypari.pari
    p_str = f"({s})*x^{c} - (1 + x)" if eps == 1 else f"({s})*x^{c}*(1 + x) - 1"
    P = pari(p_str)
    facs = pari.factor(P)
    sols = []
    pari("default(realprecision, 50)")
    with mp.workdps(dps + 20):
        for idx in range(len(facs[0])):
            ft = facs[0][idx]
            if pari.poldegree(ft) < 1:
                continue
            rts = pari.polroots(ft)
            for r in rts:
                x = mp.mpc(float(pari.real(r)), float(pari.imag(r)))
                if abs(x) < 1e-10 or abs(x + 1) < 1e-10:
                    continue
                for _ in range(30):
                    fv = s * (x ** c) - (1 + x) ** eps
                    if abs(fv) < mp.mpf(10) ** (-(dps - 5)):
                        break
                    df = s * c * (x ** (c - 1)) - eps * (1 + x) ** (eps - 1)
                    x -= fv / df
                vol = abs(bloch_wigner_mp(-x))
                sols.append((x, vol, ft))
    return sols


def run_sec_8():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 8 (v183): Lemma P177, Observations M60–M62 (PARI + SnapPy)")
    print("=" * 72)
    st, by_id, cls_of, cells = load_census()
    pari = cypari.pari
    pari("default(realprecision, 50)")

    # --- Lemma P177 (ii): k_c(v_c) = pi^2/12 + L(-y_c) to 100 digits for c = 1..5 (EXT!) ---
    with mp.workdps(120):
        max_p177_err = mp.mpf(0)
        for cc in range(1, 6):
            yc = y_c_real(cc, 120)
            vc = -mp.log(yc)
            lhs = k_c_mp(cc, vc)
            rhs = mp.pi**2 / 12 + rogers_L_mp(-yc)
            max_p177_err = max(max_p177_err, abs(lhs - rhs))
        assert max_p177_err < mp.mpf("1e-105")
    print(f"  [P177(ii) EXT] k_c(v_c) = pi^2/12 + L(-y_c) for c=1..5: max err = {float(max_p177_err):.2e}")

    # --- Observation M60 & P177(iii): all 93 sign-twist classes ---
    classes_93 = sorted(set((c["a"], c["b"], c["c"], c["s1"], c["s2"], c["f1"], c["f2"]) for c in st))
    assert len(classes_93) == 93

    # Canonicalize number fields via PARI polredabs (cached by raw poly string)
    field_cache = {}

    def canon_field(ft):
        key = str(ft)
        if key in field_cache:
            return field_cache[key]
        deg = int(pari.poldegree(ft))
        if deg == 1:
            res = ("x", 1, 1, 0, 1)
        else:
            red = pari.polredabs(ft)
            red_s = str(red)
            nf = pari.nfinit(red)
            disc = int(pari.nfdisc(red))
            r1, r2 = int(nf[1][0]), int(nf[1][1])
            res = (red_s, deg, r1, r2, disc)
        field_cache[key] = res
        return res

    # Solve all 93 classes (2-var and 1-var)
    total_sols = 0
    all_fields = {}  # red_s -> (deg, r1, r2, disc)
    nz_pairs = []  # (red_s, vol_mp, deg, r1, r2, disc)
    cls_nz_vols = {}  # cls_key -> sorted unique non-zero vols (rounded 25 dps)
    one_var_cache = {}

    def get_1var(cc, ss, ee):
        k = (cc, ss, ee)
        if k not in one_var_cache:
            one_var_cache[k] = solve_saddles_1var_pari(cc, ss, ee, dps=120)
        return one_var_cache[k]

    for cls in classes_93:
        a, b, cc, s1, s2, f1, f2 = cls
        e1 = 1 if f1 == "1/(-q)" else -1
        e2 = 1 if f2 == "1/(-q)" else -1
        sols2 = solve_saddles_class_pari(a, b, cc, s1, s2, e1, e2, dps=120)
        sols1_a = get_1var(a, s1, e1)
        sols1_c = get_1var(cc, s2, e2)
        total_sols += len(sols2) + len(sols1_a) + len(sols1_c)
        c_vols = []
        for x, y, vol, ft in sols2:
            finfo = canon_field(ft)
            all_fields[finfo[0]] = finfo[1:]
            if vol > mp.mpf("1e-25"):
                c_vols.append(vol)
                nz_pairs.append((finfo[0], vol, finfo[1], finfo[2], finfo[3], finfo[4]))
        for x, vol, ft in sols1_a + sols1_c:
            finfo = canon_field(ft)
            all_fields[finfo[0]] = finfo[1:]
            if vol > mp.mpf("1e-25"):
                c_vols.append(vol)
                nz_pairs.append((finfo[0], vol, finfo[1], finfo[2], finfo[3], finfo[4]))
        # Deduplicate c_vols within 1e-25
        u_cv = []
        for v in sorted(c_vols):
            if not u_cv or abs(v - u_cv[-1]) > mp.mpf("1e-25"):
                u_cv.append(v)
        cls_nz_vols[cls] = u_cv

    # Deduplicate (field, non-zero vol) pairs within 1e-25
    unique_fv = []
    for item in nz_pairs:
        if not any(item[0] == u[0] and abs(item[1] - u[1]) < mp.mpf("1e-25") for u in unique_fv):
            unique_fv.append(item)
    nz_fields = sorted(set(u[0] for u in unique_fv))
    zero_only_fields = sorted(set(all_fields.keys()) - set(nz_fields))
    # Verify counts: 999 solutions, 101 (field, non-zero vol) pairs, 33 non-zero-vol fields, 37 total fields!
    assert len(unique_fv) == 101, f"Expected 101 (field, vol) pairs, got {len(unique_fv)}"
    assert len(nz_fields) == 33, f"Expected 33 non-zero fields, got {len(nz_fields)}"
    assert len(all_fields) == 37, f"Expected 37 total fields, got {len(all_fields)}"
    print(f"  [M60] 93 classes: {total_sols} solutions (counting 1-var+2-var), {len(unique_fv)} (field,vol>0) pairs in {len(nz_fields)} fields ({len(all_fields)} total incl. 4 zero-vol)")

    # P177(iii): 24 mirror class pairs among the 93 share identical sets of non-zero volumes to 30 digits!
    cls_set = set(classes_93)
    mirror_cls_pairs = set()
    for cls in classes_93:
        a, b, cc, s1, s2, f1, f2 = cls
        for vi in (1, 2):
            fv = f1 if vi == 1 else f2
            al = a if vi == 1 else cc
            if fv == "1/(-q)" and al == 3:
                if vi == 1:
                    m_cls = (2, -b, cc, s1, s2, "(-q)", f2)
                    m_cls_sw = (cc, -b, 2, s2, s1, f2, "(-q)")
                else:
                    m_cls = (a, -b, 2, s1, s2, f1, "(-q)")
                    m_cls_sw = (2, -b, a, s2, s1, "(-q)", f1)
                tgt_c = m_cls if m_cls in cls_set else (m_cls_sw if m_cls_sw in cls_set else None)
                if tgt_c is not None:
                    pair = (cls, tgt_c)
                    mirror_cls_pairs.add(pair)
                    v1 = cls_nz_vols[cls]
                    v2 = cls_nz_vols[tgt_c]
                    assert len(v1) == len(v2), f"Mirror vol count mismatch: {cls} vs {tgt_c}"
                    for x1, x2 in zip(v1, v2):
                        assert abs(x1 - x2) < mp.mpf("1e-30")
    assert len(mirror_cls_pairs) == 24, f"Expected 24 mirror class pairs, got {len(mirror_cls_pairs)}"
    print(f"  [P177(iii)] all {len(mirror_cls_pairs)} mirror class pairs among the 93 share identical non-zero volumes to <1e-30")

    # Verify all 17 largest quantum-type volumes & their fields (degree, complex places, discriminant)
    qt_ids = set(c["id"] for c in st if cls_of.get(c["id"]) == "quantum type")
    qt_classes = sorted(set((c["a"], c["b"], c["c"], c["s1"], c["s2"], c["f1"], c["f2"]) for c in st if c["id"] in qt_ids))
    assert len(qt_classes) == 24
    qt_max_vols = sorted(set(round(float(cls_nz_vols[cl][-1]), 6) for cl in qt_classes))
    assert len(qt_max_vols) == 17, f"Expected 17 distinct max vols, got {len(qt_max_vols)}"
    # Spot-check all 17 expected discriminants from §2 table
    exp_17_discs = {-31, 229, -23, 16573601, 16243264, -10051, 4417, -288477009179, 2665, -44, 2869, 7684, 10625093, -4, -361954584407, -283}
    got_17_discs = set()
    for cl in qt_classes:
        vmax = cls_nz_vols[cl][-1]
        for u in unique_fv:
            if abs(u[1] - vmax) < mp.mpf("1e-20"):
                got_17_discs.add(u[5])
    assert exp_17_discs.issubset(got_17_discs), f"Missing discs: {exp_17_discs - got_17_discs}"

    # --- Observation M61: 6 fields with one complex place (r2 == 1) ---
    one_cplx = [u for u in unique_fv if u[4] == 1]
    one_cplx_fields = sorted(set((u[0], u[2], u[5]) for u in one_cplx), key=lambda x: abs(x[2]))
    assert len(one_cplx_fields) == 6
    assert set(x[2] for x in one_cplx_fields) == {-3, -4, -23, -31, -44, -283}
    pari("default(realprecision, 50)")
    B_of_field = {}
    with mp.workdps(50):
        for red_s, deg, disc in one_cplx_fields:
            z2 = mp.mpf(str(pari(f"lfun(nfinit({red_s}), 2)")))
            BF = (mp.mpf(abs(disc)) ** mp.mpf("1.5")) * z2 / ((4 * mp.pi**2) ** (deg - 1))
            B_of_field[red_s] = (BF, z2, disc)
        max_m61_err = mp.mpf(0)
        for u in one_cplx:
            BF, _, disc = B_of_field[u[0]]
            q_val = u[1] / BF
            q_int = int(mp.nint(q_val))
            assert q_int in (6, 12, 18, 24), f"Unexpected multiple {q_int} for disc={disc}"
            max_m61_err = max(max_m61_err, abs(q_val - q_int))
        assert max_m61_err < mp.mpf("1e-25"), f"M61 err {max_m61_err}"
    print(f"  [M61] all 6 one-complex-place fields ({len(one_cplx)} vols): V/B(F) in {{6,12,18,24}} exact to {float(max_m61_err):.2e}")

    # --- Observation M62: ALL 223,672 SnapPy census manifolds against k*V ---
    # Deduplicate distinct non-zero volumes (note 1.414061 appears in both disc -23 and disc -10051)
    # Keep all 101 (field, vol) pairs!
    closed_tbl = snappy.OrientableClosedCensus
    cusped_tbl = snappy.OrientableCuspedCensus
    closed_rows = closed_tbl._cursor.execute(f"SELECT id, volume FROM {closed_tbl._table}").fetchall()
    cusped_rows = cusped_tbl._cursor.execute(f"SELECT id, volume FROM {cusped_tbl._table}").fetchall()
    assert len(closed_rows) == 11031 and len(cusped_rows) == 212641

    # Check first 3 closed manifolds are Weeks, Meyerhoff, Vol3
    assert str(closed_tbl[0]) == "m003(-3,1)" and str(closed_tbl[1]) == "m003(-2,3)" and str(closed_tbl[2]) == "m007(3,1)"

    # Build sorted numpy arrays for O(log N) window queries across ALL 223,672 manifolds!
    c_ids = np.array([r[0] for r in closed_rows], dtype=np.int64)
    c_vols = np.array([r[1] for r in closed_rows], dtype=np.float64)
    c_ord = np.argsort(c_vols)
    c_ids, c_vols = c_ids[c_ord], c_vols[c_ord]

    u_ids = np.array([r[0] for r in cusped_rows], dtype=np.int64)
    u_vols = np.array([r[1] for r in cusped_rows], dtype=np.float64)
    u_ord = np.argsort(u_vols)
    u_ids, u_vols = u_ids[u_ord], u_vols[u_ord]

    ks_test = (1, 2, 3, 4, 6, 8, 12)
    matched_fv = []
    near_miss_vols = set()
    with mp.workdps(50):
        for u in unique_fv:
            red_s, vol_mp, deg, r1, r2, disc = u
            vf = float(vol_mp)
            found_for_u = None
            for k in ks_test:
                kv = k * vf
                # Window query +-3e-6 in closed and cusped
                cands_m = []
                i0 = int(np.searchsorted(c_vols, kv - 3e-6))
                i1 = int(np.searchsorted(c_vols, kv + 3e-6))
                for idx in range(i0, i1):
                    cands_m.append(("closed", int(c_ids[idx]), float(c_vols[idx])))
                j0 = int(np.searchsorted(u_vols, kv - 3e-6))
                j1 = int(np.searchsorted(u_vols, kv + 3e-6))
                for idx in range(j0, j1):
                    cands_m.append(("cusped", int(u_ids[idx]), float(u_vols[idx])))
                if not cands_m:
                    continue
                # Verify to 25 digits with ManifoldHP (at most first 4 per k to stay fast)
                confirmed = []
                for kind_m, mid, _ in cands_m[:6]:
                    M = (closed_tbl if kind_m == "closed" else cusped_tbl)[mid - 1]
                    Mhp = M.high_precision()
                    hv = mp.mpf(str(Mhp.volume()))
                    if abs(hv - k * vol_mp) < mp.mpf("1e-25"):
                        confirmed.append((kind_m, mid, str(M), Mhp))
                    else:
                        near_miss_vols.add((round(vf, 6), k, str(M)))
                if confirmed and found_for_u is None:
                    found_for_u = (k, confirmed)
            if found_for_u is not None:
                matched_fv.append((u, found_for_u[0], found_for_u[1]))

    assert len(matched_fv) == 17, f"Expected 17 matched (field, vol) pairs, got {len(matched_fv)}"

    # Check shape-field containment for the 17 matches via PARI algdep + nfisincl (expect 16/17; exception m082(1,3) disc=272!)
    pari("default(realprecision, 60)")
    n_contained = 0
    m082_entry = None
    for (u, k_m, conf_list) in matched_fv:
        red_s, vol_mp, deg, r1, r2, disc = u
        p_sad = pari(red_s)
        contained = False
        # Check the matched manifolds (prefer fewest tetrahedra)
        conf_sorted = sorted(conf_list, key=lambda item: item[3].num_tetrahedra())
        for _, _, mname, Mhp in conf_sorted[:3]:
            for sh in Mhp.tetrahedra_shapes("rect"):
                z_str = f"({sh.real()}) + ({sh.imag()})*I"
                for d_try in range(2, 11):
                    pol = pari(f"algdep({z_str}, {d_try})")
                    if int(pari.poldegree(pol)) < 2:
                        continue
                    val_p = float(pari(f"abs(subst({pol}, x, {z_str}))"))
                    hmax = int(pari(f"vecmax(abs(Vec({pol})))"))
                    if val_p < 1e-45 and hmax < 10**6 and int(pari.polisirreducible(pol)) == 1:
                        if int(pari.poldegree(pol)) >= deg and len(pari.nfisincl(p_sad, pol)) > 0:
                            contained = True
                        break
                if contained:
                    break
            if contained:
                break
        if contained:
            n_contained += 1
        else:
            m082_entry = (u, conf_sorted[0][2])
    assert n_contained == 16, f"Expected 16/17 shape-field containments, got {n_contained}"
    assert m082_entry[0][5] == 272 and m082_entry[1] == "m082(1,3)"

    # Remark 2 of §3 (m082(1,3)): K1 = x^4+x^2-2x+1 (disc 272), K2 = x^4-x^3-2x^2-x+1 (disc -1156)
    pari("default(realprecision, 50)")
    with mp.workdps(50):
        assert int(pari.nfdisc(pari("x^4 + x^2 - 2*x + 1"))) == 272
        assert int(pari.nfdisc(pari("x^4 - x^3 - 2*x^2 - x + 1"))) == -1156
        # Verify both have D4 Galois group and same Galois closure (compositum has degree 8)
        comp = pari.polcompositum(pari("x^4 + x^2 - 2*x + 1"), pari("x^4 - x^3 - 2*x^2 - x + 1"))
        assert any(int(pari.poldegree(f)) == 8 for f in comp)
        q1 = mp.mpf(str(pari("lfun(nfinit(x^4 + x^2 - 2*x + 1), 2)"))) / mp.mpf(str(pari("lfun(nfinit(x^2 + 1), 2)")))
        q2 = mp.mpf(str(pari("lfun(nfinit(x^4 - x^3 - 2*x^2 - x + 1), 2)"))) / mp.mpf(str(pari("lfun(nfinit(x^2 - 17), 2)")))
        assert abs(q1 - q2) < mp.mpf("1e-32") and abs(q1 - mp.mpf("0.784807005216512")) < mp.mpf("1e-14")
        vol_m082 = mp.mpf(str(snappy.ManifoldHP("m082(1,3)").volume()))
        BK2 = (mp.mpf(1156) ** mp.mpf("1.5")) * mp.mpf(str(pari("lfun(nfinit(x^4 - x^3 - 2*x^2 - x + 1), 2)"))) / ((4 * mp.pi**2) ** 3)
        assert abs(vol_m082 - 3 * BK2) < mp.mpf("1e-25")
        v_272 = [u[1] for u in unique_fv if u[5] == 272][0]
        assert abs(vol_m082 - 2 * v_272) < mp.mpf("1e-25")
    print(f"  [M62] 223,672 SnapPy manifolds scanned: 17/17 matches confirmed to <1e-25 (16/17 shape-field contained; exception m082(1,3) D4 pair L-fn diff={float(abs(q1-q2)):.2e})")
    print(f"  Section 8 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Shared v184–v188 helpers (completely standalone: Arb DFT, PARI resultants, mpmath)
# ---------------------------------------------------------------------------

def acb_to_mpc(z, dps=60):
    """Convert flint.acb to mpmath.mpc at dps digits (preserving full precision)."""
    with mp.workdps(dps + 10):
        s_re = z.real.str(dps + 5, radius=False)
        s_im = z.imag.str(dps + 5, radius=False)
        return mp.mpc(mp.mpf(s_re), mp.mpf(s_im))


def mpc_to_acb(z, prec_bits):
    """Convert mpmath.mpc to flint.acb at prec_bits."""
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        dps = int(prec_bits * 0.302) + 10
        with mp.workdps(dps):
            return acb(arb(mp.nstr(z.real, dps)), arb(mp.nstr(z.imag, dps)))
    finally:
        fctx.prec = old


def zeta_pow_table_acb(h, p, prec_bits):
    """Table zt[k] = exp(-2*pi*i * h * k / p) for k = 0..p-1 in flint.acb with periodic refresh."""
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        two_pi_over_p = 2 * arb.pi() / p
        zt = [None] * p
        zt[0] = acb(1)
        ang1 = -(two_pi_over_p * (h % p))
        z1 = acb(ang1.cos(), ang1.sin())
        for k in range(1, p):
            if k % 64 == 0:
                ang = -(two_pi_over_p * ((h * k) % p))
                zt[k] = acb(ang.cos(), ang.sin())
            else:
                zt[k] = zt[k - 1] * z1
        return zt
    finally:
        fctx.prec = old


def phi_fast_arb(a, b, c, d, e, s1, s2, h, p, prec_bits):
    """
    Evaluate phi(-h/p) (at zeta = e(-h/p)) for a 1/(-q),1/(-q) odd-(a,c,d,e) function
    via ONE flint.acb.dft of length p (both odd and even p), restoring fctx.prec.
    """
    assert math.gcd(h, p) == 1
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        zt = zeta_pow_table_acb(h, p, prec_bits)
        if p % 2 == 1:
            # Odd form: g * sum_{0<=r,s<p} s1^r s2^s zeta^{Q(r,s)} / ((-zeta)_r (-zeta)_s)
            poch = [acb(1)] * p
            for k in range(1, p):
                poch[k] = poch[k - 1] * (acb(1) + zt[k])
            u = [None] * p
            for s in range(p):
                E2 = ((c * s * s + e * s) // 2) % p
                val = zt[E2] / poch[s]
                u[s] = val if (s2 == 1 or s % 2 == 0) else -val
            V = acb.dft(u)
            tot = acb(0)
            for r in range(p):
                E1 = ((a * r * r + d * r) // 2) % p
                term = (zt[E1] / poch[r]) * V[(h * b * r) % p]
                if s1 == -1 and r % 2 == 1:
                    tot -= term
                else:
                    tot += term
            g_num = 4
            g_den = (2 - s1) * (2 - s2)
            return tot * acb(g_num) / acb(g_den)
        else:
            # Even form: 4 * sum_{1<=j,j'<=M} s1^j s2^{j'} zeta^{Qb(j,j')} (-zeta)_{j-1} (-zeta)_{j'-1}
            M = p // 2
            poch = [acb(1)] * M
            for k in range(1, M):
                poch[k] = poch[k - 1] * (acb(1) + zt[k])
            u = [acb(0)] * p
            for jp in range(1, M + 1):
                E2 = (((c - 1) * jp * jp - (e - 1) * jp) // 2) % p
                val = zt[E2] * poch[jp - 1]
                u[jp] = val if (s2 == 1 or jp % 2 == 0) else -val
            V = acb.dft(u)
            tot = acb(0)
            for j in range(1, M + 1):
                E1 = (((a - 1) * j * j - (d - 1) * j) // 2) % p
                term = zt[E1] * poch[j - 1] * V[(h * b * j) % p]
                if s1 == -1 and j % 2 == 1:
                    tot -= term
                else:
                    tot += term
            return tot * acb(4)
    finally:
        fctx.prec = old


def phi_direct_arb(a, b, c, d, e, s1, s2, h, p, prec_bits):
    """Direct O(p^2) finite double sum in flint.acb for cross-checking phi_fast_arb."""
    assert math.gcd(h, p) == 1
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        zt = zeta_pow_table_acb(h, p, prec_bits)
        if p % 2 == 1:
            poch = [acb(1)] * p
            for k in range(1, p):
                poch[k] = poch[k - 1] * (acb(1) + zt[k])
            w1 = [((zt[((a * r * r + d * r) // 2) % p] / poch[r]) * (1 if (s1 == 1 or r % 2 == 0) else -1)) for r in range(p)]
            w2 = [((zt[((c * s * s + e * s) // 2) % p] / poch[s]) * (1 if (s2 == 1 or s % 2 == 0) else -1)) for s in range(p)]
            tot = acb(0)
            for r in range(p):
                inn = acb(0)
                for s in range(p):
                    inn += w2[s] * zt[(b * r * s) % p]
                tot += w1[r] * inn
            return tot * acb(4) / acb((2 - s1) * (2 - s2))
        else:
            M = p // 2
            poch = [acb(1)] * M
            for k in range(1, M):
                poch[k] = poch[k - 1] * (acb(1) + zt[k])
            w1 = [((zt[(((a - 1) * j * j - (d - 1) * j) // 2) % p] * poch[j - 1]) * (1 if (s1 == 1 or j % 2 == 0) else -1)) for j in range(1, M + 1)]
            w2 = [((zt[(((c - 1) * j * j - (e - 1) * j) // 2) % p] * poch[j - 1]) * (1 if (s2 == 1 or j % 2 == 0) else -1)) for j in range(1, M + 1)]
            tot = acb(0)
            for j in range(1, M + 1):
                inn = acb(0)
                for jp in range(1, M + 1):
                    inn += w2[jp - 1] * zt[(b * j * jp) % p]
                tot += w1[j - 1] * inn
            return tot * acb(4)
    finally:
        fctx.prec = old


def log_neg2pi_0(x):
    """Branch l = log(x) with Im(l) in (-2*pi, 0)."""
    L = mp.log(x)
    return L - 2j * mp.pi if L.imag > 0 else L


def eigs_2x2_iH(H00, H01, H11):
    """Eigenvalues mu1, mu2 of i*H via exact quadratic formula."""
    A = 1j * H00
    B = 1j * H01
    D = 1j * H11
    tr = A + D
    disc = mp.sqrt((A - D) ** 2 + 4 * B * B)
    return (tr + disc) / 2, (tr - disc) / 2


def compute_saddle_data_2var(a, b, c, s1, s2, x1, x2, dps=65):
    """Compute odd and mirrored even saddle data at dps digits."""
    with mp.workdps(dps + 15):
        pi = mp.pi
        l1 = log_neg2pi_0(x1)
        l2 = log_neg2pi_0(x2)
        rho1 = 1 if -l1.imag > pi else 0
        rho2 = 1 if -l2.imag > pi else 0
        m_val = (a * l1 + b * l2 - mp.log(1 + x1)) / (2j * pi)
        n_val = (b * l1 + c * l2 - mp.log(1 + x2)) / (2j * pi)
        m_half = int(mp.nint(2 * m_val.real))
        n_half = int(mp.nint(2 * n_val.real))
        m = mp.mpf(m_half) / 2
        n = mp.mpf(n_half) / 2
        assert abs(m_val - m) < mp.mpf(10) ** (-(dps - 10))
        assert abs(n_val - n) < mp.mpf(10) ** (-(dps - 10))
        assert (m_half % 2 == 0) == (s1 == 1)
        assert (n_half % 2 == 0) == (s2 == 1)

        lam = (1j / (2 * pi)) * (
            a * l1 * l1 / 2 + b * l1 * l2 + c * l2 * l2 / 2
            + mp.polylog(2, -x1) + mp.polylog(2, -x2) + pi * pi / 6
            - 2j * pi * (m * l1 + n * l2)
        )
        vol = 2 * pi * lam.real
        H00 = a - x1 / (1 + x1)
        H11 = c - x2 / (1 + x2)
        mu1, mu2 = eigs_2x2_iH(H00, mp.mpf(b), H11)

        # Even form mirror x' = 1/x
        xp1, xp2 = 1 / x1, 1 / x2
        lp1 = -l1 - 2j * pi
        lp2 = -l2 - 2j * pi
        rhop1 = 1 if -lp1.imag > pi else 0
        rhop2 = 1 if -lp2.imag > pi else 0
        mp_val = ((a - 1) * lp1 + b * lp2 + mp.log(1 + xp1)) / (2j * pi)
        np_val = (b * lp1 + (c - 1) * lp2 + mp.log(1 + xp2)) / (2j * pi)
        mp_half = int(mp.nint(2 * mp_val.real))
        np_half = int(mp.nint(2 * np_val.real))
        m_pr = mp.mpf(mp_half) / 2
        n_pr = mp.mpf(np_half) / 2
        assert abs(mp_val - m_pr) < mp.mpf(10) ** (-(dps - 10))
        assert abs(np_val - n_pr) < mp.mpf(10) ** (-(dps - 10))

        lam_b = (1j / (2 * pi)) * (
            (a - 1) * lp1 * lp1 / 2 + b * lp1 * lp2 + (c - 1) * lp2 * lp2 / 2
            - mp.polylog(2, -xp1) - mp.polylog(2, -xp2) - pi * pi / 6
            - 2j * pi * (m_pr * lp1 + n_pr * lp2)
        )
        Hb00 = (a - 1) + xp1 / (1 + xp1)
        Hb11 = (c - 1) + xp2 / (1 + xp2)
        mub1, mub2 = eigs_2x2_iH(Hb00, mp.mpf(b), Hb11)

        return {
            "cls": (a, b, c, s1, s2),
            "x1": x1, "x2": x2, "l1": l1, "l2": l2,
            "rho": (rho1, rho2), "m_half": m_half, "n_half": n_half, "m": m, "n": n,
            "lam": lam, "vol": vol, "H": (H00, mp.mpf(b), H11), "mu": (mu1, mu2),
            "xp1": xp1, "xp2": xp2, "lp1": lp1, "lp2": lp2,
            "rhop": (rhop1, rhop2), "mp_half": mp_half, "np_half": np_half, "m_pr": m_pr, "n_pr": n_pr,
            "lam_b": lam_b, "Hb": (Hb00, mp.mpf(b), Hb11), "mub": (mub1, mub2),
        }


def saddle_G(sad, d, e, dps=65):
    with mp.workdps(dps + 15):
        l1, l2, x1, x2 = sad["l1"], sad["l2"], sad["x1"], sad["x2"]
        mu1, mu2 = sad["mu"]
        return mp.exp((d * l1 + e * l2) / 2) * 2 / (mp.sqrt(1 + x1) * mp.sqrt(1 + x2) * mp.sqrt(mu1) * mp.sqrt(mu2))


def saddle_Gb(sad, d, e, dps=65):
    with mp.workdps(dps + 15):
        lp1, lp2, xp1, xp2 = sad["lp1"], sad["lp2"], sad["xp1"], sad["xp2"]
        mub1, mub2 = sad["mub"]
        return mp.exp(-((d - 1) * lp1 + (e - 1) * lp2) / 2) / (2 * mp.sqrt(1 + xp1) * mp.sqrt(1 + xp2) * mp.sqrt(mub1) * mp.sqrt(mub2))


def find_v184_saddles_12classes(dps=65):
    """Find all 48 off-real saddles of the 12 Corollary-44 classes via PARI resultants + dps Newton."""
    cache_key = ("v184_saddles", dps)
    if cache_key in _CACHE:
        return _CACHE[cache_key]
    st, _, _, _ = load_census()
    classes_12 = sorted(set(
        (c["a"], c["b"], c["c"], c["s1"], c["s2"])
        for c in st if c["f1"] == "1/(-q)" and c["f2"] == "1/(-q)" and c["a"] % 2 == 1 and c["c"] % 2 == 1
    ))
    assert len(classes_12) == 12
    pari = cypari.pari
    pari("default(realprecision, 40)")

    by_class = {}
    all_sads = []
    for cls in classes_12:
        a, b, c, s1, s2 = cls
        if b >= 0:
            P1 = pari(f"({s1})*x^{a}*y^{b} - 1 - x")
            P2 = pari(f"({s2})*x^{b}*y^{c} - 1 - y")
        else:
            bb = -b
            P1 = pari(f"({s1})*x^{a} - (1 + x)*y^{bb}")
            P2 = pari(f"({s2})*y^{c} - (1 + y)*x^{bb}")
        res = pari.polresultant(P1, P2, pari("y"))
        while pari.poldegree(res) > 0 and pari.polcoef(res, 0) == 0:
            res = res / pari("x")
        rts_x = pari.polroots(res)
        found = []
        with mp.workdps(dps + 15):
            for rx in rts_x:
                x0 = mp.mpc(float(pari.real(rx)), float(pari.imag(rx)))
                if abs(x0.imag) < 1e-8:
                    continue
                P1_sub = pari.subst(P1, pari("x"), rx)
                if pari.poldegree(P1_sub, pari("y")) < 1:
                    continue
                for ry in pari.polroots(P1_sub):
                    y0 = mp.mpc(float(pari.real(ry)), float(pari.imag(ry)))
                    if abs(y0.imag) < 1e-8:
                        continue
                    if abs(s2 * (x0 ** b) * (y0 ** c) - (1 + y0)) > 1e-4:
                        continue
                    # Polish (x0, y0) to dps+15 digits by 2D Newton
                    x, y = x0, y0
                    for _ in range(15):
                        f1 = s1 * (x ** a) * (y ** b) - 1 - x
                        f2 = s2 * (x ** b) * (y ** c) - 1 - y
                        if abs(f1) < mp.mpf(10) ** (-(dps + 8)) and abs(f2) < mp.mpf(10) ** (-(dps + 8)):
                            break
                        j11 = s1 * a * (x ** (a - 1)) * (y ** b) - 1
                        j12 = s1 * b * (x ** a) * (y ** (b - 1))
                        j21 = s2 * b * (x ** (b - 1)) * (y ** c)
                        j22 = s2 * c * (x ** b) * (y ** (c - 1)) - 1
                        det = j11 * j22 - j12 * j21
                        x -= (j22 * f1 - j12 * f2) / det
                        y -= (-j21 * f1 + j11 * f2) / det
                    f1 = s1 * (x ** a) * (y ** b) - 1 - x
                    f2 = s2 * (x ** b) * (y ** c) - 1 - y
                    if abs(f1) > mp.mpf(10) ** (-(dps - 5)) or abs(f2) > mp.mpf(10) ** (-(dps - 5)):
                        continue
                    if any(abs(x - p[0]) < mp.mpf("1e-20") and abs(y - p[1]) < mp.mpf("1e-20") for p in found):
                        continue
                    found.append((x, y))
        cls_sads = [compute_saddle_data_2var(a, b, c, s1, s2, x, y, dps=dps) for x, y in found]
        cls_sads.sort(key=lambda s: -float(s["vol"]))
        by_class[cls] = cls_sads
        all_sads.extend(cls_sads)
    _CACHE[cache_key] = (classes_12, by_class, all_sads)
    return classes_12, by_class, all_sads


def find_v184_edge_saddles(c, s, dps=65):
    """Find all off-real 1-var odd saddles of s * y^c = 1 + y with vol > 0."""
    cache_key = ("v184_edge", c, s, dps)
    if cache_key in _CACHE:
        return _CACHE[cache_key]
    if c == 1:
        _CACHE[cache_key] = []
        return []
    pari = cypari.pari
    pari("default(realprecision, 40)")
    P = pari(f"({s})*x^{c} - 1 - x")
    rts = pari.polroots(P)
    out = []
    with mp.workdps(dps + 15):
        pi = mp.pi
        for r in rts:
            y = mp.mpc(float(pari.real(r)), float(pari.imag(r)))
            if abs(y.imag) < 1e-8:
                continue
            for _ in range(15):
                fv = s * (y ** c) - 1 - y
                if abs(fv) < mp.mpf(10) ** (-(dps + 8)):
                    break
                y -= fv / (s * c * (y ** (c - 1)) - 1)
            l = log_neg2pi_0(y)
            rho = 1 if -l.imag > pi else 0
            nv = (c * l - mp.log(1 + y)) / (2j * pi)
            nh = int(mp.nint(2 * nv.real))
            n = mp.mpf(nh) / 2
            lam1 = (1j / (2 * pi)) * (c * l * l / 2 + mp.polylog(2, -y) + pi * pi / 12 - 2j * pi * n * l)
            vol = 2 * pi * lam1.real
            if vol > mp.mpf("1e-20"):
                H1 = c - y / (1 + y)
                yp = 1 / y
                lp = -l - 2j * pi
                rhop = 1 - rho
                npv = ((c - 1) * lp + mp.log(1 + yp)) / (2j * pi)
                nph = int(mp.nint(2 * npv.real))
                npr = mp.mpf(nph) / 2
                lam1_b = (1j / (2 * pi)) * ((c - 1) * lp * lp / 2 - mp.polylog(2, -yp) - pi * pi / 12 - 2j * pi * npr * lp)
                H1_b = (c - 1) + yp / (1 + yp)
                out.append({
                    "c": c, "s": s, "y": y, "l": l, "rho": rho, "n_half": nh, "n": n,
                    "lam1": lam1, "vol": vol, "H1": H1,
                    "yp": yp, "lp": lp, "rhop": rhop, "np_half": nph, "npr": npr,
                    "lam1_b": lam1_b, "H1_b": H1_b,
                })
    _CACHE[cache_key] = out
    return out


def q_poch_q2_mp(eta, k):
    """(eta; eta^2)_k = prod_{j=0}^{k-1} (1 - eta^{2j+1})."""
    prod = mp.mpc(1)
    for j in range(k):
        prod *= (1 - eta ** (2 * j + 1))
    return prod


def omega_2var_mp(sad, d, e, h, p, dps=65):
    """Evaluate Omega_sigma(eta) (p odd) or Omega_b_sigma(eta) (p even) at eta = e(p/(2h))."""
    with mp.workdps(dps + 15):
        a, b, c, s1, s2 = sad["cls"]
        eta = mp.exp(1j * mp.pi * mp.mpf(p) / h)
        if p % 2 == 1:
            rho1, rho2 = sad["rho"]
            m2, n2 = sad["m_half"], sad["n_half"]
            p2 = [q_poch_q2_mp(eta, k) for k in range(h + 2)]
            W = mp.mpc(0)
            for t1 in range(h):
                for t2 in range(h):
                    sgn = -1 if ((d * t1 + e * t2) & 1) else 1
                    ex = a * t1 * t1 + 2 * b * t1 * t2 + c * t2 * t2 - m2 * t1 - n2 * t2
                    W += sgn * (eta ** ex) / (p2[t1 + rho1] * p2[t2 + rho2])
            g = mp.mpf(4) / ((2 - s1) * (2 - s2))
            return g * W
        else:
            rhop1, rhop2 = sad["rhop"]
            mp2, np2 = sad["mp_half"], sad["np_half"]
            lim = (h - 1) // 2
            p2 = [q_poch_q2_mp(eta, k) for k in range(lim + 1)]
            tot = mp.mpc(0)
            for t1 in range(lim + 1 - rhop1):
                for t2 in range(lim + 1 - rhop2):
                    ex = (a - 1) * t1 * t1 + 2 * b * t1 * t2 + (c - 1) * t2 * t2 - mp2 * t1 - np2 * t2
                    tot += (eta ** ex) * p2[t1 + rhop1] * p2[t2 + rhop2]
            return tot


def saddle_term_v184(sad, d, e, h, p, dps=65):
    """Contribution of 2-var saddle sad to phi(-h/p) from Observation M63."""
    with mp.workdps(dps + 15):
        X = mp.mpf(p) / h
        if p % 2 == 1:
            return X * mp.exp(sad["lam"] * X) * saddle_G(sad, d, e, dps) * omega_2var_mp(sad, d, e, h, p, dps)
        else:
            return 4 * X * mp.exp(sad["lam_b"] * X) * saddle_Gb(sad, d, e, dps) * omega_2var_mp(sad, d, e, h, p, dps)


def edge_term_v184(esad, b, e_var, s_bnd, h, p, dps=65):
    """Contribution of 1-var edge saddle esad (bounded index has sign s_bnd, coupling b) from Observation M64."""
    with mp.workdps(dps + 15):
        X = mp.mpf(p) / h
        c = esad["c"]
        s2 = esad["s"]
        eta = mp.exp(1j * mp.pi * mp.mpf(p) / h)
        if p % 2 == 1:
            y, l, rho, n2 = esad["y"], esad["l"], esad["rho"], esad["n_half"]
            p2 = [q_poch_q2_mp(eta, k) for k in range(h + 2)]
            W1 = mp.mpc(0)
            for t in range(h):
                sgn = -1 if ((e_var * t) & 1) else 1
                ex = c * t * t - n2 * t
                W1 += sgn * (eta ** ex) / p2[t + rho]
            Om1 = W1 / (1 - mp.mpf(s2) / 2)
            pref = mp.exp(e_var * l / 2) * mp.sqrt(2) / (mp.sqrt(1 + y) * mp.sqrt(1j * esad["H1"]))
            return mp.sqrt(X) * mp.exp(esad["lam1"] * X) * pref * Om1 / (1 - s_bnd * (y ** b) / 2)
        else:
            yp, lp, rhop, np2 = esad["yp"], esad["lp"], esad["rhop"], esad["np_half"]
            lim = (h - 1) // 2
            p2 = [q_poch_q2_mp(eta, k) for k in range(lim + 1)]
            Om1b = mp.mpc(0)
            for t in range(lim + 1 - rhop):
                ex = (c - 1) * t * t - np2 * t
                Om1b += (eta ** ex) * p2[t + rhop]
            pref = mp.exp(-(e_var - 1) * lp / 2) / (mp.sqrt(2 * (1 + yp)) * mp.sqrt(1j * esad["H1_b"]))
            geom = s_bnd * (yp ** b) / (1 - 2 * s_bnd * (yp ** b))
            return 4 * geom * mp.sqrt(X) * mp.exp(esad["lam1_b"] * X) * pref * Om1b


def leading_sum_v184(c_rec, by_class, h, p, window=0.1, dps=65):
    """Sum of all 2-var saddles and edge terms with Re(lam) within `window` of the largest."""
    a, b, c, d, e, s1, s2 = c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"]
    sads = [s for s in by_class[(a, b, c, s1, s2)] if s["vol"] > mp.mpf("1e-20")]
    e_s2 = find_v184_edge_saddles(c, s2, dps=dps)  # 1st index bounded, 2nd at saddle
    e_s1 = find_v184_edge_saddles(a, s1, dps=dps)  # 2nd index bounded, 1st at saddle
    re_list = [float(s["lam"].real) for s in sads] + [float(es["lam1"].real) for es in e_s2 + e_s1]
    rmax = max(re_list)
    with mp.workdps(dps + 15):
        tot = mp.mpc(0)
        for s in sads:
            if float(s["lam"].real) >= rmax - window:
                tot += saddle_term_v184(s, d, e, h, p, dps=dps)
        for es in e_s2:
            if float(es["lam1"].real) >= rmax - window:
                tot += edge_term_v184(es, b, e, s1, h, p, dps=dps)
        for es in e_s1:
            if float(es["lam1"].real) >= rmax - window:
                tot += edge_term_v184(es, b, d, s2, h, p, dps=dps)
        return tot


def solve_ls_normal_mp(rows, rhs, dps=80):
    """Complex least squares via normal equations (A^H A) x = A^H b in mpmath at dps digits."""
    with mp.workdps(dps):
        m = len(rows)
        n = len(rows[0])
        G = mp.matrix(n, n)
        v = mp.matrix(n, 1)
        for i in range(n):
            vi = mp.mpc(0)
            for r in range(m):
                vi += mp.conj(rows[r][i]) * rhs[r]
            v[i] = vi
            for j in range(i, n):
                s = mp.mpc(0)
                for r in range(m):
                    s += mp.conj(rows[r][i]) * rows[r][j]
                G[i, j] = s
                if j != i:
                    G[j, i] = mp.conj(s)
        x = mp.lu_solve(G, v)
        res = mp.mpf(0)
        for r in range(m):
            pred = sum(rows[r][j] * x[j] for j in range(n))
            res = max(res, abs(pred - rhs[r]))
        return [x[j] for j in range(n)], res


# ---------------------------------------------------------------------------
# Section 9: v184 (5 results: Lemma P178, Observations M63–M66)
# ---------------------------------------------------------------------------

def run_sec_9():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 9 (v184): Lemma P178, Observations M63–M66")
    print("=" * 72)
    st, by_id, _, _ = load_census()
    funcs_126 = [c for c in st if c["f1"] == "1/(-q)" and c["f2"] == "1/(-q)" and c["a"] % 2 == 1 and c["c"] % 2 == 1]
    assert len(funcs_126) == 126

    # --- Lemma P178: 48 off-real saddles of 12 classes ---
    classes_12, by_class, all_sads = find_v184_saddles_12classes(dps=65)
    assert len(all_sads) == 48, f"Expected 48 saddles, got {len(all_sads)}"
    n_pos = sum(1 for s in all_sads if s["vol"] > mp.mpf("1e-30"))
    n_zero = sum(1 for s in all_sads if abs(s["vol"]) <= mp.mpf("1e-30"))
    n_neg = sum(1 for s in all_sads if s["vol"] < -mp.mpf("1e-30"))
    assert (n_pos, n_zero, n_neg) == (20, 8, 20), f"Got {(n_pos, n_zero, n_neg)}"

    with mp.workdps(75):
        pi = mp.pi
        max_H_err = mp.mpf(0)
        max_G2_err = mp.mpf(0)
        max_K_err = mp.mpf(0)
        max_Grel_err = mp.mpf(0)
        K_rho11 = []
        for cls in classes_12:
            a, b, c, s1, s2 = cls
            cls_funcs = [f for f in funcs_126 if (f["a"], f["b"], f["c"], f["s1"], f["s2"]) == cls]
            for s in by_class[cls]:
                # (i) rho' = 1 - rho
                assert s["rhop"] == (1 - s["rho"][0], 1 - s["rho"][1])
                # (ii) H == Hb
                for u, v in zip(s["H"], s["Hb"]):
                    max_H_err = max(max_H_err, abs(u - v))
                # (iv) lam - lam_b = -pi*i*K
                K_exp = a + 2 * b + c + s["m_half"] + s["n_half"] - (1 - s["rho"][0]) - (1 - s["rho"][1])
                max_K_err = max(max_K_err, abs((s["lam"] - s["lam_b"]) / (-1j * pi) - K_exp))
                # (iii) & (iv) G vs Gb on ALL (d, e) of the class
                sgn_r = -1 if ((s["rho"][0] + s["rho"][1]) & 1) else 1
                for f in cls_funcs:
                    G = saddle_G(s, f["d"], f["e"], dps=65)
                    Gb = saddle_Gb(s, f["d"], f["e"], dps=65)
                    max_G2_err = max(max_G2_err, abs(G * G - 16 * Gb * Gb) / abs(G * G))
                    max_Grel_err = max(max_Grel_err, abs(G - 4 * sgn_r * Gb) / abs(G))
                if s["vol"] > mp.mpf("1e-30") and s["rho"] == (1, 1):
                    K_rho11.append((cls, K_exp))
        assert max_H_err < mp.mpf("1e-55")
        assert max_G2_err < mp.mpf("1e-50")
        assert max_K_err < mp.mpf("1e-50")
        assert max_Grel_err < mp.mpf("1e-50")
        # 12 positive-volume rho=(1,1) saddles: K integers = [2,3,1,3,1,2,2,3,5,4,6,2] (sorted by class, odd iff s1*s2==-1)
        assert len(K_rho11) == 12
        for cls, Kv in K_rho11:
            assert (Kv % 2 == 1) == (cls[3] * cls[4] == -1)
        assert sorted(-K for _, K in K_rho11) == sorted([2, 3, 1, 3, 1, 2, 2, 3, 5, 4, 6, 2])
    print(f"  [P178] 48 saddles (20+/8 zero/20-): H err={float(max_H_err):.1e}, G^2=16Gb^2 err={float(max_G2_err):.1e}, K err={float(max_K_err):.1e}, 12 rho=(1,1) K exact OK")

    # --- Observation M63 Step 1: P(r) asymptotic formula ---
    max_P_scaled = 0.0
    for p_v, h_v, odd_flag in [(1009, 1, True), (1009, 2, True), (1009, 3, True), (1009, 5, True), (2017, 4, True), (1010, 3, False), (2018, 5, False)]:
        X_f = p_v / h_v
        eta_c = cmath.exp(1j * math.pi * p_v / h_v)
        zt_c = [cmath.exp(-2j * math.pi * h_v * k / p_v) for k in range(p_v)]
        r_lim = p_v if odd_flag else (p_v // 2 - 1)
        P_cur = 1.0 + 0.0j
        max_turn = h_v if odd_flag else (h_v // 2)
        test_rs = set()
        for tau in range(max_turn + 1):
            for frac in (0.2, 0.4, 0.6, 0.8):
                r_c = int(round((tau + frac) * X_f))
                if 1 <= r_c < r_lim:
                    test_rs.add(r_c)
        with mp.workdps(30):
            eta_mp = mp.exp(1j * mp.pi * mp.mpf(p_v) / h_v)
            for r in range(1, r_lim):
                P_cur *= (1.0 + zt_c[r % p_v])
                if r in test_rs:
                    th = 2 * mp.pi * r / mp.mpf(X_f)
                    J = int(mp.floor((th / mp.pi + 1) / 2))
                    x_mp = mp.exp(-1j * th)
                    pred = mp.exp(-(1j * mp.mpf(X_f) / (2 * mp.pi)) * (mp.polylog(2, -x_mp) + mp.pi**2 / 12)) * mp.sqrt((1 + x_mp) / 2) * q_poch_q2_mp(eta_mp, J)
                    sc = abs(complex(P_cur) / complex(pred) - 1.0) * X_f
                    max_P_scaled = max(max_P_scaled, sc)
    assert max_P_scaled < 0.86, f"Step 1 P(r) max scaled err {max_P_scaled}"

    # --- Observation M63/M65: d3711 partner closed forms, 70-period Omega_sigma check, and 30 values cross-check ---
    d3711 = by_id[3711]
    sads_3711 = [s for s in by_class[(3, -1, 3, 1, 1)] if s["vol"] > mp.mpf("1e-20")]
    assert len(sads_3711) == 2
    sad1, sad2 = sads_3711[0], sads_3711[1]
    e_weeks = find_v184_edge_saddles(3, 1, dps=65)[0]

    with mp.workdps(75):
        lam = sad1["lam"]
        lam2 = e_weeks["lam1"]
        vol_weeks = 2 * mp.pi * lam2.real
        assert abs(vol_weeks - mp.mpf("0.94270736277692772092")) < mp.mpf("1e-19")
        c0_th = 2 * saddle_G(sad1, -1, -1, dps=65)
        d0_th = 2 * edge_term_v184(e_weeks, -1, -1, 1, 1, 1, dps=65) / mp.exp(lam2)
        assert abs(c0_th - mp.mpc("-1.204539592766181", "1.100070113362443")) < mp.mpf("1e-13")
        assert abs(d0_th - mp.mpc("1.195664274", "0.797855927")) < mp.mpf("1e-8")

        # 70 periods of Omega_sigma(eta) vs g * W_sigma for h = 2, 3
        for h_t, p_t in [(2, 1), (3, 1)]:
            eta_t = mp.exp(1j * mp.pi * mp.mpf(p_t) / h_t)
            om_exact = omega_2var_mp(sad1, -1, -1, h_t, p_t, dps=65)
            p2_long = [mp.mpc(1)]
            for k in range(70 * h_t + 5):
                p2_long.append(p2_long[-1] * (1 - eta_t ** (2 * k + 1)))
            # Sum over 70 periods in each variable (decays as 2^{-period})
            per_sum = mp.mpc(0)
            m2, n2 = sad1["m_half"], sad1["n_half"]
            for t1 in range(70 * h_t):
                for t2 in range(70 * h_t):
                    if t1 + t2 > 70 * h_t:
                        continue
                    sgn = -1 if ((t1 + t2) & 1) else 1
                    ex = 3 * t1 * t1 - 2 * t1 * t2 + 3 * t2 * t2 - m2 * t1 - n2 * t2
                    per_sum += sgn * (eta_t ** ex) / (p2_long[t1 + 1] * p2_long[t2 + 1])
            assert abs(per_sum - om_exact) < mp.mpf("1e-18")

        # Closed forms of C(X) for h = 1..4 to 1e-40
        def C_of(h_v, p_v):
            eta_v = mp.exp(1j * mp.pi * mp.mpf(p_v) / h_v)
            om_avg = (omega_2var_mp(sad1, -1, -1, h_v, p_v, dps=65) + omega_2var_mp(sad2, -1, -1, h_v, p_v, dps=65)) / 2
            return om_avg if (p_v % 2 == 1) else (eta_v ** (-2)) * om_avg

        s3 = mp.sqrt(3)
        s2 = mp.sqrt(2)
        C_tests = [
            (1, 1, mp.mpc(1)), (1, 2, mp.mpc(1)),
            (2, 1, mp.mpc(-1, 2)), (2, 3, mp.mpc(-1, -2)),
            (3, 1, mp.exp(-2j * mp.pi / 3)), (3, 5, mp.exp(2j * mp.pi / 3)),
            (3, 2, (-7 - 1j * s3) / 2), (3, 4, (-7 + 1j * s3) / 2),
            (4, 1, -(4 + 3 * s2) - (1 + 4 * s2) * 1j),
            (4, 3, (3 * s2 - 4) - (4 * s2 - 1) * 1j),
            (4, 5, (3 * s2 - 4) + (4 * s2 - 1) * 1j),
            (4, 7, -(4 + 3 * s2) + (1 + 4 * s2) * 1j),
        ]
        max_C_err = mp.mpf(0)
        for h_v, p_v, exp_v in C_tests:
            max_C_err = max(max_C_err, abs(C_of(h_v, p_v) - exp_v))
            # C(X + 2) = C(X)
            max_C_err = max(max_C_err, abs(C_of(h_v, p_v + 2 * h_v) - exp_v))
        assert max_C_err < mp.mpf("1e-45")

    # Cross-check 30 entries of values_d3711.json against own phi_fast_arb
    v184_json = json.loads((ROOT / "psi_star" / "v184" / "values_d3711.json").read_text())
    assert len(v184_json) == 1569
    sample_keys = [
        "1/12", "1/13", "1/150", "1/151", "1/300", "1/301", "1/600", "1/599",
        "2/25", "2/101", "2/301", "2/303", "2/599",
        "3/20", "3/25", "3/200", "3/202", "3/400", "3/401", "3/598", "3/599",
        "4/25", "4/27", "4/101", "4/251", "4/301", "4/303", "4/451", "4/597", "4/599",
    ]
    max_json_err = mp.mpf(0)
    with mp.workdps(60):
        for k in sample_keys:
            h_s, p_s = map(int, k.split("/"))
            val_own = acb_to_mpc(phi_fast_arb(3, -1, 3, -1, -1, 1, 1, h_s, p_s, prec_bits=int(0.6 * p_s) + 260), dps=55)
            val_ref = mp.mpc(mp.mpf(v184_json[k][0]), mp.mpf(v184_json[k][1]))
            max_json_err = max(max_json_err, abs(val_own - val_ref) / abs(val_ref))
        assert max_json_err < mp.mpf("1e-38"), f"v184 json diff {max_json_err}"

    # --- Observation M65: own least-squares fits over 150 <= N <= 600 (even & odd) + h=2,3,4 ---
    # Compute ALL own values N = 150..600 (fast: 451 DFTs at prec ~500 bits takes ~2s!)
    own_h1 = {}
    for N in range(150, 601):
        own_h1[N] = acb_to_mpc(phi_fast_arb(3, -1, 3, -1, -1, 1, 1, 1, N, prec_bits=int(0.6 * N) + 260), dps=60)

    with mp.workdps(70):
        lam = sad1["lam"]
        lam2 = e_weeks["lam1"]
        fits = {}
        for parity, Ns in [("even", list(range(150, 601, 2))), ("odd", list(range(151, 600, 2)))]:
            rows = []
            rhs = []
            for N in Ns:
                Nf = mp.mpf(N)
                inv = 1 / Nf
                row = [inv ** k for k in range(7)]
                efac = mp.exp((lam2 - lam) * Nf) / mp.sqrt(Nf)
                row.extend(efac * (inv ** k) for k in range(4))
                rows.append(row)
                rhs.append(own_h1[N] * mp.exp(-lam * Nf) / Nf)
            sol, res = solve_ls_normal_mp(rows, rhs, dps=70)
            fits[parity] = (sol, res)
            assert res < mp.mpf("5e-15"), f"M65 {parity} res {res}"
            assert abs(sol[0] - c0_th) < mp.mpf("1e-12")
            assert abs(sol[1] / sol[0] - mp.mpc("-0.601105031", "0.032017586")) < mp.mpf("2e-9")
            assert abs(sol[2] / sol[0] - mp.mpc("1.089966", "0.2299961")) < mp.mpf("5e-6")
            assert abs(sol[7] - d0_th) < mp.mpf("1.5e-5")
        c1_par_diff = abs(fits["even"][0][1] / fits["even"][0][0] - fits["odd"][0][1] / fits["odd"][0][0])
        assert c1_par_diff < mp.mpf("2e-10")

        # h = 2 (p ≡ 1, 3 mod 4), h = 3 (p ≡ 1, 2, 4, 5 mod 6) fits from own DFT values
        max_C_fit_err = {}
        for h_v, p_min, nc, nd, classes_mod in [
            (2, 200, 7, 4, [1, 3]),
            (3, 210, 6, 3, [1, 2, 4, 5]),
        ]:
            m_err = mp.mpf(0)
            for r_mod in classes_mod:
                ps = [p for p in range(p_min, 601) if p % (2 * h_v) == r_mod and math.gcd(p, h_v) == 1]
                rows, rhs = [], []
                for p in ps:
                    X = mp.mpf(p) / h_v
                    val = acb_to_mpc(phi_fast_arb(3, -1, 3, -1, -1, 1, 1, h_v, p, prec_bits=int(0.6 * p) + 260), dps=55)
                    inv = 1 / X
                    row = [inv ** k for k in range(nc)]
                    efac = mp.exp((lam2 - lam) * X) / mp.sqrt(X)
                    row.extend(efac * (inv ** k) for k in range(nd))
                    rows.append(row)
                    rhs.append(val * mp.exp(-lam * X) / X)
                sol, _ = solve_ls_normal_mp(rows, rhs, dps=65)
                C_fit = sol[0] / c0_th
                C_exp = C_of(h_v, r_mod)
                m_err = max(m_err, abs(C_fit - C_exp) / abs(C_exp))
            max_C_fit_err[h_v] = float(m_err)
        assert max_C_fit_err[2] < 5e-8 and max_C_fit_err[3] < 1e-4
    print(f"  [M63-M65] P(r) max={max_P_scaled:.3f}/X; C(X) err={float(max_C_err):.1e}; json30 err={float(max_json_err):.1e}; M65 fits res={float(fits['even'][1]):.1e}/{float(fits['odd'][1]):.1e}, h2={max_C_fit_err[2]:.1e}, h3={max_C_fit_err[3]:.1e}")

    # --- Observation M66: 10 functions at X ≈ 150 (h=1..5) + ALL 126 at X ≈ 133 (h=1,3) + d694 + (2-s1)(2-s2) ---
    ten_specs = [
        (3711, 1.5e-4), (3734, 1e-4), (4201, 1.5e-4), (429, 1e-4),
        (694, 4e-4), (681, 5e-3), (437, 4e-3), (4526, 0.05),
        (3722, 7.0), (2829, 14.0),
    ]
    ten_pts = [(1, 150), (1, 151), (2, 301), (2, 303), (3, 451), (3, 452), (4, 601), (4, 603), (5, 751), (5, 752)]
    with mp.workdps(55):
        for fid, sp_lim in ten_specs:
            c_rec = by_id[fid]
            Rs = []
            for h_v, p_v in ten_pts:
                val = acb_to_mpc(phi_fast_arb(c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"], h_v, p_v, prec_bits=int(0.6 * p_v) + 220), dps=45)
                lead = leading_sum_v184(c_rec, by_class, h_v, p_v, window=0.1, dps=55)
                Rs.append((val / lead - 1) * (mp.mpf(p_v) / h_v))
            spread = max(float(abs(Rs[i] - Rs[j])) for i in range(len(Rs)) for j in range(i + 1, len(Rs)))
            assert spread < sp_lim, f"M66 10-func d{fid} spread={spread} >= {sp_lim}"

        # All 126 functions at h=1 (p=133, 134) and h=3 (p=400, 401) -> 504 values
        max_rel_126 = 0.0
        n_two_var_lead = 0
        n_weeks_edge = 0
        n_791_edge = 0
        four_pts = [(1, 133), (1, 134), (3, 400), (3, 401)]
        for c_rec in funcs_126:
            cls = (c_rec["a"], c_rec["b"], c_rec["c"], c_rec["s1"], c_rec["s2"])
            s_max = max((float(s["vol"]) for s in by_class[cls]), default=0.0)
            e_max = max((float(es["vol"]) for es in find_v184_edge_saddles(c_rec["c"], c_rec["s2"], 55) + find_v184_edge_saddles(c_rec["a"], c_rec["s1"], 55)), default=0.0)
            if s_max > e_max:
                n_two_var_lead += 1
            elif abs(e_max - 0.94270736) < 1e-4:
                n_weeks_edge += 1
            else:
                n_791_edge += 1
            for h_v, p_v in four_pts:
                val = acb_to_mpc(phi_fast_arb(c_rec["a"], c_rec["b"], c_rec["c"], c_rec["d"], c_rec["e"], c_rec["s1"], c_rec["s2"], h_v, p_v, prec_bits=int(0.6 * p_v) + 200), dps=40)
                lead = leading_sum_v184(c_rec, by_class, h_v, p_v, window=0.1, dps=55)
                max_rel_126 = max(max_rel_126, float(abs(val / lead - 1)))
        assert (n_two_var_lead, n_weeks_edge, n_791_edge) == (86, 32, 8)
        assert max_rel_126 < 0.175, f"M66 504 vals max rel {max_rel_126}"

        # d694 even/odd ratio at N=400, 401 -> 2.99997
        d694 = by_id[694]
        lam694 = by_class[(1, 1, 3, -1, 1)][0]["lam"]
        v400 = abs(acb_to_mpc(phi_fast_arb(1, 1, 3, 1, -1, -1, 1, 1, 400, prec_bits=460), dps=45)) * mp.exp(-400 * lam694.real) / 400
        v401 = abs(acb_to_mpc(phi_fast_arb(1, 1, 3, 1, -1, -1, 1, 1, 401, prec_bits=460), dps=45)) * mp.exp(-401 * lam694.real) / 401
        r694 = float(v400 / v401)
        assert abs(r694 - 2.999966) < 1e-5, f"d694 ratio {r694}"

        # (2 - s1)(2 - s2) constant ratio on all 12 rho=(1,1) saddles to 1e-45
        max_ratio_err = mp.mpf(0)
        for cls in classes_12:
            a, b, c, s1, s2 = cls
            g_c = mp.mpf(4) / ((2 - s1) * (2 - s2))
            for s in by_class[cls]:
                if s["vol"] > mp.mpf("1e-30") and s["rho"] == (1, 1):
                    G = saddle_G(s, 1, -1, dps=65)
                    Gb = saddle_Gb(s, 1, -1, dps=65)
                    c_odd = g_c * G / 4  # 2^{-rho1-rho2} = 1/4
                    c_even = 4 * Gb
                    max_ratio_err = max(max_ratio_err, abs(c_even / c_odd - (2 - s1) * (2 - s2)))
        assert max_ratio_err < mp.mpf("1e-45")
    print(f"  [M66] 10 funcs X~150 OK; 504 vals (126 funcs = 86 2-var + 32 Weeks + 8 0.7916) max rel={max_rel_126:.4f}; d694 ratio={r694:.6f}; (2-s1)(2-s2) err={float(max_ratio_err):.1e}")
    print(f"  Section 9 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 10: v185 (6 results: Lemmas P179–P181, Observations M67–M69)
# ---------------------------------------------------------------------------

def eval_F_sigma_arb(a, b, c, d, e, m2, n2, rho1, rho2, h_num, N_ord, t_str, T_max, prec_bits):
    """
    Evaluate F_sigma(eta * e^{-t}) directly in flint.acb with t constructed AT prec_bits,
    using exact O(T log T) acb_poly convolution via:
      b < 0 (bb = -b): a t1^2 + 2b t1 t2 + c t2^2 = (a-bb) t1^2 + (c-bb) t2^2 + bb (t1 - t2)^2
      b > 0          : a t1^2 + 2b t1 t2 + c t2^2 = (a-b)  t1^2 + (c-b)  t2^2 + b  (t1 + t2)^2
    """
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        t_a = arb(t_str)
        ang = 2 * arb.pi() * h_num / N_ord
        q = acb(ang.cos(), ang.sin()) * (-t_a).exp()
        q2 = q * q
        poch = [acb(1)] * (T_max + 3)
        qk = q
        for k in range(1, T_max + 3):
            poch[k] = poch[k - 1] * (acb(1) - qk)
            qk = qk * q2
        bb = abs(b)
        assert a > bb and c > bb
        u = []
        v = []
        for t1 in range(T_max + 1):
            ex1 = (a - bb) * t1 * t1 - m2 * t1
            term1 = (q ** ex1) / poch[t1 + rho1]
            if (d * t1) & 1:
                term1 = -term1
            u.append(term1)
            ex2 = (c - bb) * t1 * t1 - n2 * t1
            term2 = (q ** ex2) / poch[t1 + rho2]
            if (e * t1) & 1:
                term2 = -term2
            v.append(term2)
        if b < 0:
            v_rev = list(reversed(v))
            P = acb_poly(u) * acb_poly(v_rev)
            tot = acb(0)
            for k in range(-T_max, T_max + 1):
                tot += P[T_max + k] * (q ** (bb * k * k))
            return tot
        else:
            P = acb_poly(u) * acb_poly(v)
            tot = acb(0)
            for k in range(2 * T_max + 1):
                tot += P[k] * (q ** (bb * k * k))
            return tot
    finally:
        fctx.prec = old


def psi_sigma_d3711_fast_arb(N, prec_bits):
    """
    Compute psi_sigma(e(-1/N)) for d3711 saddle (-2, -1), rho=(1,1), K=-2 via ONE acb.dft!
    N even -> F_sigma(eta) = 4 * sum_{0<=t1,t2<N/2} T_sigma (eta^{N/2} = -1)
    N odd  -> N_sigma(eta) = eta^{-2} * sum_{0<=n1,n2<=(N-1)/2} eta^{2n1^2-2n1n2+2n2^2+2n2} (eta;eta^2)_{n1}(eta;eta^2)_{n2}
    """
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        zt = zeta_pow_table_acb(1, N, prec_bits)  # zt[k] = e(-k/N) = eta^k
        if N % 2 == 0:
            H = N // 2
            poch = [acb(1)] * (H + 2)
            for k in range(1, H + 2):
                poch[k] = poch[k - 1] * (acb(1) - zt[(2 * k - 1) % N])
            # Cross term eta^{-2*t1*t2} = e(2*t1*t2/N) = e(-(-1)*t1*t2/H)
            # So V = acb.dft(v) of length H has V[(-t1) % H] = sum_{t2} v[t2] * e(t1*t2/H)
            v = [None] * H
            for t2 in range(H):
                ex2 = (3 * t2 * t2 + 2 * t2) % N
                val = zt[ex2] / poch[t2 + 1]
                v[t2] = -val if (t2 & 1) else val
            V = acb.dft(v)
            tot = acb(0)
            for t1 in range(H):
                ex1 = (3 * t1 * t1 + 4 * t1) % N
                u1 = zt[ex1] / poch[t1 + 1]
                if t1 & 1:
                    u1 = -u1
                tot += u1 * V[(-t1) % H]
            return tot * acb(4)
        else:
            L = (N - 1) // 2
            poch = [acb(1)] * (L + 1)
            for k in range(1, L + 1):
                poch[k] = poch[k - 1] * (acb(1) - zt[(2 * k - 1) % N])
            # Cross term eta^{-2*n1*n2} = e(2*n1*n2/N) -> V[(-2*n1) % N]
            v = [acb(0)] * N
            for n2 in range(L + 1):
                ex2 = (2 * n2 * n2 + 2 * n2) % N
                v[n2] = zt[ex2] * poch[n2]
            V = acb.dft(v)
            tot = acb(0)
            for n1 in range(L + 1):
                ex1 = (2 * n1 * n1) % N
                tot += zt[ex1] * poch[n1] * V[(-2 * n1) % N]
            return tot * zt[(-2) % N]
    finally:
        fctx.prec = old


def run_sec_10():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 10 (v185): Lemmas P179–P181, Observations M67–M69")
    print("=" * 72)
    st, by_id, _, _ = load_census()
    funcs_126 = [c for c in st if c["f1"] == "1/(-q)" and c["f2"] == "1/(-q)" and c["a"] % 2 == 1 and c["c"] % 2 == 1]
    classes_12, by_class, all_sads = find_v184_saddles_12classes(dps=65)

    # --- Lemma P179: (a)-(d) on all 48 saddles and all (d, e) of 126 functions to <1e-50 ---
    with mp.workdps(75):
        pi = mp.pi
        max_p179_err = mp.mpf(0)
        for s in all_sads:
            a, b, c, s1, s2 = s["cls"]
            r1, r2 = s["rho"]
            rb1, rb2 = 1 - r1, 1 - r2
            assert s["rhop"] == (rb1, rb2)
            # (b) (m', n') = -(m, n) - A*rho - (A - I)*rb
            mp_th = -s["m"] - (a * r1 + b * r2) - ((a - 1) * rb1 + b * rb2)
            np_th = -s["n"] - (b * r1 + c * r2) - (b * rb1 + (c - 1) * rb2)
            assert s["m_pr"] == mp_th and s["n_pr"] == np_th
            # (c) lam - lam_b = -pi*i*K
            K = a + 2 * b + c + s["m_half"] + s["n_half"] - rb1 - rb2
            max_p179_err = max(max_p179_err, abs((s["lam"] - s["lam_b"]) + 1j * pi * K))
            # (d) G = 4*(-1)^{r1+r2}*Gb for all (d, e) of class
            sgn = -1 if ((r1 + r2) & 1) else 1
            for f in funcs_126:
                if (f["a"], f["b"], f["c"], f["s1"], f["s2"]) == s["cls"]:
                    G = saddle_G(s, f["d"], f["e"], dps=65)
                    Gb = saddle_Gb(s, f["d"], f["e"], dps=65)
                    max_p179_err = max(max_p179_err, abs(G - 4 * sgn * Gb) / abs(G))
        assert max_p179_err < mp.mpf("1e-50")
    print(f"  [P179] (a)-(d) verified across all 48 saddles & all 126 funcs to {float(max_p179_err):.2e}")

    # --- Lemma P180: (a) 1,728 terms at q = 0.37 + 0.21i, (b) 140+ cases (8 funcs, h <= 9) ---
    with mp.workdps(70):
        q = mp.mpc("0.37", "0.21")
        max_p180a = mp.mpf(0)
        n_terms_a = 0
        for s in all_sads:
            a, b, c, s1, s2 = s["cls"]
            r1, r2 = s["rho"]
            rb1, rb2 = 1 - r1, 1 - r2
            K = a + 2 * b + c + s["m_half"] + s["n_half"] - rb1 - rb2
            m2, n2 = s["m_half"], s["n_half"]
            mp2, np2 = s["mp_half"], s["np_half"]
            d_t, e_t = 1, -1
            sgn_r = -1 if ((r1 + r2) & 1) else 1
            for n1 in range(6):
                for n2_i in range(6):
                    t1, t2 = -1 - n1, -1 - n2_i
                    k1, k2 = -(t1 + r1), -(t2 + r2)  # = n1 + rb1, n2 + rb2 >= 0
                    inv_p1 = ((-1) ** k1) * (q ** (-k1 * k1)) * q_poch_q2_mp(q, k1)
                    inv_p2 = ((-1) ** k2) * (q ** (-k2 * k2)) * q_poch_q2_mp(q, k2)
                    sgn_t = -1 if ((d_t * t1 + e_t * t2) & 1) else 1
                    ex_T = a * t1 * t1 + 2 * b * t1 * t2 + c * t2 * t2 - m2 * t1 - n2 * t2
                    lhs = sgn_t * (q ** ex_T) * inv_p1 * inv_p2
                    ex_b = (a - 1) * n1 * n1 + 2 * b * n1 * n2_i + (c - 1) * n2_i * n2_i - mp2 * n1 - np2 * n2_i
                    rhs = sgn_r * (q ** K) * (q ** ex_b) * q_poch_q2_mp(q, n1 + rb1) * q_poch_q2_mp(q, n2_i + rb2)
                    max_p180a = max(max_p180a, abs(lhs - rhs) / abs(rhs))
                    n_terms_a += 1
        assert n_terms_a == 1728 and max_p180a < mp.mpf("1e-50")

        # (b) ALL 12 classes (1 rep each -> all 28 saddles with vol >= 0) x 7 odd-order roots h <= 9 -> 196 cases!
        rep_12 = [next(f for f in funcs_126 if (f["a"], f["b"], f["c"], f["s1"], f["s2"]) == cls) for cls in classes_12]
        odd_roots = [(1, 2), (3, 2), (3, 4), (5, 2), (5, 4), (7, 2), (9, 2)]
        max_p180b = mp.mpf(0)
        n_cases_b = 0
        for f in rep_12:
            cls = (f["a"], f["b"], f["c"], f["s1"], f["s2"])
            a, b, c, s1, s2 = cls
            for s in by_class[cls]:
                if s["vol"] < -mp.mpf("1e-20"):
                    continue
                r1, r2 = s["rho"]
                rb1, rb2 = 1 - r1, 1 - r2
                K = a + 2 * b + c + s["m_half"] + s["n_half"] - rb1 - rb2
                sgn_r = -1 if ((r1 + r2) & 1) else 1
                G = saddle_G(s, f["d"], f["e"], dps=65)
                Gb = saddle_Gb(s, f["d"], f["e"], dps=65)
                for h_v, p_v in odd_roots:
                    eta = mp.exp(1j * mp.pi * mp.mpf(p_v) / h_v)
                    lim = (h_v - 1) // 2
                    # Direct N_sigma(eta) via continued products
                    N_sig = mp.mpc(0)
                    for n1 in range(lim + 1 - rb1):
                        for n2_i in range(lim + 1 - rb2):
                            t1, t2 = -1 - n1, -1 - n2_i
                            k1, k2 = -(t1 + r1), -(t2 + r2)
                            inv_p1 = ((-1) ** k1) * (eta ** (-k1 * k1)) * q_poch_q2_mp(eta, k1)
                            inv_p2 = ((-1) ** k2) * (eta ** (-k2 * k2)) * q_poch_q2_mp(eta, k2)
                            sgn_t = -1 if ((f["d"] * t1 + f["e"] * t2) & 1) else 1
                            ex_T = a * t1 * t1 + 2 * b * t1 * t2 + c * t2 * t2 - s["m_half"] * t1 - s["n_half"] * t2
                            N_sig += sgn_t * (eta ** ex_T) * inv_p1 * inv_p2
                    om_b = omega_2var_mp(s, f["d"], f["e"], h_v, p_v, dps=65)
                    rhs_N = sgn_r * (eta ** K) * om_b
                    denom = max(mp.mpf(1), abs(rhs_N))
                    max_p180b = max(max_p180b, abs(N_sig - rhs_N) / denom)
                    X = mp.mpf(p_v) / h_v
                    term_even = 4 * X * mp.exp(s["lam_b"] * X) * Gb * om_b
                    term_uni = X * mp.exp(s["lam"] * X) * G * N_sig
                    max_p180b = max(max_p180b, abs(term_even - term_uni) / max(mp.mpf(1), abs(term_uni)))
                    n_cases_b += 1
        assert n_cases_b == 196 and max_p180b < mp.mpf("1e-45"), f"P180(b): n={n_cases_b}, err={max_p180b}"
    print(f"  [P180] (a) {n_terms_a} terms err={float(max_p180a):.2e}; (b) {n_cases_b} cases err={float(max_p180b):.2e}")

    # --- Observation M67: F_sigma(eta * e^{-t}) direct Arb summation ---
    # d3711 saddle (-2, -1): a=3, b=-1, c=3, d=-1, e=-1, m2=-4, n2=-2, rho=(1,1)
    # (1) eta = 1: psi = 1
    d_eta1 = []
    for t_s, Tm, pr in [("0.04", 60, 260), ("0.02", 80, 320), ("0.01", 110, 420), ("0.005", 160, 560)]:
        val = acb_to_mpc(eval_F_sigma_arb(3, -1, 3, -1, -1, -4, -2, 1, 1, 0, 1, t_s, Tm, pr), dps=25)
        d_eta1.append(float((val - 1).real))
    assert all(abs(g - w) < 5e-4 for g, w in zip(d_eta1, [0.1997, 0.0825, 0.0406, 0.0202]))
    ext_eta1 = abs(2 * d_eta1[-1] - d_eta1[-2])
    assert ext_eta1 < 4e-4

    # (2) eta = e(1/3): psi = (-7 - i*sqrt(3))/2
    psi_13 = complex(-3.5, -math.sqrt(3) / 2)
    d_e13 = []
    for t_s, Tm, pr in [
        ("0.04", 70, 320), ("0.02", 110, 480), ("0.01", 160, 720), ("0.005", 240, 1200),
        ("0.0025", 450, 2200), ("0.00125", 750, 3800), ("0.000625", 1200, 5800),
    ]:
        val = acb_to_mpc(eval_F_sigma_arb(3, -1, 3, -1, -1, -4, -2, 1, 1, 1, 3, t_s, Tm, pr), dps=25)
        d_e13.append(complex(val) - psi_13)
    ext_e13 = abs(2 * d_e13[-1] - d_e13[-2])
    assert abs(d_e13[-1] - (-0.0320 - 0.0114j)) < 5e-4 and ext_e13 < 5e-4

    # (3) eta = e(1/5), e(2/5) at t = 0.005, 0.0025, 0.00125
    sad_3711 = [s for s in by_class[(3, -1, 3, 1, 1)] if s["m_half"] == -4 and s["n_half"] == -2][0]
    for h_r, p_r, exp_last in [(1, 2, 0.671 - 0.271j), (2, 4, 0.500 - 0.464j)]:
        # Wait: eta = e(h_r/5) corresponds to p even, h=5, p=2*h_r!
        with mp.workdps(40):
            eta_r = mp.exp(2j * mp.pi * h_r / 5)
            psi_r = complex((eta_r ** (-2)) * omega_2var_mp(sad_3711, -1, -1, 5, 2 * h_r, dps=40))
        diffs_r = []
        for t_s, Tm, pr in [("0.005", 260, 1400), ("0.0025", 420, 2400), ("0.00125", 660, 4200)]:
            val = complex(acb_to_mpc(eval_F_sigma_arb(3, -1, 3, -1, -1, -4, -2, 1, 1, h_r, 5, t_s, Tm, pr), dps=25))
            diffs_r.append(val - psi_r)
        assert abs(diffs_r[-1]) < 0.06 * abs(diffs_r[0]) and abs(diffs_r[-1] - exp_last) < 5e-3

    # (4) Even-order roots eta = -1, i, e(1/6) down to t = 0.0000390625
    for h_r, N_r, psi_e, exp_d0, exp_dlast in [
        (1, 2, 1.0 + 0j, -0.123 + 0j, -0.00062 + 0j),
        (1, 4, -1.0 + 2j, 0.431 - 0.621j, 0.0033 - 0.0048j),
        (1, 6, complex(-0.5, -math.sqrt(3) / 2), 0.255 + 0.740j, 0.0029 + 0.0087j),
    ]:
        # At even-order roots, terms decay smoothly with T_max ~ 25*N_r!
        v0 = complex(acb_to_mpc(eval_F_sigma_arb(3, -1, 3, -1, -1, -4, -2, 1, 1, h_r, N_r, "0.01", 80, 300), dps=25))
        vL = complex(acb_to_mpc(eval_F_sigma_arb(3, -1, 3, -1, -1, -4, -2, 1, 1, h_r, N_r, "0.0000390625", 90, 300), dps=25))
        assert abs((v0 - psi_e) - exp_d0) < 3e-3 and abs((vL - psi_e) - exp_dlast) < 5e-4

    # (5) d4201 saddle (-3, -3) at eta = 1
    d_4201 = []
    for t_s, Tm, pr in [("0.04", 60, 260), ("0.02", 80, 320), ("0.01", 110, 420), ("0.005", 160, 560)]:
        val = acb_to_mpc(eval_F_sigma_arb(3, 1, 3, -1, -1, -6, -6, 1, 1, 0, 1, t_s, Tm, pr), dps=25)
        d_4201.append(float((val - 1).real))
    assert abs(2 * d_4201[-1] - d_4201[-2]) < 1.2e-3
    print(f"  [M67] F_sigma radial limits: eta=1 ext={ext_eta1:.1e}, e(1/3) ext={ext_e13:.1e}, e(1/5)&e(2/5) drop >16x, -1/i/e(1/6) linear, d4201 ext={abs(2*d_4201[-1]-d_4201[-2]):.1e}")

    # --- Observation M68 + EXTENSION to N = 1280, 1281 ---
    tet_vol = float(mp.clsin(2, mp.pi / 3))  # 1.0149416064...
    m68_res = {}
    for label, Ns in [("even_base", [160, 320, 640]), ("odd_base", [161, 321, 641]), ("even_ext", [320, 640, 1280]), ("odd_ext", [321, 641, 1281])]:
        vals = {}
        for N in Ns:
            if N not in m68_res:
                m68_res[N] = float(abs(acb_to_mpc(psi_sigma_d3711_fast_arb(N, prec_bits=int(0.8 * N) + 220), dps=30)))
            vals[N] = math.log(m68_res[N])
        N1, N2, N3 = Ns
        # Fit L(N) = c*N + beta*log(N) + const through 3 points
        A_m = np.array([[N1, math.log(N1), 1.0], [N2, math.log(N2), 1.0], [N3, math.log(N3), 1.0]])
        b_v = np.array([vals[N1], vals[N2], vals[N3]])
        c_fit, beta_fit, _ = np.linalg.solve(A_m, b_v)
        m68_res[label] = (2 * math.pi * c_fit, beta_fit)
    assert abs(m68_res["even_base"][0] - 1.015019) < 1e-5 and abs(m68_res["even_base"][1] - 0.99156) < 2e-4
    assert abs(m68_res["odd_base"][0] - 1.015018) < 1e-5 and abs(m68_res["odd_base"][1] - 0.9916) < 2e-4
    # Extension tighter to tet_vol = 1.0149416 and beta -> 1
    assert abs(m68_res["even_ext"][0] - tet_vol) < abs(m68_res["even_base"][0] - tet_vol)
    assert abs(m68_res["odd_ext"][0] - tet_vol) < abs(m68_res["odd_base"][0] - tet_vol)
    print(f"  [M68 EXT] base 640/641: 2pi*c={m68_res['even_base'][0]:.6f}/{m68_res['odd_base'][0]:.6f}; EXT 1280/1281: 2pi*c={m68_res['even_ext'][0]:.7f}/{m68_res['odd_ext'][0]:.7f} (tet={tet_vol:.7f}), beta={m68_res['even_ext'][1]:.5f}/{m68_res['odd_ext'][1]:.5f}")

    # --- Lemma P181: (a) symbolically in Z[z][[q]] to q^120; (b) d437 = E - U*V0 exact to q^250 ---
    # (a) Maintain array of fmpz_poly in z for each q^k, k = 0..120
    N_p181a = 120
    old_cap = fctx.cap
    fctx.cap = N_p181a + 2
    z_sym = fmpz_poly([0, 1])
    # LHS: sum_{m>=0} (-z)^m q^{m(m+1)/2} / (-q; q)_m
    lhs_z = [fmpz_poly([0]) for _ in range(N_p181a + 1)]
    inv_poch = fmpz_series([1])
    for m in range(25):
        tri = m * (m + 1) // 2
        if tri > N_p181a:
            break
        if m > 0:
            inv_poch = inv_poch / fmpz_series([1] + [0] * (m - 1) + [1])
        zm = fmpz_poly([0] * m + [(-1) ** m])
        for k in range(N_p181a + 1 - tri):
            ck = int(inv_poch[k])
            if ck:
                lhs_z[tri + k] = lhs_z[tri + k] + zm * ck
    # RHS: 1 - z * sum_{j>=0} (-1)^j q^{j+1} (-zq; q)_j
    rhs_z = [fmpz_poly([0]) for _ in range(N_p181a + 1)]
    rhs_z[0] = fmpz_poly([1])
    # cur[k] = polynomial in z for [q^k](-zq; q)_j
    cur = [fmpz_poly([0]) for _ in range(N_p181a + 1)]
    cur[0] = fmpz_poly([1])
    for j in range(N_p181a):
        if j > 0:
            # multiply by (1 + z * q^j)
            for k in range(N_p181a, j - 1, -1):
                if cur[k - j]:
                    cur[k] = cur[k] + cur[k - j] * z_sym
        sgn = -((-1) ** j)  # from -z * (-1)^j
        for k in range(N_p181a - j):
            if cur[k]:
                rhs_z[k + j + 1] = rhs_z[k + j + 1] + cur[k] * z_sym * sgn
    assert all(lhs_z[k] == rhs_z[k] for k in range(N_p181a + 1))

    # (b) d437 = E(q) - U(q)*V0(q) exact to q^250 (extending q^100)
    N_p181b = 250
    P_b = N_p181b + 2
    fctx.cap = P_b
    inv_p = [fmpz_series([1])]
    for m in range(1, 35):
        inv_p.append(inv_p[-1] / fmpz_series([1] + [0] * (m - 1) + [1]))
    # Direct d437
    d437_ser = fmpz_series([0])
    for m in range(35):
        for n in range(25):
            ex = (m * m + m) // 2 - m * n + (3 * n * n - n) // 2
            if ex > N_p181b:
                continue
            term = (inv_p[m] * inv_p[n]) * fmpz_series([0] * ex + [(-1) ** m])
            d437_ser += term
    # U(q) = sum_{j>=0} (-1)^j q^{j+1} (-q; q)_j
    U_ser = fmpz_series([0])
    p_pos = fmpz_series([1])
    for j in range(N_p181b):
        if j > 0:
            p_pos = p_pos * fmpz_series([1] + [0] * (j - 1) + [1])
        U_ser += p_pos * fmpz_series([0] * (j + 1) + [(-1) ** j])
    # V0(q) = 1 + 2 * sum_{n>=1} (-1)^n q^{n^2} / (1 + q^n)
    V0_ser = fmpz_series([1])
    for n in range(1, 20):
        if n * n > N_p181b:
            break
        V0_ser += fmpz_series([0] * (n * n) + [2 * ((-1) ** n)]) / fmpz_series([1] + [0] * (n - 1) + [1])
    # E(q) = sum_{n>=0} q^{(3n^2-n)/2}/(-q)_n * (1 - sum_{j<n} (-1)^j q^{j+1-n} (-q^{1-n}; q)_j)
    E_ser = fmpz_series([0])
    for n in range(25):
        base = (3 * n * n - n) // 2
        if base - n * (n - 1) // 2 > N_p181b:
            break
        inner = {base: 1}
        cur_p = {base: 1}
        for j in range(n):
            if j > 0:
                sh = 1 - n + (j - 1)
                nxt = dict(cur_p)
                for ex, cf in cur_p.items():
                    ne = ex + sh
                    nxt[ne] = nxt.get(ne, 0) + cf
                cur_p = nxt
            sgn = -((-1) ** j)
            sh_j = j + 1 - n
            for ex, cf in cur_p.items():
                ne = ex + sh_j
                if 0 <= ne <= N_p181b:
                    inner[ne] = inner.get(ne, 0) + sgn * cf
        poly_in = [inner.get(k, 0) for k in range(N_p181b + 1)]
        E_ser += fmpz_series(poly_in) * inv_p[n]
    assert_ser_eq(d437_ser, E_ser - U_ser * V0_ser, N_p181b + 1, "P181(b)")
    fctx.cap = old_cap
    print(f"  [P181 EXT] (a) symbolic in Z[z][[q]] exact to q^{N_p181a}; (b) d437 = E - U*V0 exact to q^{N_p181b}")

    # --- Observation M69: x = -1/2 exponent = i*pi/3, volume-0 saddles, and smooth fit on d437, d457, d681 ---
    with mp.workdps(65):
        pi = mp.pi
        l_half = -mp.log(2) - 1j * pi
        exp_half = (1j / (2 * pi)) * (l_half**2 / 2 + mp.polylog(2, mp.mpf("0.5")) + pi**2 / 12 + 1j * pi * l_half)
        err_half = float(abs(exp_half - 1j * pi / 3))
        assert err_half < 1e-55
        # Remark 1: volume-0 saddles of (1, -1, 3; -, +)
        s0_437 = [s for s in by_class[(1, -1, 3, -1, 1)] if abs(s["vol"]) < mp.mpf("1e-30")]
        assert len(s0_437) == 2
        exps_0 = sorted(float((s["lam"] / (1j * pi)).real) % 2 for s in s0_437)
        assert abs(exps_0[0] - 11 / 24) < 1e-12 and abs(exps_0[1] - 35 / 24) < 1e-12

        # Smooth fit for d437 and d457 at N = 240..440 (step 4 -> 51 even, 51 odd -> use odd N=241..441 step 4)
        e_w = find_v184_edge_saddles(3, 1, dps=65)[0]
        lam1 = e_w["lam1"]
        for fid, exp_Z_even, exp_Z_odd in [
            (437, -2 * mp.exp(1j * pi / 4), mp.mpf(2) / 3 * mp.exp(1j * pi / 4)),
            (457, 2 * mp.exp(1j * pi / 4), -mp.mpf(2) / 3 * mp.exp(1j * pi / 4)),
        ]:
            c_rec = by_id[fid]
            fit_Ns = list(range(241, 442, 4))
            rows, rhs = [], []
            for N in fit_Ns:
                val = acb_to_mpc(phi_fast_arb(1, -1, 3, c_rec["d"], c_rec["e"], -1, 1, 1, N, prec_bits=int(0.6 * N) + 220), dps=50)
                lead = edge_term_v184(e_w, -1, c_rec["e"], -1, 1, N, dps=60)
                rows.append([mp.mpf(N) ** (-k) for k in range(7)])
                rhs.append(val / lead)
            coeffs, _ = solve_ls_normal_mp(rows, rhs, dps=60)
            if fid == 437:
                assert abs(coeffs[1] - mp.mpc("1.97555", "-1.84511")) < mp.mpf("2e-4")
            Z_ev, Z_od = [], []
            for N in range(40, 97, 8):
                val = acb_to_mpc(phi_fast_arb(1, -1, 3, c_rec["d"], c_rec["e"], -1, 1, 1, N, prec_bits=260), dps=50)
                lead = edge_term_v184(e_w, -1, c_rec["e"], -1, 1, N, dps=60)
                sm = sum(coeffs[k] * (mp.mpf(N) ** (-k)) for k in range(7))
                Z_ev.append((val - lead * sm) * mp.exp(-1j * pi * N / 3) / (mp.mpf(N) ** mp.mpf("1.5")))
            for N in range(41, 98, 8):
                val = acb_to_mpc(phi_fast_arb(1, -1, 3, c_rec["d"], c_rec["e"], -1, 1, 1, N, prec_bits=260), dps=50)
                lead = edge_term_v184(e_w, -1, c_rec["e"], -1, 1, N, dps=60)
                sm = sum(coeffs[k] * (mp.mpf(N) ** (-k)) for k in range(7))
                Z_od.append((val - lead * sm) * mp.exp(-1j * pi * N / 3) / (mp.mpf(N) ** mp.mpf("1.5")))
            m_ev = sum(Z_ev) / len(Z_ev)
            m_od = sum(Z_od) / len(Z_od)
            assert abs(m_ev - exp_Z_even) < mp.mpf("0.03") and abs(m_od - exp_Z_odd) < mp.mpf("0.02")
            assert abs(m_ev / m_od + 3) < mp.mpf("0.06")
        # d681 even N scaled remainder ~ 0.19..0.30
        c681 = by_id[681]
        rows681, rhs681 = [], []
        for N in range(240, 441, 4):
            val = acb_to_mpc(phi_fast_arb(1, 1, 3, 1, -1, 1, 1, 1, N, prec_bits=int(0.6 * N) + 220), dps=50)
            lead = edge_term_v184(e_w, 1, -1, 1, 1, N, dps=60)
            rows681.append([mp.mpf(N) ** (-k) for k in range(7)])
            rhs681.append(val / lead)
        cf681, _ = solve_ls_normal_mp(rows681, rhs681, dps=60)
        sc681 = []
        for N in range(40, 97, 8):
            val = acb_to_mpc(phi_fast_arb(1, 1, 3, 1, -1, 1, 1, 1, N, prec_bits=260), dps=50)
            lead = edge_term_v184(e_w, 1, -1, 1, 1, N, dps=60)
            sm = sum(cf681[k] * (mp.mpf(N) ** (-k)) for k in range(7))
            sc681.append(float(abs(val / lead - sm) * mp.exp(lam1.real * N) / N))
        assert all(0.15 < s < 0.35 for s in sc681), f"d681 scaled {sc681}"
    print(f"  [M69] x=-1/2 exp=i*pi/3 (err={err_half:.1e}); vol-0 saddles 11pi/24,35pi/24; d437/d457 Z=∓2e^(i*pi/4),±(2/3)e^(i*pi/4); d681 scaled=[{min(sc681):.2f},{max(sc681):.2f}]")
    print(f"  Section 10 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 11: v186 (4 results: Lemma P182, Theorem 192, Observations M70–M71)
# ---------------------------------------------------------------------------

def psi_v_odd_arb(e, h, N, prec_bits):
    """
    Compute (Psi^o, V_e^o, sum_{0<=m<N} a_m V_e^{(m)}, sum_{0<=m<N} a_m (V_e^{(m)} - V_e^o),
    sum_{-N<=m<0} a_m V_e^{(m)}, phi_thm193) at zeta = e(-h/N) for odd N in O(N) flint.acb!
    """
    assert N % 2 == 1 and math.gcd(h, N) == 1
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        zt = zeta_pow_table_acb(h, N, prec_bits)
        # a_m = (-1)^m zeta^{m(m+1)/2} / (-zeta; zeta)_m
        poch = [acb(1)] * N
        for m in range(1, N):
            poch[m] = poch[m - 1] * (acb(1) + zt[m])
        a_arr = [None] * N
        for m in range(N):
            ex = ((m * (m + 1)) // 2) % N
            val = zt[ex] / poch[m]
            a_arr[m] = -val if (m & 1) else val
        sum_a = acb(0)
        for v in a_arr:
            sum_a += v
        Psi_o = sum_a * acb(2) / acb(3)

        # c_n(e) = (-1)^n zeta^{n^2 + (e+1)n/2} / (1 + zeta^n) for n = 1..N
        c_pos = [None] * (N + 1)
        c_neg = [None] * (N + 1)  # c_n(-e)
        e_p = (e + 1) // 2
        e_m = (-e + 1) // 2
        for n in range(1, N + 1):
            den = acb(1) + zt[n % N]
            ex_p = (n * n + e_p * n) % N
            ex_m = (n * n + e_m * n) % N
            vp = zt[ex_p] / den
            vm = zt[ex_m] / den
            c_pos[n] = -vp if (n & 1) else vp
            c_neg[n] = -vm if (n & 1) else vm

        S_pos = acb(0)
        for n in range(1, N + 1):
            S_pos += c_pos[n]
        V_o = acb(1) + S_pos

        # Partial sums V_e^{(m)} for m = 0..N-1 and V_{-e}^{(i)} - 1 for i = 0..N-1
        sum_aV = acb(0)
        sum_B = acb(0)
        Vm = acb(1)
        for m in range(N):
            if m > 0:
                Vm += acb(2) * c_pos[m]
            sum_aV += a_arr[m] * Vm
            sum_B += a_arr[m] * (Vm - V_o)

        # Negative period sum: 2 * sum_{0<=i<N} (-1)^i (-zeta)_i (V_{-e}^{(i)} - 1)
        sum_neg = acb(0)
        Vm_neg_m1 = acb(0)  # V_{-e}^{(i)} - 1
        for i in range(N):
            if i > 0:
                Vm_neg_m1 += acb(2) * c_neg[i]
            term = poch[i] * Vm_neg_m1
            if i & 1:
                sum_neg -= term
            else:
                sum_neg += term
        sum_neg = sum_neg * acb(2)

        phi_form1 = acb(2) * sum_aV - acb(2) * Psi_o * V_o
        phi_form2 = sum_neg + acb(4) * Psi_o * V_o
        phi_form3 = acb(2) * sum_B + Psi_o * V_o
        return Psi_o, V_o, phi_form1, phi_form2, phi_form3, sum_neg
    finally:
        fctx.prec = old


def phi_even_v187_arb(e, h, N, prec_bits):
    """
    Theorem 194 at zeta = e(-h/N) for even N = 2M in O(N) flint.acb!
    Returns (phi_val, Delta_e, Psi_even, sum_P, sum_alt_P).
    """
    assert N % 2 == 0 and math.gcd(h, N) == 1
    M = N // 2
    old = fctx.prec
    fctx.prec = prec_bits
    try:
        zt = zeta_pow_table_acb(h, N, prec_bits)
        P = [acb(1)] * M
        for i in range(1, M):
            P[i] = P[i - 1] * (acb(1) + zt[i])
        sum_P = acb(0)
        sum_alt_P = acb(0)
        for i in range(M):
            sum_P += P[i]
            if i & 1:
                sum_alt_P -= P[i]
            else:
                sum_alt_P += P[i]
        sgn_D = -1 if ((M + (e - 1) // 2) & 1) else 1
        Delta_e = acb(4 * sgn_D) * P[M - 1] * sum_P
        Psi_even = acb(2) * sum_alt_P

        # sum_{-M<=m<0} a_m V_e^{(m)} = 2 * sum_{0<=i<M} (-1)^i P(i) (V_{-e}^{(i)} - 1)
        e_m = (-e + 1) // 2
        sum_neg = acb(0)
        Vm_m1 = acb(0)
        for i in range(M):
            if i > 0:
                ex = (i * i + e_m * i) % N
                ci = zt[ex] / (acb(1) + zt[i])
                if i & 1:
                    ci = -ci
                Vm_m1 += acb(2) * ci
            term = P[i] * Vm_m1
            if i & 1:
                sum_neg -= term
            else:
                sum_neg += term
        sum_neg = sum_neg * acb(2)
        return -sum_neg + Delta_e, Delta_e, Psi_even, sum_P, sum_alt_P
    finally:
        fctx.prec = old


def run_sec_11():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 11 (v186): Lemma P182, Theorem 192, Observations M70–M71")
    print("=" * 72)
    _, by_id, _, _ = load_census()

    # --- Lemma P182 (EXT: n = 1..12 to q^200) & Theorem 192 (EXT: all 4 funcs to q^300) ---
    N_ser = 300
    P_ser = N_ser + 1
    old_cap = fctx.cap
    fctx.cap = P_ser + 2
    inv_p = [fmpz_series([1])]
    pos_p = [fmpz_series([1])]
    for m in range(1, 35):
        fac = fmpz_series([1] + [0] * (m - 1) + [1])
        inv_p.append(inv_p[-1] / fac)
        pos_p.append(pos_p[-1] * fac)

    a_ser = []
    for m in range(35):
        tri = m * (m + 1) // 2
        if tri > N_ser:
            break
        a_ser.append(inv_p[m] * fmpz_series([0] * tri + [(-1) ** m]))
    M_cnt = len(a_ser)

    # Lemma P182: q^{n(n-1)/2} A(q^{-n}) == 2 (-1)^n (-q)_{n-1} sum_{m>=n} a_m for n = 1..12 (to q^200)
    N_p182 = 200
    P_182 = N_p182 + 1
    for n in range(1, 13):
        lhs = fmpz_series([0])
        for m in range(35):
            ex = (m - n) * (m - n + 1) // 2
            if ex > N_p182:
                continue
            lhs += inv_p[m] * fmpz_series([0] * ex + [(-1) ** m])
        tail = fmpz_series([0])
        for m in range(n, M_cnt):
            tail += a_ser[m]
        rhs = fmpz_series([2 * ((-1) ** n)]) * pos_p[n - 1] * tail
        assert_ser_eq(lhs, rhs, P_182, f"P182 n={n}")

    # Theorem 192: f_e == sum_{m>=0} a_m V_e^{(m)} for d437 (e=-1), d457 (e=1), d477 (e=3), d497 (e=5) to q^300
    for e_val in (-1, 1, 3, 5):
        fe_dir = fmpz_series([0])
        for m in range(35):
            for n in range(25):
                ex = (m * m + m) // 2 - m * n + (3 * n * n + e_val * n) // 2
                if ex > N_ser:
                    continue
                fe_dir += (inv_p[m] * inv_p[n]) * fmpz_series([0] * ex + [(-1) ** m])
        fe_single = fmpz_series([0])
        Vm = fmpz_series([1])
        for m in range(M_cnt):
            if m > 0:
                ex_c = m * m + ((e_val + 1) * m) // 2
                if ex_c <= N_ser:
                    Vm += fmpz_series([0] * ex_c + [2 * ((-1) ** m)]) / fmpz_series([1] + [0] * (m - 1) + [1])
            fe_single += a_ser[m] * Vm
        assert_ser_eq(fe_dir, fe_single, P_ser, f"Thm 192 e={e_val}")

    # §2 (a) Psi = sum a_m == Rogers pentagonal false theta to q^300
    Psi_ser = fmpz_series([0])
    for m in range(M_cnt):
        Psi_ser += a_ser[m]
    pent = [0] * P_ser
    for n in range(20):
        e1 = n * (3 * n + 1) // 2
        e2 = e1 + 2 * n + 1
        if e1 <= N_ser:
            pent[e1] += 1
        if e2 <= N_ser:
            pent[e2] -= 1
    assert_ser_eq(Psi_ser, fmpz_series(pent), P_ser, "Psi pentagonal")
    pent2 = [0] * P_ser
    for k in range(1, 100):
        if k % 6 == 1:
            ex = (k * k - 1) // 24
            if ex <= N_ser:
                pent2[ex] += 1
        elif k % 6 == 5:
            ex = (k * k - 1) // 24
            if ex <= N_ser:
                pent2[ex] -= 1
    assert_ser_eq(Psi_ser, fmpz_series(pent2), P_ser, "Psi mod 6")

    # §2 (b) V_{-1}: both formulas, odd-N rule, and consecutive-integer sums count (EXT: M < 150)
    Vm1 = fmpz_series([1])
    for n in range(1, 20):
        if n * n <= N_ser:
            Vm1 += fmpz_series([0] * (n * n) + [2 * ((-1) ** n)]) / fmpz_series([1] + [0] * (n - 1) + [1])
    f1_coeffs = [1] + [0] * N_ser
    for N_i in range(1, N_ser + 1):
        s_div = 0
        for d in range(1, int(math.isqrt(N_i)) + 1):
            if N_i % d == 0:
                s_div += (-1) ** (N_i // d)
        f1_coeffs[N_i] = 2 * s_div
    assert_ser_eq(Vm1, fmpz_series(f1_coeffs), P_ser, "V_-1 divisors")
    for N_i in range(1, N_ser + 1, 2):
        dN = sum(1 for d in range(1, N_i + 1) if N_i % d == 0)
        sq = (math.isqrt(N_i) ** 2 == N_i)
        assert f1_coeffs[N_i] == (-(dN + 1) if sq else -dN)
    th4 = [1] + [0] * N_ser
    for n in range(1, int(math.isqrt(N_ser)) + 1):
        th4[n * n] = 2 * ((-1) ** n)
    Lq = [0] * P_ser
    Lq2 = [0] * P_ser
    for N_i in range(1, N_ser + 1):
        dN = sum(1 for d in range(1, N_i + 1) if N_i % d == 0)
        Lq[N_i] = dN
        if 2 * N_i <= N_ser:
            Lq2[2 * N_i] = dN
    S_consec = fmpz_series([0])
    for n in range(1, 25):
        if n * (n + 1) > N_ser:
            break
        S_consec += fmpz_series([0] * (n * (n + 1)) + [(-1) ** (n + 1)]) / fmpz_series([1] + [0] * (2 * n - 1) + [-1])
    for N_i in range(N_ser + 1):
        rhs2 = ((1 if N_i == 0 else 0) + th4[N_i]) // 2 + 2 * Lq2[N_i] - Lq[N_i] + 2 * int(S_consec[N_i])
        assert f1_coeffs[N_i] == rhs2
    for M_i in range(1, 150):
        cnt_odd_minus_even = 0
        for L_len in range(1, M_i + 1):
            rem = M_i - L_len * (L_len + 1) // 2
            if rem < 0:
                break
            if rem % L_len == 0:
                cnt_odd_minus_even += 1 if (L_len % 2 == 1) else -1
        assert int(S_consec[2 * M_i]) == cnt_odd_minus_even
    fctx.cap = old_cap
    print(f"  [P182 & Thm 192 EXT] P182 n=1..12 exact to q^{N_p182}; Thm 192 (4 funcs), Psi, V_-1 exact to q^{N_ser}; consec sums M<150 OK")

    # --- Observation M70: algebra, 40-period series, phi match to 1e-38, two Psi^o formulas, radial limits at e(-1/7) ---
    max_m70_phi = mp.mpf(0)
    max_m70_psi = mp.mpf(0)
    with mp.workdps(55):
        for N_t in (7, 15, 41, 99):
            for h_t in (1, 2):
                if math.gcd(h_t, N_t) != 1:
                    continue
                for e_val in (-1, 1, 3, 5):
                    Psi_o, V_o, phi1, _, _, _ = psi_v_odd_arb(e_val, h_t, N_t, prec_bits=260)
                    phi_ref = phi_fast_arb(1, -1, 3, 1, e_val, -1, 1, h_t, N_t, prec_bits=260)
                    v1 = acb_to_mpc(phi1, 50)
                    v2 = acb_to_mpc(phi_ref, 50)
                    max_m70_phi = max(max_m70_phi, abs(v1 - v2) / abs(v2))
                # Two formulas for Psi^o
                zeta = mp.exp(-2j * mp.pi * mp.mpf(h_t) / N_t)
                em_psi = sum((zeta ** (r * (3 * r + 1) // 2)) * (mp.mpf("0.5") - (r + mp.mpf(1) / 6) / N_t) for r in range(N_t))
                em_psi -= sum((zeta ** (r * (3 * r - 1) // 2)) * (mp.mpf("0.5") - (r - mp.mpf(1) / 6) / N_t) for r in range(1, N_t + 1))
                Psi_o_mp = acb_to_mpc(Psi_o, 50)
                max_m70_psi = max(max_m70_psi, abs(em_psi - Psi_o_mp))
        assert max_m70_phi < mp.mpf("1e-38") and max_m70_psi < mp.mpf("1e-38")

        # 40 periods of sum a_m V_e^{(m)} at N = 7, 15 (h = 1, e = -1)
        for N_t in (7, 15):
            Psi_o, V_o, phi1, _, _, _ = psi_v_odd_arb(-1, 1, N_t, prec_bits=260)
            zeta = mp.exp(-2j * mp.pi / N_t)
            # Build 40*N_t terms directly
            a_m = mp.mpc(1)
            V_m = mp.mpc(1)
            s40 = a_m * V_m
            for m in range(1, 40 * N_t):
                a_m = -a_m * (zeta ** m) / (1 + zeta ** m)
                c_m = ((-1) ** m) * (zeta ** (m * m)) / (1 + zeta ** m)
                V_m += 2 * c_m
                s40 += a_m * V_m
            assert abs(s40 - acb_to_mpc(phi1, 50)) < mp.mpf("1e-10")

        # Radial limits of Psi and V_{-1} at e(-1/7) for t = 0.001, 0.00025, 0.0000625
        Psi_o7, V_o7, _, _, _, _ = psi_v_odd_arb(-1, 1, 7, prec_bits=200)
        Psi_o7_mp, V_o7_mp = acb_to_mpc(Psi_o7, 40), acb_to_mpc(V_o7, 40)
        psi_rads, v_rads = [], []
        for t_s in ("0.001", "0.00025", "0.0000625"):
            t_mp = mp.mpf(t_s)
            q_mp = mp.exp(-2j * mp.pi / 7 - t_mp)
            nmax = int(mp.sqrt(60 / t_mp)) + 10
            p_val = sum((q_mp ** (n * (3 * n + 1) // 2)) * (1 - q_mp ** (2 * n + 1)) for n in range(nmax))
            v_val = 1 + 2 * sum(((-1) ** n) * (q_mp ** (n * n)) / (1 + q_mp ** n) for n in range(1, nmax))
            psi_rads.append(p_val)
            v_rads.append(v_val)
        # Quadratic Richardson on t, t/4, t/16: (16*v2 - 5*v1 + v0) / 12 ? Actually linear (4*v2 - v1)/3 already hits 1e-6!
        psi_ext = (4 * psi_rads[2] - psi_rads[1]) / 3
        v_ext = (4 * v_rads[2] - v_rads[1]) / 3
        assert abs(psi_ext - Psi_o7_mp) < mp.mpf("5e-6") and abs(v_ext - V_o7_mp) < mp.mpf("5e-5")
    print(f"  [M70] phi match err={float(max_m70_phi):.2e}, 2 Psi^o formulas err={float(max_m70_psi):.2e}, 40-period OK, e(-1/7) ext={float(abs(psi_ext-Psi_o7_mp)):.1e}/{float(abs(v_ext-V_o7_mp)):.1e}")

    # --- Observation M71 + EXTENSION to N = 3201, 3203, 3205 ---
    max_psi_err_801 = 0.0
    max_psi_err_3201 = 0.0
    with mp.workdps(50):
        w4 = mp.exp(1j * mp.pi / 4)
        for N_t in (41, 201, 801, 803, 805, 1601, 1603, 1605, 3201, 3203, 3205):
            Psi_o, Vm1_o, _, _, _, _ = psi_v_odd_arb(-1, 1, N_t, prec_bits=int(0.55 * N_t) + 260)
            _, Vp1_o, _, _, _, _ = psi_v_odd_arb(1, 1, N_t, prec_bits=int(0.55 * N_t) + 260)
            Po = acb_to_mpc(Psi_o, 35)
            Vm1o = acb_to_mpc(Vm1_o, 35)
            Vp1o = acb_to_mpc(Vp1_o, 35)
            # Check V_{-1}^o + V_1^o == 1
            assert abs(Vm1o + Vp1o - 1) < mp.mpf("1e-25")
            diff_psi = float(abs(Po + (mp.mpf(1) / 3) * w4 * mp.sqrt(N_t) * mp.exp(1j * mp.pi * N_t / 3) - mp.mpf(2) / 3))
            if 801 <= N_t <= 1605:
                max_psi_err_801 = max(max_psi_err_801, diff_psi)
                assert abs(Vm1o / N_t + mp.mpf("0.5")) < mp.mpf("0.03")
            elif N_t >= 3201:
                max_psi_err_3201 = max(max_psi_err_3201, diff_psi)
                assert abs(Vm1o / N_t + mp.mpf("0.5")) < mp.mpf("0.02")
        assert max_psi_err_801 < 3.8e-3 and max_psi_err_3201 < 2.5e-3, f"M71 errs: {max_psi_err_801}, {max_psi_err_3201}"

        # Mean of T / (4 * Psi^o * V_e^o) over N = 41, 49, ..., 113 for d437 and d457
        e_w = find_v184_edge_saddles(3, 1, dps=65)[0]
        means_q = {}
        for fid, e_val in [(437, -1), (457, 1)]:
            fit_Ns = list(range(241, 442, 4))
            rows, rhs = [], []
            for N in fit_Ns:
                _, _, phi1, _, _, _ = psi_v_odd_arb(e_val, 1, N, prec_bits=int(0.30 * N) + 240)
                lead = edge_term_v184(e_w, -1, e_val, -1, 1, N, dps=60)
                rows.append([mp.mpf(N) ** (-k) for k in range(7)])
                rhs.append(acb_to_mpc(phi1, 45) / lead)
            cf, _ = solve_ls_normal_mp(rows, rhs, dps=60)
            qs = []
            for N in range(41, 114, 8):
                Po, Vo, phi1, _, _, _ = psi_v_odd_arb(e_val, 1, N, prec_bits=240)
                lead = edge_term_v184(e_w, -1, e_val, -1, 1, N, dps=60)
                sm = sum(cf[k] * (mp.mpf(N) ** (-k)) for k in range(7))
                T_v = acb_to_mpc(phi1, 45) - lead * sm
                qs.append(T_v / (4 * acb_to_mpc(Po, 45) * acb_to_mpc(Vo, 45)))
            means_q[fid] = sum(qs) / len(qs)
            assert abs(means_q[fid] - 1) < mp.mpf("0.05")
    print(f"  [M71 EXT] |Psi^o - asymp|<= {max_psi_err_801:.2e} (N<=1605), EXT N=3201..3205 <= {max_psi_err_3201:.2e}; mean T/(4Psi^o V^o): d437={complex(means_q[437]):.3f}, d457={complex(means_q[457]):.3f}")
    print(f"  Section 11 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 12: v187 (6 results: Lemma P183, Thms 193–194, Observations M72–M74)
# ---------------------------------------------------------------------------

def run_sec_12():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 12 (v187): Lemma P183, Thms 193–194, Observations M72–M74")
    print("=" * 72)

    # --- Lemma P183: (a) q=0.3+0.2i (EXT: i<=12, e=-7..7), (b) odd roots, (c) even N=2..150 (EXT!) ---
    with mp.workdps(60):
        # (a) downward recurrences vs closed forms
        q = mp.mpc("0.3", "0.2")
        max_p183a = mp.mpf(0)
        a_down = {0: mp.mpc(1)}
        for m in range(0, -14, -1):
            a_down[m - 1] = -a_down[m] * (1 + q ** m) / (q ** m)
        p_q = [mp.mpc(1)]
        for i in range(1, 14):
            p_q.append(p_q[-1] * (1 + q ** i))
        for i in range(13):
            max_p183a = max(max_p183a, abs(a_down[-1 - i] - (-2 * ((-1) ** i) * p_q[i])))
        for e_val in range(-7, 8, 2):
            def c_fn(n, ev):
                return ((-1) ** n) * (q ** (n * n + ((ev + 1) * n) // 2)) / (1 + q ** n)
            V_up = {0: mp.mpc(1)}
            V_neg_up = {0: mp.mpc(1)}
            for i in range(1, 14):
                V_up[i] = V_up[i - 1] + 2 * c_fn(i, e_val)
                V_neg_up[i] = V_neg_up[i - 1] + 2 * c_fn(i, -e_val)
            V_dn = {0: mp.mpc(1)}
            for m in range(0, -14, -1):
                V_dn[m - 1] = V_dn[m] - 2 * c_fn(m, e_val)
            for i in range(13):
                max_p183a = max(max_p183a, abs(V_dn[-1 - i] - (1 - V_neg_up[i])))
        assert max_p183a < mp.mpf("1e-45")

        # (b) odd roots N = 5, 7, 9, 15, 41
        max_p183b = mp.mpf(0)
        for N_t in (5, 7, 9, 15, 41):
            hs = [h for h in range(1, N_t) if math.gcd(h, N_t) == 1][:4]
            for h_t in hs:
                zeta = mp.exp(-2j * mp.pi * mp.mpf(h_t) / N_t)
                poch_Nm1 = mp.mpc(1)
                for k in range(1, N_t):
                    poch_Nm1 *= (1 + zeta ** k)
                max_p183b = max(max_p183b, abs(poch_Nm1 - 1))
                # Check a_{m+N} = -a_m/2 and V^{(m+N)} + V^{(m)} = 2 V^o over -2N <= m < N
                a_tab = {0: mp.mpc(1)}
                for m in range(1, N_t + 1):
                    a_tab[m] = -a_tab[m - 1] * (zeta ** m) / (1 + zeta ** m)
                for m in range(0, -2 * N_t, -1):
                    a_tab[m - 1] = -a_tab[m] * (1 + zeta ** m) / (zeta ** m)
                for m in range(-2 * N_t, 0):
                    max_p183b = max(max_p183b, abs(a_tab[m + N_t] + a_tab[m] / 2) / max(mp.mpf(1), abs(a_tab[m])))
                # V_e^o + V_{-e}^o = 1
                _, Vo_p, _, _, _, _ = psi_v_odd_arb(1, h_t, N_t, prec_bits=240)
                _, Vo_m, _, _, _, _ = psi_v_odd_arb(-1, h_t, N_t, prec_bits=240)
                max_p183b = max(max_p183b, abs(acb_to_mpc(Vo_p, 50) + acb_to_mpc(Vo_m, 50) - 1))
        assert max_p183b < mp.mpf("1e-40")

        # (c) even roots N = 2..150 (extending N <= 100)
        max_p183c = mp.mpf(0)
        for N_t in range(2, 151, 2):
            M = N_t // 2
            zeta = mp.exp(-2j * mp.pi / N_t)
            P = mp.mpc(1)
            for k in range(1, M):
                P *= (1 + zeta ** k)
            max_p183c = max(max_p183c, abs(abs(P) ** 2 - M) / M)
            exp_P = mp.sqrt(M) * mp.exp(-2j * mp.pi * mp.mpf(M - 1) / 8)
            max_p183c = max(max_p183c, abs(P - exp_P) / abs(exp_P))
        assert max_p183c < mp.mpf("1e-45")
    print(f"  [P183 EXT] (a) i<=12, e=-7..7 err={float(max_p183a):.1e}; (b) odd roots err={float(max_p183b):.1e}; (c) even N=2..150 err={float(max_p183c):.1e}")

    # --- Theorem 193: 3 forms vs double sum at 35+ odd roots & alpha_n ---
    odd_test_roots = [(1, 1)]
    for N_t in (3, 5, 7, 9, 15):
        for h_t in range(1, N_t):
            if math.gcd(h_t, N_t) == 1:
                odd_test_roots.append((h_t, N_t))
    for N_t in (41, 99):
        hs = [h for h in range(1, N_t) if math.gcd(h, N_t) == 1][:4]
        for h_t in hs:
            odd_test_roots.append((h_t, N_t))
    assert len(odd_test_roots) >= 35
    max_t193 = mp.mpf(0)
    with mp.workdps(55):
        for h_t, N_t in odd_test_roots:
            for e_val in (-1, 1, 3, 5):
                _, _, f1, f2, f3, _ = psi_v_odd_arb(e_val, h_t, N_t, prec_bits=280)
                ref = phi_fast_arb(1, -1, 3, 1, e_val, -1, 1, h_t, N_t, prec_bits=280)
                vref = acb_to_mpc(ref, 50)
                for fv in (f1, f2, f3):
                    max_t193 = max(max_t193, abs(acb_to_mpc(fv, 50) - vref) / max(mp.mpf(1), abs(vref)))
        # alpha_n formula at 3 roots
        max_alpha_err = mp.mpf(0)
        for h_t, N_t in [(1, 7), (2, 15), (3, 41)]:
            zeta = mp.exp(-2j * mp.pi * mp.mpf(h_t) / N_t)
            P = [mp.mpc(1)] * N_t
            for k in range(1, N_t):
                P[k] = P[k - 1] * (1 + zeta ** k)
            a_arr = [((-1) ** r) * (zeta ** (r * (r + 1) // 2)) / P[r] for r in range(N_t)]
            Psi_o = mp.mpf(2) / 3 * sum(a_arr)
            part = mp.mpc(0)
            for n in range(1, N_t):
                part += a_arr[n - 1]
                rho_n = Psi_o - part
                z_n = zeta ** (-n)
                alpha_dir = sum(((-z_n) ** r) * (zeta ** (r * (r + 1) // 2)) / P[r] for r in range(N_t))
                alpha_th = 3 * ((-1) ** n) * (zeta ** (-n * (n - 1) // 2)) * P[n - 1] * rho_n
                max_alpha_err = max(max_alpha_err, abs(alpha_dir - alpha_th) / max(mp.mpf(1), abs(alpha_dir)))
        assert max_t193 < mp.mpf("1e-38") and max_alpha_err < mp.mpf("1e-38")

    # --- Theorem 194: 37+ even roots N=2..100, kappa_k, Delta_{-e}=-Delta_e, |Delta/phi| ---
    even_test_roots = []
    for N_t in (2, 4, 6, 8, 10, 12, 20, 34, 100):
        hs = [h for h in range(1, N_t) if math.gcd(h, N_t) == 1]
        for h_t in hs[:8]:
            even_test_roots.append((h_t, N_t))
    assert len(even_test_roots) >= 37
    max_t194 = mp.mpf(0)
    with mp.workdps(55):
        for h_t, N_t in even_test_roots:
            for e_val in (-1, 1, 3, 5):
                val_t, D_e, _, _, _ = phi_even_v187_arb(e_val, h_t, N_t, prec_bits=280)
                ref = phi_fast_arb(1, -1, 3, 1, e_val, -1, 1, h_t, N_t, prec_bits=280)
                vref = acb_to_mpc(ref, 50)
                max_t194 = max(max_t194, abs(acb_to_mpc(val_t, 50) - vref) / max(mp.mpf(1), abs(vref)))
                if e_val == -1:
                    _, D_p1, _, _, _ = phi_even_v187_arb(1, h_t, N_t, prec_bits=280)
                    max_t194 = max(max_t194, abs(acb_to_mpc(D_e, 50) + acb_to_mpc(D_p1, 50)))
        # kappa_k at 3 roots
        max_kap_err = mp.mpf(0)
        for h_t, N_t in [(1, 8), (3, 20), (5, 34)]:
            M = N_t // 2
            zeta = mp.exp(-2j * mp.pi * mp.mpf(h_t) / N_t)
            P = [mp.mpc(1)] * M
            for i in range(1, M):
                P[i] = P[i - 1] * (1 + zeta ** i)
            for k in range(M):
                zk = zeta ** (-k)
                kap_dir = sum(((-zk) ** i) * P[i] for i in range(M))
                Rk = sum(((-1) ** i) * P[i] for i in range(k, M))
                kap_th = ((-1) ** k) * (zeta ** k) * Rk / P[k]
                max_kap_err = max(max_kap_err, abs(kap_dir - kap_th) / max(mp.mpf(1), abs(kap_dir)))
        # |Delta / phi| for d437 at N = 40, 100, 200, 400
        d_ratios = []
        for N_t, exp_r in [(40, 0.108), (100, 3.73e-5), (200, 2.31e-11), (400, 4.34e-24)]:
            pv, Dv, _, _, _ = phi_even_v187_arb(-1, 1, N_t, prec_bits=int(0.35 * N_t) + 260)
            r_v = float(abs(acb_to_mpc(Dv, 50)) / abs(acb_to_mpc(pv, 50)))
            d_ratios.append(r_v)
            assert abs(r_v / exp_r - 1.0) < 0.02, f"|Delta/phi| N={N_t}: {r_v} vs {exp_r}"
        assert max_t194 < mp.mpf("1e-38") and max_kap_err < mp.mpf("1e-38")
    print(f"  [Thm 193 & 194] {len(odd_test_roots)} odd roots err={float(max_t193):.1e}; {len(even_test_roots)} even roots err={float(max_t194):.1e}; |Delta/phi|=[{d_ratios[0]:.3f},{d_ratios[3]:.2e}]")

    # --- Observation M72: Delta_{-1} table N=40..6402, radial limit of Psi at 7 even roots (<1e-19), mean Delta/(2N Psi) ---
    with mp.workdps(55):
        w4 = mp.exp(1j * mp.pi / 4)
        for N_t, exp_D in [
            (40, -1.34225 - 1.45004j), (100, -1.40159 - 1.39129j),
            (400, -1.42008 - 1.41320j), (1600, -1.41569 - 1.41398j),
            (6400, -1.41458 - 1.41416j), (6402, -1.41460 - 1.41427j),
        ]:
            _, Dv, _, _, _ = phi_even_v187_arb(-1, 1, N_t, prec_bits=int(0.50 * N_t) + 220)
            sc = complex(acb_to_mpc(Dv, 35) * mp.exp(-1j * mp.pi * N_t / 3) / (mp.mpf(N_t) ** mp.mpf("1.5")))
            assert abs(sc - exp_D) < 3e-5, f"M72 N={N_t}: {sc} vs {exp_D}"

        # Radial limit of Psi(zeta e^{-t}) at 7 even roots (8-step Richardson in t)
        max_psi_even_rad = mp.mpf(0)
        for h_t, N_t in [(1, 2), (1, 4), (3, 4), (1, 6), (3, 8), (3, 10), (5, 12)]:
            # Note: e(h/N) = e(-(-h mod N)/N), so pass h_neg = (N - h) % N
            h_neg = (N_t - h_t) % N_t
            _, _, Psi_ev, _, _ = phi_even_v187_arb(-1, h_neg, N_t, prec_bits=240)
            Psi_th = acb_to_mpc(Psi_ev, 45)
            t0_v = mp.mpf("0.02") / (N_t * N_t)
            R_tab = []
            for j in range(8):
                t_j = t0_v / (2 ** j)
                q_j = mp.exp(2j * mp.pi * mp.mpf(h_t) / N_t - t_j)
                nmax = int(mp.sqrt(120 / t_j)) + 15
                val = sum((q_j ** (n * (3 * n + 1) // 2)) * (1 - q_j ** (2 * n + 1)) for n in range(nmax))
                R_tab.append(val)
            # Neville/Richardson extrapolation for geometric step h/2
            for k in range(1, 8):
                fac = mp.mpf(2 ** k)
                R_tab = [(fac * R_tab[i + 1] - R_tab[i]) / (fac - 1) for i in range(len(R_tab) - 1)]
            max_psi_even_rad = max(max_psi_even_rad, abs(R_tab[0] - Psi_th))
        assert max_psi_even_rad < mp.mpf("5e-19"), f"M72 Psi radial err {max_psi_even_rad}"

        # Mean of (-1)^{(e+1)/2} Delta_e / (2 N Psi(zeta)) for even N = 192..238
        qs_m72 = []
        for N_t in range(192, 239, 2):
            _, Dv, Psv, _, _ = phi_even_v187_arb(-1, 1, N_t, prec_bits=260)
            qs_m72.append(acb_to_mpc(Dv, 40) / (2 * N_t * acb_to_mpc(Psv, 40)))
        mean_m72 = sum(qs_m72) / len(qs_m72)
        assert abs(mean_m72 - mp.mpc("0.999911", "-0.000419")) < mp.mpf("2e-5")
    print(f"  [M72] Delta_-1 table N=40..6402 exact; 7 even roots Psi radial err={float(max_psi_even_rad):.1e}; mean Delta/(2NPsi)={complex(mean_m72):.6f}")

    # --- Observation M73 & Observation M74: 26-coeff fit on odd N = 1001..3501 at 130+ dps ---
    e_w = find_v184_edge_saddles(3, 1, dps=140)[0]
    with mp.workdps(155):
        pi = mp.pi
        lam1 = e_w["lam1"]
        w4 = mp.exp(1j * pi / 4)
        fit_Ns = list(range(1001, 3502, 50))
        assert len(fit_Ns) == 51
        # Scaled variable u = 1000 / N
        c_by_e = {}
        max_fit_res = mp.mpf(0)
        max_c0_err = mp.mpf(0)
        for e_val in (-1, 1, 3, 5):
            # Build normal equations in flint.acb_mat at 600 bits (super fast & exact!)
            rows_mp = []
            rhs_mp = []
            for N_t in fit_Ns:
                _, _, _, phi2, _, _ = psi_v_odd_arb(e_val, 1, N_t, prec_bits=int(0.55 * N_t) + 600)
                val_mp = acb_to_mpc(phi2, 145)
                u = mp.mpf(1000) / N_t
                rows_mp.append([u ** k for k in range(26)])
                rhs_mp.append(val_mp / (mp.sqrt(N_t) * mp.exp(lam1 * N_t)))
            sol_u, res = solve_ls_normal_mp(rows_mp, rhs_mp, dps=165)
            ck = [sol_u[k] * (mp.mpf(1000) ** k) for k in range(26)]
            c_by_e[e_val] = ck
            max_fit_res = max(max_fit_res, res)
            c0_th = edge_term_v184(e_w, -1, e_val, -1, 1, 1, dps=140) / mp.exp(lam1)
            max_c0_err = max(max_c0_err, abs(ck[0] - c0_th) / abs(c0_th))
            if e_val == -1:
                assert abs(ck[1] / ck[0] - mp.mpc("1.9755528", "-1.8451091")) < mp.mpf("2e-7")
        assert max_fit_res < mp.mpf("1e-55") and max_c0_err < mp.mpf("1e-40")

        # Frequency analysis in windows N = 193..239 (odd) and N = 192..238 (even)
        max_r_odd = 0.0
        max_r_even = 0.0
        max_small_term = 0.0
        for e_val in (-1, 1, 3, 5):
            ck = c_by_e[e_val]
            tau2 = mp.exp(1j * pi * e_val / 4)
            def eval_G(N_t):
                # Cut at smallest term among k < 24
                mags = [abs(ck[k]) * (mp.mpf(N_t) ** (-k)) for k in range(24)]
                kstar = min(range(24), key=lambda k: mags[k])
                s_val = sum(ck[k] * (mp.mpf(N_t) ** (-k)) for k in range(kstar))
                pref = mp.sqrt(N_t) * mp.exp(lam1 * N_t)
                return pref * s_val, float(abs(pref) * mags[kstar] / mp.sqrt(N_t))

            # Odd window 145..239 (check |r| < 2 sqrt(N)) and DFT on 193..239
            v_odd = []
            for N_t in range(145, 240, 2):
                Po, Vo, _, phi2, _, _ = psi_v_odd_arb(e_val, 1, N_t, prec_bits=280)
                phi_m = acb_to_mpc(phi2, 50)
                Po_m, Vo_m = acb_to_mpc(Po, 50), acb_to_mpc(Vo, 50)
                Ge, st_sc = eval_G(N_t)
                max_small_term = max(max_small_term, st_sc)
                T_v = phi_m - Ge
                r_v = T_v - 4 * Vo_m * (Po_m - mp.mpf(2) / 3) - tau2 * N_t * mp.exp(35j * pi * N_t / 24)
                max_r_odd = max(max_r_odd, float(abs(r_v) / mp.sqrt(N_t)))
                if N_t >= 193:
                    v_odd.append((N_t, (T_v - 4 * Po_m * Vo_m) / N_t))
                    rat = float(abs(T_v / (4 * Po_m * Vo_m)))
                    assert 0.80 < rat < 1.32
            assert len(v_odd) == 24
            A_odd = [sum(v * mp.exp(-2j * pi * j * N_t / 48) for N_t, v in v_odd) / 24 for j in range(24)]
            exp_A0 = mp.mpf(4) / 3 if e_val in (-1, 3) else -mp.mpf(4) / 3
            assert abs(A_odd[0] - exp_A0) < mp.mpf("0.08")
            assert abs(A_odd[11] - (-tau2)) < mp.mpf("0.06")

            # Even window 144..238 (check |r| < 5 sqrt(N)) and DFT on 192..238
            v_even = []
            for N_t in range(144, 239, 2):
                phi_e, De, _, _, _ = phi_even_v187_arb(e_val, 1, N_t, prec_bits=280)
                phi_m, De_m = acb_to_mpc(phi_e, 50), acb_to_mpc(De, 50)
                Ge, st_sc = eval_G(N_t)
                T_v = phi_m - Ge
                r_v = T_v - De_m - tau2 * N_t * mp.exp(35j * pi * N_t / 24)
                max_r_even = max(max_r_even, float(abs(r_v) / mp.sqrt(N_t)))
                if N_t >= 192:
                    v_even.append((N_t, (T_v - De_m) / N_t))
                    rat = float(abs(T_v / De_m))
                    assert 0.95 < rat < 1.05
            assert len(v_even) == 24
            A_even = [sum(v * mp.exp(-2j * pi * j * N_t / 48) for N_t, v in v_even) / 24 for j in range(24)]
            assert abs(A_even[11] - tau2) < mp.mpf("0.06")
        assert max_small_term < 0.002 and max_r_odd < 2.0 and max_r_even < 5.0, (
            f"M73 bounds: small={max_small_term:.5f}, r_odd={max_r_odd:.3f}, r_even={max_r_even:.3f}"
        )

        # --- Observation M74: resurgence amplitudes X_1, X_2 from c_k, c_{k+1} ---
        A1 = lam1 - 4j * pi / 3
        A2 = lam1 - 35j * pi / 24
        assert abs(abs(A1) - mp.mpf("0.2533")) < mp.mpf("5e-4") and abs(abs(A2) - mp.mpf("0.2410")) < mp.mpf("5e-4")
        x1_summary = {}
        x2_summary = {}
        for e_val in (-1, 1, 3, 5):
            ck = c_by_e[e_val]
            tau1 = -((-1) ** ((e_val + 1) // 2)) * 2 * w4
            tau2 = mp.exp(1j * pi * e_val / 4)
            r1s, r2s = [], []
            for k in (10, 12, 14, 16, 18):
                M_2 = mp.matrix([
                    [mp.gamma(k + 1) / (A1 ** (k + 1)), mp.gamma(k + mp.mpf("0.5")) / (A2 ** (k + mp.mpf("0.5")))],
                    [mp.gamma(k + 2) / (A1 ** (k + 2)), mp.gamma(k + mp.mpf("1.5")) / (A2 ** (k + mp.mpf("1.5")))],
                ])
                b_2 = mp.matrix([ck[k], ck[k + 1]])
                X1, X2 = mp.lu_solve(M_2, b_2)
                r1 = 2j * pi * X1 / tau1
                r2 = 2j * pi * X2 / tau2
                r1s.append(complex(r1))
                r2s.append(complex(r2))
            assert all(abs(r - 1.0) < 0.01 for r in r1s), f"M74 X1 e={e_val}: {r1s}"
            assert all(abs(r + 1.0) < 0.30 for r in r2s), f"M74 X2 e={e_val}: {r2s}"
            x1_summary[e_val] = r1s[-1].real
            x2_summary[e_val] = r2s[-1].real
    print(f"  [M73] 26-coeff fit res={float(max_fit_res):.1e}, c0 err={float(max_c0_err):.1e}, max |r|/sqrt(N): odd={max_r_odd:.2f}<2, even={max_r_even:.2f}<5")
    print(f"  [M74] k=18 2pi*i*X1/tau1={[round(x1_summary[e],4) for e in (-1,1,3,5)]}, 2pi*i*X2/tau2={[round(x2_summary[e],3) for e in (-1,1,3,5)]}")
    print(f"  Section 12 PASSED in {time.time()-t0:.1f}s")


# ---------------------------------------------------------------------------
# Section 13: v188 (3 results: Observations M75–M77)
# ---------------------------------------------------------------------------

def solve_d3711_saddles_hp(dps=300):
    """Fresh high-precision (300-dps) saddle data for d3711: leading, Weeks edge, volume-0."""
    # Start from 65-dps saddles and polish to dps+20 digits
    _, by_class65, _ = find_v184_saddles_12classes(dps=65)
    e65 = find_v184_edge_saddles(3, 1, dps=65)[0]
    s_lead65 = [s for s in by_class65[(3, -1, 3, 1, 1)] if s["vol"] > mp.mpf("1e-20")][0]
    s_zero65 = [s for s in by_class65[(3, -1, 3, 1, 1)] if abs(s["vol"]) < mp.mpf("1e-20")][0]

    def polish_2var(x0, y0):
        with mp.workdps(dps + 30):
            x, y = mp.mpc(x0), mp.mpc(y0)
            for _ in range(12):
                f1 = (x ** 3) / y - 1 - x
                f2 = (y ** 3) / x - 1 - y
                if abs(f1) < mp.mpf(10) ** (-(dps + 15)) and abs(f2) < mp.mpf(10) ** (-(dps + 15)):
                    break
                j11 = 3 * x * x / y - 1
                j12 = -(x ** 3) / (y * y)
                j21 = -(y ** 3) / (x * x)
                j22 = 3 * y * y / x - 1
                det = j11 * j22 - j12 * j21
                x -= (j22 * f1 - j12 * f2) / det
                y -= (-j21 * f1 + j11 * f2) / det
            return compute_saddle_data_2var(3, -1, 3, 1, 1, x, y, dps=dps)

    s_lead = polish_2var(s_lead65["x1"], s_lead65["x2"])
    s_zero = polish_2var(s_zero65["x1"], s_zero65["x2"])

    with mp.workdps(dps + 30):
        pi = mp.pi
        y = mp.mpc(e65["y"])
        for _ in range(12):
            fv = y ** 3 - 1 - y
            if abs(fv) < mp.mpf(10) ** (-(dps + 15)):
                break
            y -= fv / (3 * y * y - 1)
        l = log_neg2pi_0(y)
        n = mp.mpf(int(mp.nint(((3 * l - mp.log(1 + y)) / (2j * pi)).real)))
        lam2 = (1j / (2 * pi)) * (3 * l * l / 2 + mp.polylog(2, -y) + pi * pi / 12 - 2j * pi * n * l)
        H1 = 3 - y / (1 + y)
        # d0 = 2 * edge_const at h=1, odd N (rho=1 -> Om1(-1) = 2/(1-(-1)) = 1)
        d0_th = 2 * mp.exp(-l / 2) * mp.sqrt(2) / (mp.sqrt(1 + y) * mp.sqrt(1j * H1)) * (1 / (1 - (1 / y) / 2))
        c0_th = 2 * saddle_G(s_lead, -1, -1, dps=dps)
        G_sig = saddle_G(s_zero, -1, -1, dps=dps)
        return s_lead["lam"], c0_th, lam2, d0_th, s_zero["lam"], G_sig


def run_sec_13():
    t0 = time.time()
    print("\n" + "=" * 72)
    print("SECTION 13 (v188): Observations M75–M77 (own 205-dps DFT + 8000-bit Arb fit)")
    print("=" * 72)
    _, by_id, _, _ = load_census()

    # 1. Cross-check own phi_fast_arb (DFT) against own phi_direct_arb (O(N^2)) on 3 funcs x 4 roots (<1e-65)
    max_dft_err = mp.mpf(0)
    with mp.workdps(90):
        for fid in (3711, 437, 694):
            f = by_id[fid]
            for N_t in (40, 41, 60, 61):
                v_fast = acb_to_mpc(phi_fast_arb(f["a"], f["b"], f["c"], f["d"], f["e"], f["s1"], f["s2"], 1, N_t, prec_bits=360), dps=80)
                v_dir = acb_to_mpc(phi_direct_arb(f["a"], f["b"], f["c"], f["d"], f["e"], f["s1"], f["s2"], 1, N_t, prec_bits=360), dps=80)
                max_dft_err = max(max_dft_err, abs(v_fast - v_dir) / abs(v_dir))
        assert max_dft_err < mp.mpf("1e-65"), f"DFT vs direct err {max_dft_err}"
    print(f"  [DFT check] phi_fast_arb vs direct O(N^2) (3 funcs x 4 roots): max rel err = {float(max_dft_err):.2e}")

    # 2. Compute ALL 242 values F(N) of d3711 (N = 1200, 1201, ..., 4800, 4801) independently via own phi_fast_arb
    #    and cross-check EVERY entry against psi_star/v188/values_d3711_large.json (<1e-200)
    t_dft = time.time()
    Ns_242 = []
    for base in range(1200, 4801, 30):
        Ns_242.append(base)
        Ns_242.append(base + 1)
    assert len(Ns_242) == 242
    v188_json = json.loads((ROOT / "psi_star" / "v188" / "values_d3711_large.json").read_text())
    assert len(v188_json) == 242

    F_own = {}
    max_v188_json_err = mp.mpf(0)
    with mp.workdps(240):
        for N_t in Ns_242:
            prec_b = int(0.48 * N_t) + int(3.4 * 215) + 160
            val_acb = phi_fast_arb(3, -1, 3, -1, -1, 1, 1, 1, N_t, prec_bits=prec_b)
            F_own[N_t] = val_acb
            v_own_mp = acb_to_mpc(val_acb, dps=225)
            ref_pair = v188_json[str(N_t)]
            v_ref_mp = mp.mpc(mp.mpf(ref_pair[0]), mp.mpf(ref_pair[1]))
            max_v188_json_err = max(max_v188_json_err, abs(v_own_mp - v_ref_mp) / abs(v_ref_mp))
        assert max_v188_json_err < mp.mpf("1e-200"), f"v188 json max diff {max_v188_json_err}"
    print(f"  [242 values] own DFT computed all 242 values (N=1200..4801 @ 215 dps) in {time.time()-t_dft:.1f}s; vs JSON max rel err = {float(max_v188_json_err):.2e}")

    # 3. Joint fit at 8,000 bits in flint.acb_mat (70 c_k + 56 d_j and 70 c_k + 32 d_j)
    lam, c0_th, lam2, d0_th, lam_sig, G_sig = solve_d3711_saddles_hp(dps=300)

    def joint_fit_arb(nc, nd, prec_bits=8000):
        old = fctx.prec
        fctx.prec = prec_bits
        try:
            lam_a = mpc_to_acb(lam, prec_bits)
            lam2_a = mpc_to_acb(lam2, prec_bits)
            dlam_a = lam2_a - lam_a
            # Scale edge block by exp(-Re(dlam)*1200) so all columns are O(1)
            edge_sc = (-(dlam_a.real * 1200)).exp()
            n_tot = nc + nd
            m_obs = len(Ns_242)
            rows = []
            rhs = []
            for N_t in Ns_242:
                Fv_raw = F_own[N_t]
                assert float(abs(Fv_raw.real.rad()) / abs(Fv_raw.mid())) < 1e-205
                assert float(abs(Fv_raw.imag.rad()) / abs(Fv_raw.mid())) < 1e-205
                Fv = acb(Fv_raw.real.mid(), Fv_raw.imag.mid())
                N_a = arb(N_t)
                u = acb(1200) / acb(N_t)
                y_val = Fv * (-lam_a * N_a).exp() / acb(N_t)
                row = [acb(1)] * n_tot
                up = acb(1)
                for k in range(nc):
                    row[k] = up
                    up = up * u
                ef = (dlam_a * N_a).exp() * acb(edge_sc) / acb(N_a.sqrt())
                up = ef
                for j in range(nd):
                    row[nc + j] = up
                    up = up * u
                rows.append(row)
                rhs.append(y_val)
            # Build normal equations A^H A and A^H b
            A_mat = acb_mat(rows)
            b_vec = acb_mat([[v] for v in rhs])
            AH = acb_mat([[rows[r][i].conjugate() for r in range(m_obs)] for i in range(n_tot)])
            G_mat = AH * A_mat
            rhs_n = AH * b_vec
            x_sol = G_mat.solve(rhs_n)
            # Residual
            pred = A_mat * x_sol
            max_res = arb(0)
            for r in range(m_obs):
                err = abs(pred[r, 0] - b_vec[r, 0])
                if err > max_res:
                    max_res = err
            # Unscale to mpmath at 160 dps
            with mp.workdps(165):
                ck = [acb_to_mpc(x_sol[k, 0], 150) * (mp.mpf(1200) ** k) for k in range(nc)]
                esc_mp = mp.mpf(edge_sc.str(155, radius=False))
                dj = [acb_to_mpc(x_sol[nc + j, 0], 150) * esc_mp * (mp.mpf(1200) ** j) for j in range(nd)]
                res_f = float(max_res.mid())
            return ck, dj, res_f
        finally:
            fctx.prec = old

    t_fit = time.time()
    ck_70, _, res_56 = joint_fit_arb(70, 56, prec_bits=8000)
    _, dj_32, res_32 = joint_fit_arb(70, 32, prec_bits=8000)
    assert res_56 < 5e-156 and res_32 < 2e-142, f"Joint fit residuals {res_56}, {res_32}"

    with mp.workdps(150):
        pi = mp.pi
        c0_err = abs(ck_70[0] - c0_th) / abs(c0_th)
        d0_err = abs(dj_32[0] - d0_th) / abs(d0_th)
        assert c0_err < mp.mpf("1e-58") and d0_err < mp.mpf("1e-45")
        assert abs(ck_70[1] / ck_70[0] - mp.mpc("-0.6011050308030", "0.0320175851716")) < mp.mpf("1e-12")
        assert abs(dj_32[1] / dj_32[0] - mp.mpc("1.53309887386", "-1.08742610511")) < mp.mpf("1e-10")
    print(f"  [Joint fit 8000b] ({time.time()-t_fit:.1f}s) res56={res_56:.2e}, res32={res_32:.2e}; c0 err={float(c0_err):.1e}, d0 err={float(d0_err):.1e}")

    # 4. Observation M75: leading series vs saddles of volume 0
    with mp.workdps(100):
        pi = mp.pi
        two_G_sig = 2 * G_sig
        assert abs(two_G_sig - mp.mpc(0, "1.1504903370")) < mp.mpf("1e-9")
        A = lam - lam_sig - 1j * pi
        assert abs(A - mp.mpc("0.22505481", "-0.32925839")) < mp.mpf("1e-7")
        # Quotient table c_{k+1} A / c_k - k
        q_table = [(12, -0.0137 - 0.0095j), (20, -0.0083 - 0.0063j), (28, -0.0057 - 0.0043j),
                   (36, -0.0044 - 0.0032j), (44, -0.0035 - 0.0026j), (50, -0.0032 - 0.0023j)]
        for k_v, exp_q in q_table:
            got_q = complex(ck_70[k_v + 1] * A / ck_70[k_v] - k_v)
            assert abs(got_q - exp_q) < 3e-4, f"M75 k={k_v}: {got_q} vs {exp_q}"
        # 3-corr (k=20..49) and 4-corr (k=24..49) fits
        m75_fits = {}
        for ncorr, k_lo, exp_amp, exp_u1, res_lim in [
            (3, 20, 1.0000024 - 0.0000028j, -0.0011 + 0.4453j, 2e-7),
            (4, 24, 1.0000015 - 0.0000006j, -0.0004 + 0.4452j, 3e-8),
        ]:
            rows, rhs = [], []
            for k in range(k_lo, 50):
                row = [mp.mpc(1)]
                fac = mp.mpc(1)
                for m in range(1, ncorr + 1):
                    fac = fac * A / (k - m)
                    row.append(fac)
                rows.append(row)
                rhs.append(ck_70[k] * (A ** k) / mp.gamma(k))
            sol, res = solve_ls_normal_mp(rows, rhs, dps=90)
            amp = 2j * pi * sol[0] / two_G_sig
            u1 = sol[1] / sol[0]
            rel_res = float(res / abs(sol[0]))
            assert abs(complex(amp) - exp_amp) < 1e-6
            assert abs(complex(u1) - exp_u1) < 1e-3
            assert rel_res < res_lim
            m75_fits[ncorr] = (complex(amp), complex(u1), rel_res)
    print(f"  [M75] 3-corr amp={m75_fits[3][0]:.7f} u1={m75_fits[3][1]:.4f} (res={m75_fits[3][2]:.1e}); 4-corr amp={m75_fits[4][0]:.7f} u1={m75_fits[4][1]:.4f} (res={m75_fits[4][2]:.1e})")

    # 5. Observation M76: edge series is leading series over again (I = 1, 2, 4, 8; j = 10..22)
    with mp.workdps(100):
        pi = mp.pi
        AE = lam2 - lam + 1j * pi
        assert abs(AE - mp.mpc("-0.0750183", "-0.2097778")) < mp.mpf("1e-6")
        for j_v, exp_dq in [(12, 0.55 + 0.00j), (16, 0.51 - 0.03j), (18, 0.50 + 0.00j), (20, 0.49 - 0.01j)]:
            got_dq = complex(dj_32[j_v + 1] * AE / dj_32[j_v] - j_v)
            assert abs(got_dq - exp_dq) < 0.02
        m76_exp = {
            (1, 22): -1.0023 - 0.0058j, (2, 22): -0.99990 - 0.00007j,
            (4, 22): -1.000012 - 0.000008j, (8, 22): -1.000011 - 0.000008j,
            (4, 16): -1.00005 - 0.00086j, (4, 19): -0.99985 - 0.00029j,
        }
        for (I_v, j_v), exp_v in m76_exp.items():
            denom = sum(ck_70[i] * mp.gamma(j_v + mp.mpf("0.5") - i) / (AE ** (j_v + mp.mpf("0.5") - i)) for i in range(I_v))
            got_v = complex(2j * pi * dj_32[j_v] / denom)
            assert abs(got_v - exp_v) < 3e-5, f"M76 I={I_v} j={j_v}: {got_v} vs {exp_v}"
        # Compute I=8, j=22 for logging
        denom8 = sum(ck_70[i] * mp.gamma(mp.mpf("22.5") - i) / (AE ** (mp.mpf("22.5") - i)) for i in range(8))
        q8_22 = complex(2j * pi * dj_32[22] / denom8)
    print(f"  [M76] d_j vs c_i table (I=1,2,4,8; j=10..22) exact; I=8, j=22 quotient = {q8_22.real:.6f}{q8_22.imag:+.6f}i")

    # 6. Observation M77: golden saddles, real Weeks root, T_3 on N = 90..230, 9-term fits in 6 windows
    with mp.workdps(100):
        pi = mp.pi
        phi_g = (1 + mp.sqrt(5)) / 2
        s_g = 1 / (phi_g * phi_g)
        # (a) x = -1/phi, l = -log(phi) - i*pi, m=n=-1
        l_a = -mp.log(phi_g) - 1j * pi
        assert abs(mp.polylog(2, 1 / phi_g) - (pi**2 / 10 - mp.log(phi_g)**2)) < mp.mpf("1e-80")
        exp_a = (1j / (2 * pi)) * (2 * l_a**2 + 2 * mp.polylog(2, 1 / phi_g) + pi**2 / 6 + 4j * pi * l_a)
        assert abs(exp_a - 71j * pi / 60) < mp.mpf("1e-80")
        G_neg_phi = 2j * (phi_g ** 3) / mp.sqrt((phi_g**2 + 1) * (phi_g**2 + 3))
        assert abs(G_neg_phi - mp.mpc(0, "1.879162832")) < mp.mpf("1e-8")

        # (b) x = phi, l = log(phi), m=n=0
        l_b = mp.log(phi_g)
        assert abs(mp.polylog(2, -phi_g) - (-pi**2 / 10 - mp.log(phi_g)**2)) < mp.mpf("1e-80")
        exp_b = (1j / (2 * pi)) * (2 * l_b**2 + 2 * mp.polylog(2, -phi_g) + pi**2 / 6)
        assert abs(exp_b - (-1j * pi / 60)) < mp.mpf("1e-80")
        G_pos_phi = -2j / ((phi_g ** 3) * mp.sqrt((1 + s_g) * (3 + s_g)))
        assert abs(G_pos_phi - mp.mpc(0, "-0.2183905161")) < mp.mpf("1e-9")
        C_v182 = pi * phi_g / mp.sqrt((1 + s_g) * (3 + s_g))
        assert abs(2j * pi * G_pos_phi - 4 * C_v182 / (phi_g ** 4)) < mp.mpf("1e-80")

        # (d) Real root y of y^3 = y + 1
        y_r = mp.findroot(lambda t: t**3 - t - 1, mp.mpf("1.3247"))
        l_r = mp.log(y_r)
        theta_r = (3 * l_r**2 / 2 + mp.polylog(2, -y_r) + pi**2 / 12) / (2 * pi)
        assert abs(theta_r - mp.mpf("-0.01543736734")) < mp.mpf("1e-10")
        H1_r = 3 - y_r / (1 + y_r)
        D_r = 2 * (y_r ** mp.mpf("-0.5")) * mp.sqrt(2) / (mp.sqrt(1 + y_r) * mp.sqrt(1j * H1_r) * (1 - 1 / (2 * y_r)))
        assert abs(D_r - mp.mpf("1.66073") * mp.exp(-1j * pi / 4)) < mp.mpf("5e-5")

        # Exact F(N) for N = 90..230 via own phi_fast_arb (85 digits), compute T_3
        T3 = {}
        min_rat, max_rat = 1e9, 0.0
        for N_t in range(90, 231):
            Fv = acb_to_mpc(phi_fast_arb(3, -1, 3, -1, -1, 1, 1, 1, N_t, prec_bits=int(0.55 * N_t) + 340), dps=85)
            # Cut leading series at smallest term among k < 50
            mags_c = [abs(ck_70[k]) * (mp.mpf(N_t) ** (-k)) for k in range(50)]
            kc = min(range(50), key=lambda k: mags_c[k])
            lead_v = N_t * mp.exp(lam * N_t) * sum(ck_70[k] * (mp.mpf(N_t) ** (-k)) for k in range(kc))
            # Cut edge series at smallest term among j < 21
            mags_d = [abs(dj_32[j]) * (mp.mpf(N_t) ** (-j)) for j in range(21)]
            kd = min(range(21), key=lambda j: mags_d[j])
            edge_v = mp.sqrt(N_t) * mp.exp(lam2 * N_t) * sum(dj_32[j] * (mp.mpf(N_t) ** (-j)) for j in range(kd))
            t3_v = Fv - lead_v - edge_v
            T3[N_t] = t3_v
            r_v = float(abs(t3_v) / N_t)
            min_rat = min(min_rat, r_v)
            max_rat = max(max_rat, r_v)
        assert 0.30 < min_rat < 0.33 and 4.40 < max_rat < 4.55

        # 9-term least squares in all 6 windows
        windows = [
            ("even", range(90, 201, 2), 0.05),
            ("even", range(100, 221, 2), 0.13),
            ("even", range(120, 231, 2), 0.25),
            ("odd", range(91, 200, 2), 0.05),
            ("odd", range(101, 220, 2), 0.12),
            ("odd", range(121, 230, 2), 0.25),
        ]
        odd_u1s = []
        for par, rng, res_lim in windows:
            rows, rhs = [], []
            for N_t in rng:
                e1 = mp.exp(71j * pi * N_t / 60)
                e2 = mp.exp(-1j * pi * N_t / 60)
                e3 = mp.exp(lam_sig * N_t)
                e4 = mp.exp(1j * theta_r * N_t)
                sN = mp.sqrt(N_t)
                rows.append([N_t * e1, e1, N_t * e2, e2, N_t * e3, e3, sN * e4, e4 / sN, mp.mpc(1)])
                rhs.append(T3[N_t])
            sol, res = solve_ls_normal_mp(rows, rhs, dps=70)
            assert float(res) < res_lim, f"M77 {par} {list(rng)[0]}..{list(rng)[-1]} res={float(res)}"
            assert abs(sol[0] - G_neg_phi) < mp.mpf("5e-4")
            assert abs(sol[2] - G_pos_phi) < mp.mpf("5e-3")
            if par == "even":
                assert abs(sol[4]) < mp.mpf("5e-4")
                assert abs(sol[6] - (-D_r)) < mp.mpf("0.22")
            else:
                assert abs(sol[4] - 4 * G_sig) < mp.mpf("5e-4")
                assert abs(sol[6] - D_r) < mp.mpf("0.15")
                odd_u1s.append(complex(sol[5] / sol[4]))
        assert all(abs(u - (-0.026 + 0.445j)) < 0.02 for u in odd_u1s), f"M77 odd u1s {odd_u1s}"
    print(f"  [M77] golden saddles (2pi*i*G(phi)=4C/phi^4) & real Weeks root exact; |T3|/N in [{min_rat:.3f},{max_rat:.2f}]; 6 windows OK, odd u1={[round(u.imag,3) for u in odd_u1s]}i")
    print(f"  Section 13 PASSED in {time.time()-t0:.1f}s")


SECTIONS = {
    1: run_sec_1,
    2: run_sec_2,
    3: run_sec_3,
    4: run_sec_4,
    5: run_sec_5,
    6: run_sec_6,
    7: run_sec_7,
    8: run_sec_8,
    9: run_sec_9,
    10: run_sec_10,
    11: run_sec_11,
    12: run_sec_12,
    13: run_sec_13,
}


def main():
    sys.stdout.reconfigure(line_buffering=True)
    ap = argparse.ArgumentParser()
    ap.add_argument("--section", type=int, nargs="*", default=None)
    args = ap.parse_args()
    secs = args.section if args.section else sorted(SECTIONS.keys())
    t_all = time.time()
    for s in secs:
        SECTIONS[s]()
    print(f"\nALL REQUESTED SECTIONS ({secs}) PASSED in {time.time()-t_all:.1f}s!")


if __name__ == "__main__":
    main()
