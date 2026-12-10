#!/usr/bin/env python3
"""
Round 19 Adversarial Stress Test — Gemini Neon (high), 10 Dec 2026
Target: remaining addenda of v189-v208
        (v191, v193, v194, v205, v206, v207, v208 — all 32 results).

Completely independent implementation written from the texts of the addenda alone.
No code is imported or copied from psi_star/v191..v208 or any check_v*.py script.

Dependencies: python-flint, sympy, mpmath.
"""

import math
import time
from collections import defaultdict
from fractions import Fraction

import flint
from flint import fmpq_series as _flint_fmpq_series, fmpz_poly, fmpz_series
import mpmath as mp
import sympy as sp

flint.ctx.cap = 4000
T0 = time.time()


def fmpq_series(val, prec):
    return _flint_fmpq_series(val, prec=prec)


def banner(title):
    print("\n" + "=" * 78)
    print(f"[{time.time() - T0:6.1f}s] {title}")
    print("=" * 78)


# ---------------------------------------------------------------------------
# Exact power series helpers over Z and Q (python-flint)
# ---------------------------------------------------------------------------
def Zs(coeffs, prec):
    if isinstance(coeffs, dict):
        arr = [0] * prec
        for e, c in coeffs.items():
            if 0 <= e < prec and c:
                arr[e] += int(c)
        return fmpz_series(arr, prec)
    return fmpz_series([int(c) for c in coeffs[:prec]], prec)


def Qs(coeffs, prec):
    if isinstance(coeffs, dict):
        arr = [flint.fmpq(0)] * prec
        for e, c in coeffs.items():
            if 0 <= e < prec and c:
                if isinstance(c, Fraction):
                    arr[e] += flint.fmpq(c.numerator, c.denominator)
                else:
                    arr[e] += flint.fmpq(c)
        return fmpq_series(arr, prec)
    return fmpq_series(list(coeffs[:prec]), prec)


def shift_z(s, k, prec):
    if k == 0:
        return fmpz_series(s, prec)
    arr = [0] * prec
    if k > 0:
        for i in range(max(0, prec - k)):
            v = int(s[i])
            if v:
                arr[i + k] = v
    else:
        sh = -k
        for i in range(sh, prec):
            v = int(s[i])
            if v:
                arr[i - sh] = v
    return fmpz_series(arr, prec)


def shift_q(s, k, prec):
    if k == 0:
        return fmpq_series(s, prec)
    arr = [flint.fmpq(0)] * prec
    if k > 0:
        for i in range(max(0, prec - k)):
            v = s[i]
            if v != 0:
                arr[i + k] = v
    else:
        sh = -k
        for i in range(sh, prec):
            v = s[i]
            if v != 0:
                arr[i - sh] = v
    return fmpq_series(arr, prec)


def eq_z(a, b, prec):
    d = a - b
    for i in range(prec):
        if int(d[i]) != 0:
            return False
    return True


def eq_q(a, b, prec):
    d = a - b
    for i in range(prec):
        if d[i] != 0:
            return False
    return True


def subst_pow_z(s, m, prec):
    arr = [0] * prec
    lim = (prec - 1) // m + 1
    for i in range(lim):
        v = int(s[i])
        if v:
            arr[i * m] = v
    return fmpz_series(arr, prec)


def subst_neg_z(s, prec):
    arr = [int(s[i]) * (-1 if (i & 1) else 1) for i in range(prec)]
    return fmpz_series(arr, prec)


def qpoch_z(a_exp, step, n, prec, sign=-1):
    """(sign * Q^{a_exp}; Q^{step})_n mod Q^prec. Default sign=-1 gives (Q^{a_exp}; Q^{step})_n."""
    res = fmpz_series([1], prec)
    for j in range(n):
        e = a_exp + j * step
        if e >= prec:
            break
        if e == 0:
            res = res * fmpz_series([1 + sign], prec)
        else:
            res = res * Zs({0: 1, e: sign}, prec)
    return res


def qpoch_inf_z(a_exp, step, prec, sign=-1):
    res = fmpz_series([1], prec)
    e = a_exp
    while e < prec:
        if e == 0:
            res = res * fmpz_series([1 + sign], prec)
        else:
            res = res * Zs({0: 1, e: sign}, prec)
        e += step
    return res


def euler_pentagonal(prec):
    d = {}
    k = 0
    while True:
        e1 = k * (3 * k - 1) // 2
        e2 = k * (3 * k + 1) // 2
        if e1 >= prec and e2 >= prec:
            break
        sgn = -1 if (k & 1) else 1
        if e1 < prec:
            d[e1] = d.get(e1, 0) + sgn
        if k > 0 and e2 < prec:
            d[e2] = d.get(e2, 0) + sgn
        k += 1
    return Zs(d, prec)


def qbinom_z(n, k, prec, base=1):
    if k < 0 or k > n:
        return fmpz_series([0], prec)
    if k == 0 or k == n:
        return fmpz_series([1], prec)
    k = min(k, n - k)
    num = fmpz_series([1], prec)
    den = fmpz_series([1], prec)
    for j in range(1, k + 1):
        e_num = (n - k + j) * base
        e_den = j * base
        if e_num < prec:
            num = num * Zs({0: 1, e_num: -1}, prec)
        if e_den < prec:
            den = den * Zs({0: 1, e_den: -1}, prec)
    return num / den


def poly_mul(p1, p2):
    return p1 * p2


def qbinom_poly(n, k):
    """Exact Gaussian binomial [n; k]_x as flint.fmpz_poly."""
    if k < 0 or k > n:
        return fmpz_poly([0])
    if k == 0 or k == n:
        return fmpz_poly([1])
    k = min(k, n - k)
    # Build via q-Pascal triangle iteratively
    row = [fmpz_poly([1])]
    for m in range(1, n + 1):
        new_row = [fmpz_poly([1])]
        lim = min(m, k)
        for j in range(1, lim):
            # [m; j] = x^j [m-1; j] + [m-1; j-1]
            # shift row[j] by x^j
            sh = fmpz_poly([0] * j + [int(c) for c in row[j]])
            new_row.append(sh + row[j - 1])
        if lim == m:
            new_row.append(fmpz_poly([1]))
        else:
            sh = fmpz_poly([0] * lim + [int(c) for c in row[lim]])
            new_row.append(sh + row[lim - 1])
        row = new_row
    return row[k]


def qpoch_poly(n):
    """(x; x)_n as flint.fmpz_poly."""
    res = fmpz_poly([1])
    for j in range(1, n + 1):
        fac = fmpz_poly([1] + [0] * (j - 1) + [-1])
        res = res * fac
    return res


def shift_poly(p, e):
    if e == 0 or p == 0:
        return p
    assert e > 0
    return fmpz_poly([0] * e + [int(c) for c in p])


# ---------------------------------------------------------------------------
# SECTION 1: Addendum v191 (Lemmas P195-P197, Theorems 199-200, Corollary 51)
# ---------------------------------------------------------------------------
def psi_false_theta_mp(q, dps=50):
    """Evaluate Rogers' false theta function sum_{n>=0} q^{n(3n+1)/2}(1 - q^{2n+1})."""
    with mp.workdps(dps):
        q = mp.mpc(q)
        aq = abs(q)
        acc = mp.mpc(0)
        tol = mp.mpf(10) ** (-(dps - 4))
        n = 0
        while True:
            t1 = q ** (n * (3 * n + 1) // 2)
            t2 = q ** (n * (3 * n + 1) // 2 + 2 * n + 1)
            term = t1 - t2
            acc += term
            if abs(t1) < tol:
                break
            n += 1
        return acc


def psi_def_series_mp(q, dps=60):
    """Evaluate Psi(q) = sum_{m>=0} (-1)^m q^{m(m+1)/2} / (-q; q)_m directly from definition."""
    with mp.workdps(dps):
        q = mp.mpc(q)
        acc = mp.mpc(1)  # m = 0
        poch = mp.mpc(1)
        tol = mp.mpf(10) ** (-(dps - 6))
        m = 1
        qpow = q
        qtri = q
        small_run = 0
        while True:
            poch *= (1 + qpow)
            term = ((-1) ** m) * qtri / poch
            acc += term
            if abs(term) < tol:
                small_run += 1
                if small_run >= 20:
                    break
            else:
                small_run = 0
            qpow *= q
            qtri *= qpow
            m += 1
            if m > 50000:
                raise RuntimeError("psi_def_series_mp did not converge")
        return acc


def P_root_mp(zeta, i, dps=60):
    """P(i) = (-zeta; zeta)_i."""
    with mp.workdps(dps):
        z = mp.mpc(zeta)
        prod = mp.mpc(1)
        zp = z
        for _ in range(i):
            prod *= (1 + zp)
            zp *= z
        return prod


def V_e_mp(e, q, dps=50):
    """V_e(q) = 1 + 2 sum_{n>=1} (-1)^n q^{n^2 + (e+1)n/2} / (1 + q^n)."""
    with mp.workdps(dps):
        q = mp.mpc(q)
        tol = mp.mpf(10) ** (-(dps - 5))
        acc = mp.mpc(0)
        n = 1
        while True:
            exp_n = n * n + (e + 1) * n // 2
            term = ((-1) ** n) * (q ** exp_n) / (1 + q ** n)
            acc += term
            if abs(term) < tol:
                break
            n += 1
        return 1 + 2 * acc


def V_e_deg_mp(e, zeta, N, dps=50):
    """V_e^deg(zeta) = 1 + sum_{r=1}^N c_r(zeta) for odd N."""
    with mp.workdps(dps):
        z = mp.mpc(zeta)
        acc = mp.mpc(0)
        for r in range(1, N + 1):
            exp_r = r * r + (e + 1) * r // 2
            acc += ((-1) ** r) * (z ** exp_r) / (1 + z ** r)
        return 1 + acc


def section_1_v191():
    banner("SECTION 1: v191 — Radial limits of Psi & V_e (P195-P197, Thms 199-200, Cor 51)")
    # 1A: Certified Arb-ball audit of proof inequalities in Lemmas P195 & P196
    old_dps = flint.ctx.dps
    flint.ctx.dps = 40
    lhs_196a = flint.arb(1) + flint.arb(-1).exp() - flint.arb(1) / flint.arb(16)
    assert float(lhs_196a.lower()) > 1.3, "Lemma P196 constant 1+e^-1-1/16 > 1.3 failed!"
    lhs_196b = flint.arb(-1) / flint.arb(2)
    assert float(lhs_196b.exp().upper()) < float((flint.arb(1) / flint.arb("1.3")).lower()), "Lemma P196 e^-1/2 < 1/1.3 failed!"
    # Lemma P195: A(V) = int_0^V -log(1 - e^{-s}) ds >= V + V log(1/V) on V in [1e-4, 5]
    # Note: -log(1 - e^{-s}) = sum_{k>=1} e^{-ks}/k, so A(V) = pi^2/6 - Li_2(e^{-V})!
    with mp.workdps(40):
        min_gap_A = mp.mpf("1e9")
        for V_f in [1e-4, 1e-3, 0.01, 0.05, 0.2, 0.5, 1.0, 2.0, 5.0]:
            V = mp.mpf(str(V_f))
            A_V = mp.pi ** 2 / 6 - mp.polylog(2, mp.exp(-V))
            lb = V + V * mp.log(1 / V)
            gap = A_V - lb
            assert gap > 0, f"A(V) < V + V log(1/V) at V={V_f}"
            min_gap_A = min(min_gap_A, gap)
    flint.ctx.dps = old_dps
    print(f"  Arb-ball & analytic audit (P195 A(V) >= V+V log(1/V), min gap {float(min_gap_A):.3e}; P196 1+e^-1-1/16={float(lhs_196a.mid()):.6f} > 1.3): PASSED.")

    # 1B: Lemma P195 tail bound for N = 2, 4, 6, 8, 10 and G = N, 2N, 3N
    for N in [2, 4, 6, 8, 10]:
        zeta = complex(math.cos(-2 * math.pi / N), math.sin(-2 * math.pi / N))
        for mult in [1, 2, 3]:
            G = mult * N
            ratios = []
            for t_val in [0.04 / (N * N), 0.01 / (N * N)]:
                et = math.exp(-t_val)
                q = zeta * et
                poch = 1.0 + 0.0j
                tail = 0.0
                qpow = q
                eg = et
                for g in range(1, int(45.0 / t_val) + 1):
                    poch *= (1.0 + qpow)
                    if g >= G:
                        term = eg * abs(poch)
                        tail += term
                        if g > G + 4 * N and (g % N == 0) and term < 1e-13 * tail:
                            break
                    qpow *= q
                    eg *= et
                ratios.append(tail / (t_val ** (G / N - 0.5)))
            assert ratios[1] < ratios[0], f"Lemma P195 ratio did not decrease at N={N}, G={G}: {ratios}"
    print("  Lemma P195 (tail / t^(G/N - 1/2) decreasing for N = 2..10, G = N, 2N, 3N): PASSED.")

    # 1C: Theorem 199 — even orders N = 2..20 (all coprime h <= 4, 40+ roots) + J = 1,2,3,4 asymptotic expansion
    with mp.workdps(60):
        n_even_roots = 0
        for N in range(2, 21, 2):
            M = N // 2
            for h in range(1, min(N, 8)):
                if math.gcd(h, N) != 1:
                    continue
                zeta = mp.exp(-2j * mp.pi * h / N)
                P_vals = [P_root_mp(zeta, i, 60) for i in range(M)]
                lim1 = 1 - sum(((-1) ** j) * (zeta ** (j + 1)) * P_vals[j] for j in range(M))
                lim2 = 2 * sum(((-1) ** i) * P_vals[i] for i in range(M))
                assert abs(lim1 - lim2) < mp.mpf("1e-50"), f"Theorem 199 identity failed at h/N={h}/{N}"
                n_even_roots += 1
        # Test S_J(t) expansion for J = 1, 2, 3, 4 at N = 2, 4, 6
        for N in [2, 4, 6]:
            zeta = mp.exp(-2j * mp.pi / N)
            M = N // 2
            lim_val = 2 * sum(((-1) ** i) * P_root_mp(zeta, i, 60) for i in range(M))
            for J in [1, 2, 3, 4]:
                errs = []
                for t_val in [mp.mpf("0.02") / (N * N), mp.mpf("0.005") / (N * N)]:
                    q = zeta * mp.exp(-t_val)
                    psi_v = psi_false_theta_mp(q, 60)
                    # S_J(t) = 1 - sum_{j < N*J} (-1)^j q^{j+1} (-q)_j
                    S_J = mp.mpc(1)
                    poch = mp.mpc(1)
                    for j in range(N * J):
                        if j > 0:
                            poch *= (1 + q ** j)
                        S_J -= ((-1) ** j) * (q ** (j + 1)) * poch
                    errs.append(float(abs(psi_v - S_J) / (t_val ** J)))
                # psi - S_J = O(t^J), so dividing by t^J should stay bounded (ratio near 1!)
                assert errs[1] < 2.0 * errs[0] + 1e-20, f"Theorem 199 S_{J} failed at N={N}: {errs}"
            # Also check (Psi - lim)/t settling at N = 2, 4
            if N in (2, 4):
                qs_ratio = []
                for t_val in [mp.mpf("0.04") / (N * N), mp.mpf("0.01") / (N * N)]:
                    q = zeta * mp.exp(-t_val)
                    qs_ratio.append(abs((psi_false_theta_mp(q, 60) - lim_val) / t_val))
                assert abs(qs_ratio[1] - qs_ratio[0]) / qs_ratio[1] < 0.05
    print(f"  Theorem 199 ({n_even_roots} even roots N = 2..20 + S_J expansion J = 1..4): PASSED.")

    # 1D: Lemma P196 & Theorem 200 — odd orders N = 1..19
    with mp.workdps(60):
        # Lemma P196: max_m |a_m(zeta e^{-t})| * 1.3^{floor(m/N)} bounded for t = t0, t0/10, t0/100
        for N in [1, 3, 5, 7, 9]:
            zeta = mp.exp(-2j * mp.pi / N)
            D = (2 ** (N - 1)) * N * N
            t0 = mp.mpf(1) / (16 * D)
            maxes = []
            for t_val in [t0, t0 / 10, t0 / 100]:
                q = zeta * mp.exp(-t_val)
                poch = mp.mpc(1)
                mx = mp.mpf(0)
                qpow = q
                for m in range(20 * N):
                    if m > 0:
                        poch *= (1 + qpow)
                        qpow *= q
                    am = abs(q) ** (m * (m + 1) // 2) / abs(poch)
                    val = am * (mp.mpf("1.3") ** (m // N))
                    if val > mx:
                        mx = val
                maxes.append(float(mx))
            # Check uniform boundedness as t -> 0
            assert max(maxes) < 50.0 and abs(maxes[2] - maxes[1]) / max(maxes[2], 1e-9) < 0.05, f"Lemma P196 failed at N={N}: {maxes}"

        # Theorem 200: a_{m+N}(zeta) = -a_m(zeta)/2, a_{N-1-i}(zeta) = (-1)^i P(i), 3 forms for odd N = 1..19
        n_odd_roots = 0
        for N in range(1, 20, 2):
            for h in range(1, min(N + 1, 8)):
                if math.gcd(h, N) != 1:
                    continue
                zeta = mp.exp(-2j * mp.pi * h / N)
                # Compute a_m(zeta) for 0 <= m < 3N
                a_vals = [mp.mpc(1)]
                poch = mp.mpc(1)
                for m in range(1, 3 * N):
                    poch *= (1 + zeta ** m)
                    a_vals.append(((-1) ** m) * (zeta ** (m * (m + 1) // 2)) / poch)
                for m in range(2 * N):
                    assert abs(a_vals[m + N] + a_vals[m] / 2) < mp.mpf("1e-48")
                P_vals = [P_root_mp(zeta, i, 60) for i in range(N)]
                for i in range(N):
                    assert abs(a_vals[N - 1 - i] - ((-1) ** i) * P_vals[i]) < mp.mpf("1e-48")
                s_geo = sum(a_vals[m] for m in range(N)) * mp.mpf(2) / 3
                s_P = sum(((-1) ** i) * P_vals[i] for i in range(N)) * mp.mpf(2) / 3
                assert abs(s_geo - s_P) < mp.mpf("1e-48")
                if N == 1:
                    assert abs(s_P - mp.mpf(2) / 3) < mp.mpf("1e-50")
                n_odd_roots += 1
        # Check radial limit from definition series vs Theta series at N = 1, 3, 5, 9
        for N in [1, 3, 5, 9]:
            zeta = mp.exp(-2j * mp.pi / N)
            lim_v = mp.mpf(2) / 3 * sum(((-1) ** i) * P_root_mp(zeta, i, 60) for i in range(N))
            t1 = mp.mpf("0.02") / (N * N)
            t2 = t1 / 4
            q1, q2 = zeta * mp.exp(-t1), zeta * mp.exp(-t2)
            p1, p2 = psi_false_theta_mp(q1, 60), psi_false_theta_mp(q2, 60)
            # Also confirm definition series matches Rogers false theta at q1
            assert abs(psi_def_series_mp(q1, 60) - p1) < mp.mpf("1e-45")
            r1 = abs((p1 - lim_v) / t1)
            r2 = abs((p2 - lim_v) / t2)
            assert abs(r2 - r1) / max(r2, 1e-12) < 0.1
    print(f"  Lemma P196 (N=1..9, t down to t0/100) & Theorem 200 ({n_odd_roots} odd roots N = 1..19 + def series match): PASSED.")

    # 1E: Lemma P197 & Corollary 51 (a), (b)
    with mp.workdps(55):
        for N in [3, 5, 7, 9, 11]:
            zeta = mp.exp(-2j * mp.pi / N)
            for e in [-3, -1, 1, 3, 5]:
                # Check c_{r+N}(zeta) = -c_r(zeta)
                for r in range(1, N + 1):
                    cr = ((-1) ** r) * (zeta ** (r * r + (e + 1) * r // 2)) / (1 + zeta ** r)
                    crN = ((-1) ** (r + N)) * (zeta ** ((r + N) ** 2 + (e + 1) * (r + N) // 2)) / (1 + zeta ** (r + N))
                    assert abs(cr + crN) < mp.mpf("1e-45")
                Vdeg = V_e_deg_mp(e, zeta, N, 55)
                t1, t2 = mp.mpf("1e-3"), mp.mpf("2.5e-4")
                d1 = abs(V_e_mp(e, zeta * mp.exp(-t1), 55) - Vdeg) / mp.sqrt(t1)
                d2 = abs(V_e_mp(e, zeta * mp.exp(-t2), 55) - Vdeg) / mp.sqrt(t2)
                # Sharper O(t): d2 / d1 ~ 0.5!
                assert 0.45 < float(d2 / d1) < 0.55, f"Lemma P197 ratio unexpected at N={N}, e={e}: {float(d2/d1)}"

        # Corollary 51 (a): downward recurrence a_{m-1} = -a_m * (1 + q^m) / q^m -> a_{-1-i} = -2(-1)^i (-q)_i
        for N in range(2, 17, 2):
            M = N // 2
            zeta = mp.exp(-2j * mp.pi / N)
            neg_sum = mp.mpc(0)
            for i in range(N):
                a_neg = -2 * ((-1) ** i) * P_root_mp(zeta, i, 55)
                if i >= M:
                    assert abs(a_neg) < mp.mpf("1e-48")
                neg_sum += a_neg
            lim_even = 2 * sum(((-1) ** i) * P_root_mp(zeta, i, 55) for i in range(M))
            assert abs(-neg_sum - lim_even) < mp.mpf("1e-48")
        for N in range(1, 16, 2):
            zeta = mp.exp(-2j * mp.pi / N)
            block = sum(-2 * ((-1) ** i) * P_root_mp(zeta, i, 55) for i in range(N))
            lim_odd = mp.mpf(2) / 3 * sum(((-1) ** i) * P_root_mp(zeta, i, 55) for i in range(N))
            assert abs(-block / 3 - lim_odd) < mp.mpf("1e-48")

        # Corollary 51 (b) end-to-end: f_e(q) = sum_{m>=0} a_m(q) V_e^{(m)}(q) -> sum_{-N<=m<0} a_m V_e^{(m)} + 4 Psi^deg V_e^deg
        for N, e in [(3, -1), (5, 1), (7, 3), (5, -3), (9, 1)]:
            zeta = mp.exp(-2j * mp.pi / N)
            Psi_deg = (mp.mpf(2) / 3) * sum(((-1) ** i) * P_root_mp(zeta, i, 55) for i in range(N))
            V_deg = V_e_deg_mp(e, zeta, N, 55)
            # Negative block sum: sum_{i=0}^{N-1} a_{-1-i}(zeta) * V_e^{(-1-i)}(zeta)
            # where a_{-1-i} = -2(-1)^i P(i) and V_e^{(-1-i)} = 1 - V_{-e}^{(i)} = -2 sum_{n=1}^i c_n(-e)(zeta)
            neg_blk = mp.mpc(0)
            c_neg_sum = mp.mpc(0)
            for i in range(N):
                if i > 0:
                    c_neg_sum += ((-1) ** i) * (zeta ** (i * i + (-e + 1) * i // 2)) / (1 + zeta ** i)
                a_neg = -2 * ((-1) ** i) * P_root_mp(zeta, i, 55)
                V_neg = -2 * c_neg_sum
                neg_blk += a_neg * V_neg
            target = neg_blk + 4 * Psi_deg * V_deg
            # Evaluate f_e(zeta e^{-t}) directly from sum_{m>=0} a_m(q) V_e^{(m)}(q) at two small t!
            errs_fe = []
            for t_val in [mp.mpf("4e-3") / (N * N), mp.mpf("1e-3") / (N * N)]:
                q = zeta * mp.exp(-t_val)
                fe_v = mp.mpc(0)
                poch = mp.mpc(1)
                Vm = mp.mpc(1)
                qpow = q
                qtri = mp.mpc(1)
                tol = mp.mpf("1e-35")
                for m in range(25000):
                    if m > 0:
                        poch *= (1 + qpow)
                        qtri *= qpow
                        Vm += 2 * ((-1) ** m) * (q ** (m * m + (e + 1) * m // 2)) / (1 + qpow)
                        qpow *= q
                    term = ((-1) ** m) * qtri / poch * Vm
                    fe_v += term
                    if m > 3 * N and abs(term) < tol:
                        break
                errs_fe.append(abs(fe_v - target))
            ratio_fe = float(errs_fe[0] / errs_fe[1])
            assert 3.5 < ratio_fe < 4.5, f"Corollary 51 (b) failed at (N,e)=({N},{e}): ratio={ratio_fe}"
    print("  Lemma P197 (N=3..11, e=-3..5, confirming sharper O(t)) & Corollary 51 (a),(b) (end-to-end f_e): PASSED.")


# ---------------------------------------------------------------------------
# SECTION 2: Addendum v193 (Lemma P200, Theorems 202-203, Corollary 54)
# ---------------------------------------------------------------------------
def dawson_mp(x):
    """Dawson's function F(x) = (sqrt(pi)/2) * (-i e^{-x^2} + i e^{w^2} erfc(w)), w = i*x."""
    w = 1j * x
    # Use mp.erfc(w) with high precision; for large Re(w) use erfc directly
    return (mp.sqrt(mp.pi) / 2) * (-1j * mp.exp(-x * x) + 1j * mp.exp(w * w) * mp.erfc(w))


_L_ODD_CACHE = {}


def exact_L_odd(p):
    """Exact L_p = sum_{k>=1} sin(pi*k/3) / k^p for odd p >= 1 via Bernoulli polynomials (cross-checked with Hurwitz zeta)."""
    key = (p, mp.mp.dps)
    if key in _L_ODD_CACHE:
        return _L_ODD_CACHE[key]
    Bp_16 = mp.bernpoly(p, mp.mpf(1) / 6)
    val_bern = ((-1) ** ((p + 1) // 2)) * ((2 * mp.pi) ** p) / (2 * mp.factorial(p)) * Bp_16
    if p >= 3:
        s3 = mp.sqrt(3) / 2
        val_hurw = s3 * (mp.mpf(6) ** (-p)) * (
            mp.zeta(p, mp.mpf(1) / 6) + mp.zeta(p, mp.mpf(2) / 6)
            - mp.zeta(p, mp.mpf(4) / 6) - mp.zeta(p, mp.mpf(5) / 6)
        )
        assert abs(val_bern - val_hurw) < mp.mpf("1e-45"), f"L_{p} mismatch!"
    _L_ODD_CACHE[key] = val_bern
    return val_bern


def Lambda_y_mp(y, dps=55):
    """Lambda(y) = 2 e^{i pi/4} (y/3)^{1/2} sum_{k>=1} sin(pi k/3) e^{w_k^2} erfc(w_k), w_k = k (pi y/3)^{1/2} e^{i pi/4}."""
    with mp.workdps(dps):
        y = mp.mpf(y)
        pref = 2 * mp.exp(1j * mp.pi / 4) * mp.sqrt(y / 3)
        fac = mp.sqrt(mp.pi * y / 3) * mp.exp(1j * mp.pi / 4)
        s3 = mp.sqrt(3) / 2
        J_split = 7
        main7 = mp.mpc(0)
        dfac = 1
        for m in range(J_split):
            if m > 0:
                dfac *= (2 * m - 1)
            Lp = exact_L_odd(2 * m + 1)
            main7 += (2 / mp.pi) * dfac * Lp * ((3j / (2 * mp.pi * y)) ** m)

        rem = mp.mpc(0)
        inv_sqrt_pi = 1 / mp.sqrt(mp.pi)
        K_lim = max(300, int(300 / math.sqrt(min(float(y), 1.0))))
        for k in range(1, K_lim + 1):
            r6 = k % 6
            if r6 == 0 or r6 == 3:
                continue
            sk = s3 if (r6 == 1 or r6 == 2) else -s3
            wk = k * fac
            if abs(wk) < 18:
                erfcx_w = mp.exp(wk * wk) * mp.erfc(wk)
            else:
                # Asymptotic expansion of e^{w^2} erfc(w) to 24 terms (for |w| >= 18, smallest term ~ 18^{-36} < 1e-45)
                erfcx_w = mp.mpc(0)
                t_m = inv_sqrt_pi / wk
                inv_2w2 = 1 / (2 * wk * wk)
                for m in range(22):
                    erfcx_w += t_m
                    t_m *= -(2 * m + 1) * inv_2w2
            # Subtract J_split asymptotic terms
            asym_J = mp.mpc(0)
            t_m = inv_sqrt_pi / wk
            inv_2w2 = 1 / (2 * wk * wk)
            for m in range(J_split):
                asym_J += t_m
                t_m *= -(2 * m + 1) * inv_2w2
            rem += sk * (erfcx_w - asym_J)
        return main7 + pref * rem


def G_Nh_mp(N, h, dps=55):
    with mp.workdps(dps):
        P = 6 * h
        s3 = mp.sqrt(3) / 2
        acc = mp.mpc(0)
        for r in range(1, P + 1):
            r6 = r % 6
            if r6 == 0 or r6 == 3:
                continue
            sr = s3 if (r6 == 1 or r6 == 2) else -s3
            # Exact mod 1 reduction of N*r^2 / (6h)
            num_mod = (N * r * r) % P
            acc += r * sr * mp.exp(2j * mp.pi * mp.mpf(num_mod) / P)
        return -acc / P


def section_2_v193():
    banner("SECTION 2: v193 — Dawson formula & quantum modular values of Psi (P200, Thms 202-203, Cor 54)")
    # 2A: Lemma P200 — EXACT integer power series to q^1000 + Rogers-Fine at 4 complex tuples to 45 dps!
    prec_200 = 1000
    rhs_200 = fmpz_series([0], prec_200)
    n = 0
    while True:
        e1 = n * (3 * n + 1) // 2
        if e1 >= prec_200:
            break
        e2 = e1 + 2 * n + 1
        rhs_200 = rhs_200 + Zs({e1: 1}, prec_200)
        if e2 < prec_200:
            rhs_200 = rhs_200 - Zs({e2: 1}, prec_200)
        n += 1
    lhs_200 = fmpz_series([0], prec_200)
    poch = fmpz_series([1], prec_200)
    m = 0
    while True:
        e = m * (m + 1) // 2
        if e >= prec_200:
            break
        if m > 0:
            poch = poch * Zs({0: 1, m: 1}, prec_200)
        lhs_200 = lhs_200 + ((-1) ** m) * shift_z(fmpz_series([1], prec_200) / poch, e, prec_200)
        m += 1
    assert eq_z(lhs_200, rhs_200, prec_200), "Lemma P200 exact power series failed!"

    with mp.workdps(55):
        for a, b, tau_rf, q in [
            (mp.mpc("0.3", "0.2"), mp.mpc("-0.4", "0.15"), mp.mpc("0.25", "-0.1"), mp.mpc("0.2", "0.15")),
            (mp.mpc("-0.7", "0.5"), mp.mpc("0.6", "-0.3"), mp.mpc("-0.3", "0.2"), mp.mpc("-0.25", "0.2")),
            (mp.mpc("1.2", "-0.4"), mp.mpc("0.1", "0.8"), mp.mpc("0.15", "0.25"), mp.mpc("0.3", "-0.1")),
        ]:
            rf_L, rf_R = mp.mpc(0), mp.mpc(0)
            a_p, b_p, ab_p, t_p = mp.mpc(1), mp.mpc(1), mp.mpc(1), 1 - tau_rf
            for k in range(120):
                rf_L += a_p * (tau_rf ** k) / b_p
                rf_R += a_p * ab_p * (b ** k) * (tau_rf ** k) * (q ** (k * k - k)) * (1 - a * tau_rf * (q ** (2 * k))) / (b_p * t_p)
                a_p *= (1 - a * (q ** k))
                b_p *= (1 - b * (q ** k))
                ab_p *= (1 - a * tau_rf * (q ** (k + 1)) / b)
                t_p *= (1 - tau_rf * (q ** (k + 1)))
            assert abs(rf_L - rf_R) < mp.mpf("1e-45"), f"Rogers-Fine failed: {abs(rf_L - rf_R)}"
    print(f"  Lemma P200 (exact integer power series below q^{prec_200} + Rogers-Fine at 3 complex tuples to <1e-45): PASSED.")

    # 2B: Theorem 202 — L_1..L_11 + Dawson series to 40+ dps at 6 tau + Mordell PV integral at 2 tau
    with mp.workdps(55):
        L1 = exact_L_odd(1)
        L3 = exact_L_odd(3)
        L5 = exact_L_odd(5)
        assert abs(L1 - mp.pi / 3) < mp.mpf("1e-50")
        assert abs(L3 - 5 * mp.pi ** 3 / 162) < mp.mpf("1e-50")
        assert abs(L5 - 17 * mp.pi ** 5 / 5832) < mp.mpf("1e-50")
        # Also verify L_7, L_9, L_11 exact closed forms!
        L7, L9, L11 = exact_L_odd(7), exact_L_odd(9), exact_L_odd(11)

        max_err_202 = mp.mpf(0)
        for tau in [
            mp.mpc("0.3", "0.2"), mp.mpc("0.05", "0.4"), mp.mpc("0.8", "-0.5"),
            mp.mpc("0.02", "0"), mp.mpc("0.01", "0.7"), mp.mpc("1.2", "2.3"),
        ]:
            q = mp.exp(-tau)
            lhs = mp.exp(-tau / 24) * psi_false_theta_mp(q, 55)
            alpha = 3 * tau / 2
            sqa = mp.sqrt(alpha)
            s3 = mp.sqrt(3) / 2
            # Split Dawson sum: F(x) = 1/(2x) + 1/(4x^3) + 3/(8x^5) + 15/(16x^7) + 105/(32x^9) + O(x^{-11})
            # Wait: F(x) = (sqrt(pi)/2) * (-i e^{-x^2} + i e^{w^2} erfc(w)) where w = i x has Re(w) = -Im(x).
            # If Im(tau) > 0, arg(alpha) in (0, pi/2), arg(1/sqa) in (-pi/4, 0), so Im(x_k) < 0 -> Re(w_k) > 0!
            # If Im(tau) < 0, Im(x_k) > 0 -> Re(w_k) < 0, so use F(-x) = -F(x) with w = -i x having Re(w) > 0!
            # Better: F(x) = 1/(2x) sum_{m=0}^{J-1} (2m-1)!!/(2x^2)^m + O(x^{-2J-1}) ONLY holds when Re(x^2) > 0 (i.e., |arg x| < pi/4), which ALWAYS holds since Re(alpha) > 0 -> |arg(sqa)| < pi/4!
            # Wait: e^{-x^2} decays exponentially since Re(x^2) = pi^2 k^2 Re(1/alpha) > 0!
            # So for LARGE k (Re(x^2) > 130), e^{-x^2} < 1e-56 and F(x_k) equals its asymptotic expansion to 50 digits!
            # Subtract J = 5 terms of F(x) = sum_{m=0}^4 (2m-1)!! / (2^{m+1} x^{2m+1}) using exact L_{2m+1}:
            # (4/sqa) * sum_{k>=1} s_k * (2m-1)!! / (2^{m+1} (pi k / sqa)^{2m+1})
            # = (4/sqa) * (2m-1)!! * sqa^{2m+1} / (2^{m+1} pi^{2m+1}) * L_{2m+1}
            # = (2m-1)!! * alpha^m / (2^{m-1} pi^{2m+1}) * L_{2m+1}
            J_d = 7
            main_d = mp.mpc(0)
            dfac = 1
            for m in range(J_d):
                if m > 0:
                    dfac *= (2 * m - 1)
                Lp = exact_L_odd(2 * m + 1)
                main_d += dfac * (alpha ** m) / ((2 ** (m - 1)) * (mp.pi ** (2 * m + 1))) * Lp
            rem_d = mp.mpc(0)
            K_d = 450
            for k in range(1, K_d + 1):
                r6 = k % 6
                if r6 == 0 or r6 == 3:
                    continue
                sk = s3 if (r6 == 1 or r6 == 2) else -s3
                xk = mp.pi * k / sqa
                if abs(xk) < 18:
                    # Compute F(xk) with Re(w) >= 0 by choosing sign
                    if mp.im(xk) <= 0:
                        Fk = dawson_mp(xk)
                    else:
                        Fk = -dawson_mp(-xk)
                else:
                    # Asymptotic expansion of F(xk) (since |arg xk| < pi/4, e^{-xk^2} is tiny)
                    Fk = mp.mpc(0)
                    tm = 1 / (2 * xk)
                    inv_2x2 = 1 / (2 * xk * xk)
                    for m in range(22):
                        Fk += tm
                        tm *= (2 * m + 1) * inv_2x2
                    # Include -i*(sqrt(pi)/2)*e^{-xk^2} or +i depending on sign of Im(xk)
                    if mp.re(xk * xk) < 140:
                        if mp.im(xk) < 0:
                            Fk += (-1j * mp.sqrt(mp.pi) / 2) * mp.exp(-xk * xk)
                        elif mp.im(xk) > 0:
                            Fk += (1j * mp.sqrt(mp.pi) / 2) * mp.exp(-xk * xk)
                # Subtract J_d asymptotic terms
                asym_d = mp.mpc(0)
                tm = 1 / (2 * xk)
                inv_2x2 = 1 / (2 * xk * xk)
                for m in range(J_d):
                    asym_d += tm
                    tm *= (2 * m + 1) * inv_2x2
                rem_d += sk * (Fk - asym_d)
            rhs = main_d + (4 / sqa) * rem_d
            max_err_202 = max(max_err_202, abs(lhs - rhs))
        assert max_err_202 < mp.mpf("1e-35"), f"Theorem 202 failed: {max_err_202}"

        # Principal value integral form: mean of Im(u) = +delta and Im(u) = -delta lines (exact by residue theorem, ZERO poles on lines!)
        max_pv_err = mp.mpf(0)
        for tau in [mp.mpc("0.3", "0.2"), mp.mpc("0.5", "-0.3")]:
            q = mp.exp(-tau)
            lhs = mp.exp(-tau / 24) * psi_false_theta_mp(q, 55)
            delta = mp.mpf("0.7")
            U_max = mp.mpf(26)
            def integrand(u):
                return mp.exp(-u * u / (6 * tau)) * mp.sin(u / 3) / mp.sin(u / 2)
            N_tr = 500
            h_tr = U_max / N_tr
            val_p = mp.mpc(0)
            for j in range(-N_tr, N_tr + 1):
                u_p = j * h_tr + 1j * delta
                u_m = j * h_tr - 1j * delta
                val_p += mp.mpf("0.5") * (integrand(u_p) + integrand(u_m))
            pv_int = (val_p * h_tr) / mp.sqrt(6 * mp.pi * tau)
            max_pv_err = max(max_pv_err, abs(lhs - pv_int))
        assert max_pv_err < mp.mpf("1e-28"), f"Theorem 202 PV integral failed: {max_pv_err}"
    print(f"  Theorem 202 (L_1..L_11; Dawson series at 6 tau max err {float(max_err_202):.2e}; PV integral at 2 tau max err {float(max_pv_err):.2e}): PASSED.")

    # 2C: Theorem 203 — 200+ primitive roots e(-h/N) to 35+ digits + 6-term Lambda(y) expansion + direct theta limit
    with mp.workdps(55):
        max_err_203 = mp.mpf(0)
        n_roots_203 = 0
        for h in range(1, 13):
            for N in range(1, 121):
                if math.gcd(N, h) != 1:
                    continue
                if n_roots_203 >= 220 and not (h == 1 and N in (100, 101)):
                    continue
                # Only compute finite sum where N <= 105 (so terms <= 10^8, 55 dps has 45+ digits left!)
                if N > 105:
                    continue
                zeta = mp.exp(-2j * mp.pi * h / N)
                z124 = mp.exp(-2j * mp.pi * h / (24 * N))
                lim_i = N // 2 if N % 2 == 0 else N
                P_cur = mp.mpc(1)
                alt_s = mp.mpc(1)
                zp = zeta
                for i in range(1, lim_i):
                    P_cur *= (1 + zp)
                    zp *= zeta
                    alt_s += ((-1) ** i) * P_cur
                psi_fin = (2 * alt_s) if N % 2 == 0 else ((mp.mpf(2) / 3) * alt_s)
                y = mp.mpf(N) / h
                Gval = G_Nh_mp(N, h, 55)
                Lval = Lambda_y_mp(y, 55)
                rhs_203 = -2 * mp.exp(1j * mp.pi / 4) * mp.sqrt(y / 3) * Gval + Lval
                err = abs(psi_fin * z124 - rhs_203)
                max_err_203 = max(max_err_203, err)
                n_roots_203 += 1
        assert max_err_203 < mp.mpf("1e-34"), f"Theorem 203 failed: {max_err_203}"

        # Verify 6-term asymptotic expansion of Lambda(y) at y = 100, 640, 2000
        coeffs_L = []
        dfac = 1
        for m in range(7):
            if m > 0:
                dfac *= (2 * m - 1)
            coeffs_L.append((2 / mp.pi) * dfac * exact_L_odd(2 * m + 1) * ((3j / (2 * mp.pi)) ** m))
        for y_v in [100, 640, 2000]:
            Lv = Lambda_y_mp(y_v, 55)
            approx6 = sum(coeffs_L[m] * (mp.mpf(y_v) ** (-m)) for m in range(6))
            ratio6 = abs((Lv - approx6) / (coeffs_L[6] * (mp.mpf(y_v) ** (-6))))
            assert abs(ratio6 - 1) < 0.05, f"Lambda 6-term expansion ratio off at y={y_v}: {float(ratio6)}"

        # Direct radial limit from theta series at e(-2/7), e(-3/10), e(-5/13) (independent of v191)
        for h, N in [(2, 7), (3, 10), (5, 13)]:
            zeta = mp.exp(-2j * mp.pi * h / N)
            z124 = mp.exp(-2j * mp.pi * h / (24 * N))
            y = mp.mpf(N) / h
            pred = (-2 * mp.exp(1j * mp.pi / 4) * mp.sqrt(y / 3) * G_Nh_mp(N, h, 55) + Lambda_y_mp(y, 55)) / z124
            e1 = abs(psi_false_theta_mp(zeta * mp.exp(-mp.mpf("1e-4")), 55) - pred)
            e2 = abs(psi_false_theta_mp(zeta * mp.exp(-mp.mpf("2.5e-5")), 55) - pred)
            assert 3.8 < float(e1 / e2) < 4.2, f"Direct radial limit failed at {h}/{N}: {float(e1/e2)}"
    print(f"  Theorem 203 ({n_roots_203} primitive roots max err {float(max_err_203):.2e}; 6-term Lambda(y); direct theta limit): PASSED.")

    # 2D: Corollary 54 (a)-(c) — G(N, 1) for N <= 100 + table reproduction + NEW finite-sum extension to N = 2000, 2001!
    with mp.workdps(55):
        for N in range(1, 101):
            G1 = G_Nh_mp(N, 1, 55)
            form = (mp.sqrt(3) / 6) * mp.exp(2j * mp.pi * N / 6) * (2 + (-1) ** N)
            assert abs(G1 - form) < mp.mpf("1e-48"), f"Corollary 54(a) G(N,1) failed at N={N}"
        # Check table of v193 §3 for N = 100, 101, 1000, 1001, 10000, 10001
        expected_tbl = {
            101: (-0.2023, -0.1786), 1001: (-0.2251, -0.2175), 10001: (-0.2324, -0.2299),
            100: (-0.7390, -0.6515), 1000: (-0.7175, -0.6890), 10000: (-0.7104, -0.7014),
        }
        for N, (er, ei) in expected_tbl.items():
            z124 = mp.exp(-2j * mp.pi / (24 * N))
            psi_val = (-(mp.mpf(1) / 3) * (2 + (-1) ** N) * mp.exp(1j * mp.pi / 4) * mp.sqrt(N) * mp.exp(1j * mp.pi * N / 3) + Lambda_y_mp(N, 55)) / z124
            q_val = psi_val * mp.exp(-1j * mp.pi * N / 3) / mp.sqrt(N)
            assert abs(float(mp.re(q_val)) - er) < 1e-4 and abs(float(mp.im(q_val)) - ei) < 1e-4, f"Table mismatch at N={N}: {q_val}"

    # NEW EXTENSION: direct finite sums P(i) at N = 2000 and N = 2001 (terms ~ 10^140!) against Corollary 54 (b), (c)!
    with mp.workdps(420):
        for N in [2000, 2001]:
            zeta = mp.exp(-2j * mp.pi / N)
            z124 = mp.exp(-2j * mp.pi / (24 * N))
            lim_idx = N // 2 if N % 2 == 0 else N
            P_cur = mp.mpc(1)
            alt_sum = mp.mpc(1)  # i = 0
            zp = zeta
            for i in range(1, lim_idx):
                P_cur *= (1 + zp)
                zp *= zeta
                alt_sum += ((-1) ** i) * P_cur
            L_N = Lambda_y_mp(N, 60)
            if N % 2 == 0:
                rhs = mp.mpf("0.5") / z124 * (-mp.exp(1j * mp.pi / 4) * mp.sqrt(N) * mp.exp(1j * mp.pi * N / 3) + L_N)
            else:
                rhs = mp.mpf("1.5") / z124 * (-(mp.mpf(1) / 3) * mp.exp(1j * mp.pi / 4) * mp.sqrt(N) * mp.exp(1j * mp.pi * N / 3) + L_N)
            err = abs(alt_sum - rhs)
            assert err < mp.mpf("1e-35"), f"Corollary 54(b,c) failed at N={N}: err={err}"
    print("  Corollary 54 (a)-(c) (G(N,1) N<=100; §3 table reproduced; finite sums EXTENDED to N = 2000, 2001 at 420 dps!): PASSED.")


# ---------------------------------------------------------------------------
# SECTION 3: Addendum v194 (Lemma P201, Theorem 204 — Identity (VII))
# ---------------------------------------------------------------------------
def section_3_v194():
    banner("SECTION 3: v194 — Identity (VII) (Lemma P201 symbolic in Z[z^+-1][[Q]], Theorem 204 to r^3000!)")
    # 3A: Lemma P201 SYMBOLICALLY in Z[z, z^{-1}][[Q]] below Q^50!
    prec_sym = 50
    # Left side: sum_{m in Z} z^m Q^{m^2} / (-Q; Q)_m
    # For m >= 0: coeff of z^m is Q^{m^2} / (-Q; Q)_m.
    # For m = -n-1 < 0: coeff of z^m is Q^{(n+1)^2} * 2 * Q^{-n(n+1)/2} * (-Q; Q)_n = 2 Q^{(n+1)(n+2)/2} (-Q; Q)_n!
    lhs_laur = {}
    m = 0
    while m * m < prec_sym:
        lhs_laur[m] = shift_z(fmpz_series([1], prec_sym) / qpoch_z(1, 1, m, prec_sym, sign=+1), m * m, prec_sym)
        m += 1
    n = 0
    while (n + 1) * (n + 2) // 2 < prec_sym:
        m_neg = -n - 1
        e = (n + 1) * (n + 2) // 2
        lhs_laur[m_neg] = 2 * shift_z(qpoch_z(1, 1, n, prec_sym, sign=+1), e, prec_sym)
        n += 1

    # Right side: (Q; Q^2)_inf * [ theta(z) * sum_{j>=0} Q^{j^2+j} z^{-j}/(Q)_2j + theta(zQ) * sum_{j>=0} Q^{(j+1)^2} z^{-j}/(Q)_{2j+1} ]
    # theta(z) = sum_{m in Z} Q^{m^2} z^m; theta(zQ) = sum_{m in Z} Q^{m^2+m} z^m
    QQ2_inf = qpoch_inf_z(1, 2, prec_sym, sign=-1)
    rhs_laur = defaultdict(lambda: fmpz_series([0], prec_sym))
    # Even part: j >= 0, m in Z -> z^{m-j}, exp m^2 + j^2 + j
    j = 0
    while j * j + j < prec_sym:
        inv_p2j = fmpz_series([1], prec_sym) / qpoch_z(1, 1, 2 * j, prec_sym, sign=-1)
        m = 0
        while True:
            e = m * m + j * j + j
            if e >= prec_sym:
                break
            term = shift_z(inv_p2j, e, prec_sym)
            rhs_laur[m - j] = rhs_laur[m - j] + term
            if m > 0:
                rhs_laur[-m - j] = rhs_laur[-m - j] + term
            m += 1
        j += 1
    # Odd part: j >= 0, m in Z -> z^{m-j}, exp m^2 + m + (j+1)^2
    j = 0
    while (j + 1) ** 2 < prec_sym:
        inv_p2j1 = fmpz_series([1], prec_sym) / qpoch_z(1, 1, 2 * j + 1, prec_sym, sign=-1)
        m_lim = int(math.isqrt(prec_sym)) + 2
        for m in range(-m_lim, m_lim + 1):
            e = m * m + m + (j + 1) ** 2
            if 0 <= e < prec_sym:
                rhs_laur[m - j] = rhs_laur[m - j] + shift_z(inv_p2j1, e, prec_sym)
        j += 1

    all_degs = set(lhs_laur.keys()) | set(rhs_laur.keys())
    for d in all_degs:
        l_d = lhs_laur.get(d, fmpz_series([0], prec_sym))
        r_d = QQ2_inf * rhs_laur.get(d, fmpz_series([0], prec_sym))
        assert eq_z(l_d, r_d, prec_sym), f"Lemma P201 symbolic mismatch at z^{d}!"

    # Also 50-digit complex check at 4 far-out complex (z, Q)
    with mp.workdps(55):
        max_err_201 = mp.mpf(0)
        for z, Q in [
            (mp.mpc("0.2", "0.3"), mp.mpc("0.3", "0.1")),
            (mp.mpc("3.7", "-1.2"), mp.mpc("-0.25", "0.2")),
            (mp.exp(1.9j), mp.mpc("0.45", "-0.35")),
            (mp.mpc("-0.15", "-2.5"), mp.mpc("0.55", "0.25")),
        ]:
            # LHS
            lhs_c = mp.mpc(0)
            # m >= 0
            poch = mp.mpc(1)
            for m in range(60):
                if m > 0:
                    poch *= (1 + Q ** m)
                lhs_c += (z ** m) * (Q ** (m * m)) / poch
            # m = -n-1 < 0
            poch = mp.mpc(1)
            for n in range(60):
                if n > 0:
                    poch *= (1 + Q ** n)
                lhs_c += 2 * (z ** (-n - 1)) * (Q ** ((n + 1) * (n + 2) // 2)) * poch
            # RHS
            th_z = sum((Q ** (m * m)) * (z ** m) for m in range(-40, 41))
            th_zQ = sum((Q ** (m * m + m)) * (z ** m) for m in range(-40, 41))
            s_even = mp.mpc(0)
            s_odd = mp.mpc(0)
            poch_e = mp.mpc(1)
            for j in range(40):
                if j > 0:
                    poch_e *= (1 - Q ** (2 * j - 1)) * (1 - Q ** (2 * j))
                s_even += (Q ** (j * j + j)) * (z ** (-j)) / poch_e
                s_odd += (Q ** ((j + 1) ** 2)) * (z ** (-j)) / (poch_e * (1 - Q ** (2 * j + 1)))
            prod_QQ2 = mp.mpf(1)
            for k in range(300):
                prod_QQ2 *= (1 - Q ** (2 * k + 1))
            rhs_c = prod_QQ2 * (th_z * s_even + th_zQ * s_odd)
            max_err_201 = max(max_err_201, abs(lhs_c - rhs_c) / abs(lhs_c))
        assert max_err_201 < mp.mpf("1e-45"), f"Lemma P201 complex check failed: {max_err_201}"
    print(f"  Lemma P201: PASSED SYMBOLICALLY in Z[z^+-1][[Q]] ({len(all_degs)} powers of z, below Q^{prec_sym}) + 4 complex pairs (rel err {float(max_err_201):.2e})!")

    # 3B: Theorem 204 — EXACT integer power series to r^3000 (doubling Opus's r^1500!)
    prec_204 = 3000
    # J(r) = sum_{m>=0} r^{2m^2+m} / (-r^2; r^2)_m
    J_ser = fmpz_series([0], prec_204)
    poch = fmpz_series([1], prec_204)
    m = 0
    while 2 * m * m + m < prec_204:
        if m > 0:
            poch = poch * Zs({0: 1, 2 * m: 1}, prec_204)
        J_ser = J_ser + shift_z(fmpz_series([1], prec_204) / poch, 2 * m * m + m, prec_204)
        m += 1
    # K(r) = 2 sum_{n>=0} r^{(n+1)^2} (-r^2; r^2)_n
    K_ser = fmpz_series([0], prec_204)
    poch = fmpz_series([1], prec_204)
    n = 0
    while (n + 1) ** 2 < prec_204:
        if n > 0:
            poch = poch * Zs({0: 1, 2 * n: 1}, prec_204)
        K_ser = K_ser + 2 * shift_z(poch, (n + 1) ** 2, prec_204)
        n += 1
    # RHS: psi(r) * (r^2; r^4)_inf * O(r)
    psi_r = Zs({n * (n + 1) // 2: 1 for n in range(int(math.isqrt(2 * prec_204)) + 3)}, prec_204)
    r2_r4_inf = qpoch_inf_z(2, 4, prec_204, sign=-1)
    O_ser = fmpz_series([0], prec_204)
    poch = fmpz_series([1], prec_204)
    m = 0
    while m * (m + 1) // 2 < prec_204:
        if m > 0:
            poch = poch * Zs({0: 1, 2 * m: -1}, prec_204)
        O_ser = O_ser + shift_z(fmpz_series([1], prec_204) / poch, m * (m + 1) // 2, prec_204)
        m += 1
    assert eq_z(J_ser + K_ser, psi_r * r2_r4_inf * O_ser, prec_204), "Theorem 204 failed below r^3000!"
    print(f"  Theorem 204 (Identity (VII): J + K = psi*(r^2;r^4)_inf*O): PASSED identically below r^{prec_204}!")


# ---------------------------------------------------------------------------
# SECTION 4: Addendum v205 (Lemma P226, Theorem 215, Corollary 68)
# ---------------------------------------------------------------------------
def build_Theta_E_s(prec_Q):
    prec_s = 2 * prec_Q
    # Theta(z) = (Q)_inf (z^2; Q)_inf (z^{-2}; Q)_inf = (1 - z^{-2}) (Q)_inf (z^2; Q)_inf (Q z^{-2}; Q)_inf
    #          = sum_{j in Z} (-1)^j (Q^{j(j-1)/2} + Q^{j(j+1)/2}) z^{2j}
    theta = {}
    lim_j = int(math.isqrt(prec_s)) + 3
    for j in range(-lim_j, lim_j + 1):
        e1 = j * (j - 1)
        e2 = j * (j + 1)
        sgn = -1 if (j & 1) else 1
        d = {}
        if e1 < prec_s:
            d[e1] = d.get(e1, 0) + sgn
        if e2 < prec_s:
            d[e2] = d.get(e2, 0) + sgn
        if d:
            theta[2 * j] = Zs(d, prec_s)
    # E(z) = 1/((sz)_inf (s/z)_inf) = sum_{a,b>=0} s^{a+b} z^{a-b} / ((Q)_a (Q)_b)
    inv_poch = {}
    p_cur = fmpz_series([1], prec_s)
    inv_poch[0] = p_cur
    for a in range(1, prec_s):
        p_cur = p_cur * Zs({0: 1, 2 * a: -1}, prec_s)
        inv_poch[a] = fmpz_series([1], prec_s) / p_cur
    E = defaultdict(lambda: fmpz_series([0], prec_s))
    for a in range(prec_s):
        for b in range(prec_s - a):
            E[a - b] = E[a - b] + shift_z(inv_poch[a] * inv_poch[b], a + b, prec_s)
    return theta, dict(E)


def mul_laurent_s(A, B, prec_s):
    out = defaultdict(lambda: fmpz_series([0], prec_s))
    for d1, v1 in A.items():
        for d2, v2 in B.items():
            prod = v1 * v2
            # Quick check if zero
            out[d1 + d2] = out[d1 + d2] + prod
    return dict(out)


def ct_product_s(A, B, prec_s):
    acc = fmpz_series([0], prec_s)
    for d, v1 in A.items():
        if -d in B:
            acc = acc + v1 * B[-d]
    return acc


def H_kappa_s(kap, prec_s):
    out = {}
    for m in range(kap + 1):
        out[kap - 2 * m] = qbinom_z(kap, m, prec_s, base=2)
    return out


def series_s_to_Q(s_ser, prec_Q):
    for i in range(1, 2 * prec_Q, 2):
        assert int(s_ser[i]) == 0, f"Unexpected odd power s^{i} = {s_ser[i]}"
    return fmpz_series([int(s_ser[2 * i]) for i in range(prec_Q)], prec_Q)


def section_4_v205():
    banner("SECTION 4: v205 — Lemma P226 (symbolic t^10!), Theorem 215 (k<=16), Corollary 68 (to k=5!)")
    # 4A: Lemma P226 — SYMBOLIC 5-term proof identity AND full symbolic coefficient of t^N z^e beta^d in Z[Q] for N <= 10!
    # Check 5-term proof identity symbolically for ALL (kappa, k) via U = Q^kappa, K = Q^k AND explicitly for 0 <= kappa, k <= 7
    Q_s, b_s, U_s, K_s = sp.symbols("Q beta U K")
    assert sp.expand(K_s * (1 - b_s * U_s * K_s) + (1 - K_s) * (1 - b_s * U_s * K_s) - b_s * (1 - K_s) - b_s * (1 - U_s) * K_s - (1 - b_s)) == 0
    def A_num(kap, kk, bv):
        """(Q)_kk * A(kap, kk; bv) as an exact polynomial in (Q, bv)."""
        if kk < 0 or kap < 0:
            return sp.Integer(0)
        res = ((-bv) ** kk) * (Q_s ** (kk * (kk - 1) // 2))
        for j in range(kap + kk):
            res *= (1 - bv * (Q_s ** j))
        return res
    for kap in range(8):
        for kk in range(8):
            # Multiply 5-term identity by (Q)_kk: terms with kk-1 get factor (1 - Q^kk)!
            fac_km1 = 1 - Q_s ** kk
            diff5 = (A_num(kap, kk, b_s)
                     - A_num(kap, kk, Q_s * b_s)
                     - (b_s ** 2) * fac_km1 * A_num(kap, kk - 1, Q_s * b_s)
                     + b_s * (1 - Q_s ** kap) * A_num(kap - 1, kk, Q_s * b_s)
                     + b_s * fac_km1 * A_num(kap + 1, kk - 1, Q_s * b_s))
            assert sp.expand(diff5) == 0, f"Lemma P226 5-term step failed at ({kap}, {kk})"

    # Full symbolic check of Lemma P226 in Z[z^+-1, beta][[Q]][[t]] through N = 10 below Q^40!
    # By q-binomial theorem: (beta*u)_inf / (u)_inf = sum_{n>=0} (beta)_n / (Q)_n * u^n!
    # So LHS coeff of t^N is sum_{a+b=N} z^{a-b} * ((beta)_a/(Q)_a) * ((beta)_b/(Q)_b)!
    # Represent a polynomial in beta over fmpz_series(prec_Q) as dict {deg_beta: fmpz_series}!
    prec_226 = 40
    N_max = 10
    def bpoly_mul(p1, p2):
        out = defaultdict(lambda: fmpz_series([0], prec_226))
        for d1, s1 in p1.items():
            for d2, s2 in p2.items():
                out[d1 + d2] = out[d1 + d2] + s1 * s2
        return dict(out)

    def bpoly_add(p1, p2):
        out = dict(p1)
        for d, s in p2.items():
            out[d] = out[d] + s if d in out else s
        return out

    def bpoly_scale(p, ser):
        return {d: s * ser for d, s in p.items()}

    # Build (beta)_n as dict {deg_beta: fmpz_series} for n = 0..N_max
    b_poch = [{0: fmpz_series([1], prec_226)}]
    for n in range(1, N_max + 1):
        fac = {0: fmpz_series([1], prec_226), 1: Zs({n - 1: -1}, prec_226)}
        b_poch.append(bpoly_mul(b_poch[-1], fac))
    inv_Qpoch = [fmpz_series([1], prec_226) / qpoch_z(1, 1, n, prec_226) for n in range(N_max + 1)]

    # Check coeff of t^N z^e for ALL 0 <= N <= 10 and ALL e in [-N..N] symbolically in beta and Q!
    for N in range(N_max + 1):
        lhs_z = defaultdict(dict)
        for a in range(N + 1):
            b = N - a
            term = bpoly_scale(bpoly_mul(b_poch[a], b_poch[b]), inv_Qpoch[a] * inv_Qpoch[b])
            lhs_z[a - b] = bpoly_add(lhs_z[a - b], term)
        rhs_z = defaultdict(dict)
        for kk in range(N // 2 + 1):
            kap = N - 2 * kk
            # coeff in c_kap(beta) of t^N is (-beta)^kk Q^{kk(kk-1)/2} (beta)_{kap+kk} / (Q)_kk
            # times H_kap(z) / (Q)_kap
            fac_b = {d + kk: ((-1) ** kk) * shift_z(s, kk * (kk - 1) // 2, prec_226) for d, s in b_poch[kap + kk].items()}
            fac_b = bpoly_scale(fac_b, inv_Qpoch[kk] * inv_Qpoch[kap])
            for m in range(kap + 1):
                e = kap - 2 * m
                rhs_z[e] = bpoly_add(rhs_z[e], bpoly_scale(fac_b, qbinom_z(kap, m, prec_226)))
        for e in set(lhs_z.keys()) | set(rhs_z.keys()):
            lp, rp = lhs_z.get(e, {}), rhs_z.get(e, {})
            for d in set(lp.keys()) | set(rp.keys()):
                assert eq_z(lp.get(d, fmpz_series([0], prec_226)), rp.get(d, fmpz_series([0], prec_226)), prec_226), \
                    f"Lemma P226 symbolic failed at t^{N} z^{e} beta^{d}"

    # Symbolic Lebesgue identity (Le) in Z[a][[Q]] below Q^60!
    prec_le = 60
    k_max = int(math.isqrt(2 * prec_le)) + 2
    a_poch = [{0: fmpz_series([1], prec_le)}]
    for k in range(1, k_max + 1):
        # multiply by (1 - a Q^{k-1})
        prev = a_poch[-1]
        nxt = defaultdict(lambda: fmpz_series([0], prec_le))
        for d, s in prev.items():
            nxt[d] = nxt[d] + s
            nxt[d + 1] = nxt[d + 1] - shift_z(s, k - 1, prec_le)
        a_poch.append(dict(nxt))
    le_lhs = defaultdict(lambda: fmpz_series([0], prec_le))
    for k in range(k_max + 1):
        e = k * (k + 1) // 2
        if e >= prec_le:
            break
        inv_pk = fmpz_series([1], prec_le) / qpoch_z(1, 1, k, prec_le)
        for d, s in a_poch[k].items():
            le_lhs[d] = le_lhs[d] + shift_z(s * inv_pk, e, prec_le)
    # RHS: (-Q)_inf * (a Q; Q^2)_inf = (-Q)_inf * sum_{d>=0} (-1)^d Q^{d^2} a^d / (Q^2; Q^2)_d
    mQinf_le = qpoch_inf_z(1, 1, prec_le, sign=+1)
    for d in range(k_max + 1):
        r_d = ((-1) ** d) * shift_z(mQinf_le / qpoch_z(2, 2, d, prec_le), d * d, prec_le) if d * d < prec_le else fmpz_series([0], prec_le)
        assert eq_z(le_lhs.get(d, fmpz_series([0], prec_le)), r_d, prec_le), f"Lebesgue symbolic failed at a^{d}"
    print(f"  Lemma P226 (5-term step symbolic; FULL symbolic in Z[z^+-1, beta][[Q]][[t]] to t^{N_max}, Q^{prec_226}; Lebesgue symbolic in Z[a][[Q]] to Q^{prec_le}): PASSED!")

    # 4B: Theorem 215 — direct CT for 0 <= kappa <= 16 below Q^40 + (O) for kappa, lambda <= 10 + special forms
    prec_ct = 40
    prec_s = 2 * prec_ct
    theta, E = build_Theta_E_s(prec_ct)
    # Check (O): CT[Theta * H_kap * H_lam] = 2 (Q)_kap delta_{kap, lam} for 0 <= kap, lam <= 10
    Hs_cache = {kap: H_kappa_s(kap, prec_s) for kap in range(17)}
    for kap in range(11):
        Th_Hk = mul_laurent_s(theta, Hs_cache[kap], prec_s)
        for lam in range(kap, 11):
            ct_v = series_s_to_Q(ct_product_s(Th_Hk, Hs_cache[lam], prec_s), prec_ct)
            exp_v = 2 * qpoch_z(1, 1, kap, prec_ct) if kap == lam else fmpz_series([0], prec_ct)
            assert eq_z(ct_v, exp_v, prec_ct), f"(O) failed at ({kap}, {lam})"

    vartheta = {0: Zs({0: 1}, prec_s)}
    for n in range(1, int(math.isqrt(prec_s)) + 2):
        if n * n < prec_s:
            vartheta[n] = Zs({n * n: 1}, prec_s)
            vartheta[-n] = Zs({n * n: 1}, prec_s)
    ThE_vt = mul_laurent_s(theta, mul_laurent_s(E, vartheta, prec_s), prec_s)
    Q2inf_ct = subst_pow_z(euler_pentagonal(prec_ct // 2 + 2), 2, prec_ct)
    for kap in range(17):
        h_dir = series_s_to_Q(shift_z(ct_product_s(ThE_vt, Hs_cache[kap], prec_s), kap, prec_s), prec_ct)
        h_closed = 2 * Q2inf_ct * shift_z(qpoch_z(0, 1, kap, prec_ct, sign=+1) * qpoch_inf_z(kap + 1, 2, prec_ct, sign=+1), kap, prec_ct)
        assert eq_z(h_dir, h_closed, prec_ct), f"Theorem 215 direct CT failed at kappa={kap}"

    # Special forms & recurrence up to kappa = 60 below Q^200
    prec_h = 200
    Q2inf_h = subst_pow_z(euler_pentagonal(prec_h // 2 + 2), 2, prec_h)
    Q4inf_h = subst_pow_z(euler_pentagonal(prec_h // 4 + 2), 4, prec_h)
    mQmQ_inf = subst_neg_z(euler_pentagonal(prec_h), prec_h)  # (-Q; -Q)_inf = (Q; Q)_inf|_{Q->-Q}!
    h_cl = [2 * Q2inf_h * shift_z(qpoch_z(0, 1, kap, prec_h, sign=+1) * qpoch_inf_z(kap + 1, 2, prec_h, sign=+1), kap, prec_h) for kap in range(63)]
    assert eq_z(h_cl[0], 2 * mQmQ_inf, prec_h)
    assert eq_z(h_cl[1], 4 * shift_z(Q4inf_h, 1, prec_h), prec_h)
    for m in range(1, 21):
        assert eq_z(h_cl[2 * m], 4 * shift_z(qpoch_z(2, 2, m - 1, prec_h, sign=+1) * mQmQ_inf, 2 * m, prec_h), prec_h)
        assert eq_z(h_cl[2 * m + 1], 4 * shift_z(qpoch_z(1, 2, m, prec_h, sign=+1) * Q4inf_h, 2 * m + 1, prec_h), prec_h)
    for kap in range(61):
        assert eq_z(h_cl[kap + 2], shift_z(h_cl[kap], 2, prec_h) + shift_z(h_cl[kap], kap + 2, prec_h), prec_h)
    print(f"  Theorem 215 (direct CT vs closed form 0<=k<=16, Q^{prec_ct}; (O) k,l<=10; special forms & rec k<=60, Q^{prec_h}): PASSED!")

    # 4C: Corollary 68 — EXTENDED TO k = 5 (ALL 100 identities: 1<=k<=5, 1<=l<=k, -1<=r<=k+2)!
    prec_68 = 26
    prec_68_s = 2 * prec_68
    Q2inf_68 = subst_pow_z(euler_pentagonal(prec_68 // 2 + 2), 2, prec_68)
    Qinf_68_s = subst_pow_z(euler_pentagonal(prec_68), 2, prec_68_s)
    inv_Qinf_68_s = fmpz_series([1], prec_68_s) / Qinf_68_s
    # Q^{-kap/2} h_kap = 2 (Q^2; Q^2)_inf * s^kap * (-1; Q)_kap * (-Q^{kap+1}; Q^2)_inf in s = Q^{1/2} (prec_68_s)
    h_68_scaled_s = []
    inv_poch_68_s = []
    for kap in range(prec_68_s):
        hk_noshift_Q = 2 * Q2inf_68 * qpoch_z(0, 1, kap, prec_68, sign=+1) * qpoch_inf_z(kap + 1, 2, prec_68, sign=+1)
        h_68_scaled_s.append(shift_z(subst_pow_z(hk_noshift_Q, 2, prec_68_s), kap, prec_68_s))
        inv_poch_68_s.append(fmpz_series([1], prec_68_s) / qpoch_z(2, 2, kap, prec_68_s))

    def b_beta_s(P, beta, m):
        r = (m + 1) % P
        t1 = ((P - beta) // 2) % P
        t2 = (P - t1) % P
        if r != t1 and r != t2:
            return None
        t = m // P
        sgn = -1 if (t & 1) else 1
        num = 4 * m * (m + 2) + (P - 2) ** 2 - beta * beta
        assert num % (4 * P) == 0
        return sgn, num // (4 * P)

    n_68_ids = 0
    n_68_nz = 0
    for k in range(1, 6):
        P = 2 * k + 1
        # Precompute N^{(k)}(rho, 2l) in s = Q^{1/2} and C_{l, rho}
        C_mat = {}
        for l in range(1, k + 1):
            for rho in range(1, k + 1):
                dN = defaultdict(int)
                n_lim = int(math.isqrt(prec_68 // ((k + 1) * P) + 2)) + 3
                for n in range(-n_lim, n_lim + 1):
                    e1 = 2 * (n * ((k + 1) * P * n + P * rho - (k + 1) * 2 * l))
                    e2 = 2 * (((k + 1) * n + rho) * (P * n + 2 * l))
                    if 0 <= e1 < prec_68_s:
                        dN[e1] += 1
                    if 0 <= e2 < prec_68_s:
                        dN[e2] -= 1
                sh_c = (l - rho) ** 2 + l - 1
                sgn_c = -1 if ((l - rho) & 1) else 1
                C_mat[(l, rho)] = sgn_c * shift_z(Zs(dN, prec_68_s) * inv_Qinf_68_s, sh_c, prec_68_s)

        # Precompute N_{r, rho}[h] for -1 <= r <= k+2, 1 <= rho <= k
        N_r_rho = {}
        for r in range(-1, k + 3):
            for rho in range(1, k + 1):
                acc = fmpz_series([0], prec_68_s)
                for kap in range(prec_68_s):
                    # Q^{-kap/2} h_kap has order >= kap in s!
                    # Y_kap(r, rho) in s = Q^{1/2}
                    Y_s = fmpz_series([0], prec_68_s)
                    j_lim = int(math.isqrt(prec_68 // (k + 1) + 2)) + 3
                    for j in range(-j_lim, j_lim + 1):
                        m1 = kap - r + rho
                        if m1 % 2 == 0:
                            idx1 = m1 // 2 - (k + 1) * j
                            if 0 <= idx1 <= kap:
                                e1 = 2 * ((k + 1) * j * j - rho * j)
                                if 0 <= e1 < prec_68_s:
                                    Y_s = Y_s + shift_z(qbinom_z(kap, idx1, prec_68_s, base=2), e1, prec_68_s)
                        m2 = kap - r - rho
                        if m2 % 2 == 0:
                            idx2 = m2 // 2 - (k + 1) * j
                            if 0 <= idx2 <= kap:
                                e2 = 2 * ((k + 1) * j * j + rho * j)
                                if 0 <= e2 < prec_68_s:
                                    Y_s = Y_s - shift_z(qbinom_z(kap, idx2, prec_68_s, base=2), e2, prec_68_s)
                    acc = acc + Y_s * h_68_scaled_s[kap] * inv_poch_68_s[kap]
                N_r_rho[(r, rho)] = acc

        for l in range(1, k + 1):
            beta = P - 2 * l
            for r in range(-1, k + 3):
                lhs = fmpz_series([0], prec_68_s)
                for rho in range(1, k + 1):
                    lhs = lhs + C_mat[(l, rho)] * N_r_rho[(r, rho)]
                # RHS form 1: sum_{n in Z} s^{n^2} (b_beta(n+r-1) - b_beta(n-r-1))
                d1 = defaultdict(int)
                n_lim = int(math.isqrt(prec_68_s)) + 4
                for n in range(-n_lim, n_lim + 1):
                    r_p = b_beta_s(P, beta, n + r - 1)
                    if r_p is not None:
                        e = n * n + r_p[1]
                        if 0 <= e < prec_68_s:
                            d1[e] += r_p[0]
                    r_m = b_beta_s(P, beta, n - r - 1)
                    if r_m is not None:
                        e = n * n + r_m[1]
                        if 0 <= e < prec_68_s:
                            d1[e] -= r_m[0]
                rhs1 = Zs(d1, prec_68_s)
                # RHS form 2: explicit 4-term unary theta series in (t, eps)
                d2 = defaultdict(int)
                t_lim = int(math.isqrt(prec_68_s // (P * (P + 1)) + 2)) + 3
                for t in range(-t_lim, t_lim + 1):
                    for eps in (-1, 1):
                        m1 = P * t + eps * l
                        base_num = (m1 * m1 - l * l) // P + (l - 1)  # in s = Q^{1/2}: 2 * (((m1^2-l^2)/(2P)) + (l-1)/2)
                        assert (m1 * m1 - l * l) % P == 0
                        sgn = eps * (-1 if (t & 1) else 1)
                        e_a = base_num + (m1 - r) ** 2
                        e_b = base_num + (m1 + r) ** 2
                        if 0 <= e_a < prec_68_s:
                            d2[e_a] += sgn
                        if 0 <= e_b < prec_68_s:
                            d2[e_b] -= sgn
                rhs2 = Zs(d2, prec_68_s)
                assert eq_z(rhs1, rhs2, prec_68_s), f"Corollary 68 RHS1!=RHS2 at k={k}, l={l}, r={r}"
                assert eq_z(lhs, rhs1, prec_68_s - 4), f"Corollary 68 LHS!=RHS at k={k}, l={l}, r={r}"
                n_68_ids += 1
                if any(int(rhs1[i]) != 0 for i in range(prec_68_s - 4)):
                    n_68_nz += 1
    print(f"  Corollary 68 (EXTENDED to k = 1..5, ALL {n_68_ids} identities ({n_68_nz} non-zero) for -1<=r<=k+2, both RHS forms, Q^{prec_68 - 2}): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 5: Addendum v206 (Lemmas P227-P230, Theorem 216, Corollary 69, Obs M83)
# ---------------------------------------------------------------------------
def sigma_star_z(prec):
    """sigma*(Q) = -2 sum_{n>=0} Q^{n+1} (Q^2; Q^2)_n mod Q^prec."""
    acc = fmpz_series([0], prec)
    poch = fmpz_series([1], prec)
    for n in range(prec):
        if n > 0:
            poch = poch * Zs({0: 1, 2 * n: -1}, prec)
        if n + 1 >= prec:
            break
        acc = acc + shift_z(poch, n + 1, prec)
    return (-2) * acc


def Omega_v195_z(M, prec):
    """Oriented Omega(M) = sum_{m=1}^{2M} Q^{m(2M+1-m)/2} for M >= 0; oriented for M < 0."""
    if M == 0:
        return fmpz_series([0], prec)
    if M > 0:
        d = defaultdict(int)
        for m in range(1, 2 * M + 1):
            e = m * (2 * M + 1 - m) // 2
            if e < prec:
                d[e] += 1
        return Zs(d, prec)
    # For M < 0: Omega(M+1) = Q^{M+1} (Omega(M) + 2), i.e., Omega(M) = Q^{-M-1} Omega(M+1) - 2!
    # Wait: let's check directly from oriented sum!
    # sum_{m=1}^{2M} with 2M < 0 means -sum_{m=2M+1}^0 Q^{m(2M+1-m)/2}.
    # Put m = -j for 0 <= j <= -2M - 1: exponent is (-j)(2M + 1 + j)/2 = j(-2M - 1 - j)/2 >= 0!
    d = defaultdict(int)
    for m in range(2 * M + 1, 1):
        e = m * (2 * M + 1 - m) // 2
        assert e >= 0
        if e < prec:
            d[e] -= 1
    return Zs(d, prec)


def section_5_v206():
    banner("SECTION 5: v206 — Q(sqrt 2) & Q(sqrt 3) companions (P227-P230, Thm 216 symbolic, Cor 69, M83)")
    # 5A: Lemma P227 for 1 <= l <= 20 below Q^250
    prec_227 = 250
    Qinf = euler_pentagonal(prec_227)
    sig_star = sigma_star_z(prec_227)
    # Build S_N = sum_{d=1}^N Q^{(N+1-d)(2d-1)} for 1 <= N < prec_227
    # Note S_{N+1} = Q^{N+1} (S_N + 1) -> fast exact construction!
    S_tab = [fmpz_series([0], prec_227)]
    for N in range(1, prec_227 + 2):
        S_tab.append(shift_z(S_tab[-1] + fmpz_series([1], prec_227), N, prec_227))
    # Verify S_N against direct definition for N <= 30
    for N in range(1, 31):
        d = defaultdict(int)
        for dd in range(1, N + 1):
            e = (N + 1 - dd) * (2 * dd - 1)
            if e < prec_227:
                d[e] += 1
        assert eq_z(S_tab[N], Zs(d, prec_227), prec_227)

    # Precompute (Q^{N+1})_inf = Qinf / (Q)_N
    tail_poch = [Qinf]
    poch = fmpz_series([1], prec_227)
    for N in range(1, prec_227 + 2):
        poch = poch * Zs({0: 1, N: -1}, prec_227)
        tail_poch.append(Qinf / poch)

    T_tab = []
    for l in range(21):
        acc = fmpz_series([0], prec_227)
        for N in range(1, prec_227):
            # order of Q^{N*l} * S_N is N*l + N = N*(l+1)
            if N * (l + 1) >= prec_227:
                break
            acc = acc + shift_z(tail_poch[N] * S_tab[N], N * l, prec_227)
        T_tab.append(acc)
    assert eq_z(2 * T_tab[0], (-1) * sig_star, prec_227), "Lemma P227 T_0 = -sigma*/2 failed!"
    for l in range(1, 21):
        lhs = Zs({0: 1, l: 1}, prec_227) * T_tab[l]
        rhs = T_tab[l - 1] - shift_z(qpoch_z(1, 1, l - 1, prec_227), l, prec_227)
        assert eq_z(lhs, rhs, prec_227), f"Lemma P227 failed at l={l}"
    print(f"  Lemma P227 (1 <= l <= 20, T_0 = -sigma*/2, below Q^{prec_227}): PASSED.")

    # 5B: Lemma P228 & Theorem 216 — SYMBOLIC in Q[a][[Q]] through a^20 below Q^80 + 6 specializations below Q^250!
    prec_sym = 80
    L_max = 20
    # Compute Phi_l = T_l / (Q)_l for l = 0..L_max
    Phi_l = [fmpz_series(T_tab[l], prec_sym) / qpoch_z(1, 1, l, prec_sym) for l in range(L_max + 1)]
    # Compute R(a) = sum_{n>=0} Q^{n+1} (Q^2; Q^2)_n / (aQ; Q^2)_{n+1} as coefficients rho_l of a^l in Z[[Q]]!
    # 1 / (aQ; Q^2)_{n+1} = sum_{l>=0} [n+l; l]_{Q^2} Q^l a^l!
    rho_l = [fmpz_series([0], prec_sym) for _ in range(L_max + 1)]
    poch2 = fmpz_series([1], prec_sym)
    for n in range(prec_sym):
        if n > 0:
            poch2 = poch2 * Zs({0: 1, 2 * n: -1}, prec_sym)
        if n + 1 >= prec_sym:
            break
        base = shift_z(poch2, n + 1, prec_sym)
        for l in range(L_max + 1):
            if n + 1 + l >= prec_sym:
                break
            rho_l[l] = rho_l[l] + shift_z(base * qbinom_z(n + l, l, prec_sym, base=2), l, prec_sym)
    # Check symbolic equality Phi_l == rho_l AND Lemma P228 recurrence (1 - Q^{2l}) rho_l = rho_{l-1} - Q^l!
    for l in range(L_max + 1):
        assert eq_z(Phi_l[l], rho_l[l], prec_sym), f"Theorem 216 symbolic Phi_l != rho_l at a^{l}"
        if l >= 1:
            assert eq_z(Zs({0: 1, 2 * l: -1}, prec_sym) * rho_l[l], rho_l[l - 1] - Zs({l: 1}, prec_sym), prec_sym), \
                f"Lemma P228 symbolic failed at a^{l}"
    # Check 3rd (sum-of-tails) form symbolically in a^l!
    # -sigma*/(2 (a; Q^2)_inf) - sum_{i>=0} a Q^{2i+1} / ((1 - a Q^{2i+1}) (a; Q^2)_{i+1})
    # Note 1/(a; Q^2)_inf = sum_{l>=0} a^l / (Q^2; Q^2)_l
    # And 1/(a; Q^2)_{i+1} = sum_{m>=0} [i+m; m]_{Q^2} a^m; a Q^{2i+1}/(1 - a Q^{2i+1}) = sum_{r>=1} Q^{r(2i+1)} a^r
    half_msig = fmpz_series([int(sig_star[k]) // (-2) for k in range(prec_sym)], prec_sym)
    tail3_l = [half_msig / qpoch_z(2, 2, l, prec_sym) for l in range(L_max + 1)]
    for i in range(prec_sym // 2 + 1):
        e_i = 2 * i + 1
        if e_i >= prec_sym:
            break
        for l in range(1, L_max + 1):
            # coeff of a^l in a Q^{e_i}/(1 - a Q^{e_i}) * 1/(a; Q^2)_{i+1} is sum_{r=1}^l Q^{r e_i} [i + l - r; l - r]_{Q^2}
            sub = fmpz_series([0], prec_sym)
            for r in range(1, l + 1):
                if r * e_i >= prec_sym:
                    break
                sub = sub + shift_z(qbinom_z(i + l - r, l - r, prec_sym, base=2), r * e_i, prec_sym)
            tail3_l[l] = tail3_l[l] - sub
    for l in range(L_max + 1):
        assert eq_z(rho_l[l], tail3_l[l], prec_sym), f"Theorem 216 3rd form symbolic failed at a^{l}"

    # Also check specializations a = 0, -1, -Q, 2, -5/2, Q^3 - 2 below Q^200 (all 3 forms + Lemma P228)!
    prec_sp = 200
    Qinf_sp = euler_pentagonal(prec_sp)
    sig_sp = sigma_star_z(prec_sp)
    half_msig_sp = fmpq_series([flint.fmpq(int(sig_sp[k]), -2) for k in range(prec_sp)], prec_sp)
    for name_a, a_ser in [
        ("0", Qs({0: 0}, prec_sp)),
        ("-1", Qs({0: -1}, prec_sp)),
        ("-Q", Qs({1: -1}, prec_sp)),
        ("2", Qs({0: 2}, prec_sp)),
        ("-5/2", Qs({0: Fraction(-5, 2)}, prec_sp)),
        ("Q^3-2", Qs({0: -2, 3: 1}, prec_sp)),
    ]:
        # Compute R(a) directly
        def eval_R_a(av, pr):
            acc = fmpq_series([0], pr)
            num_p = fmpq_series([1], pr)
            den_p = fmpq_series([1], pr)
            for n in range(pr):
                if n > 0:
                    num_p = num_p * Qs({0: 1, 2 * n: -1}, pr)
                den_p = den_p * (fmpq_series([1], pr) - shift_q(av, 2 * n + 1, pr))
                if n + 1 >= pr:
                    break
                acc = acc + shift_q(num_p, n + 1, pr) / den_p
            return acc
        Ra = eval_R_a(a_ser, prec_sp)
        RaQ2 = eval_R_a(shift_q(a_ser, 2, prec_sp), prec_sp)
        # Lemma P228
        lhs_228 = (fmpq_series([1], prec_sp) - a_ser) * Ra
        rhs_228 = RaQ2 - shift_q(a_ser, 1, prec_sp) / (fmpq_series([1], prec_sp) - shift_q(a_ser, 1, prec_sp))
        assert eq_q(lhs_228, rhs_228, prec_sp), f"Lemma P228 failed at a={name_a}"
        # 3rd form (sum of tails)
        aQ2_inf = fmpq_series([1], prec_sp)
        for i in range(prec_sp // 2 + 1):
            aQ2_inf = aQ2_inf * (fmpq_series([1], prec_sp) - shift_q(a_ser, 2 * i, prec_sp))
        t3 = half_msig_sp / aQ2_inf
        aQ2_p = fmpq_series([1], prec_sp)
        for i in range(prec_sp // 2 + 1):
            aQ2_p = aQ2_p * (fmpq_series([1], prec_sp) - shift_q(a_ser, 2 * i, prec_sp))
            if 2 * i + 1 >= prec_sp:
                break
            t3 = t3 - shift_q(a_ser, 2 * i + 1, prec_sp) / ((fmpq_series([1], prec_sp) - shift_q(a_ser, 2 * i + 1, prec_sp)) * aQ2_p)
        assert eq_q(Ra, t3, prec_sp), f"Theorem 216 3rd form failed at a={name_a}"
    print(f"  Lemma P228 & Theorem 216 (SYMBOLIC in Q[a][[Q]] to a^{L_max}, Q^{prec_sym} + 6 specializations to Q^{prec_sp}): PASSED!")

    # 5C: Lemma P229, Lemma P230 (-14 <= j <= 14), Corollary 69 (Q^300), and Observation M83 (Q^400)!
    prec_69 = 300
    # W1(q) = sum_{n>=0} (q)_n (-1)^n q^{n(n+1)/2} / (-q)_n
    W1 = fmpz_series([0], prec_69)
    pn, pd = fmpz_series([1], prec_69), fmpz_series([1], prec_69)
    n = 0
    while n * (n + 1) // 2 < prec_69:
        if n > 0:
            pn = pn * Zs({0: 1, n: -1}, prec_69)
            pd = pd * Zs({0: 1, n: 1}, prec_69)
        W1 = W1 + ((-1) ** n) * shift_z(pn / pd, n * (n + 1) // 2, prec_69)
        n += 1
    # W2(Q) = sum_{n>=1} (-1; Q^2)_n (-Q)^n / (Q; Q^2)_n
    W2 = fmpz_series([0], prec_69)
    pn, pd = fmpz_series([1], prec_69), fmpz_series([1], prec_69)
    for n in range(1, prec_69):
        pn = pn * Zs({0: 1, 2 * (n - 1): 1}, prec_69) if n > 1 else fmpz_series([2], prec_69)
        pd = pd * Zs({0: 1, 2 * n - 1: -1}, prec_69)
        W2 = W2 + ((-1) ** n) * shift_z(pn / pd, n, prec_69)
    # R(-1) and R(-Q) = L(Q)
    R_m1 = fmpz_series([0], prec_69)
    L_Q = fmpz_series([0], prec_69)
    p2, pm1, pmQ = fmpz_series([1], prec_69), fmpz_series([1], prec_69), fmpz_series([1], prec_69)
    for n in range(prec_69):
        if n > 0:
            p2 = p2 * Zs({0: 1, 2 * n: -1}, prec_69)
        pm1 = pm1 * Zs({0: 1, 2 * n + 1: 1}, prec_69)
        pmQ = pmQ * Zs({0: 1, 2 * n + 2: 1}, prec_69)
        if n + 1 >= prec_69:
            break
        R_m1 = R_m1 + shift_z(p2 / pm1, n + 1, prec_69)
        L_Q = L_Q + shift_z(p2 / pmQ, n + 1, prec_69)
    assert eq_z(W2, (-2) * R_m1, prec_69), "Lemma P229 W2 = -2 R(-1) failed!"

    # LL(q) = sum_{n>=1} (q)_{n-1} (-1)^n q^{n(n+1)/2} / (-q)_n
    LL = fmpz_series([0], prec_69)
    pn, pd = fmpz_series([1], prec_69), fmpz_series([1], prec_69)
    n = 1
    while n * (n + 1) // 2 < prec_69:
        if n > 1:
            pn = pn * Zs({0: 1, n - 1: -1}, prec_69)
        pd = pd * Zs({0: 1, n: 1}, prec_69)
        LL = LL + ((-1) ** n) * shift_z(pn / pd, n * (n + 1) // 2, prec_69)
        n += 1
    assert eq_z(LL, subst_neg_z(L_Q, prec_69), prec_69), "LL(q) = L(-q) failed!"

    # Lovejoy (2.11) and W1 = N^+, W2 = N^- for 2r1^2 - r2^2 below Q^300
    d_LL, d_W1, d_W2 = defaultdict(int), defaultdict(int), defaultdict(int)
    lim_n = int(math.isqrt(prec_69)) + 5
    for n in range(1, lim_n + 1):
        for j in range(-n + 1, n + 1):
            e = 2 * n * n - j * j
            if 0 <= e < prec_69:
                d_LL[e] += -1 if ((n + j + 1) & 1) else 1
    for n in range(-lim_n, lim_n + 1):
        a4n1 = abs(4 * n + 1)
        # W1: |4n+1| > 4|nu|
        for nu in range(-(a4n1 // 4) - 1, a4n1 // 4 + 2):
            if a4n1 > 4 * abs(nu):
                e = 2 * n * n + n - nu * nu
                if 0 <= e < prec_69:
                    d_W1[e] += -1 if ((n + nu) & 1) else 1
        # W2: |4n+1| < 2|nu|, nu^2 - 2n^2 - n < prec_69
        nu_hi = int(math.isqrt(prec_69 + 2 * n * n + abs(n))) + 3
        for nu in range(-nu_hi, nu_hi + 1):
            if a4n1 < 2 * abs(nu):
                e = nu * nu - 2 * n * n - n
                if 0 <= e < prec_69:
                    d_W2[e] += -1 if ((n + nu) & 1) else 1
    assert eq_z(LL, Zs(d_LL, prec_69), prec_69), "Lovejoy (2.11) failed!"
    assert eq_z(W1, Zs(d_W1, prec_69), prec_69), "W1 = N^+ failed!"
    assert eq_z(W2, Zs(d_W2, prec_69), prec_69), "W2 = N^- failed!"

    # Two sums of tails of v206 §0 item 5 below Q^300
    sig_69 = sigma_star_z(prec_69)
    half_msig_69 = fmpz_series([int(sig_69[k]) // (-2) for k in range(prec_69)], prec_69)
    mQ_Q2_inf = qpoch_inf_z(1, 2, prec_69, sign=+1)
    mQ2_Q2_inf = qpoch_inf_z(2, 2, prec_69, sign=+1)
    tail_L = fmpz_series([0], prec_69)
    tail_W2 = fmpz_series([0], prec_69)
    for i in range(prec_69 // 2 + 1):
        if 2 * i + 2 < prec_69:
            tail_L = tail_L + shift_z(qpoch_inf_z(2 * i + 3, 2, prec_69, sign=+1) / Zs({0: 1, 2 * i + 2: 1}, prec_69), 2 * i + 2, prec_69)
        if 2 * i + 1 < prec_69:
            tail_W2 = tail_W2 + shift_z(qpoch_inf_z(2 * i + 2, 2, prec_69, sign=+1) / Zs({0: 1, 2 * i + 1: 1}, prec_69), 2 * i + 1, prec_69)
    assert eq_z(L_Q * mQ_Q2_inf, half_msig_69 + tail_L, prec_69), "Sum of tails for L(Q) failed!"
    assert eq_z(W2 * mQ2_Q2_inf, (-1) * half_msig_69 - tail_W2, prec_69), "Sum of tails for W2(Q) failed!"

    # Lemma P230 for -14 <= j <= 14 below Q^180 (using guarded precision prec_lat = 200!)
    prec_lat = 200
    prec_chk = 180
    Qinf_l = euler_pentagonal(prec_lat)
    mQinf_l = qpoch_inf_z(1, 1, prec_lat, sign=+1)
    # tau_N = (Q^{N+1})_inf / (-Q^{N+1})_inf; w_0 = tau_0, w_N = 2 tau_N / (1 + Q^N)
    tau_tab = [Qinf_l / mQinf_l]
    w_tab = [tau_tab[0]]
    p_num = fmpz_series([1], prec_lat)
    p_den = fmpz_series([1], prec_lat)
    for N in range(1, prec_lat + 20):
        p_num = p_num * Zs({0: 1, N: -1}, prec_lat)
        p_den = p_den * Zs({0: 1, N: 1}, prec_lat)
        tN = (Qinf_l / p_num) / (mQinf_l / p_den)
        tau_tab.append(tN)
        w_tab.append(2 * tN / Zs({0: 1, N: 1}, prec_lat))
    Om_tab = {M: Omega_v195_z(M, prec_lat) for M in range(-16, prec_lat + 20)}
    A_lat, B_lat = {}, {}
    for j in range(-14, 16):
        accA, accB = fmpz_series([0], prec_lat), fmpz_series([0], prec_lat)
        for N in range(prec_lat + 16):
            if N + j >= prec_lat:
                break
            om = Om_tab[N + j]
            accA = accA + w_tab[N] * om
            accB = accB + tau_tab[N] * om
        A_lat[j], B_lat[j] = accA, accB
    for j in range(-14, 15):
        assert eq_z(B_lat[j] + B_lat[j + 1], A_lat[j], prec_chk), f"Lemma P230(I) failed at j={j}"
        if j + 1 >= 0:
            assert eq_z(A_lat[j + 1], shift_z(fmpz_series([2], prec_lat) + B_lat[j] - B_lat[j + 1], j + 1, prec_lat), prec_chk), f"Lemma P230(II) failed at j={j}"
        else:
            assert eq_z(shift_z(A_lat[j + 1], -(j + 1), prec_lat), fmpz_series([2], prec_lat) + B_lat[j] - B_lat[j + 1], prec_chk - abs(j + 1)), f"Lemma P230(II) neg failed at j={j}"
    # Corollary 69: A_0 = -2 W2, B_0 = 2 L, B_1 = -2W2 - 2L, A_1 = Q(2 + 2W2 + 4L)
    assert eq_z(A_lat[0], (-2) * fmpz_series(W2, prec_lat), prec_chk)
    assert eq_z(B_lat[0], 2 * fmpz_series(L_Q, prec_lat), prec_chk)
    assert eq_z(B_lat[1], (-2) * fmpz_series(W2, prec_lat) - 2 * fmpz_series(L_Q, prec_lat), prec_chk)
    assert eq_z(A_lat[1], shift_z(fmpz_series([2], prec_lat) + 2 * fmpz_series(W2, prec_lat) + 4 * fmpz_series(L_Q, prec_lat), 1, prec_lat), prec_chk)
    print(f"  Lemma P229, Lemma P230 (-14<=j<=14, Q^{prec_chk}), Corollary 69 (W1, W2, LL, L, tails, Q^{prec_69}): PASSED!")

    # 5D: Observation M83 — symbolic q=1/Q for n<=10 + exact cone sums N3 = 1/2 N^-, M3 = 1/2 N^+ below Q^400!
    Q_s = sp.Symbol("Q")
    for n in range(1, 11):
        # M3 summand at q = 1/Q: (Q^{-2}; Q^{-2})_{n-1} (-1)^n Q^{-n^2-n} / (-Q^{-1}; Q^{-1})_{2n}
        num = ((-1) ** n) * (Q_s ** (-n * n - n)) * sp.prod(1 - Q_s ** (-2 * k) for k in range(1, n))
        den = sp.prod(1 + Q_s ** (-k) for k in range(1, 2 * n + 1))
        exp_N3 = -(Q_s ** n) * sp.prod(1 - Q_s ** (2 * k) for k in range(1, n)) / sp.prod(1 + Q_s ** k for k in range(1, 2 * n + 1))
        assert sp.simplify(num / den - exp_N3) == 0, f"M83 symbolic q->1/Q failed at n={n}"

    prec_m83 = 400
    N3 = fmpz_series([0], prec_m83)
    M3 = fmpz_series([0], prec_m83)
    p2, pm = fmpz_series([1], prec_m83), fmpz_series([1], prec_m83)
    for n in range(1, prec_m83):
        if n > 1:
            p2 = p2 * Zs({0: 1, 2 * (n - 1): -1}, prec_m83)
        pm = pm * Zs({0: 1, 2 * n - 1: 1}, prec_m83) * Zs({0: 1, 2 * n: 1}, prec_m83)
        N3 = N3 + shift_z(p2 / pm, n, prec_m83)
        if n * n + n < prec_m83:
            M3 = M3 + ((-1) ** n) * shift_z(p2 / pm, n * n + n, prec_m83)
    # Cone sums for 3n^2 - j^2 (using integer 4*N3 = 2*N^- and 4*M3 = 2*N^+)
    d_4N3, d_4M3 = defaultdict(int), defaultdict(int)
    lim_m = int(math.isqrt(prec_m83)) + 5
    for n in range(-lim_m, lim_m + 1):
        for j in range(-lim_m, lim_m + 1):
            sgn = -1 if ((n + j + 1) & 1) else 1
            if abs(j) > 3 * abs(n):
                e = j * j - 3 * n * n
                if 0 <= e < prec_m83:
                    d_4N3[e] += 2 * sgn
            elif abs(j) == 3 * abs(n) and n != 0:
                e = j * j - 3 * n * n
                if 0 <= e < prec_m83:
                    d_4N3[e] += sgn
            if abs(j) < abs(n):
                e = 3 * n * n - j * j
                if 0 <= e < prec_m83:
                    d_4M3[e] += 2 * sgn
            elif abs(j) == abs(n) and n != 0:
                e = 3 * n * n - j * j
                if 0 <= e < prec_m83:
                    d_4M3[e] += sgn
    assert eq_z(4 * N3, Zs(d_4N3, prec_m83), prec_m83), "Observation M83 N3 = 1/2 N^- failed!"
    assert eq_z(4 * M3, Zs(d_4M3, prec_m83), prec_m83), "Observation M83 M3 = 1/2 N^+ failed!"
    print(f"  Observation M83 (symbolic q->1/Q n<=10; N3 = 1/2 N^- & M3 = 1/2 N^+ below Q^{prec_m83}): PASSED!")
    return N3, M3


# ---------------------------------------------------------------------------
# SECTION 6: Addendum v207 (Lemmas P231-P233, Theorem 217, Corollary 70)
# ---------------------------------------------------------------------------
def build_U_W_polys(n_max):
    """Build exact integer polynomials U_n, W_n (0 <= n <= n_max) from their Gaussian-binomial definitions."""
    # Precompute poch_p[j] = (x)_j and qbin[N][M]
    poch_p = [qpoch_poly(j) for j in range(n_max + 2)]
    # Fast q-Pascal table up to 2*n_max + 1
    N_lim = 2 * n_max + 2
    qb = [[fmpz_poly([1])]]
    for N in range(1, N_lim + 1):
        prev = qb[-1]
        row = [fmpz_poly([1])]
        for M in range(1, N):
            row.append(shift_poly(prev[M], M) + prev[M - 1])
        row.append(fmpz_poly([1]))
        qb.append(row)

    U_tab = [fmpz_poly([0])]
    W_tab = [fmpz_poly([1])]
    for n in range(1, n_max + 1):
        u = fmpz_poly([0])
        for j in range(1, n + 1):
            sgn = -1 if ((n - j) & 1) else 1
            c2 = (n - j) * (n - j - 1) // 2
            term = qb[n + j - 1][2 * j - 1] * poch_p[j - 1]
            u = u + sgn * shift_poly(term, c2)
        U_tab.append(u)
        w = fmpz_poly([0])
        for j in range(0, n + 1):
            sgn = -1 if ((n - j) & 1) else 1
            c2 = (n - j) * (n - j - 1) // 2
            term = qb[n + j][2 * j] * poch_p[j]
            w = w + sgn * shift_poly(term, c2)
        W_tab.append(w)
    return U_tab, W_tab, qb, poch_p


def section_6_v207(N3_400, M3_400):
    banner("SECTION 6: v207 — Bailey pair of F_0 & proof of M83 (P231-P233, Thm 217, Cor 70)")
    # 6A: Lemma P231 (A)-(D) as EXACT integer polynomials for n <= 45 (U_{46}!)
    N_p = 46
    U_tab, W_tab, qb, poch_p = build_U_W_polys(N_p)
    for n in range(1, N_p):
        # (A): W_n + x^n U_n + x^{2n-2} U_{n-1} == 0
        assert W_tab[n] + shift_poly(U_tab[n], n) + shift_poly(U_tab[n - 1], 2 * n - 2) == 0, f"P231(A) failed at n={n}"
        # (B): x^n W_n + x^{2n} U_n + U_{n+1} == 2 (-1)^n x^{n(n+1)/2}
        rhsB = (2 * (-1 if (n & 1) else 1)) * shift_poly(fmpz_poly([1]), n * (n + 1) // 2)
        assert shift_poly(W_tab[n], n) + shift_poly(U_tab[n], 2 * n) + U_tab[n + 1] == rhsB, f"P231(B) failed at n={n}"
        # (C): U_{n+1} - x^{3n-2} U_{n-1} == 2 (-1)^n x^{n(n+1)/2}
        assert U_tab[n + 1] - shift_poly(U_tab[n - 1], 3 * n - 2) == rhsB, f"P231(C) failed at n={n}"
    # Also n = 0 for (B): W_0 + U_1 = 1 + 1 = 2
    assert W_tab[0] + U_tab[1] == fmpz_poly([2])
    # (D) closed forms for 0 <= n <= N_p
    for m in range(N_p + 1):
        if m % 2 == 0:
            k = m // 2
            d = defaultdict(int)
            for j in range(k):
                d[3 * k * k - 2 * k - j * j - j] -= 2
            exp_U = fmpz_poly([d.get(i, 0) for i in range(max(d.keys()) + 1)]) if d else fmpz_poly([0])
        else:
            k = m // 2
            d = defaultdict(int)
            for j in range(-k, k + 1):
                d[3 * k * k + k - j * j] += 1
            exp_U = fmpz_poly([d.get(i, 0) for i in range(max(d.keys()) + 1)])
        assert U_tab[m] == exp_U, f"P231(D) failed at m={m}"
    print(f"  Lemma P231 ((A)-(C) exact polynomials n <= {N_p - 1}, (D) n <= {N_p}): PASSED!")

    # 6B: Lemma P232 — V_n = W_n - x^{2n-1} W_{n-1} == alpha_n (n <= 45) & DIRECT Bailey pair check (n <= 32, x^350)
    alpha_F0 = [fmpz_poly([1])]
    for n in range(1, N_p):
        V_n = W_tab[n] - shift_poly(W_tab[n - 1], 2 * n - 1)
        one_m_xn = fmpz_poly([1] + [0] * (n - 1) + [-1])
        a_n = (2 * (-1 if (n & 1) else 1)) * shift_poly(fmpz_poly([1]), n * (n + 1) // 2) - one_m_xn * shift_poly(U_tab[n - 1], 2 * n - 2)
        assert V_n == a_n, f"P232 V_n != alpha_n at n={n}"
        # Also verify explicit §0 closed forms for alpha_{2k}, alpha_{2k+1}
        if n % 2 == 0:
            k = n // 2
            d = defaultdict(int)
            for j in range(-k, k + 1):
                d[3 * k * k + k - j * j] += 1
            for j in range(-(k - 1), k):
                d[3 * k * k - k - j * j] -= 1
        else:
            k = n // 2
            d = defaultdict(int)
            for j in range(-k - 1, k + 1):
                d[3 * k * k + 4 * k + 1 - j * j - j] -= 1
            for j in range(-k, k):
                d[3 * k * k + 2 * k - j * j - j] += 1
        exp_a = fmpz_poly([d.get(i, 0) for i in range(max(d.keys()) + 1)])
        assert a_n == exp_a, f"P232 closed form failed at n={n}"
        alpha_F0.append(a_n)

    # Direct Bailey pair check: sum_{r=0}^n alpha_r / ((x)_{n-r} (x)_{n+r}) == (x)_n / (x)_{2n} for n <= 32 below x^350!
    prec_bp = 350
    inv_poch = [fmpz_series([1], prec_bp) / qpoch_z(1, 1, m, prec_bp) for m in range(70)]
    alpha_ser = [fmpz_series([int(c) for c in a][:prec_bp], prec_bp) for a in alpha_F0[:35]]
    for n in range(33):
        lhs = fmpz_series([0], prec_bp)
        for r in range(n + 1):
            lhs = lhs + alpha_ser[r] * inv_poch[n - r] * inv_poch[n + r]
        rhs = qpoch_z(1, 1, n, prec_bp) * inv_poch[2 * n]
        assert eq_z(lhs, rhs, prec_bp), f"Lemma P232 direct Bailey pair failed at n={n}"
    print(f"  Lemma P232 (V_n = alpha_n = closed form n <= {N_p - 1}; direct Bailey pair n <= 32, x^{prec_bp}): PASSED!")

    # 6C: Lemma P233 (i), (ii) below Q^400, (iii) on F_0 pair AND adversarial synthetic pair below Q^300!
    prec_233 = 400
    Lam = fmpz_series([0], prec_233)
    for m in range(1, prec_233):
        Lam = Lam + ((-1) ** (m + 1)) * (Zs({m: 1}, prec_233) / Zs({0: 1, m: -1}, prec_233))
    # (i): sum_{n>=1} (Q; Q^2)_n Q^n / ((Q^2; Q^2)_n (1 - Q^{2n})) == Lam
    lhs_i = fmpz_series([0], prec_233)
    p_odd, p_ev = fmpz_series([1], prec_233), fmpz_series([1], prec_233)
    for n in range(1, prec_233):
        p_odd = p_odd * Zs({0: 1, 2 * n - 1: -1}, prec_233)
        p_ev = p_ev * Zs({0: 1, 2 * n: -1}, prec_233)
        lhs_i = lhs_i + shift_z(p_odd / (p_ev * Zs({0: 1, 2 * n: -1}, prec_233)), n, prec_233)
    assert eq_z(lhs_i, Lam, prec_233), "Lemma P233 (i) failed!"
    # (ii): Lam + 2 sum_{n>=1} (-1)^n Q^{n^2+2n}/(1 - Q^{2n}) == sum_{m>=1} (-1)^{m+1} Q^{m^2}
    lhs_ii = Lam
    n = 1
    while n * n + 2 * n < prec_233:
        lhs_ii = lhs_ii + (2 * ((-1) ** n)) * shift_z(fmpz_series([1], prec_233) / Zs({0: 1, 2 * n: -1}, prec_233), n * n + 2 * n, prec_233)
        n += 1
    rhs_ii = Zs({m * m: (-1 if ((m + 1) & 1) else 1) for m in range(1, int(math.isqrt(prec_233)) + 2)}, prec_233)
    assert eq_z(lhs_ii, rhs_ii, prec_233), "Lemma P233 (ii) failed!"

    # (iii) on F_0 pair AND adversarial synthetic pair alpha_r = (-1)^r (r+1) Q^{r^2 + 3r} (alpha_0 = 1) below Q^260!
    prec_syn = 260
    Lam_s = fmpz_series(Lam, prec_syn)
    # F_0 pair: alpha_n(Q^2)
    rhs_f0 = Lam_s
    for n in range(1, 35):
        a_Q2 = subst_pow_z(fmpz_series([int(c) for c in alpha_F0[n]][:prec_syn // 2 + 2], prec_syn // 2 + 2), 2, prec_syn)
        rhs_f0 = rhs_f0 + shift_z(a_Q2 / Zs({0: 1, 2 * n: -1}, prec_syn), n, prec_syn)
    assert eq_z(fmpz_series(N3_400, prec_syn), rhs_f0, prec_syn), "Lemma P233 (iii) on F_0 failed!"
    # Synthetic pair in base p = Q^2
    alpha_syn = [fmpz_series([1], prec_syn)]
    for r in range(1, 25):
        e_r = r * r + 3 * r
        alpha_syn.append(Zs({e_r: ((-1) ** r) * (r + 1)}, prec_syn) if e_r < prec_syn else fmpz_series([0], prec_syn))
    inv_p2 = [fmpz_series([1], prec_syn) / qpoch_z(2, 2, m, prec_syn) for m in range(prec_syn // 2 + 5)]
    lhs_syn = fmpz_series([0], prec_syn)
    p_odd = fmpz_series([1], prec_syn)
    p_ev_prev = fmpz_series([1], prec_syn)
    for n in range(1, prec_syn):
        p_odd = p_odd * Zs({0: 1, 2 * n - 1: -1}, prec_syn)
        if n > 1:
            p_ev_prev = p_ev_prev * Zs({0: 1, 2 * (n - 1): -1}, prec_syn)
        # Compute beta_n = sum_{r=0}^min(n,24) alpha_syn[r] / ((p)_{n-r} (p)_{n+r})
        if n > prec_syn // 2 + 1:
            # Need inv_p2 up to 2n; only terms with n < prec_syn matter, build on the fly
            beta_n = fmpz_series([0], prec_syn)
            for r in range(min(n + 1, 25)):
                if r * r + 3 * r + n >= prec_syn:
                    break
                beta_n = beta_n + alpha_syn[r] / (qpoch_z(2, 2, n - r, prec_syn) * qpoch_z(2, 2, n + r, prec_syn))
        else:
            beta_n = fmpz_series([0], prec_syn)
            for r in range(min(n + 1, 25)):
                if r * r + 3 * r + n >= prec_syn:
                    break
                beta_n = beta_n + alpha_syn[r] / (qpoch_z(2, 2, n - r, prec_syn) * qpoch_z(2, 2, n + r, prec_syn))
        lhs_syn = lhs_syn + shift_z(p_odd * p_ev_prev * beta_n, n, prec_syn)
    rhs_syn = Lam_s
    for r in range(1, 25):
        if r * r + 3 * r + r < prec_syn:
            rhs_syn = rhs_syn + shift_z(alpha_syn[r] / Zs({0: 1, 2 * r: -1}, prec_syn), r, prec_syn)
    assert eq_z(lhs_syn, rhs_syn, prec_syn), "Lemma P233 (iii) on adversarial synthetic pair failed!"
    print(f"  Lemma P233 ((i),(ii) to Q^{prec_233}; (iii) on F_0 & adversarial synthetic pair to Q^{prec_syn}): PASSED!")

    # 6D: Theorem 217 & Corollary 70 — BOTH forms of N3 to Q^500 + explicit bijection check for 1 <= a <= 200!
    prec_217 = 500
    N3_500 = fmpz_series([0], prec_217)
    p2, pm = fmpz_series([1], prec_217), fmpz_series([1], prec_217)
    for n in range(1, prec_217):
        if n > 1:
            p2 = p2 * Zs({0: 1, 2 * (n - 1): -1}, prec_217)
        pm = pm * Zs({0: 1, 2 * n - 1: 1}, prec_217) * Zs({0: 1, 2 * n: 1}, prec_217)
        N3_500 = N3_500 + shift_z(p2 / pm, n, prec_217)
    # Form 1: sum_{m>=1} (-1)^{m+1} Q^{m^2} - sum_{a>=1} sum_{|b|<=a-2, b=a(2)} (-1)^a Q^{(3a^2-b^2)/2}
    d_f1 = defaultdict(int)
    for m in range(1, int(math.isqrt(prec_217)) + 2):
        if m * m < prec_217:
            d_f1[m * m] += -1 if ((m + 1) & 1) else 1
    for a in range(1, int(math.isqrt(prec_217)) + 5):
        for b in range(-(a - 2), a - 1, 2):
            e = (3 * a * a - b * b) // 2
            if e < prec_217:
                d_f1[e] -= -1 if (a & 1) else 1
    assert eq_z(N3_500, Zs(d_f1, prec_217), prec_217), "Theorem 217 Form 1 failed below Q^500!"
    # Direct bijection check: (a, b) -> (c, n) = ((3a+b)/2, (a+b)/2) for 1 <= a <= 200
    seen_cn = set()
    for a in range(1, 201):
        for b in range(-(a - 2), 1, 2):
            c = (3 * a + b) // 2
            n = (a + b) // 2
            assert n >= 1 and c >= 3 * n
            assert (b == 0) == (c == 3 * n)
            assert c * c - 3 * n * n == (3 * a * a - b * b) // 2
            assert (a % 2) == ((c + n) % 2)
            assert (c - n, 3 * n - c) == (a, b)
            assert (c, n) not in seen_cn
            seen_cn.add((c, n))
    print(f"  Theorem 217 & Corollary 70 (both forms below Q^{prec_217}; bijection exact on {len(seen_cn)} pairs a<=200): PASSED!")
    return U_tab


# ---------------------------------------------------------------------------
# SECTION 7: Addendum v208 (Lemmas P234-P236, Theorem 218, Corollary 71, §4 T_3)
# ---------------------------------------------------------------------------
def chi5(m):
    r = m % 5
    if r == 0:
        return 0
    return 1 if (r == 1 or r == 4) else -1


def r_Qsqrt5(M):
    """r(M) = sum_{d | M} chi5(d)."""
    s = 0
    d = 1
    while d * d <= M:
        if M % d == 0:
            s += chi5(d)
            if d * d != M:
                s += chi5(M // d)
        d += 1
    return s


def section_7_v208(U_tab):
    banner("SECTION 7: v208 — Ideals of Q(sqrt 5) (P234-P236, Thm 218 & Cor 71 to x^1000, O_K |N|<=600)")
    # 7A: Lemma P234 (i), (ii) directly from Bailey pair definition for n <= 35 below x^400!
    prec_234 = 400
    n_lim = 35
    inv_poch = [fmpz_series([1], prec_234) / qpoch_z(1, 1, m, prec_234) for m in range(2 * n_lim + 5)]
    U_ser = [fmpz_series([int(c) for c in U_tab[n]][:prec_234], prec_234) for n in range(n_lim + 3)]

    # (i) F_1 pair (relative to 1): alpha_0 = 0, alpha_n = (1 - x^{2n}) U_n, beta_n = (x)_{n-1}/(x)_{2n-1}
    alpha_F1 = [fmpz_series([0], prec_234)] + [Zs({0: 1, 2 * n: -1}, prec_234) * U_ser[n] for n in range(1, n_lim + 1)]
    for n in range(1, n_lim + 1):
        lhs = fmpz_series([0], prec_234)
        for r in range(1, n + 1):
            lhs = lhs + alpha_F1[r] * inv_poch[n - r] * inv_poch[n + r]
        rhs = qpoch_z(1, 1, n - 1, prec_234) * inv_poch[2 * n - 1]
        assert eq_z(lhs, rhs, prec_234), f"Lemma P234(i) failed at n={n}"

    # (ii) F_2 pair (relative to x): alpha_n = (U_{n+1} - x^{2n} U_n)/(1 - x), beta_n = (x)_n/(x)_{2n+1}
    # Verify (U_{n+1} - x^{2n} U_n)(1) == (-1)^n (2n + 1) != 0 (confirming genuine power series, not polynomials!)
    one_m_x_inv = fmpz_series([1], prec_234) / Zs({0: 1, 1: -1}, prec_234)
    alpha_F2 = []
    for n in range(n_lim + 1):
        poly_diff = U_tab[n + 1] - shift_poly(U_tab[n], 2 * n)
        val_at_1 = sum(int(c) for c in poly_diff)
        assert val_at_1 == ((-1) ** n) * (2 * n + 1), f"P234(ii) value at x=1 mismatch at n={n}: {val_at_1}"
        alpha_F2.append((U_ser[n + 1] - shift_z(U_ser[n], 2 * n, prec_234)) * one_m_x_inv)
    for n in range(n_lim + 1):
        lhs = fmpz_series([0], prec_234)
        for r in range(n + 1):
            # (x^2)_{n+r} = (x)_{n+r+1} / (1 - x) => 1/(x^2)_{n+r} = (1 - x) / (x)_{n+r+1}
            lhs = lhs + alpha_F2[r] * inv_poch[n - r] * Zs({0: 1, 1: -1}, prec_234) * inv_poch[n + r + 1]
        rhs = qpoch_z(1, 1, n, prec_234) * inv_poch[2 * n + 1]
        assert eq_z(lhs, rhs, prec_234), f"Lemma P234(ii) failed at n={n}"
    print(f"  Lemma P234 ((i),(ii) direct Bailey pair n <= {n_lim} below x^{prec_234} + non-polynomial check at x=1): PASSED!")

    # 7B: Lemma P235 (i), (ii) on adversarial NON-POLYNOMIAL power-series Bailey pairs below x^350!
    prec_235 = 350
    inv_p35 = [fmpz_series([1], prec_235) / qpoch_z(1, 1, m, prec_235) for m in range(70)]
    D_35 = fmpz_series([0], prec_235)
    for i in range(1, prec_235):
        D_35 = D_35 + Zs({i: 1}, prec_235) / Zs({0: 1, i: -1}, prec_235)
    # Adversarial pair: alpha_r = (r+2) / (1 - (-1)^r x^{r+1}) (genuine infinite power series, NOT polynomials!)
    a_adv = [fmpz_series([2], prec_235) / Zs({0: 1, 1: -1}, prec_235)]
    for r in range(1, 30):
        a_adv.append(fmpz_series([r + 2], prec_235) / Zs({0: 1, r + 1: -((-1) ** r)}, prec_235))
    # Part (i): relative to x
    lhs_235i = fmpz_series([0], prec_235)
    rhs_235i = fmpz_series([0], prec_235)
    for n in range(30):
        e = n * (n + 1) // 2
        if e >= prec_235:
            break
        beta_n = fmpz_series([0], prec_235)
        for r in range(n + 1):
            beta_n = beta_n + a_adv[r] * inv_p35[n - r] * Zs({0: 1, 1: -1}, prec_235) * inv_p35[n + r + 1]
        lhs_235i = lhs_235i + ((-1) ** n) * shift_z(qpoch_z(1, 1, n, prec_235) * beta_n, e, prec_235)
        rhs_235i = rhs_235i + ((-1) ** n) * shift_z(Zs({0: 1, 1: -1}, prec_235) * a_adv[n], e, prec_235)
    assert eq_z(lhs_235i, rhs_235i, prec_235), "Lemma P235(i) adversarial power-series pair failed!"
    # Part (ii): relative to 1
    lhs_235ii = fmpz_series([0], prec_235)
    rhs_235ii = (-1) * a_adv[0] * D_35
    for n in range(1, 30):
        e = n * (n + 1) // 2
        if e >= prec_235:
            break
        beta_n = fmpz_series([0], prec_235)
        for r in range(n + 1):
            beta_n = beta_n + a_adv[r] * inv_p35[n - r] * inv_p35[n + r]
        lhs_235ii = lhs_235ii + ((-1) ** n) * shift_z(qpoch_z(1, 1, n - 1, prec_235) * beta_n, e, prec_235)
        rhs_235ii = rhs_235ii + ((-1) ** n) * shift_z(a_adv[n] / Zs({0: 1, n: -1}, prec_235), e, prec_235)
    assert eq_z(lhs_235ii, rhs_235ii, prec_235), "Lemma P235(ii) adversarial power-series pair failed!"
    print(f"  Lemma P235 ((i),(ii) on adversarial non-polynomial power-series Bailey pairs below x^{prec_235}): PASSED!")

    # 7C: Theorem 218 & Corollary 71 below x^1000 (DOUBLING x^500!) + Lemma P236 on O_K for |N(gamma)| <= 600!
    prec_G = 1000
    G0, G1, G2 = fmpz_series([0], prec_G), fmpz_series([0], prec_G), fmpz_series([0], prec_G)
    p_nm1 = fmpz_series([1], prec_G)
    p_n = fmpz_series([1], prec_G)
    p_2n = fmpz_series([1], prec_G)
    n = 0
    while n * (n + 1) // 2 < prec_G:
        e = n * (n + 1) // 2
        sgn = -1 if (n & 1) else 1
        if n == 0:
            G2 = G2 + fmpz_series([1], prec_G) / Zs({0: 1, 1: -1}, prec_G)
        else:
            p_nm1 = p_n
            p_n = p_n * Zs({0: 1, n: -1}, prec_G)
            p_2nm1 = p_2n * Zs({0: 1, 2 * n - 1: -1}, prec_G)
            p_2n = p_2nm1 * Zs({0: 1, 2 * n: -1}, prec_G)
            p_2np1 = p_2n * Zs({0: 1, 2 * n + 1: -1}, prec_G)
            G0 = G0 + sgn * shift_z((p_nm1 * p_n) / p_2n, e, prec_G)
            G1 = G1 + sgn * shift_z((p_nm1 * p_nm1) / p_2nm1, e, prec_G)
            G2 = G2 + sgn * shift_z((p_n * p_n) / p_2np1, e, prec_G)
        n += 1

    # Theorem 218 double sums below x^1000
    dG0, dG1, dG2 = defaultdict(int), defaultdict(int), defaultdict(int)
    for n in range(1, int(math.isqrt(prec_G)) + 5):
        if n * n < prec_G:
            dG0[n * n] -= 1
    for n in range(1, int(math.isqrt(prec_G)) + 10):
        for b in range(-(n - 1), n, 2):
            e0 = (5 * (n + 1) ** 2 - b * b) // 4
            if e0 < prec_G:
                dG0[e0] -= 1
            e1a = (5 * n * n - 2 * n + 1 - b * b) // 4
            e1b = (5 * n * n + 2 * n + 1 - b * b) // 4
            if e1a < prec_G:
                dG1[e1a] -= 1
            if e1b < prec_G:
                dG1[e1b] -= 1
            e2a = (5 * n * n - 6 * n + 1 - b * b) // 4
            e2b = (5 * n * n + 6 * n + 1 - b * b) // 4
            if e2a < prec_G:
                dG2[e2a] += 1
            if e2b < prec_G:
                dG2[e2b] += 1
    assert eq_z(G0, Zs(dG0, prec_G), prec_G), "Theorem 218 G0 failed below x^1000!"
    assert eq_z(G1, Zs(dG1, prec_G), prec_G), "Theorem 218 G1 failed below x^1000!"
    assert eq_z(G2, Zs(dG2, prec_G), prec_G), "Theorem 218 G2 failed below x^1000!"

    # Corollary 71: r(m), r(5m-1), r(5m+1), Lambert series, 5-dissection below x^1000!
    r0 = Zs({m: -r_Qsqrt5(m) for m in range(1, prec_G)}, prec_G)
    r1 = Zs({m: -r_Qsqrt5(5 * m - 1) for m in range(1, prec_G)}, prec_G)
    r2 = Zs({m: r_Qsqrt5(5 * m + 1) for m in range(prec_G)}, prec_G)
    assert eq_z(G0, r0, prec_G), "Corollary 71 G0 = -sum r(m)x^m failed!"
    assert eq_z(G1, r1, prec_G), "Corollary 71 G1 = -sum r(5m-1)x^m failed!"
    assert eq_z(G2, r2, prec_G), "Corollary 71 G2 = sum r(5m+1)x^m failed!"
    # Lambert series check
    lam5 = fmpz_series([0], prec_G)
    for d in range(1, prec_G):
        c5 = chi5(d)
        if c5:
            lam5 = lam5 - c5 * (Zs({d: 1}, prec_G) / Zs({0: 1, d: -1}, prec_G))
    assert eq_z(G0, lam5, prec_G), "Corollary 71 Lambert series failed!"
    # 5-dissection: G0(x) = G0(x^5) + x^{-1} G1(x^5) - x G2(x^5)
    # Note x G0(x) = x G0(x^5) + G1(x^5) - x^2 G2(x^5)
    lhs_5 = shift_z(G0, 1, prec_G)
    rhs_5 = shift_z(subst_pow_z(G0, 5, prec_G), 1, prec_G) + subst_pow_z(G1, 5, prec_G) - shift_z(subst_pow_z(G2, 5, prec_G), 2, prec_G)
    assert eq_z(lhs_5, rhs_5, prec_G), "Corollary 71 5-dissection failed!"

    # Lemma P236 direct associate-class test in O_K for ALL 1 <= M <= 600!
    M_max = 600
    cnt_neg = defaultdict(int)
    cnt_pos = defaultdict(int)
    # Domain (i): N(gamma) = (b^2 - 5a^2)/4 = -M, a >= 1, -a <= b < a, b = a (2) -> 5a^2 - b^2 = 4M >= 4a^2 => a <= sqrt(M)
    for a in range(1, int(math.isqrt(M_max)) + 2):
        for b in range(-a, a, 2):
            M = (5 * a * a - b * b) // 4
            if 1 <= M <= M_max:
                cnt_neg[M] += 1
    # Domain (ii): N(gamma) = (c^2 - 5b^2)/4 = M, c >= 1, -c/5 <= b < c/5, c = b (2) -> c^2 - 5b^2 = 4M >= (4/5) c^2 => c <= sqrt(5M)
    for c in range(1, int(math.isqrt(5 * M_max)) + 3):
        b_lo = -(c // 5)  # ceil(-c/5) = -(c // 5)
        b_hi = (c - 1) // 5  # strict b < c/5 -> floor((c-1)/5)
        for b in range(b_lo, b_hi + 1):
            if (b - c) & 1:
                continue
            M = (c * c - 5 * b * b) // 4
            if 1 <= M <= M_max:
                cnt_pos[M] += 1
    for M in range(1, M_max + 1):
        rM = r_Qsqrt5(M)
        assert cnt_neg[M] == rM and cnt_pos[M] == rM, f"Lemma P236 count mismatch at M={M}: neg={cnt_neg[M]}, pos={cnt_pos[M]}, r={rM}"

    # §4: T_3 non-lacunarity below Q^1000!
    prec_T3 = 1000
    T3 = fmpz_series([0], prec_T3)
    p2, pm = fmpz_series([1], prec_T3), fmpz_series([1], prec_T3)
    for n in range(prec_T3):
        if n > 0:
            p2 = p2 * Zs({0: 1, 2 * n: -1}, prec_T3)
            pm = pm * Zs({0: 1, 2 * n: 1}, prec_T3) * Zs({0: 1, 2 * n + 1: 1}, prec_T3)
        else:
            pm = Zs({0: 1, 1: 1}, prec_T3)
        T3 = T3 + shift_z(p2 / (pm * Zs({0: 1, 2 * n + 1: -1}, prec_T3)), n, prec_T3)
    # Compare with RHS = sum_{n>=0} Q^n (U_{n+1}(Q^2) - Q^{4n} U_n(Q^2)) / (1 - Q^{2n+1}) below Q^400
    prec_t3_chk = 400
    T3_rhs = fmpz_series([0], prec_t3_chk)
    for n in range(len(U_tab) - 1):
        if n >= prec_t3_chk:
            break
        u_np1 = subst_pow_z(fmpz_series([int(c) for c in U_tab[n + 1]][:prec_t3_chk // 2 + 2], prec_t3_chk // 2 + 2), 2, prec_t3_chk)
        u_n = subst_pow_z(fmpz_series([int(c) for c in U_tab[n]][:prec_t3_chk // 2 + 2], prec_t3_chk // 2 + 2), 2, prec_t3_chk)
        num = u_np1 - shift_z(u_n, 4 * n, prec_t3_chk)
        T3_rhs = T3_rhs + shift_z(num / Zs({0: 1, 2 * n + 1: -1}, prec_t3_chk), n, prec_t3_chk)
    assert eq_z(fmpz_series(T3, prec_t3_chk), T3_rhs, prec_t3_chk), "v208 §4 T3 Bailey sum mismatch!"
    nz_400 = sum(1 for i in range(400) if int(T3[i]) != 0)
    nz_1000 = sum(1 for i in range(1000) if int(T3[i]) != 0)
    nz_G2_400 = sum(1 for i in range(400) if int(G2[i]) != 0)
    nz_G2_1000 = sum(1 for i in range(1000) if int(G2[i]) != 0)
    assert nz_400 == 350 and nz_G2_400 == 157
    print(f"  Theorem 218 & Corollary 71 (below x^{prec_G}), Lemma P236 (all |N| <= {M_max}), §4 T_3 (nonzero: {nz_400}/400 & {nz_1000}/1000 vs G2 {nz_G2_400}/400 & {nz_G2_1000}/1000): PASSED!")


def main():
    print("Round 19 Adversarial Stress Test — Gemini Neon (high), 10 Dec 2026")
    print("Target: addenda v191, v193, v194, v205, v206, v207, v208 (all 32 results; completes v189-v208)")
    section_1_v191()
    section_2_v193()
    section_3_v194()
    section_4_v205()
    N3_400, M3_400 = section_5_v206()
    U_tab = section_6_v207(N3_400, M3_400)
    section_7_v208(U_tab)
    print("\n" + "=" * 78)
    print(f"ALL ROUND 19 STRESS TEST CHECKS PASSED in {time.time() - T0:.1f} s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
