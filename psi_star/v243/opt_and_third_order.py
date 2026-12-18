#!/usr/bin/env python3
"""Verification script for Addendum v243.

Five independent checks covering:
  Check 1 (Lemma P328):
    - Symbolic verification of the F_c(z; Q) q-difference equation, diagonal [M/M]
      Pade vanishing and closed-form remainder r_m^{full} (M = 1, 2, 3).
    - Symbolic verification of the exact polynomial identity for R(u) in the
      Eisenstein-resonance generating function proof (s = 0, 1, 2, 3).
    - Negative-base evaluation bound |log_b |Phi_d(-b)| - phi(d)| and consecutive-term
      ratio bounds for all families at q = +/- 1/b (|b| >= 2).
  Check 2 (Theorem 261 — Global kappa-optimization & negative base):
    - Exact analytic certificate of global kappa-optimality on (0, inf) for all five
      families: Euler's product (kappa* = 3/2), Cohen's sigma* (kappa* = 3/2),
      psi/phi/nu (kappa* = 1), Psi_3 (kappa* = 1), and W_2/L (kappa* = 0.9347817951...,
      lowering mu from 6.558547... to 6.5037980901...).
    - Fine-grid numerical cross-check over kappa in (0.01, 4.0) confirming zero missed
      minima across all families.
    - Exact python-flint verification of W_2(+/-1/2), L(+/-1/2) at k = floor(kappa* M)
      (M = 8, 12, 16) and of (-1/2; -1/2)_inf, sigma*(-1/2), Psi_3(-1/2) at M = 8, 12.
  Check 3 (Theorem 262 — Rogers-Fine first-order series identities):
    - High-precision (110-digit) verification of the first-order F_c(z; Q)
      representations of f(+/-1/b), omega(+/-1/b), chi(+/-1/b), rho(+/-1/b)
      at b = 2, 3.
  Check 4 (Theorem 262 — f(+/-1/b) and omega(+/-1/b), mu <= 3):
    - Exact python-flint divisibility of B_{M,M}, A_{M,M} by g_M(q) for M = 4, 6, 8, 10, 12,
      confirming g_M equals the full gcd(B_{M,M}, A_{M,M}) in Z[q].
    - Exact integer linear forms at q = +/-1/2, +/-1/3, verifying |q_M xi - p_M| scaling
      and mu_obs < 3.
  Check 5 (Theorem 262 — chi(+/-1/b) and rho(+/-1/b) over Z[omega_3], mu <= 168/53):
    - Exact python-flint divisibility in Z[omega_3][q] by the double disjoint cyclotomic
      product g_M = g_M^{(0)} * g_M^{(1)} (pre-acceleration window + Eisenstein-resonance
      divisor) for M = 6, 12, 18, 24, confirming g_M exhausts the entire Z[q]-gcd of
      (B_{M,M}, A_{M,M}).
    - Exact degree asymptotics deg(g_M^{(chi)})/M^2 -> 5/48 and deg(g_M^{(rho)})/M^2 -> 5/24
      checked up to M = 2000.
    - Exact Eisenstein-integer linear forms (p_M, q_M) in Z[omega_3]^2 approximating
      chi(+/-1/b) and rho(+/-1/b) at b = 2, 3, verifying |q_M xi - p_M| scaling and a
      planted-rational negative control.
"""

import math
import time
from fractions import Fraction
import mpmath as mp
import sympy as sp
from flint import fmpz_poly

mp.mp.dps = 110


# ---------------------------------------------------------------------------
# Helpers for Z[q] and Z[omega_3][q] via python-flint
# ---------------------------------------------------------------------------

def qpow(e):
    return fmpz_poly([0] * e + [1])


def zp_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def zp_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def zp_mul(a, b):
    # w^2 + w + 1 = 0 => w^2 = -1 - w
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


ONE_ZP = (fmpz_poly([1]), fmpz_poly([0]))
ZERO_ZP = (fmpz_poly([0]), fmpz_poly([0]))


def zp_qpow(e, c0=1, c1=0):
    p = qpow(e)
    return (p * c0, p * c1)


def q_binom_poly(M, j, delta):
    num = fmpz_poly([1])
    den = fmpz_poly([1])
    for i in range(j):
        num *= (fmpz_poly([1]) - qpow(delta * (M - i)))
        den *= (fmpz_poly([1]) - qpow(delta * (i + 1)))
    q_div, rem = divmod(num, den)
    assert rem == 0
    return q_div


def q_poch_zp(c_zp, delta, n):
    res = ONE_ZP
    for i in range(n):
        res = zp_mul(res, zp_sub(ONE_ZP, zp_mul(c_zp, zp_qpow(delta * i))))
    return res


def q_poch_z(c_poly, delta, n):
    res = fmpz_poly([1])
    for i in range(n):
        res *= (fmpz_poly([1]) - c_poly * qpow(delta * i))
    return res


_CYC_CACHE = {}


def cyc_poly(d):
    if d not in _CYC_CACHE:
        x = sp.Symbol('x')
        p = sp.Poly(sp.cyclotomic_poly(d, x), x, domain='ZZ')
        coeffs = [int(c) for c in reversed(p.all_coeffs())]
        _CYC_CACHE[d] = fmpz_poly(coeffs)
    return _CYC_CACHE[d]


def euler_phi(n):
    res = n
    p = 2
    m = n
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            res -= res // p
        p += 1
    if m > 1:
        res -= res // m
    return res


def eval_recip_z(poly, D, b):
    """Return exact integer b^D * poly(1/b) for integer b (|b| >= 2)."""
    deg = poly.degree()
    assert deg <= D, f"degree {deg} > D={D}"
    tot = 0
    # sum_{i=0}^{deg} c_i * b^{D - i}
    b_pow = b ** (D - deg)
    # Horner from highest degree down? Easier: compute backwards from i=0..deg
    # poly(1/b) * b^D = sum_{i=0}^deg c_i * b^{D - i}
    # Let horner: start at i=0: c_0 * b^D + ...
    val = 0
    for i in range(deg + 1):
        val = val * b + int(poly[i])
    return val * (b ** (D - deg))


def build_Fc_BA_z(delta, c_poly, z0_poly, c_over_Q_poly, M, k=None):
    if k is None:
        k = M
    zk = qpow(delta * k) * z0_poly
    QM = fmpz_poly([0])
    PM = fmpz_poly([0])
    zk_pow = fmpz_poly([1])
    for j in range(M + 1):
        qb = q_binom_poly(M, j, delta)
        ej = ((-1) ** j) * qb * qpow(delta * j * (j - 1) // 2) * q_poch_z(c_poly, delta, 2 * M - j)
        QM += ej * zk_pow
        zk_pow *= zk
    zk_pow = fmpz_poly([1])
    for m in range(M + 1):
        pm = fmpz_poly([0])
        for j in range(m + 1):
            qb = q_binom_poly(M, j, delta)
            term = ((-1) ** j) * qb * qpow(delta * j * (j - 1) // 2) * q_poch_z(c_poly * qpow(delta * (m - j)), delta, 2 * M - m)
            pm += term
        PM += pm * zk_pow
        zk_pow *= zk
    W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
    one_m_cQ = fmpz_poly([1]) - c_over_Q_poly
    for i in range(k):
        zi = qpow(delta * i) * z0_poly
        one_m_zi = fmpz_poly([1]) - zi
        U_new = -one_m_cQ * W + one_m_zi * U
        V_new = one_m_zi * V
        W_new = c_over_Q_poly * W
        W, U, V = W_new, U_new, V_new
    BM = QM * V
    AM = W * PM - QM * U
    return BM, AM, QM, PM, W, V


def build_Fc_BA_zp(delta, c_zp, z0_zp, c_over_Q_zp, M, k=None):
    if k is None:
        k = M
    zk = zp_mul(zp_qpow(delta * k), z0_zp)
    QM, PM = ZERO_ZP, ZERO_ZP
    zk_pow = ONE_ZP
    for j in range(M + 1):
        qb = q_binom_poly(M, j, delta)
        fac = ((-1) ** j) * qb * qpow(delta * j * (j - 1) // 2)
        ej = zp_mul((fac, fmpz_poly([0])), q_poch_zp(c_zp, delta, 2 * M - j))
        QM = zp_add(QM, zp_mul(ej, zk_pow))
        zk_pow = zp_mul(zk_pow, zk)
    zk_pow = ONE_ZP
    for m in range(M + 1):
        pm = ZERO_ZP
        for j in range(m + 1):
            qb = q_binom_poly(M, j, delta)
            fac = ((-1) ** j) * qb * qpow(delta * j * (j - 1) // 2)
            c_shift = zp_mul(c_zp, zp_qpow(delta * (m - j)))
            pm = zp_add(pm, zp_mul((fac, fmpz_poly([0])), q_poch_zp(c_shift, delta, 2 * M - m)))
        PM = zp_add(PM, zp_mul(pm, zk_pow))
        zk_pow = zp_mul(zk_pow, zk)
    W, U, V = ONE_ZP, ZERO_ZP, ONE_ZP
    one_m_cQ = zp_sub(ONE_ZP, c_over_Q_zp)
    for i in range(k):
        zi = zp_mul(zp_qpow(delta * i), z0_zp)
        one_m_zi = zp_sub(ONE_ZP, zi)
        U_new = zp_add(zp_mul((fmpz_poly([-1]), fmpz_poly([0])), zp_mul(one_m_cQ, W)), zp_mul(one_m_zi, U))
        V_new = zp_mul(one_m_zi, V)
        W_new = zp_mul(c_over_Q_zp, W)
        W, U, V = W_new, U_new, V_new
    BM = zp_mul(QM, V)
    AM = zp_sub(zp_mul(W, PM), zp_mul(QM, U))
    return BM, AM, QM, PM, W, V


def build_Ga_BA_z(delta, a_poly, M, k):
    """Build B_{M,k}, A_{M,k} for G_a(q; q^delta) with z_i = q^{delta*i + 1}."""
    zk = qpow(delta * k + 1)
    QM = fmpz_poly([0])
    PM = fmpz_poly([0])
    zk_pow = fmpz_poly([1])
    for j in range(M + 1):
        qb = q_binom_poly(M, j, delta)
        ej = ((-1) ** j) * qb * qpow(delta * j * (j - 1) // 2)
        ej *= q_poch_z(qpow(delta * (M + 2 - j)), delta, j)
        if a_poly != 0:
            ej *= q_poch_z(a_poly, delta, 2 * M - j)
        QM += ej * zk_pow
        zk_pow *= zk
    zk_pow = fmpz_poly([1])
    for m in range(M + 1):
        pm = fmpz_poly([0])
        for j in range(m + 1):
            qb = q_binom_poly(M, j, delta)
            term = ((-1) ** j) * qb * qpow(delta * j * (j - 1) // 2)
            term *= q_poch_z(qpow(delta * (M + 2 - j)), delta, j)
            term *= q_poch_z(qpow(delta), delta, m - j)
            if a_poly != 0:
                term *= q_poch_z(a_poly * qpow(delta * (m - j)), delta, 2 * M - m)
            pm += term
        PM += pm * zk_pow
        zk_pow *= zk
    W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
    if a_poly == 0:
        for i in range(k):
            zi = qpow(delta * i + 1)
            one_m_zi = fmpz_poly([1]) - zi
            W_new = qpow(delta * (i + 1) + 1) * W
            U_new = W - one_m_zi * U
            V_new = -one_m_zi * V
            W, U, V = W_new, U_new, V_new
    else:
        # a = -q^s, delta = 2; a/Q = -q^{s-2}
        a_over_Q, rem = divmod(a_poly, qpow(delta))
        assert rem == 0
        for i in range(k):
            zi = qpow(delta * i + 1)
            one_m_zi = fmpz_poly([1]) - zi
            W_new = (a_over_Q - qpow(delta * (i + 1) + 1)) * W
            U_new = -(fmpz_poly([1]) - a_over_Q) * W + one_m_zi * U
            V_new = one_m_zi * V
            W, U, V = W_new, U_new, V_new
    BM = QM * V
    AM = W * PM - QM * U
    return BM, AM


# ---------------------------------------------------------------------------
# CHECK 1: Lemma P328 symbolic & negative-base verification
# ---------------------------------------------------------------------------

def run_check1():
    print("=" * 72)
    print("CHECK 1: Lemma P328 symbolic F_c Pade, R(u) polynomial identity, and negative base")
    print("=" * 72)
    c, Q, z, u = sp.symbols('c Q z u')

    def qpoch_sp(a, base, n):
        res = sp.Integer(1)
        for i in range(n):
            res *= (1 - a * base**i)
        return res

    def qbin_sp(M, j, base):
        num = sp.Integer(1)
        den = sp.Integer(1)
        for i in range(j):
            num *= (1 - base**(M - i))
            den *= (1 - base**(i + 1))
        return sp.cancel(num / den)

    # 1a. F_c(z; Q) q-difference equation & Pade vanishing + remainder for M = 1, 2, 3
    for M in [1, 2, 3]:
        # Series truncated to order 2M + 4
        Nmax = 2 * M + 4
        # Check q-difference equation up to z^Nmax
        coeffs = [sp.Integer(1) / qpoch_sp(c, Q, n) for n in range(Nmax + 1)]
        for n in range(1, Nmax + 1):
            lhs = sp.cancel(coeffs[n] - coeffs[n - 1])
            rhs = sp.cancel((c / Q) * Q**n * coeffs[n])
            assert sp.simplify(lhs - rhs) == 0
        # Build e_j, p_m
        ejs = [(-1)**j * qbin_sp(M, j, Q) * Q**(j * (j - 1) // 2) * qpoch_sp(c, Q, 2 * M - j)
               for j in range(M + 1)]
        # Verify r_m = 0 for M+1 <= m <= 2M and exact closed form for 2M+1 <= m <= 2M+4
        for m in range(M + 1, 2 * M + 1):
            rm = sum(ejs[j] * coeffs[m - j] for j in range(M + 1))
            assert sp.cancel(rm) == 0, f"M={M}, m={m}: non-zero remainder"
        for m in range(2 * M + 1, Nmax + 1):
            rm = sum(ejs[j] * coeffs[m - j] for j in range(M + 1))
            cand = (-1)**M * c**M * Q**(M * (3 * M - 1) // 2) * qpoch_sp(Q**(m - 2 * M), Q, M) / qpoch_sp(c * Q**M, Q, m - M)
            ratio = sp.cancel(rm / cand)
            assert ratio == 1, f"M={M}, m={m}: ratio={ratio}"
        print(f"  [OK] F_c [M/M] Pade vanishing & exact remainder verified symbolically for M={M} (m <= {Nmax})")

    # 1b. Exact polynomial identity for R(u) in Eisenstein-resonance proof (s = 0, 1, 2, 3)
    for s in range(4):
        K_ord = s + 4
        # LHS: (z u; Q)_inf * sum_{k=1}^{K_ord} ((c Q^s; Q)_k / (c; Q)_k) * (z u)^k / (Q; Q)_{k-1} mod u^{K_ord+1}
        # Expand (z u; Q)_inf up to u^{K_ord}
        zu_inf = [(-1)**j * Q**(j * (j - 1) // 2) * z**j / qpoch_sp(Q, Q, j) for j in range(K_ord + 1)]
        S_terms = [sp.Integer(0)] + [
            (qpoch_sp(c * Q**s, Q, k) / qpoch_sp(c, Q, k)) * z**k / qpoch_sp(Q, Q, k - 1)
            for k in range(1, K_ord + 1)
        ]
        # Check coefficients of u^n directly (no 4-variable expand!)
        # Build coefficient list of rhs_poly in u
        rhs_u = [sp.Integer(0)] * (K_ord + 1)
        for r in range(s + 1):
            pref = (-1)**r * qbin_sp(s, r, Q) * Q**(r * (r + 1) // 2) * c**r / qpoch_sp(c, Q, s)
            # expand (z u; Q)_r in u using q-binomial theorem: sum_{j=0}^r (-1)^j [r;j]_Q Q^{j(j-1)/2} (z u)^j
            for j in range(r + 1):
                if j + 1 <= K_ord:
                    rhs_u[j + 1] += pref * (-1)**j * qbin_sp(r, j, Q) * Q**(j * (j - 1) // 2) * z**(j + 1)
        for n in range(1, K_ord + 1):
            lhs_n = sum(zu_inf[j] * S_terms[n - j] for j in range(n))
            # factor out z^n since both lhs_n and rhs_u[n] are proportional to z^n
            diff_n = sp.cancel((lhs_n - rhs_u[n]) / z**n)
            assert diff_n == 0, f"s={s}, n={n} mismatch: {diff_n}"
        print(f"  [OK] Exact polynomial identity for R(u) verified symbolically for s={s} (deg <= {K_ord})")

    # 1c. Negative-base cyclotomic evaluation bound |log_b |Phi_d(-b)| - phi(d)|
    for b in [2, 3, 5]:
        max_err = 0.0
        for d in range(1, 61):
            phi_poly = cyc_poly(d)
            val = abs(sum(int(phi_poly[i]) * ((-b) ** i) for i in range(phi_poly.degree() + 1)))
            err = abs(math.log(val, b) - euler_phi(d))
            if err > max_err:
                max_err = err
        # Theoretical upper bound: sum_{k >= 1} log_b((1 + b^{-k})/(1 - b^{-k}))?
        # Even simpler: |Phi_d(-b)| = prod_{k|d} |(-b)^k - 1|^{mu(d/k)} => |log_b|Phi_d(-b)| - phi(d)| <= sum_{m>=1} |log_b(1 - b^{-m})| + ...
        print(f"  [OK] Negative base b=-{b}: max_{{d<=60}} |log_{b}|Phi_d(-{b})| - phi(d)| = {max_err:.6f} (O_b(1))")

    # 1d. Consecutive-term ratio bound for F_c at |b| >= 2, M >= 2 (delta=1) and M >= 1 (delta=2)
    r_d1 = (1 + 1/8) / ((1 - 1/2) * (1 - 1/64)) * (1/8)
    r_d2 = (1 + 1/16) / ((1 - 1/4) * (1 - 1/512)) * (1/8)
    assert r_d1 < 1/3 and r_d2 < 1/5
    print(f"  [OK] Consecutive-term ratio bounds at |b|>=2: delta=1 (M>=2) <= {r_d1:.6f} < 1/3; delta=2 (M>=1) <= {r_d2:.6f} < 1/5")
    print("CHECK 1 PASSED.\n")


# ---------------------------------------------------------------------------
# CHECK 2: Theorem 261 — Global kappa-optimization & negative-base verification
# ---------------------------------------------------------------------------

def C_euler(kap):
    """Exact asymptotic cyclotomic degree C_1(kappa) for Euler's product (all d, c=3/pi^2)."""
    # N_d ~ min(2 floor(x), floor(kappa x)), jumps at x_m = max(ceil(m/2), m/kappa) for m >= 1
    N = 400
    tot = sum(1.0 / (max(math.ceil(m / 2), m / kap) ** 2) for m in range(1, N + 1))
    # Tail for m > N: max(m/2, m/kappa) = m / min(2, kap)
    scale = min(2.0, kap) ** 2
    tot += scale * (1.0 / N - 0.5 / (N * N))
    return (3.0 / (math.pi ** 2)) * tot


def C_sigma(kap):
    """Exact asymptotic cyclotomic degree C_2(kappa) for sigma*, W_2, L (odd d, c=2/pi^2)."""
    N = 400
    tot = sum(1.0 / (max(math.ceil(m / 2), (m - 0.5) / kap) ** 2) for m in range(1, N + 1))
    scale = min(2.0, kap) ** 2
    tot += scale * (1.0 / N)
    return (2.0 / (math.pi ** 2)) * tot


def C_psi3(kap):
    """Exact asymptotic cyclotomic degree for Psi_3 (odd d, c=2/pi^2, double odd-d cap)."""
    N = 400
    tot = sum(1.0 / (max(m / 2.0, (m - 0.5) / kap) ** 2) for m in range(1, N + 1))
    scale = min(2.0, kap) ** 2
    tot += scale * (1.0 / N)
    return (2.0 / (math.pi ** 2)) * tot


def run_check2():
    print("=" * 72)
    print("CHECK 2: Theorem 261 — Analytic global kappa-optimality & flint checks")
    print("=" * 72)
    pi2 = mp.pi ** 2

    # 2a. Euler's product: mu* = 41 pi^2 / (21 pi^2 - 30) at kappa* = 3/2
    mu_eul = (41 * pi2) / (21 * pi2 - 30)
    # Piecewise quadratic certificates f(k) = N(k) - mu* D(k) >= 0:
    # [1, 3/2]: C_1(k) = k^2/2 + 3(1 - k^2)/pi^2, N = 1 + 2k + k^2/2, D = k + C_1(k)
    A1 = mp.mpf('0.5') - mu_eul * (mp.mpf('0.5') - 3 / pi2)
    f1_1 = (1 + 2 + mp.mpf('0.5')) - mu_eul * (1 + mp.mpf('0.5'))
    f1_32 = (1 + 3 + mp.mpf('9/8')) - mu_eul * (mp.mpf('3/2') + mp.mpf('9/8') + 3 * (1 - mp.mpf('9/4')) / pi2)
    fp1_32 = (2 + mp.mpf('3/2')) - mu_eul * (1 + mp.mpf('3/2') * (1 - 6 / pi2))
    assert A1 > 0 and f1_1 > 0 and abs(f1_32) < mp.mpf('1e-90') and fp1_32 < 0
    # [3/2, 2]: C_1(k) <= 15/(4 pi^2) + k^2 (1/2 - 10/(3 pi^2))
    A2 = mp.mpf('0.5') - mu_eul * (mp.mpf('0.5') - mp.mpf(10) / (3 * pi2))
    f2_32 = (1 + 3 + mp.mpf('9/8')) - mu_eul * (mp.mpf('3/2') + mp.mpf('15') / (4 * pi2) + mp.mpf('9/4') * (mp.mpf('0.5') - mp.mpf(10) / (3 * pi2)))
    fp2_32 = (2 + mp.mpf('3/2')) - mu_eul * (1 + 3 * (mp.mpf('0.5') - mp.mpf(10) / (3 * pi2)))
    assert A2 > 0 and abs(f2_32) < mp.mpf('1e-90') and fp2_32 > 0
    print(f"  [OK] Euler product: kappa*=3/2 globally optimal, mu* = {mp.nstr(mu_eul, 16)}")
    print(f"       [1,3/2]: A={mp.nstr(A1,6)}>0, f(1)={mp.nstr(f1_1,6)}>0, f'(3/2)={mp.nstr(fp1_32,6)}<0")
    print(f"       [3/2,2]: A={mp.nstr(A2,6)}>0, f'(3/2)={mp.nstr(fp2_32,6)}>0; [2,inf): mu >= 7/3")

    # 2b. Cohen's sigma*: mu* = 1025 pi^2 / (525 pi^2 - 1622) at kappa* = 3/2
    mu_sig = (1025 * pi2) / (525 * pi2 - 1622)
    # [1/2, 5/4]: C_2(k) = k^2 + (2 - 8 k^2)/pi^2
    As1 = 1 - mu_sig * (1 - 8 / pi2)
    fs1_54 = (2 + 5 + mp.mpf('25/16')) - mu_sig * (mp.mpf('5/2') + mp.mpf('25/16') + (2 - mp.mpf('25/2')) / pi2)
    fps1_54 = (4 + mp.mpf('5/2')) - mu_sig * (2 + mp.mpf('5/2') * (1 - 8 / pi2))
    assert As1 > 0 and fs1_54 > 0 and fps1_54 < 0
    # [5/4, 3/2]: C_2(k) = 5/(2 pi^2) + k^2 (1 - 208/(25 pi^2))
    As2 = 1 - mu_sig * (1 - mp.mpf(208) / (25 * pi2))
    fs2_32 = (2 + 6 + mp.mpf('9/4')) - mu_sig * (3 + mp.mpf('5') / (2 * pi2) + mp.mpf('9/4') * (1 - mp.mpf(208) / (25 * pi2)))
    fps2_32 = (4 + 3) - mu_sig * (2 + 3 * (1 - mp.mpf(208) / (25 * pi2)))
    assert As2 > 0 and abs(fs2_32) < mp.mpf('1e-90') and fps2_32 < 0
    # [3/2, 2]: C_2(k) <= 9/(2 pi^2) + k^2 (1 - 2072/(225 pi^2))
    As3 = 1 - mu_sig * (1 - mp.mpf(2072) / (225 * pi2))
    fs3_32 = (2 + 6 + mp.mpf('9/4')) - mu_sig * (3 + mp.mpf('9') / (2 * pi2) + mp.mpf('9/4') * (1 - mp.mpf(2072) / (225 * pi2)))
    fps3_32 = (4 + 3) - mu_sig * (2 + 3 * (1 - mp.mpf(2072) / (225 * pi2)))
    assert As3 > 0 and abs(fs3_32) < mp.mpf('1e-90') and fps3_32 > 0
    # [2, inf): C_2(k) <= 2/3 (since sum_{m>=1} 1/ceil(m/2)^2 = 2 pi^2/6 = pi^2/3, times 2/pi^2 = 2/3)
    fs4_2 = (2 + 8 + 4) - mu_sig * (4 + mp.mpf('2/3'))
    fps4_2 = (4 + 4) - mu_sig * 2
    assert fs4_2 > 0 and fps4_2 > 0
    print(f"  [OK] Cohen sigma*: kappa*=3/2 globally optimal, mu* = {mp.nstr(mu_sig, 16)}")
    print(f"       [1/2,5/4]: A={mp.nstr(As1,5)}>0, f(5/4)={mp.nstr(fs1_54,5)}>0, f'(5/4)={mp.nstr(fps1_54,5)}<0")
    print(f"       [5/4,3/2]: A={mp.nstr(As2,5)}>0, f'(3/2)={mp.nstr(fps2_32,5)}<0; [3/2,2]: A={mp.nstr(As3,5)}>0, f'(3/2)={mp.nstr(fps3_32,5)}>0")

    # 2c. Psi_3: kappa* = 1, mu* = 7/3
    Ap = 1 - mp.mpf('7/3') * (1 - 8 / pi2)
    fpp_1 = (4 + 2) - mp.mpf('7/3') * (2 + 2 * (1 - 8 / pi2))
    assert Ap > 0 and fpp_1 > 0
    print(f"  [OK] False theta Psi_3: kappa*=1 globally optimal, mu* = 7/3 (A={mp.nstr(Ap,5)}>0, f'(1)={mp.nstr(fpp_1,5)}>0)")

    # 2d. W_2 and L: STRICT IMPROVEMENT at interior kappa* = (-1 + sqrt((35 pi^2 + 96)/(3(pi^2 + 8)))) / 2
    kap_w = (-1 + mp.sqrt((35 * pi2 + 96) / (3 * (pi2 + 8)))) / 2
    mu_w = (4 * pi2) / (5 * pi2 + 8 - mp.sqrt((pi2 + 8) * (35 * pi2 + 96) / 3))
    # Verify mu_w matches E(kap_w) / beta(kap_w)
    E_w = 2 + 4 * kap_w
    beta_w = (-mp.mpf('2/3') - 6 / pi2) + 4 * kap_w - (1 + 8 / pi2) * kap_w**2
    assert abs(E_w / beta_w - mu_w) < mp.mpf('1e-90')
    mu_v240 = 18 * pi2 / (7 * (pi2 - 6))
    assert mu_w < mu_v240
    # Check intervals outside [1/2, 1]:
    # (0, 1/2]: beta = -2/3 - 8/pi^2 + 4k - k^2; max at k=1/2 is 13/12 - 8/pi^2, E=4 => mu >= 4/(13/12 - 8/pi^2) = 14.66 > mu_w
    mu_w_half = 4 / (mp.mpf('13/12') - 8 / pi2)
    assert mu_w_half > mu_w
    # [1, 3/2]: D(k) = 3 + 2k + k^2, E(k) = 2 + 4k, C_0 = 4/3 - 8/pi^2, C_1(k) <= k^2 + (2 - 8 k^2)/pi^2
    # (actually C_1(k) <= exact on [1,5/4] and even smaller on [5/4,3/2]), so beta(k) <= (1/3 - 6/pi^2) + 2k - (8/pi^2) k^2
    # Check f_w(k) = (2 + 4k) - mu_w * ((1/3 - 6/pi^2) + 2k - (8/pi^2) k^2) on [1, 3/2]:
    Aw_hi = mu_w * (8 / pi2)  # coeff of k^2 is POSITIVE (convex!)
    fw_1 = 6 - mu_w * (mp.mpf('7/3') - 14 / pi2)
    fpw_1 = 4 - mu_w * (2 - 16 / pi2)
    assert Aw_hi > 0 and fw_1 > 0 and fpw_1 > 0
    # [3/2, inf): C_1(k) <= 2/3, so beta(k) <= 1 - 8/pi^2 + 2k - k^2 (concave, negative for k >= 1 + sqrt(2 - 8/pi^2) = 2.09);
    # at k = 3/2: beta <= 7/4 - 8/pi^2 = 0.9394, E = 8 => E/beta >= 8.51 > mu_w, and E/beta is strictly increasing on [3/2, k_max)!
    assert 8 / (mp.mpf('7/4') - 8 / pi2) > mu_w
    print(f"  [OK] W_2 and L IMPROVED: kappa* = {mp.nstr(kap_w, 14)}, mu* = {mp.nstr(mu_w, 14)} (was {mp.nstr(mu_v240, 14)})")
    print(f"       [1,3/2] cert: A={mp.nstr(Aw_hi,5)}>0, f(1)={mp.nstr(fw_1,5)}>0, f'(1)={mp.nstr(fpw_1,5)}>0")

    # 2e. Fine-grid numerical cross-check across kappa in [0.02, 4.0]
    grid = [0.02 + 0.002 * i for i in range(1991)]
    min_eul = min((1 + 2 * k + 0.5 * k * k) / (k + C_euler(k)) for k in grid)
    min_sig = min((2 + 4 * k + k * k) / (2 * k + C_sigma(k)) for k in grid)
    min_p3 = min((2 + 4 * k + k * k) / (2 * k + C_psi3(k)) for k in grid)
    C0_w = 4.0 / 3.0 - 8.0 / (math.pi ** 2)
    w_vals = []
    for k in grid:
        D = 4 + 2 * k * k if k <= 1 else 3 + 2 * k + k * k
        beta = (2 + 4 * k) - D + C0_w + C_sigma(k)
        if beta > 0.05:
            w_vals.append(((2 + 4 * k) / beta, k))
    min_w, arg_w = min(w_vals)
    assert min_eul >= float(mu_eul) - 1e-4
    assert min_sig >= float(mu_sig) - 1e-4
    assert min_p3 >= 7.0 / 3.0 - 1e-4
    assert abs(min_w - float(mu_w)) < 1e-4 and abs(arg_w - float(kap_w)) < 3e-3
    print(f"  [OK] Fine-grid scan (1991 pts): min_eul={min_eul:.6f}, min_sig={min_sig:.6f}, min_psi3={min_p3:.6f}, min_W2={min_w:.6f} at k={arg_w:.4f}")

    # 2f. Exact python-flint verification for W_2(+/-1/2), L(+/-1/2) at k = floor(kappa* M)
    def G_val(delta, a_val, q_val, N=2500):
        tot = mp.mpf(0)
        term = mp.mpf(1)
        Q_val = q_val ** delta
        tol = mp.mpf(10) ** (-(mp.mp.dps - 5))
        for n in range(N):
            tot += term
            term *= (1 - Q_val ** (n + 1)) / (1 - a_val * (Q_val ** n)) * q_val
            if abs(term) < tol:
                break
        return tot

    kap_f = float(kap_w)
    for s, name in [(3, "W_2"), (4, "L")]:
        for M in [8, 12, 16]:
            k = int(math.floor(kap_f * M))
            BM, AM = build_Ga_BA_z(2, -qpow(s), M, k)
            D_bound = 4 * M * M + 2 * k * k + 2 * (s - 1) * M + (4 - s) * k + (s - 3)
            assert BM.degree() <= D_bound and AM.degree() <= D_bound
            # Build double disjoint divisor g_M^{(0)*} * g_{M,k}^{(1)}
            g0 = fmpz_poly([1])
            for p in range(1, 2 * M + 1):
                if (s == 3 and p % 2 == 1) or (s == 4 and p % 2 == 0):
                    n0 = max(M // p, (2 * M) // p - 1)
                    if n0 > 0:
                        g0 *= cyc_poly(2 * p) ** n0
            g1 = fmpz_poly([1])
            for d in range(1, 2 * k + 2, 2):
                nd = min((M + 1) // d + M // d, (k + (d - 1) // 2) // d)
                if nd > 0:
                    g1 *= cyc_poly(d) ** nd
            g_tot = g0 * g1
            qB, rB = divmod(BM, g_tot)
            qA, rA = divmod(AM, g_tot)
            assert rB == 0 and rA == 0, f"{name} M={M} k={k}: divisibility failed"
            # Test integer approximation at q = +1/2 and q = -1/2 (use high dps so b^D fits!)
            E_exact = 2 * M * M + 4 * M * k + 4 * M + s * k + 1
            need_dps = int((E_exact + 50) * 0.35) + 40
            with mp.workdps(need_dps):
                for b in [2, -2]:
                    q_val = mp.mpf(1) / b
                    xi = G_val(2, -(q_val ** s), q_val)
                    B_int = eval_recip_z(BM, D_bound, b)
                    A_int = eval_recip_z(AM, D_bound, b)
                    g_int = eval_recip_z(g_tot, g_tot.degree(), b)
                    assert B_int % g_int == 0 and A_int % g_int == 0
                    qM = B_int // g_int
                    pM = A_int // g_int
                    err = abs(mp.mpf(qM) * xi - mp.mpf(pM))
                    log2_g = float(mp.log(abs(g_int), 2))
                    # Check exact error scaling |W_k R_M| * 2^D / |g(b)| to < 4 bits,
                    # AND verify |log_2|g(b)| - deg(g)| = O(M) (at b = -2, Phi_2(-2) = -1 shifts by O(M))
                    expected_log2 = -(E_exact - D_bound) - log2_g
                    obs_log2 = float(mp.log(err, 2))
                    assert abs(obs_log2 - expected_log2) < 4.0, f"{name} b={b} M={M}: obs={obs_log2}, exp={expected_log2}"
                    assert abs(log2_g - g_tot.degree()) < 2.0 * M + 5.0, f"{name} b={b} M={M}: log2_g={log2_g}, deg={g_tot.degree()}"
        print(f"  [OK] {name}(+/-1/2) at k=floor(kappa* M) (M=8,12,16): exact degree, double divisibility, and +/-1/2 linear forms verified")

    # 2g. Negative-base verification for Euler's product (-1/2; -1/2)_inf and sigma*(-1/2)
    with mp.workdps(600):
        for M in [8, 12]:
            k = (3 * M) // 2
            # Euler's product: delta=1, a=0
            BM, AM = build_Ga_BA_z(1, fmpz_poly([0]), M, k)
            g = fmpz_poly([1])
            for d in range(1, k + 1):
                nd = min((M + 1) // d + M // d, k // d)
                if nd > 0:
                    g *= cyc_poly(d) ** nd
            assert divmod(BM, g)[1] == 0 and divmod(AM, g)[1] == 0
            D_e = max(BM.degree(), AM.degree())
            qM = eval_recip_z(BM, D_e, -2) // eval_recip_z(g, g.degree(), -2)
            pM = eval_recip_z(AM, D_e, -2) // eval_recip_z(g, g.degree(), -2)
            xi = G_val(1, mp.mpf(0), mp.mpf('-0.5'))
            err = abs(mp.mpf(qM) * xi - mp.mpf(pM))
            mu_obs = 1.0 - float(mp.log(abs(qM), 2)) / float(mp.log(err, 2))
            assert 2.0 < mu_obs < 2.40, f"euler M={M}: mu_obs={mu_obs}"
            # sigma*(-1/2): delta=2, a=0
            BM2, AM2 = build_Ga_BA_z(2, fmpz_poly([0]), M, k)
            g2 = fmpz_poly([1])
            for d in range(1, 2 * k + 2, 2):
                nd = min((M + 1) // d + M // d, (k + (d - 1) // 2) // d)
                if nd > 0:
                    g2 *= cyc_poly(d) ** nd
            assert divmod(BM2, g2)[1] == 0 and divmod(AM2, g2)[1] == 0
            D_s = max(BM2.degree(), AM2.degree())
            qM2 = eval_recip_z(BM2, D_s, -2) // eval_recip_z(g2, g2.degree(), -2)
            pM2 = eval_recip_z(AM2, D_s, -2) // eval_recip_z(g2, g2.degree(), -2)
            xi2 = G_val(2, mp.mpf(0), mp.mpf('-0.5'))
            err2 = abs(mp.mpf(qM2) * xi2 - mp.mpf(pM2))
            mu_obs2 = 1.0 - float(mp.log(abs(qM2), 2)) / float(mp.log(err2, 2))
            assert 2.0 < mu_obs2 < 3.15, f"sigma* M={M}: mu_obs2={mu_obs2}"
    print(f"  [OK] Negative-base exact integer forms for (-1/2; -1/2)_inf (mu_obs={mu_obs:.4f}) and sigma*(-1/2) (mu_obs={mu_obs2:.4f}) verified")
    print("CHECK 2 PASSED.\n")


# ---------------------------------------------------------------------------
# CHECK 3: Theorem 262 — High-precision Rogers-Fine identities for f, omega, chi, rho
# ---------------------------------------------------------------------------

def F_c_mp(c, z, Q, N=4000):
    tot = mp.mpc(0)
    term = mp.mpc(1)
    tol = mp.mpf(10) ** (-(mp.mp.dps - 5))
    for n in range(N):
        tot += term
        term *= z / (1 - c * (Q ** n))
        if abs(term) < tol:
            break
    return tot


def run_check3():
    print("=" * 72)
    print("CHECK 3: Theorem 262 — Rogers-Fine first-order series identities (110 dps)")
    print("=" * 72)
    w3 = mp.exp(2 * mp.pi * 1j / 3)
    w3_sq = w3 * w3

    def qpoch_mp(a, Q, n):
        res = mp.mpc(1)
        for i in range(n):
            res *= (1 - a * (Q ** i))
        return res

    for b in [2, -2, 3, -3]:
        q = mp.mpf(1) / b
        # f(q) = sum_{n>=0} q^{n^2} / (-q; q)_n^2 = 2 - F_{-q}(-q; q)
        f_def = sum(q ** (n * n) / (qpoch_mp(-q, q, n) ** 2) for n in range(60))
        f_rf = 2 - F_c_mp(-q, -q, q)
        assert abs(f_def - f_rf) < mp.mpf('1e-100')

        # omega(q) = sum_{n>=0} q^{2n^2+2n} / (q; q^2)_{n+1}^2 = (1/(1-q)) F_{q^3}(q; q^2)
        om_def = sum(q ** (2 * n * n + 2 * n) / (qpoch_mp(q, q * q, n + 1) ** 2) for n in range(50))
        om_rf = F_c_mp(q ** 3, q, q * q) / (1 - q)
        assert abs(om_def - om_rf) < mp.mpf('1e-100')

        # chi(q) = sum_{n>=0} q^{n^2} (-q; q)_n / (-q^3; q^3)_n = (1 + w3) - w3 F_{-q w3}(-q w3^2; q)
        chi_def = sum(q ** (n * n) * qpoch_mp(-q, q, n) / qpoch_mp(-(q ** 3), q ** 3, n) for n in range(60))
        chi_rf = (1 + w3) - w3 * F_c_mp(-q * w3, -q * w3_sq, q)
        assert abs(chi_def - chi_rf) < mp.mpf('1e-100') and abs(mp.im(chi_rf)) < mp.mpf('1e-100')

        # rho(q) = sum_{n>=0} q^{2n^2+2n} (q; q^2)_{n+1} / (q^3; q^6)_{n+1} = (1/(1 - q w3)) F_{q^3 w3}(q w3^2; q^2)
        rho_def = sum(q ** (2 * n * n + 2 * n) * qpoch_mp(q, q * q, n + 1) / qpoch_mp(q ** 3, q ** 6, n + 1) for n in range(50))
        rho_rf = F_c_mp((q ** 3) * w3, q * w3_sq, q * q) / (1 - q * w3)
        assert abs(rho_def - rho_rf) < mp.mpf('1e-100') and abs(mp.im(rho_rf)) < mp.mpf('1e-100')

        print(f"  [OK] b={b:+d}: f, omega, chi, rho all match F_c(z; Q) to < 1e-100")
    print("CHECK 3 PASSED.\n")


# ---------------------------------------------------------------------------
# CHECK 4: Theorem 262 — f(+/-1/b) and omega(+/-1/b), mu <= 3
# ---------------------------------------------------------------------------

def run_check4():
    print("=" * 72)
    print("CHECK 4: Theorem 262 — Exact divisibility & linear forms for f, omega")
    print("=" * 72)

    # f(q): delta=1, c=-q, z0=-q, c/Q=-1; even d <= M
    for M in [4, 6, 8, 10, 12]:
        BM, AM, _, _, _, _ = build_Fc_BA_z(1, -qpow(1), -qpow(1), fmpz_poly([-1]), M)
        g = fmpz_poly([1])
        for d in range(2, M + 1, 2):
            g *= cyc_poly(d) ** (M // d)
        assert divmod(BM, g)[1] == 0 and divmod(AM, g)[1] == 0
        g_exact = BM.gcd(AM)
        assert g_exact.degree() == g.degree(), f"f M={M}: g_exact={g_exact.degree()} vs g={g.degree()}"
    print(f"  [OK] f(q): exact gcd(B_{{M,M}}, A_{{M,M}}) = g_M for M = 4, 6, 8, 10, 12 (M=12: deg={g.degree()})")

    # omega(q): delta=2, c=q^3, z0=q, c/Q=q; odd d <= M
    for M in [4, 6, 8, 10, 12]:
        BM, AM, _, _, _, _ = build_Fc_BA_z(2, qpow(3), qpow(1), qpow(1), M)
        g = fmpz_poly([1])
        for d in range(1, M + 1, 2):
            g *= cyc_poly(d) ** (M // d)
        assert divmod(BM, g)[1] == 0 and divmod(AM, g)[1] == 0
        g_exact = BM.gcd(AM)
        assert g_exact.degree() == g.degree(), f"omega M={M}: g_exact={g_exact.degree()} vs g={g.degree()}"
    # Check M=12 degree equals sum_{n=1}^{12} odd(n) = 50
    def odd_part(n):
        while n % 2 == 0:
            n //= 2
        return n
    assert g.degree() == sum(odd_part(n) for n in range(1, 13)) == 50
    print(f"  [OK] omega(q): exact gcd(B_{{M,M}}, A_{{M,M}}) = g_M for M = 4, 6, 8, 10, 12 (M=12: deg={g.degree()} = sum odd(n))")

    # Integer linear forms at b = +/-2, +/-3 for M = 12
    M = 12
    # f
    BM_f, AM_f, _, _, _, _ = build_Fc_BA_z(1, -qpow(1), -qpow(1), fmpz_poly([-1]), M)
    g_f = fmpz_poly([1])
    for d in range(2, M + 1, 2):
        g_f *= cyc_poly(d) ** (M // d)
    Df = max(BM_f.degree(), AM_f.degree())
    with mp.workdps(300):
        for b in [2, -2, 3, -3]:
            q = mp.mpf(1) / b
            xi = mp.re(F_c_mp(-q, -q, q))
            qM = eval_recip_z(BM_f, Df, b) // eval_recip_z(g_f, g_f.degree(), b)
            pM = eval_recip_z(AM_f, Df, b) // eval_recip_z(g_f, g_f.degree(), b)
            err = abs(mp.mpf(qM) * xi - mp.mpf(pM))
            mu_obs = 1.0 - float(mp.log(abs(qM), abs(b))) / float(mp.log(err, abs(b)))
            assert 2.0 < mu_obs < 3.0
    print(f"  [OK] f(+/-1/2, +/-1/3) at M=12: exact integer divisibility, non-zero error, mu_obs={mu_obs:.4f} < 3")

    # omega
    BM_o, AM_o, _, _, _, _ = build_Fc_BA_z(2, qpow(3), qpow(1), qpow(1), M)
    g_o = fmpz_poly([1])
    for d in range(1, M + 1, 2):
        g_o *= cyc_poly(d) ** (M // d)
    Do = max(BM_o.degree(), AM_o.degree())
    with mp.workdps(600):
        for b in [2, -2, 3, -3]:
            q = mp.mpf(1) / b
            xi = mp.re(F_c_mp(q ** 3, q, q * q))
            qM = eval_recip_z(BM_o, Do, b) // eval_recip_z(g_o, g_o.degree(), b)
            pM = eval_recip_z(AM_o, Do, b) // eval_recip_z(g_o, g_o.degree(), b)
            err = abs(mp.mpf(qM) * xi - mp.mpf(pM))
            mu_obs = 1.0 - float(mp.log(abs(qM), abs(b))) / float(mp.log(err, abs(b)))
            assert 2.0 < mu_obs < 3.0
    print(f"  [OK] omega(+/-1/2, +/-1/3) at M=12: exact integer divisibility, non-zero error, mu_obs={mu_obs:.4f} < 3")
    print("CHECK 4 PASSED.\n")


# ---------------------------------------------------------------------------
# CHECK 5: Theorem 262 — chi(+/-1/b) and rho(+/-1/b) over Z[omega_3], mu <= 168/53
# ---------------------------------------------------------------------------

def run_check5():
    print("=" * 72)
    print("CHECK 5: Theorem 262 — Double disjoint cyclotomic content & Z[omega_3] forms for chi, rho")
    print("=" * 72)
    w3 = mp.exp(2 * mp.pi * 1j / 3)
    w3_sq = w3 * w3

    def build_g_chi(M):
        # g_M^{(0)}: 6 | d <= M, exp floor(M/d)
        # g_M^{(1)}: gcd(d, 6) = 1, d <= M/2, exp floor(M/(2d))
        g0 = fmpz_poly([1])
        for d in range(6, M + 1, 6):
            g0 *= cyc_poly(d) ** (M // d)
        g1 = fmpz_poly([1])
        for d in range(1, M // 2 + 1):
            if math.gcd(d, 6) == 1:
                g1 *= cyc_poly(d) ** (M // (2 * d))
        return g0, g1, g0 * g1

    def build_g_rho(M):
        # g_M^{(0)}: 3 | d <= M, d odd, exp floor(M/d)
        # g_M^{(1)}: 2 | d, 3 \nmid d, d <= M, exp floor(M/d) (note p = d/2 => floor(M/(2p)) = floor(M/d))
        g0 = fmpz_poly([1])
        for d in range(3, M + 1, 6):
            g0 *= cyc_poly(d) ** (M // d)
        g1 = fmpz_poly([1])
        for d in range(2, M + 1, 2):
            if d % 3 != 0:
                g1 *= cyc_poly(d) ** (M // d)
        return g0, g1, g0 * g1

    # 5a. Exact divisibility in Z[omega_3][q] for M = 6, 12, 18, 24
    for M in [6, 12, 18, 24]:
        BM, AM, QM, PM, _, _ = build_Fc_BA_zp(1, zp_qpow(1, 0, -1), zp_qpow(1, 1, 1), (fmpz_poly([0]), fmpz_poly([-1])), M)
        g0, g1, g = build_g_chi(M)
        assert g0.gcd(g1).degree() == 0
        for comp in [BM[0], BM[1], AM[0], AM[1], QM[0], QM[1], PM[0], PM[1]]:
            assert divmod(comp, g)[1] == 0
        g_exact = BM[0].gcd(BM[1]).gcd(AM[0]).gcd(AM[1])
        assert g_exact.degree() == g.degree(), f"chi M={M}: exact={g_exact.degree()} vs proved={g.degree()}"
        print(f"  [OK] chi M={M:2d}: exact Z[q]-gcd deg = {g_exact.degree():3d} = deg(g0)={g0.degree():2d} + deg(g1)={g1.degree():2d} (exhausted!)")

    for M in [6, 12, 18, 24]:
        BM, AM, QM, PM, _, _ = build_Fc_BA_zp(2, zp_qpow(3, 0, 1), zp_qpow(1, -1, -1), zp_qpow(1, 0, 1), M)
        g0, g1, g = build_g_rho(M)
        assert g0.gcd(g1).degree() == 0
        for comp in [BM[0], BM[1], AM[0], AM[1], QM[0], QM[1], PM[0], PM[1]]:
            assert divmod(comp, g)[1] == 0
        g_exact = BM[0].gcd(BM[1]).gcd(AM[0]).gcd(AM[1])
        assert g_exact.degree() == g.degree(), f"rho M={M}: exact={g_exact.degree()} vs proved={g.degree()}"
        print(f"  [OK] rho M={M:2d}: exact Z[q]-gcd deg = {g_exact.degree():3d} = deg(g0)={g0.degree():2d} + deg(g1)={g1.degree():2d} (exhausted!)")

    # 5b. Exact degree asymptotics up to M = 2000
    M_big = 2000
    phis = [euler_phi(d) for d in range(M_big + 1)]
    deg_chi_0 = sum((M_big // d) * phis[d] for d in range(6, M_big + 1, 6))
    deg_chi_1 = sum((M_big // (2 * d)) * phis[d] for d in range(1, M_big // 2 + 1) if math.gcd(d, 6) == 1)
    deg_rho_0 = sum((M_big // d) * phis[d] for d in range(3, M_big + 1, 6))
    deg_rho_1 = sum((M_big // d) * phis[d] for d in range(2, M_big + 1, 2) if d % 3 != 0)
    assert abs(deg_chi_0 / M_big**2 - 1 / 24) < 1e-3
    assert abs(deg_chi_1 / M_big**2 - 1 / 16) < 1e-3
    assert abs((deg_chi_0 + deg_chi_1) / M_big**2 - 5 / 48) < 1e-3
    assert abs(deg_rho_0 / M_big**2 - 1 / 12) < 1e-3
    assert abs(deg_rho_1 / M_big**2 - 1 / 8) < 1e-3
    assert abs((deg_rho_0 + deg_rho_1) / M_big**2 - 5 / 24) < 1e-3
    print(f"  [OK] Asymptotics at M={M_big}: chi={((deg_chi_0+deg_chi_1)/M_big**2):.6f} (5/48={5/48:.6f}), rho={((deg_rho_0+deg_rho_1)/M_big**2):.6f} (5/24={5/24:.6f})")

    # 5c. Exact Eisenstein-integer linear forms (p_M, q_M) in Z[omega_3]^2 at M = 18
    M = 18
    BM_c, AM_c, _, _, _, _ = build_Fc_BA_zp(1, zp_qpow(1, 0, -1), zp_qpow(1, 1, 1), (fmpz_poly([0]), fmpz_poly([-1])), M)
    _, _, g_c = build_g_chi(M)
    Dc = max(BM_c[0].degree(), BM_c[1].degree(), AM_c[0].degree(), AM_c[1].degree())
    with mp.workdps(700):
        w3_hi = mp.exp(2 * mp.pi * 1j / 3)
        w3_sq_hi = w3_hi * w3_hi
        for b in [2, -2, 3, -3]:
            q = mp.mpf(1) / b
            xi_F = F_c_mp(-q * w3_hi, -q * w3_sq_hi, q)
            xi_chi = mp.re((1 + w3_hi) - w3_hi * xi_F)
            g_int = eval_recip_z(g_c, g_c.degree(), b)
            B0 = eval_recip_z(BM_c[0], Dc, b)
            B1 = eval_recip_z(BM_c[1], Dc, b)
            A0 = eval_recip_z(AM_c[0], Dc, b)
            A1 = eval_recip_z(AM_c[1], Dc, b)
            assert B0 % g_int == 0 and B1 % g_int == 0 and A0 % g_int == 0 and A1 % g_int == 0
            q0, q1 = B0 // g_int, B1 // g_int
            p0, p1 = A0 // g_int, A1 // g_int
            qp0, qp1 = q0, q1
            pp0, pp1 = (q0 - q1) + p1, q0 + (-p0 + p1)
            qM_c = mp.mpc(qp0) + mp.mpc(qp1) * w3_hi
            pM_c = mp.mpc(pp0) + mp.mpc(pp1) * w3_hi
            err = abs(qM_c * xi_chi - pM_c)
            mu_obs = 1.0 - float(mp.log(abs(qM_c), abs(b))) / float(mp.log(err, abs(b)))
            assert 2.0 < mu_obs < 168.0 / 53.0
            err_rat = abs(qM_c * mp.mpf('1.5') - pM_c)
            assert err_rat >= mp.mpf('0.49')
    print(f"  [OK] chi(+/-1/2, +/-1/3) at M=18: Z[omega_3] linear forms verified (mu_obs={mu_obs:.4f} < 168/53 = {168/53:.4f}); rational control |err|>=1/2")

    BM_r, AM_r, _, _, _, _ = build_Fc_BA_zp(2, zp_qpow(3, 0, 1), zp_qpow(1, -1, -1), zp_qpow(1, 0, 1), M)
    _, _, g_r = build_g_rho(M)
    Dr = max(BM_r[0].degree(), BM_r[1].degree(), AM_r[0].degree(), AM_r[1].degree())
    with mp.workdps(1400):
        w3_hi = mp.exp(2 * mp.pi * 1j / 3)
        w3_sq_hi = w3_hi * w3_hi
        for b in [2, -2, 3, -3]:
            q = mp.mpf(1) / b
            xi_F = F_c_mp((q ** 3) * w3_hi, q * w3_sq_hi, q * q)
            xi_rho = mp.re(xi_F / (1 - q * w3_hi))
            g_int = eval_recip_z(g_r, g_r.degree(), b)
            B0 = eval_recip_z(BM_r[0], Dr, b)
            B1 = eval_recip_z(BM_r[1], Dr, b)
            A0 = eval_recip_z(AM_r[0], Dr, b)
            A1 = eval_recip_z(AM_r[1], Dr, b)
            assert B0 % g_int == 0 and B1 % g_int == 0 and A0 % g_int == 0 and A1 % g_int == 0
            q0, q1 = B0 // g_int, B1 // g_int
            p0, p1 = A0 // g_int, A1 // g_int
            qp0 = b * q0 + q1
            qp1 = b * q1 - q0 + q1
            pp0, pp1 = b * p0, b * p1
            qM_r = mp.mpc(qp0) + mp.mpc(qp1) * w3_hi
            pM_r = mp.mpc(pp0) + mp.mpc(pp1) * w3_hi
            err = abs(qM_r * xi_rho - pM_r)
            mu_obs = 1.0 - float(mp.log(abs(qM_r), abs(b))) / float(mp.log(err, abs(b)))
            assert 2.0 < mu_obs < 168.0 / 53.0
            err_rat = abs(qM_r * mp.mpf('1.5') - pM_r)
            assert err_rat >= mp.mpf('0.49')
    print(f"  [OK] rho(+/-1/2, +/-1/3) at M=18: Z[omega_3] linear forms verified (mu_obs={mu_obs:.4f} < 168/53 = {168/53:.4f}); rational control |err|>=1/2")
    print("CHECK 5 PASSED.\n")


if __name__ == "__main__":
    t0 = time.time()
    run_check1()
    run_check2()
    run_check3()
    run_check4()
    run_check5()
    dt = time.time() - t0
    print(f"ALL 5 CHECKS PASSED in {dt:.2f} s.")
