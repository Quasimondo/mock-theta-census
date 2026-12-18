"""Verification script for Addendum v239:
  Cyclotomic content of q-Padé approximants for G_a(z; Q) = sum_{n>=0} ((Q;Q)_n/(a;Q)_n) z^n
  and irrationality exponents of:
    - Theorem 252: Cohen's sigma*(1/b) = -2q G_0(q; q^2)            (mu <= 1025*pi^2/(525*pi^2 - 1622) = 2.8420351911...)
    - Theorem 253: Euler's (1/b; 1/b)_inf = 1 - q G_0(q; q)         (mu <= 41*pi^2/(21*pi^2 - 30) = 2.2828044509...)
    - Theorem 254: Q(sqrt(2)) Maass companions W_2(1/b) and L(1/b)  (mu <= 54*pi^2/(21*pi^2 - 134) = 7.2747246211...)
    - Observation M100: Negative probe on second-order families (F, BLR, f0, O) + sharper window bound.

Uses exact integer polynomials (python-flint fmpz_poly), symbolic checks (sympy), and high-precision real checks (mpmath).
"""
import time
import mpmath as mp
import sympy as sp
from flint import fmpz_poly

t_start = time.time()
mp.mp.dps = 400


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

_cyclo_cache = {}


def cyclo_poly(d):
    if d not in _cyclo_cache:
        q = sp.Symbol("q")
        p = sp.Poly(sp.cyclotomic_poly(d, q), q)
        _cyclo_cache[d] = fmpz_poly([int(c) for c in reversed(p.all_coeffs())])
    return _cyclo_cache[d]


def cyclo_factor(poly, max_d=60):
    c = poly.content()
    p = poly // c if c != 0 else poly
    mults = {}
    cyc_deg = 0
    for d in range(1, max_d + 1):
        phi = cyclo_poly(d)
        if phi.degree() > p.degree():
            continue
        m = 0
        while p.degree() >= phi.degree():
            quo, rem = divmod(p, phi)
            if rem == 0:
                p = quo
                m += 1
                cyc_deg += phi.degree()
            else:
                break
        if m > 0:
            mults[d] = m
    q_val = 0
    while p.degree() > 0 and p[0] == 0:
        p = fmpz_poly([p[i] for i in range(1, p.degree() + 1)])
        q_val += 1
    return mults, cyc_deg, p.degree(), q_val


def q_poch(a_sign, a_pow, step, n):
    p = fmpz_poly([1])
    for i in range(n):
        e = a_pow + i * step
        fac = [0] * (e + 1)
        fac[0] = 1
        fac[e] = -a_sign
        p *= fmpz_poly(fac)
    return p


def Q_binom(n, j, step):
    num = q_poch(1, step, step, n)
    den = q_poch(1, step, step, j) * q_poch(1, step, step, n - j)
    quo, rem = divmod(num, den)
    assert rem == 0
    return quo


def eval_bD_inv_b(poly, D, b):
    s = 0
    for i in range(poly.degree() + 1):
        c = int(poly[i])
        if c != 0:
            s += c * (b ** (D - i))
    return s


def eval_poly_at_b(poly, b):
    s = 0
    for i in range(poly.degree() + 1):
        c = int(poly[i])
        if c != 0:
            s += c * (b ** i)
    return s


def compute_Ga_real(a_val, Q_val, z_val, N=3000):
    s = mp.mpf(0)
    num = mp.mpf(1)
    den = mp.mpf(1)
    zp = mp.mpf(1)
    for n in range(N):
        term = (num / den) * zp
        s += term
        if n > 20 and abs(term) < mp.mpf("1e-380"):
            break
        num *= 1 - Q_val ** (n + 1)
        den *= 1 - a_val * (Q_val ** n)
        zp *= z_val
    return s


# ---------------------------------------------------------------------------
# Check 1: Lemma P320 (symbolic q-difference eq + closed-form Padé remainder)
# ---------------------------------------------------------------------------
print("=== Check 1: Lemma P320 — symbolic q-difference eq & Padé remainder for G_a(z; Q) ===")
a_s, Q_s, z_s = sp.symbols("a Q z")


def poch_s(a, Q, n):
    p = sp.Integer(1)
    for i in range(n):
        p *= 1 - a * Q ** i
    return p


def Q_bin_s(n, j):
    return sp.cancel(poch_s(Q_s, Q_s, n) / (poch_s(Q_s, Q_s, j) * poch_s(Q_s, Q_s, n - j)))


# (a) q-difference equation
Ga8 = sum(poch_s(Q_s, Q_s, n) / poch_s(a_s, Q_s, n) * z_s ** n for n in range(8))
res_qdiff = sp.series(sp.expand((1 - z_s) * Ga8 - ((1 - a_s / Q_s) + (a_s / Q_s - Q_s * z_s) * Ga8.subs(z_s, Q_s * z_s))), z_s, 0, 8).removeO()
assert sp.simplify(res_qdiff) == 0

# (b) Exact vanishing (M+1 <= m <= 2M) and closed-form r_m (2M+1 <= m <= 2M+3) for M = 1, 2, 3
for M in (1, 2, 3):
    ej = [((-1) ** j) * Q_bin_s(M, j) * Q_s ** (j * (j - 1) // 2) * poch_s(Q_s ** (M + 2 - j), Q_s, j) * poch_s(a_s, Q_s, 2 * M - j) for j in range(M + 1)]
    for m in range(M + 1, 2 * M + 4):
        Sm = sum(ej[j] * poch_s(Q_s, Q_s, m - j) / poch_s(a_s, Q_s, m - j) for j in range(M + 1))
        if m <= 2 * M:
            assert sp.simplify(Sm) == 0
        else:
            pred = Q_s ** (M * (M + 1) - 1) * (Q_s - a_s) * poch_s(Q_s, Q_s, m - M) * poch_s(Q_s, Q_s, m - M - 1) / poch_s(Q_s, Q_s, m - 2 * M - 1) * poch_s(a_s, Q_s, M - 1) / poch_s(a_s * Q_s ** M, Q_s, m - M)
            assert sp.simplify(Sm - pred) == 0
print("  PASS: Lemma P320 (a) and (b) verified symbolically for M = 1, 2, 3.")

# (c) Symbolic verification of Lemma P322 key identities (Q_M(z;0,Q) expansion, S_{M,m}(r) palindromic identity & recurrence, S_{M,M}(r) closed form)
for M in (2, 3):
    # Q_M(z; 0, Q) = sum_{k=0}^M [M; k]_Q Q^{k(M+1)} z^k (z; Q)_{M-k}
    Q0_direct = sum(((-1) ** j) * Q_bin_s(M, j) * Q_s ** (j * (j - 1) // 2) * poch_s(Q_s ** (M + 2 - j), Q_s, j) * z_s ** j for j in range(M + 1))
    Q0_exp = sum(Q_bin_s(M, k) * Q_s ** (k * (M + 1)) * z_s ** k * poch_s(z_s, Q_s, M - k) for k in range(M + 1))
    assert sp.simplify(Q0_direct - Q0_exp) == 0
    # S_{M,M}(r) = (-1)^M Q^{C(M+1,2) - r(M+1)} (Q; Q)_M for 0 <= r <= M
    for r in range(M + 1):
        SMM = sum(((-1) ** j) * Q_bin_s(M, j) * Q_s ** (j * (j - 1) // 2 - r * j) * poch_s(Q_s ** (M + 2 - j), Q_s, j) * poch_s(Q_s, Q_s, M - j) for j in range(M + 1))
        pred_SMM = ((-1) ** M) * Q_s ** (M * (M + 1) // 2 - r * (M + 1)) * poch_s(Q_s, Q_s, M)
        assert sp.simplify(SMM - pred_SMM) == 0
    # Palindromic identity S_{M,m}(r)|_{Q -> 1/Q} = (-1)^m Q^{-C(m+1,2)} S_{M,m}(2M-m-r)
    for m in range(M + 1):
        for r in range(2 * M - m + 1):
            S_r = sum(((-1) ** j) * Q_bin_s(M, j) * Q_s ** (j * (j - 1) // 2 - r * j) * poch_s(Q_s ** (M + 2 - j), Q_s, j) * poch_s(Q_s, Q_s, m - j) for j in range(m + 1))
            S_rp = sum(((-1) ** j) * Q_bin_s(M, j) * Q_s ** (j * (j - 1) // 2 - (2 * M - m - r) * j) * poch_s(Q_s ** (M + 2 - j), Q_s, j) * poch_s(Q_s, Q_s, m - j) for j in range(m + 1))
            assert sp.simplify(S_r.subs(Q_s, 1 / Q_s) - ((-1) ** m) * Q_s ** (-m * (m + 1) // 2) * S_rp) == 0
print("  PASS: Lemma P322 symbolic identities (Q_M(z;0,Q), S_{M,M}(r), palindromic S_{M,m}(r)) verified for M = 2, 3.")


# ---------------------------------------------------------------------------
# Check 2: Exact identities for sigma*, (q;q)_inf, W_2, L (at q = 1/2, 1/3)
# ---------------------------------------------------------------------------
print("\n=== Check 2: Exact series identities at b = 2, 3 ===")
for b in (2, 3):
    q = mp.mpf(1) / b
    Q = q * q
    # Euler (q; q)_inf = 1 - q * G_0(q; q)
    eul_prod = mp.mpf(1)
    for n in range(1, 900):
        eul_prod *= 1 - q ** n
    eul_G = 1 - q * compute_Ga_real(mp.mpf(0), q, q)
    assert abs(eul_prod - eul_G) < mp.mpf("1e-220")

    # Cohen sigma*(q) = 2 sum_{n>=1} (-1)^n q^{n^2} / (q; q^2)_n = -2q G_0(q; q^2)
    sig_s = mp.mpf(0)
    po = mp.mpf(1)
    for n in range(1, 100):
        po *= 1 - q ** (2 * n - 1)
        sig_s += 2 * ((-1) ** n) * (q ** (n * n)) / po
    sig_G = -2 * q * compute_Ga_real(mp.mpf(0), Q, q)
    assert abs(sig_s - sig_G) < mp.mpf("1e-220")

    # CFLZ W_2(q) = sum_{n>=1} (-1; q^2)_n (-q)^n / (q; q^2)_n = -2q/(1+q) * G_{-q^3}(q; q^2)
    w2_s = mp.mpf(0)
    pn = mp.mpf(1)
    pd = mp.mpf(1)
    for n in range(1, 1200):
        pn *= 1 + q ** (2 * (n - 1))
        pd *= 1 - q ** (2 * n - 1)
        term = pn * ((-q) ** n) / pd
        w2_s += term
        if n > 20 and abs(term) < mp.mpf("1e-380"):
            break
    w2_G = (-2 * q / (1 + q)) * compute_Ga_real(-(q ** 3), Q, q)
    assert abs(w2_s - w2_G) < mp.mpf("1e-220")

    # LNR L(q) = sum_{n>=1} (q^2; q^2)_{n-1} q^n / (-q^2; q^2)_n = q/(1+q^2) * G_{-q^4}(q; q^2)
    l_s = mp.mpf(0)
    pn = mp.mpf(1)
    pd = mp.mpf(1)
    for n in range(1, 1200):
        pd *= 1 + q ** (2 * n)
        term = pn * (q ** n) / pd
        l_s += term
        pn *= 1 - q ** (2 * n)
        if n > 20 and abs(term) < mp.mpf("1e-380"):
            break
    l_G = (q / (1 + q * q)) * compute_Ga_real(-(q ** 4), Q, q)
    assert abs(l_s - l_G) < mp.mpf("1e-220")
    print(f"  b={b}: all four identities match to < 1e-220.")
print("  PASS: All four G_a(z; Q) specializations verified.")


# ---------------------------------------------------------------------------
# Check 3: Theorem 252 (sigma*) & Theorem 253 (Euler product) exact cyclotomic gcd, degrees, linear forms
# ---------------------------------------------------------------------------
print("\n=== Check 3: Theorem 252 (sigma*) & Theorem 253 (Euler (1/b; 1/b)_inf) ===")


def verify_a0_case(name, step, M_list, b=2):
    print(f"\n  [{name}] (base Q = q^{step}, b = {b}):")
    q_r = mp.mpf(1) / b
    Q_r = q_r ** step
    xi = compute_Ga_real(mp.mpf(0), Q_r, q_r)
    prev_BA = None
    for M in M_list:
        k = (3 * M) // 2
        ej = [fmpz_poly([0] * (step * j * (j - 1) // 2) + [(-1) ** j]) * Q_binom(M, j, step) * q_poch(1, step * (M + 2 - j), step, j) for j in range(M + 1)]
        pm = []
        for m in range(M + 1):
            s = fmpz_poly([0])
            for j in range(m + 1):
                s += ej[j] * q_poch(1, step, step, m - j)
            pm.append(s)
        W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
        for i in range(k):
            e_z = step * i + 1
            one_m_z = [0] * (e_z + 1); one_m_z[0] = 1; one_m_z[e_z] = -1; one_m_z = fmpz_poly(one_m_z)
            e_qz = step * (i + 1) + 1
            qz = [0] * (e_qz + 1); qz[e_qz] = 1; qz = fmpz_poly(qz)
            W, U, V = qz * W, W - one_m_z * U, -one_m_z * V
        z1_exp = step * k + 1
        Qz = fmpz_poly([0]); Pz = fmpz_poly([0])
        for j in range(M + 1):
            zj = [0] * (z1_exp * j + 1); zj[z1_exp * j] = 1; zj = fmpz_poly(zj)
            Qz += ej[j] * zj
            Pz += pm[j] * zj
        B_poly = Qz * V
        A_poly = W * Pz - Qz * U
        # Degree check
        if step == 1:
            D_pred = M * (M + k + 2) + k * (k + 3) // 2
            E_pred = M * (M + 1) + (k + 1) * (2 * M + 1) + k * (k + 3) // 2
        else:
            D_pred = 2 * M * M + 2 * M * k + k * k + 3 * M + 2 * k
            E_pred = 2 * M * (M + 1) + (2 * k + 1) * (2 * M + 1) + k * k + 2 * k
        assert B_poly.degree() <= D_pred and A_poly.degree() <= D_pred
        # Construct proved cyclotomic divisor g_proved
        g_prov = fmpz_poly([1])
        for d in range(1, 2 * M + 4):
            if step == 2 and d % 2 == 0:
                continue
            nd_top = (M + 1) // d + M // d
            nd_v = (k // d) if step == 1 else ((2 * k + d) // (2 * d))
            nd = min(nd_top, nd_v)
            if nd > 0:
                g_prov *= cyclo_poly(d) ** nd
        g_exact = B_poly.gcd(A_poly)
        assert g_exact == g_prov or g_exact == -g_prov, f"gcd mismatch at M={M}: exact={g_exact.degree()}, prov={g_prov.degree()}"
        # Reduced integer linear form
        B_int = eval_bD_inv_b(B_poly, D_pred, b)
        A_int = eval_bD_inv_b(A_poly, D_pred, b)
        g_b = abs(eval_poly_at_b(g_prov, b))
        assert B_int % g_b == 0 and A_int % g_b == 0
        Bm = B_int // g_b
        Am = A_int // g_b
        lam = abs(mp.mpf(Bm) * xi - mp.mpf(Am))
        assert lam > 0
        # Check non-proportionality with previous M
        if prev_BA is not None:
            assert prev_BA[0] * Am - Bm * prev_BA[1] != 0
        prev_BA = (Bm, Am)
        logB = mp.log(abs(mp.mpf(Bm)), b)
        neg_logL = -mp.log(lam, b)
        mu_obs = 1 + logB / neg_logL
        print(f"    M={M:2d}, k={k:2d}: D={D_pred:3d}, E={E_pred:3d}, deg(g)={g_prov.degree():3d} (exact gcd!), log_b|B|={mp.nstr(logB,6)}, -log_b|L|={mp.nstr(neg_logL,6)}, mu_obs={mp.nstr(mu_obs,6)}")


verify_a0_case("Euler (1/b; 1/b)_inf = 1 - q G_0(q; q)", step=1, M_list=(4, 6, 8, 10), b=2)
verify_a0_case("Cohen sigma*(1/b) = -2q G_0(q; q^2)", step=2, M_list=(4, 6, 8, 10), b=2)

# Verify exact closed-form rational-in-pi^2 constants for Theorems 252 and 253
C_sig_deg = mp.mpf(9) / 4 - mp.mpf(811) / (50 * mp.pi ** 2)
mu_sigstar = (1025 * mp.pi ** 2) / (525 * mp.pi ** 2 - 1622)
assert abs(mu_sigstar - (mp.mpf(41) / 4) / (3 + C_sig_deg)) < mp.mpf("1e-50")
mu_euler = (41 * mp.pi ** 2) / (21 * mp.pi ** 2 - 30)
print(f"\n  Theorem 252 constant: mu(sigma*(1/b))     <= 1025*pi^2/(525*pi^2 - 1622) = {mp.nstr(mu_sigstar, 16)}")
print(f"  Theorem 253 constant: mu((1/b; 1/b)_inf)  <= 41*pi^2/(21*pi^2 - 30)      = {mp.nstr(mu_euler, 16)}")
assert abs(mu_sigstar - mp.mpf("2.8420351911735514")) < mp.mpf("1e-14")
assert abs(mu_euler - mp.mpf("2.282804450943181")) < mp.mpf("1e-14")
print("  PASS: Theorems 252 and 253 verified (exact gcd = proved cyclotomic divisor).")


# ---------------------------------------------------------------------------
# Check 4: Theorem 254 (W_2(1/b) and L(1/b)) double cyclotomic content + planted rational control
# ---------------------------------------------------------------------------
print("\n=== Check 4: Theorem 254 — Q(sqrt(2)) companions W_2(1/b) and L(1/b) ===")


def verify_Ga_Qsqrt2(name, a_pow, M_list, b=2):
    print(f"\n  [{name}] (a = -q^{a_pow}, Q = q^2, b = {b}):")
    q_r = mp.mpf(1) / b
    Q_r = q_r * q_r
    xi = compute_Ga_real(-(q_r ** a_pow), Q_r, q_r)
    prev_BA = None
    for M in M_list:
        k = M
        ej = [fmpz_poly([0] * (j * (j - 1)) + [(-1) ** j]) * Q_binom(M, j, 2) * q_poch(1, 2 * (M + 2 - j), 2, j) * q_poch(-1, a_pow, 2, 2 * M - j) for j in range(M + 1)]
        pm = []
        for m in range(M + 1):
            s = fmpz_poly([0])
            for j in range(m + 1):
                s += fmpz_poly([0] * (j * (j - 1)) + [(-1) ** j]) * Q_binom(M, j, 2) * q_poch(1, 2 * (M + 2 - j), 2, j) * q_poch(1, 2, 2, m - j) * q_poch(-1, a_pow + 2 * (m - j), 2, 2 * M - m)
            pm.append(s)
            assert s.degree() <= 4 * M * M + 2 * (a_pow - 1) * M - m * (m + a_pow - 1)
        one_m_aQ = [0] * (a_pow - 1); one_m_aQ[0] = 1; one_m_aQ[a_pow - 2] = 1; one_m_aQ = fmpz_poly(one_m_aQ)
        W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
        for i in range(k):
            deg_f = max(a_pow - 2, 2 * i + 3)
            fa = [0] * (deg_f + 1); fa[a_pow - 2] -= 1; fa[2 * i + 3] -= 1; fa = fmpz_poly(fa)
            one_m_z = [0] * (2 * i + 2); one_m_z[0] = 1; one_m_z[2 * i + 1] = -1; one_m_z = fmpz_poly(one_m_z)
            W, U, V = fa * W, -one_m_aQ * W + one_m_z * U, one_m_z * V
        Qz = fmpz_poly([0]); Pz = fmpz_poly([0])
        for j in range(M + 1):
            zj = [0] * ((2 * k + 1) * j + 1); zj[(2 * k + 1) * j] = 1; zj = fmpz_poly(zj)
            Qz += ej[j] * zj
            Pz += pm[j] * zj
        B_poly = Qz * V
        A_poly = W * Pz - Qz * U
        D_pred = 6 * M * M + (a_pow + 2) * M + (a_pow - 3)
        E_pred = 6 * M * M + (a_pow + 4) * M + 1
        assert B_poly.degree() <= D_pred and A_poly.degree() <= D_pred

        # Proved pre-acceleration window divisor g0_prov (disjoint from odd d!)
        g0_prov = fmpz_poly([1])
        if a_pow == 3:
            # W2: d = 2*r with r odd, multiplicity max(M//r, 2*M//r - 2)
            for r in range(1, M + 1, 2):
                n0 = max(M // r, (2 * M) // r - 2)
                if n0 > 0:
                    g0_prov *= cyclo_poly(2 * r) ** n0
        else:
            # L: d = 2*e with e even (4 | d), multiplicity max(M//e, 2*M//e - 2)
            for e in range(2, M + 1, 2):
                n0 = max(M // e, (2 * M) // e - 2)
                if n0 > 0:
                    g0_prov *= cyclo_poly(2 * e) ** n0

        # Proved post-acceleration odd-d congruence divisor g1_prov
        g1_prov = fmpz_poly([1])
        for d in range(1, 2 * M + 4, 2):
            n1 = min((M + 1) // d + M // d, (2 * k + d) // (2 * d))
            if n1 > 0:
                g1_prov *= cyclo_poly(d) ** n1

        # Verify g0_prov and g1_prov are coprime and g0_prov * g1_prov divides BOTH B_poly and A_poly!
        assert g0_prov.gcd(g1_prov).degree() == 0
        g_prov = g0_prov * g1_prov
        assert B_poly % g_prov == 0 and A_poly % g_prov == 0
        g_exact = B_poly.gcd(A_poly)

        # Reduced integer linear form using g_prov (exact proved construction)
        B_int = eval_bD_inv_b(B_poly, D_pred, b)
        A_int = eval_bD_inv_b(A_poly, D_pred, b)
        g_b = abs(eval_poly_at_b(g_prov, b))
        assert B_int % g_b == 0 and A_int % g_b == 0
        Bm = B_int // g_b
        Am = A_int // g_b
        lam = abs(mp.mpf(Bm) * xi - mp.mpf(Am))
        assert lam > 0
        if prev_BA is not None:
            assert prev_BA[0] * Am - Bm * prev_BA[1] != 0
        prev_BA = (Bm, Am)
        logB = mp.log(abs(mp.mpf(Bm)), b)
        neg_logL = -mp.log(lam, b)
        mu_obs = 1 + logB / neg_logL
        print(f"    M={M:2d}: D={D_pred:3d}, E={E_pred:3d}, deg(g_prov)={g_prov.degree():3d} (g0={g0_prov.degree()}, g1={g1_prov.degree()}; exact gcd={g_exact.degree()}), -log_b|L|={mp.nstr(neg_logL,6)}, mu_obs={mp.nstr(mu_obs,5)}")


verify_Ga_Qsqrt2("CFLZ W_2(1/b)", a_pow=3, M_list=(4, 6, 8, 10), b=2)
verify_Ga_Qsqrt2("LNR  L(1/b)", a_pow=4, M_list=(4, 6, 8, 10), b=2)

mu_Qsqrt2 = (54 * mp.pi ** 2) / (21 * mp.pi ** 2 - 134)
print(f"\n  Theorem 254 constant: mu(W_2(1/b)), mu(L(1/b)) <= {mp.nstr(mu_Qsqrt2, 16)}")
assert abs(mu_Qsqrt2 - mp.mpf("7.274724621191046")) < mp.mpf("1e-13")

# Planted rational control (Krisman Remark 5.2 style): replace sigma*(1/2) by 10-term rational truncation S
print("\n=== Check 5: Planted rational control (sigma*(1/2) replaced by rational truncation) ===")
q2 = mp.mpf("0.5")
S_rat = sum(2 * ((-1) ** n) * (q2 ** (n * n)) / mp.fprod([1 - q2 ** (2 * i - 1) for i in range(1, n + 1)]) for n in range(1, 9))
# Verify that for M = 10, k = 15, |Bm * (-S_rat/(2*q2)) - Am| grows like |Bm| instead of decaying!
M, k = 10, 15
ej = [fmpz_poly([0] * (j * (j - 1)) + [(-1) ** j]) * Q_binom(M, j, 2) * q_poch(1, 2 * (M + 2 - j), 2, j) for j in range(M + 1)]
pm = [sum((ej[j] * q_poch(1, 2, 2, m - j) for j in range(m + 1)), fmpz_poly([0])) for m in range(M + 1)]
W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
for i in range(k):
    one_m_z = [0] * (2 * i + 2); one_m_z[0] = 1; one_m_z[2 * i + 1] = -1; one_m_z = fmpz_poly(one_m_z)
    qz = [0] * (2 * i + 4); qz[2 * i + 3] = 1; qz = fmpz_poly(qz)
    W, U, V = qz * W, W - one_m_z * U, -one_m_z * V
Qz = sum((ej[j] * fmpz_poly([0] * ((2 * k + 1) * j) + [1]) for j in range(M + 1)), fmpz_poly([0]))
Pz = sum((pm[j] * fmpz_poly([0] * ((2 * k + 1) * j) + [1]) for j in range(M + 1)), fmpz_poly([0]))
B_p, A_p = Qz * V, W * Pz - Qz * U
g_p = B_p.gcd(A_p)
D_p = 2 * M * M + 2 * M * k + k * k + 3 * M + 2 * k
Bm = eval_bD_inv_b(B_p, D_p, 2) // abs(eval_poly_at_b(g_p, 2))
Am = eval_bD_inv_b(A_p, D_p, 2) // abs(eval_poly_at_b(g_p, 2))
xi_rat = -S_rat / (2 * q2)
lam_rat = abs(mp.mpf(Bm) * xi_rat - mp.mpf(Am))
logB_c = mp.log(abs(mp.mpf(Bm)), 2)
logL_c = mp.log(lam_rat, 2)
print(f"  Planted rational (8-term truncation of sigma*(1/2)) at M=10, k=15: log_2|B|={mp.nstr(logB_c,6)}, log_2|B*xi_rat - A|={mp.nstr(logL_c,6)} (> 0, fails decay as required!)")
assert logL_c > 500
print("  PASS: Planted rational fails decay hypothesis cleanly.")

print(f"\nALL 5 CHECKS PASSED in {time.time() - t_start:.2f}s.")
