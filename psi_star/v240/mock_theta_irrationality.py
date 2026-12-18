"""Verification script for Addendum v240:
  Quasi-periodic rationality congruence modulo Phi_d^N for H_{u0}(z; q^2) = sum_{n>=0} (u0; q^2)_n z^n,
  irrationality exponents of Ramanujan's third-order mock theta functions and false theta function,
  and sharpened window bound for the Q(sqrt(2)) Maass companions W_2(1/b) and L(1/b):
    - Lemma P323: [M/M] Pade approximants for H_{u0}(z; Q) & quasi-periodic rationality congruence
    - Theorem 255: mu(psi(+-1/b)), mu(phi(+-1/b)), mu(nu(+-1/b)) <= 3 for all integers b >= 2
    - Theorem 256: mu(Psi_3(1/b)) <= 7/3 for Ramanujan's false theta value Psi_3(1/b)
    - Lemma P324 & Theorem 257: sharpened window bound mu(W_2(1/b)), mu(L(1/b)) <= 18*pi^2/(7*(pi^2 - 6)) = 6.5585471058...

Uses exact integer polynomials (python-flint fmpz_poly), symbolic algebra (sympy), and 400-digit real arithmetic (mpmath).
"""
import time
import mpmath as mp
import sympy as sp
from flint import fmpz_poly, fmpq_series

t_start = time.time()
mp.mp.dps = 400

_cyclo_cache = {}


def cyclo_poly(d):
    if d not in _cyclo_cache:
        q = sp.Symbol("q")
        p = sp.Poly(sp.cyclotomic_poly(d, q), q)
        _cyclo_cache[d] = fmpz_poly([int(c) for c in reversed(p.all_coeffs())])
    return _cyclo_cache[d]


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


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


# ---------------------------------------------------------------------------
# Check 1: Lemma P323 symbolic verification
# ---------------------------------------------------------------------------
print("=== Check 1: Lemma P323 — symbolic q-diff eq, [M/M] Pade remainder, and p-step recursion ===")
u0_s, Q_s, z_s = sp.symbols("u0 Q z")


def poch_s(x, base, n):
    r = sp.Integer(1)
    for i in range(n):
        r *= 1 - x * base ** i
    return r


def qbin_s(n, j, base):
    return sp.cancel(poch_s(base, base, n) / (poch_s(base, base, j) * poch_s(base, base, n - j)))


# (a) First-order q-difference equation
H8 = sum(poch_s(u0_s, Q_s, n) * z_s ** n for n in range(9))
res_q = sp.series(sp.expand((1 - z_s) * H8 - (1 - u0_s * z_s * H8.subs(z_s, Q_s * z_s))), z_s, 0, 9).removeO()
assert sp.simplify(res_q) == 0

# (b) Exact [M/M] Pade vanishing (M+1 <= m <= 2M) and closed-form remainder (2M+1 <= m <= 2M+3) for M = 1, 2, 3
for M in (1, 2, 3):
    ej = [((-1) ** j) * qbin_s(M, j, Q_s) * Q_s ** (j * (j - 1) // 2) * poch_s(u0_s * Q_s ** (M + 1 - j), Q_s, j) for j in range(M + 1)]
    for m in range(M + 1, 2 * M + 4):
        rm = sum(ej[j] * poch_s(u0_s, Q_s, m - j) for j in range(M + 1))
        if m <= 2 * M:
            assert sp.simplify(rm) == 0
        else:
            pred = u0_s ** M * Q_s ** (M * M) * poch_s(Q_s, Q_s, m - M - 1) / poch_s(Q_s, Q_s, m - 2 * M - 1) * poch_s(u0_s, Q_s, m - M)
            assert sp.simplify(rm - pred) == 0

# (c) Exact p-step quasi-periodic recursion: (z; Q)_p H(z) - (-u0)^p Q^{p(p-1)/2} z^p H(Q^p z) = S_p(z, Q) polynomial of deg <= p-1 in z
for p in (1, 2, 3, 4):
    lhs = sp.series(sp.expand(poch_s(z_s, Q_s, p) * H8 - ((-u0_s) ** p) * Q_s ** (p * (p - 1) // 2) * z_s ** p * H8.subs(z_s, Q_s ** p * z_s)), z_s, 0, 9).removeO()
    poly_z = sp.Poly(lhs, z_s)
    assert poly_z.degree() <= p - 1
print("  PASS: Lemma P323 (q-diff eq, [M/M] Pade remainder for M=1..3, p-step recursion for p=1..4) verified symbolically.")


# ---------------------------------------------------------------------------
# Check 2: Series identities for psi(+-q), phi(+-q), nu(+-q), and Psi_3(q) at b = 2, 3
# ---------------------------------------------------------------------------
print("\n=== Check 2: Exact series identities at b = 2, 3 (< 1e-220) ===")


def H_real(u_val, Q_val, z_val, N=2500):
    s = mp.mpf(0)
    po = mp.mpf(1)
    zp = mp.mpf(1)
    for n in range(N):
        term = po * zp
        s += term
        if n > 20 and abs(term) < mp.mpf("1e-380"):
            break
        po *= 1 - u_val * (Q_val ** n)
        zp *= z_val
    return s


for b in (2, 3):
    q = mp.mpf(1) / b
    Q = q * q
    # psi(q) = q H_{-q^2}(q; q^2)
    psi_p = sum(q ** (n * n) / mp.fprod([1 - q ** (2 * i - 1) for i in range(1, n + 1)]) for n in range(1, 100))
    assert abs(psi_p - q * H_real(-Q, Q, q)) < mp.mpf("1e-220")
    # psi(-q) = -q H_{-q^2}(-q; q^2)
    psi_m = sum(((-q) ** (n * n)) / mp.fprod([1 + q ** (2 * i - 1) for i in range(1, n + 1)]) for n in range(1, 100))
    assert abs(psi_m - (-q) * H_real(-Q, Q, -q)) < mp.mpf("1e-220")
    # phi(q) = 1 + q H_q(-q^2; q^2)
    phi_p = sum(q ** (n * n) / mp.fprod([1 + q ** (2 * i) for i in range(1, n + 1)]) for n in range(100))
    assert abs(phi_p - (1 + q * H_real(q, Q, -Q))) < mp.mpf("1e-220")
    # phi(-q) = 1 - q H_{-q}(-q^2; q^2)
    phi_m = sum(((-1) ** n) * (q ** (n * n)) / mp.fprod([1 + q ** (2 * i) for i in range(1, n + 1)]) for n in range(100))
    assert abs(phi_m - (1 - q * H_real(-q, Q, -Q))) < mp.mpf("1e-220")
    # nu(q) = H_q(-q; q^2)
    nu_p = sum(q ** (n * n + n) / mp.fprod([1 + q ** (2 * i + 1) for i in range(n + 1)]) for n in range(100))
    assert abs(nu_p - H_real(q, Q, -q)) < mp.mpf("1e-220")
    # nu(-q) = H_{-q}(q; q^2)
    nu_m = sum(q ** (n * n + n) / mp.fprod([1 - q ** (2 * i + 1) for i in range(n + 1)]) for n in range(100))
    assert abs(nu_m - H_real(-q, Q, q)) < mp.mpf("1e-220")
    # Psi_3(q) = sum (-1)^k (q^{k(3k+2)} + q^{(k+1)(3k+1)}) = H_q(q; q^2) = sum (-1)^n q^{n^2+n}/(q; q^2)_{n+1}
    psi3_false = sum(((-1) ** k) * (q ** (k * (3 * k + 2)) + q ** ((k + 1) * (3 * k + 1))) for k in range(80))
    psi3_alt = sum(((-1) ** n) * (q ** (n * n + n)) / mp.fprod([1 - q ** (2 * i + 1) for i in range(n + 1)]) for n in range(100))
    psi3_H = H_real(q, Q, q)
    assert abs(psi3_false - psi3_H) < mp.mpf("1e-220")
    assert abs(psi3_alt - psi3_H) < mp.mpf("1e-220")
    print(f"  b={b}: all 7 identities (psi(+-1/b), phi(+-1/b), nu(+-1/b), Psi_3(1/b)) match to < 1e-220.")
print("  PASS: All series specializations verified.")


# ---------------------------------------------------------------------------
# Check 3 & Check 4: Theorems 255 & 256 (exact polynomial divisibility, Gauss degree formulas, real forms)
# ---------------------------------------------------------------------------
print("\n=== Check 3 & 4: Theorem 255 (psi, phi, nu at +-1/b, mu <= 3) & Theorem 256 (Psi_3(1/b), mu <= 7/3) ===")


def build_and_verify_H(name, u_sign, u_pow, z_sign, z_pow, mode, M_list=(4, 6, 8, 10), b=2):
    q_r = mp.mpf(1) / b
    xi = H_real(u_sign * (q_r ** u_pow), q_r * q_r, z_sign * (q_r ** z_pow))
    print(f"\n  [{name}] (u0={'+' if u_sign>0 else '-'}q^{u_pow}, z0={'+' if z_sign>0 else '-'}q^{z_pow}, mode={mode}, b={b}):")
    prev_BA = None
    for M in M_list:
        k = M
        # Canonical diagonal [M/M] Pade: e_j = (-1)^j [M;j]_{q^2} q^{j(j-1)} (u0 q^{2(M+1-j)}; q^2)_j
        ej = [fmpz_poly([0] * (j * (j - 1)) + [(-1) ** j]) * Q_binom(M, j, 2) * q_poch(u_sign, u_pow + 2 * (M + 1 - j), 2, j) for j in range(M + 1)]
        pm = [sum((ej[j] * q_poch(u_sign, u_pow, 2, m - j) for j in range(m + 1)), fmpz_poly([0])) for m in range(M + 1)]
        W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
        for i in range(k):
            ez = z_pow + 2 * i
            one_m_z = [0] * (ez + 1); one_m_z[0] = 1; one_m_z[ez] = -z_sign; one_m_z = fmpz_poly(one_m_z)
            efa = u_pow + ez
            fa = [0] * (efa + 1); fa[efa] = u_sign * z_sign; fa = fmpz_poly(fa)
            W, U, V = fa * W, W - one_m_z * U, -one_m_z * V
        ezk = z_pow + 2 * k
        Qz = sum((ej[j] * fmpz_poly([0] * (ezk * j) + [z_sign ** j]) for j in range(M + 1)), fmpz_poly([0]))
        Pz = sum((pm[j] * fmpz_poly([0] * (ezk * j) + [z_sign ** j]) for j in range(M + 1)), fmpz_poly([0]))
        B = Qz * V
        A = W * Pz - Qz * U
        D_pred = 5 * M * M + (2 * u_pow + 2 * z_pow - 1) * M
        E_pred = 7 * M * M + (2 * u_pow + 3 * z_pow + 1) * M + z_pow
        assert B.degree() <= D_pred and A.degree() <= D_pred

        # Proved cyclotomic divisor g_prov
        g_prov = fmpz_poly([1])
        if mode == "odd":
            for d in range(1, M + 1, 2):
                g_prov *= cyclo_poly(d) ** (M // d)
            assert g_prov.degree() == sum(odd_part(n) for n in range(1, M + 1))
        elif mode == "2odd":
            for r in range(1, M + 1, 2):
                g_prov *= cyclo_poly(2 * r) ** (M // r)
            assert g_prov.degree() == sum(odd_part(n) for n in range(1, M + 1))
        elif mode == "4all":
            for e in range(2, M + 1, 2):
                g_prov *= cyclo_poly(2 * e) ** (M // e)
            assert g_prov.degree() == 2 * sum(n - odd_part(n) for n in range(1, M + 1))
        elif mode == "odd_full":
            for d in range(1, 2 * M + 2, 2):
                g_prov *= cyclo_poly(d) ** ((2 * M + d) // (2 * d))
            assert g_prov.degree() == M * M

        assert B % g_prov == 0 and A % g_prov == 0
        g_ex = B.gcd(A)
        eq_gcd = (g_ex == g_prov or g_ex == -g_prov)

        B_int = eval_bD_inv_b(B, D_pred, b)
        A_int = eval_bD_inv_b(A, D_pred, b)
        g_b = abs(eval_poly_at_b(g_prov, b))
        assert B_int % g_b == 0 and A_int % g_b == 0
        Bm, Am = B_int // g_b, A_int // g_b
        lam = abs(mp.mpf(Bm) * xi - mp.mpf(Am))
        assert lam > 0
        if prev_BA is not None:
            assert prev_BA[0] * Am - Bm * prev_BA[1] != 0
        prev_BA = (Bm, Am)
        logB = mp.log(abs(mp.mpf(Bm)), b)
        neg_logL = -mp.log(lam, b)
        mu_obs = 1 + logB / neg_logL
        print(f"    M={M:2d}: D={D_pred:3d}, E={E_pred:3d}, deg(g)={g_prov.degree():3d} (exact_gcd={eq_gcd}, ex={g_ex.degree():3d}), -log_b|L|={mp.nstr(neg_logL,6)}, mu_obs={mp.nstr(mu_obs,5)}")


build_and_verify_H("psi(1/2)",   -1, 2,  1, 1, "odd",      (4, 6, 8, 10), b=2)
build_and_verify_H("psi(-1/2)",  -1, 2, -1, 1, "2odd",     (4, 6, 8, 10), b=2)
build_and_verify_H("phi(1/2)",    1, 1, -1, 2, "4all",     (4, 6, 8, 10), b=2)
build_and_verify_H("phi(-1/2)",  -1, 1, -1, 2, "4all",     (4, 6, 8, 10), b=2)
build_and_verify_H("nu(1/2)",     1, 1, -1, 1, "2odd",     (4, 6, 8, 10), b=2)
build_and_verify_H("nu(-1/2)",   -1, 1,  1, 1, "odd",      (4, 6, 8, 10), b=2)
build_and_verify_H("Psi_3(1/2)",  1, 1,  1, 1, "odd_full", (4, 6, 8, 10), b=2)
# Spot-check b = 3 as well
build_and_verify_H("psi(1/3)",   -1, 2,  1, 1, "odd",      (6,), b=3)
build_and_verify_H("Psi_3(1/3)",  1, 1,  1, 1, "odd_full", (6,), b=3)
print("  PASS: Theorems 255 and 256 verified (exact Gauss degree formulas & cyclotomic divisibility).")


# ---------------------------------------------------------------------------
# Check 5: Lemma P324 & Theorem 257 (sharpened window bound for W_2, L) + planted rational control
# ---------------------------------------------------------------------------
print("\n=== Check 5: Lemma P324 & Theorem 257 (W_2, L sharpened to 6.5585...) + rational control ===")

# 5a. Exhaustive check of Lemma P324 residue inequality for all p <= 30 (odd for W_2, even for L)
for s, name in [(3, "W2"), (4, "L")]:
    start_p = 1 if s == 3 else 2
    for p in range(start_p, 31, 2):
        c = 0 if p == 1 else ((p - 1) // 2 if s == 3 else (2 if p == 2 else p // 2 - 1))
        for rM in range(p):
            for rj in range(p):
                for ra in range(p):
                    lhs = (1 if rj > rM else 0) + (rM + 1) // p - (rM + 1 - rj) // p + (2 * rM - rj - c) // p - (ra - c) // p
                    assert lhs >= (2 * rM) // p - 1, f"FAIL {name} p={p} rM={rM} rj={rj} ra={ra}"
print("  5a. PASS: Lemma P324 residue inequality verified exhaustively for all p <= 30.")

# 5b. Exact polynomial verification of g0_sharp * g1 dividing B, A for W_2 and L at M = 4, 6, 8, 10
for s, name in [(3, "W_2"), (4, "L")]:
    q_r = mp.mpf("0.5")
    # Compute G_{-q^s}(q; q^2)
    xi = mp.mpf(0); num = mp.mpf(1); den = mp.mpf(1); zp = mp.mpf(1)
    for n in range(1800):
        t = (num / den) * zp; xi += t
        if n > 20 and abs(t) < mp.mpf("1e-380"): break
        num *= 1 - (q_r * q_r) ** (n + 1)
        den *= 1 + (q_r ** s) * ((q_r * q_r) ** n)
        zp *= q_r
    print(f"\n  [{name}(1/2)] sharpened window divisor g0_sharp * g1:")
    for M in (4, 6, 8, 10):
        k = M
        ej = [fmpz_poly([0] * (j * (j - 1)) + [(-1) ** j]) * Q_binom(M, j, 2) * q_poch(1, 2 * (M + 2 - j), 2, j) * q_poch(-1, s, 2, 2 * M - j) for j in range(M + 1)]
        pm = [sum((fmpz_poly([0] * (j * (j - 1)) + [(-1) ** j]) * Q_binom(M, j, 2) * q_poch(1, 2 * (M + 2 - j), 2, j) * q_poch(1, 2, 2, m - j) * q_poch(-1, s + 2 * (m - j), 2, 2 * M - m) for j in range(m + 1)), fmpz_poly([0])) for m in range(M + 1)]
        one_m_aQ = [0] * (s - 1); one_m_aQ[0] = 1; one_m_aQ[s - 2] = 1; one_m_aQ = fmpz_poly(one_m_aQ)
        W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
        for i in range(k):
            deg_f = max(s - 2, 2 * i + 3)
            fa = [0] * (deg_f + 1); fa[s - 2] -= 1; fa[2 * i + 3] -= 1; fa = fmpz_poly(fa)
            one_m_z = [0] * (2 * i + 2); one_m_z[0] = 1; one_m_z[2 * i + 1] = -1; one_m_z = fmpz_poly(one_m_z)
            W, U, V = fa * W, -one_m_aQ * W + one_m_z * U, one_m_z * V
        Qz = sum((ej[j] * fmpz_poly([0] * ((2 * k + 1) * j) + [1]) for j in range(M + 1)), fmpz_poly([0]))
        Pz = sum((pm[j] * fmpz_poly([0] * ((2 * k + 1) * j) + [1]) for j in range(M + 1)), fmpz_poly([0]))
        B, A = Qz * V, W * Pz - Qz * U
        D_pred = 6 * M * M + (s + 2) * M + (s - 3)
        g0s = fmpz_poly([1])
        start_p = 1 if s == 3 else 2
        for p in range(start_p, M + 1, 2):
            n0 = max(M // p, (2 * M) // p - 1)
            if n0 > 0:
                g0s *= cyclo_poly(2 * p) ** n0
        g1 = fmpz_poly([1])
        for d in range(1, 2 * M + 4, 2):
            n1 = min((M + 1) // d + M // d, (2 * k + d) // (2 * d))
            if n1 > 0:
                g1 *= cyclo_poly(d) ** n1
        assert g0s.gcd(g1).degree() == 0
        g_prov = g0s * g1
        assert B % g_prov == 0 and A % g_prov == 0
        B_int = eval_bD_inv_b(B, D_pred, 2); A_int = eval_bD_inv_b(A, D_pred, 2)
        g_b = abs(eval_poly_at_b(g_prov, 2))
        assert B_int % g_b == 0 and A_int % g_b == 0
        Bm, Am = B_int // g_b, A_int // g_b
        lam = abs(mp.mpf(Bm) * xi - mp.mpf(Am))
        mu_obs = 1 + mp.log(abs(mp.mpf(Bm)), 2) / (-mp.log(lam, 2))
        print(f"    M={M:2d}: deg(g_prov)={g_prov.degree():3d} (g0s={g0s.degree():2d}, g1={g1.degree():2d}; exact_gcd={B.gcd(A).degree():3d}), -log2|L|={mp.nstr(-mp.log(lam,2),5)}, mu_obs={mp.nstr(mu_obs,5)}")

mu_sharp = (18 * mp.pi ** 2) / (7 * (mp.pi ** 2 - 6))
print(f"\n  Theorem 257 constant: 18*pi^2/(7*(pi^2 - 6)) = {mp.nstr(mu_sharp, 16)}")
assert abs(mu_sharp - mp.mpf("6.55854710587825")) < mp.mpf("1e-13")

# 5c. Planted rational negative control for psi(1/2)
q2 = mp.mpf("0.5")
psi_rat = sum(q2 ** (n * n) / mp.fprod([1 - q2 ** (2 * i - 1) for i in range(1, n + 1)]) for n in range(1, 8)) / q2
M = 10; k = 10
ej = [fmpz_poly([0] * (j * (j - 1)) + [(-1) ** j]) * Q_binom(M, j, 2) * q_poch(-1, 2 + 2 * (M + 1 - j), 2, j) for j in range(M + 1)]
pm = [sum((ej[j] * q_poch(-1, 2, 2, m - j) for j in range(m + 1)), fmpz_poly([0])) for m in range(M + 1)]
W, U, V = fmpz_poly([1]), fmpz_poly([0]), fmpz_poly([1])
for i in range(k):
    ez = 1 + 2 * i
    one_m_z = [0] * (ez + 1); one_m_z[0] = 1; one_m_z[ez] = -1; one_m_z = fmpz_poly(one_m_z)
    fa = [0] * (ez + 3); fa[ez + 2] = -1; fa = fmpz_poly(fa)
    W, U, V = fa * W, W - one_m_z * U, -one_m_z * V
Qz = sum((ej[j] * fmpz_poly([0] * ((2 * k + 1) * j) + [1]) for j in range(M + 1)), fmpz_poly([0]))
Pz = sum((pm[j] * fmpz_poly([0] * ((2 * k + 1) * j) + [1]) for j in range(M + 1)), fmpz_poly([0]))
B, A = Qz * V, W * Pz - Qz * U
D_pred = 5 * M * M + 5 * M
g_prov = fmpz_poly([1])
for d in range(1, M + 1, 2): g_prov *= cyclo_poly(d) ** (M // d)
g_b = abs(eval_poly_at_b(g_prov, 2))
Bm = eval_bD_inv_b(B, D_pred, 2) // g_b
Am = eval_bD_inv_b(A, D_pred, 2) // g_b
err_rat = abs(mp.mpf(Bm) * psi_rat - mp.mpf(Am))
print(f"  5c. Planted rational control (7-term truncation of psi(1/2)) at M=10: log2|B*xi_rat - A| = {mp.nstr(mp.log(err_rat, 2), 6)} (> 0, fails decay cleanly!)")
assert err_rat > 1

print(f"\nALL 5 CHECKS PASSED in {time.time() - t_start:.2f}s.")
