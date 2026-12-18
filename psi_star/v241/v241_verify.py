"""Verification script for Addendum v241:
  - Lemma P325: mod-5 ordered-sum vanishing, base case N_{5r}, N'_{5r} in R_r[pi],
    and inductive step N_{5^a r}, N'_{5^a r} in R_r[pi]
  - Theorem 258: exact p_5-adic valuation v_{p_5}(S'_{m-1}(1; zeta)) = 2*5^{a-1} - 1
    and v_{p_5}(T'_m(1; zeta)) = 2*5^{a-1} - 1 for all odd m = 5^a r (a >= 1, 5 nmid r),
    resolving Observation M99 of v237 unconditionally
  - Theorem 259: complete radial asymptotic of psi_0(zeta e^{-t}) = q F(q; q)
    at every root of unity (all odd and all even m), including the direct v234
    evaluation of |y A(h/m; zeta)| for 5 | m, h == +-2 (mod 5)
"""

import math
import time
import sympy as sp
import mpmath as mp


def check_1_ordered_sums_and_K_identity():
    """Check 1: Lemma P325(a) (all ordered sums with k + sum a_i <= 4 vanish mod 5)
    and Lemma P325(b) (coordinate-free matrix identity for K_r in M_2(F_5) for
    arbitrary nilpotent U, traceless B, and arbitrary C).
    """
    print("=== Check 1: Lemma P325(a) ordered sums and P325(b) K_r matrix identity ===")

    # 1a. Exhaustive check of all k >= 1 and a_1,...,a_k >= 0 with k + sum(a_i) <= 4
    def gen_tuples(k, max_sum):
        if k == 0:
            yield ()
            return
        for a in range(max_sum + 1):
            for rest in gen_tuples(k - 1, max_sum - a):
                yield (a,) + rest

    def ordered_sum_mod5(exps):
        k = len(exps)
        def rec(idx, upper):
            if idx == k:
                return 1
            tot = 0
            a = exps[idx]
            for j in range(k - 1 - idx, upper):
                val = 1 if a == 0 else pow(j, a, 5)
                tot = (tot + val * rec(idx + 1, j)) % 5
            return tot
        return rec(0, 5)

    checked = 0
    for k in range(1, 5):
        for exps in gen_tuples(k, 4 - k):
            s = ordered_sum_mod5(exps)
            assert s == 0, f"Failed for {exps}: got {s}"
            checked += 1
    print(f"  1a. All {checked} ordered-sum tuples with k + sum(a_i) <= 4 vanish mod 5: PASS")

    # Also verify the k = 2 (m = 4) column sums sum_{4>=i1>i2>i3>i4>=0} i_p == -p (mod 5)
    col_sums = [0, 0, 0, 0]
    for omit in range(5):
        tup = [j for j in range(4, -1, -1) if j != omit]
        for p in range(4):
            col_sums[p] = (col_sums[p] + tup[p]) % 5
    for p in range(1, 5):
        assert col_sums[p - 1] == (-p) % 5, f"col_sum[{p}] = {col_sums[p-1]}"
    print(f"  1b. Length-4 column sums mod 5 = {col_sums} == [-1,-2,-3,-4] mod 5: PASS")

    # 1c. Symbolic check of K_r = -r*t_B*(U*B) + (-r*t_B^2 + 2*t_B*t_C)*U + 3*r*t_B^2*I in M_2(F_5)
    x, y, b1, b2, b3, c1, c2, c3, c4, r = sp.symbols("x y b1 b2 b3 c1 c2 c3 c4 r")
    vars_all = (x, y, b1, b2, b3, c1, c2, c3, c4, r)
    U = sp.Matrix([[x * y, x**2], [-y**2, -x * y]])
    assert U * U == sp.zeros(2)
    B = sp.Matrix([[b1, b2], [b3, -b1]])
    C = sp.Matrix([[c1, c2], [c3, c4]])

    def Apow(k):
        return pow(3, k, 5) * sp.eye(2) + (k * pow(3, (k - 1) % 4, 5)) * U

    def mod5(M):
        return M.applyfunc(
            lambda expr: sp.Poly(sp.expand(expr), *vars_all, modulus=5).as_expr()
        )

    # Verify linear sums sum_{j=0}^4 j^s A^{4-j} M A^j == 0 mod 5 for s = 0, 1
    for s in (0, 1):
        S_lin = sp.zeros(2)
        for j in range(5):
            S_lin += (j**s) * Apow(4 - j) * C * Apow(j)
        assert mod5(S_lin) == sp.zeros(2), f"Linear sum s={s} did not vanish mod 5"

    # Compute exact [eps^1 pi^1] double sum K
    K = sp.zeros(2)
    for j1 in range(5):
        for j2 in range(j1):
            K += Apow(4 - j1) * B * Apow(j1 - j2 - 1) * (j2 * r * B + C) * Apow(j2)
            K += Apow(4 - j1) * (j1 * r * B + C) * Apow(j1 - j2 - 1) * B * Apow(j2)
    K = mod5(K)

    tB = sp.expand((U * B).trace())
    tC = sp.expand((U * C).trace())
    K_formula = mod5(
        -r * tB * (U * B) + (-r * tB**2 + 2 * tB * tC) * U + 3 * r * tB**2 * sp.eye(2)
    )
    assert mod5(K - K_formula) == sp.zeros(2), "K_r formula mismatch!"
    print("  1c. Coordinate-free K_r matrix identity (arbitrary tr(C)) in M_2(F_5): PASS")


def poly_add_mod5(a, b):
    n = max(len(a), len(b))
    res = [( (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) ) % 5 for i in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mul_mod5(a, b, mod_poly):
    # Multiply two polys in F_5[z] and reduce modulo monic mod_poly
    prod = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    prod[i + j] = (prod[i + j] + ai * bj) % 5
    d = len(mod_poly) - 1
    while len(prod) - 1 >= d:
        c = prod[-1]
        if c:
            shift = len(prod) - 1 - d
            for i in range(d + 1):
                prod[shift + i] = (prod[shift + i] - c * mod_poly[i]) % 5
        prod.pop()
    while len(prod) > 1 and prod[-1] == 0:
        prod.pop()
    return prod if prod else [0]


def poly_scale_mod5(a, s):
    s %= 5
    if s == 0:
        return [0]
    res = [(c * s) % 5 for c in a]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def series_add(A, B, prec):
    return [poly_add_mod5(A[i], B[i]) for i in range(prec)]


def series_mul(A, B, prec, mod_poly):
    out = [[0] for _ in range(prec)]
    for i in range(prec):
        if A[i] == [0]:
            continue
        for j in range(prec - i):
            if B[j] == [0]:
                continue
            out[i + j] = poly_add_mod5(out[i + j], poly_mul_mod5(A[i], B[j], mod_poly))
    return out


def cyclotomic_mod5(r):
    z = sp.Symbol("z")
    p = sp.Poly(sp.cyclotomic_poly(r, z), z, modulus=5)
    deg = p.degree()
    coeffs = [int(p.nth(i)) % 5 for i in range(deg + 1)]
    assert coeffs[-1] == 1
    return coeffs


def compute_N_and_Nprime_mod5(m, r, prec):
    """Compute N_m(1; q) and N'_m(1; q) in M_2(R_r[pi]/(pi^prec)),
    where R_r = F_5[z]/(Phi_r(z)) and q = z*(1 + pi).
    Uses direct transfer-matrix product M_m ... M_1 over R_r[pi]/(pi^prec).
    """
    mod_poly = cyclotomic_mod5(r)
    zero_s = [[0] for _ in range(prec)]
    one_s = [[1]] + [[0] for _ in range(prec - 1)]

    # q = z * (1 + pi)
    z_poly = poly_mul_mod5([0, 1], [1], mod_poly)  # z mod Phi_r(z)
    q_s = [z_poly, z_poly] + [[0] for _ in range(prec - 2)]

    # Maintain N = [[a, b], [c, d]] and N' = [[ap, bp], [cp, dp]]
    # Start with N_0 = I, N'_0 = 0
    a, b, c, d = one_s, zero_s, zero_s, one_s
    ap, bp, cp, dp = zero_s, zero_s, zero_s, zero_s

    qpow = one_s  # q^{k-1}
    for k in range(1, m + 1):
        # M_k(1) = [[1, q^{k-1}], [1, 0]], M'_k(1) = [[0, q^{k-1}], [0, 0]]
        # N_k = M_k * N_{k-1}:
        #   new_a = a + qpow * c, new_b = b + qpow * d, new_c = a, new_d = b
        # N'_k = M'_k * N_{k-1} + M_k * N'_{k-1}:
        #   new_ap = qpow * c + ap + qpow * cp
        #   new_bp = qpow * d + bp + qpow * dp
        #   new_cp = ap
        #   new_dp = bp
        qc = series_mul(qpow, c, prec, mod_poly)
        qd = series_mul(qpow, d, prec, mod_poly)
        qcp = series_mul(qpow, cp, prec, mod_poly)
        qdp = series_mul(qpow, dp, prec, mod_poly)

        new_a = series_add(a, qc, prec)
        new_b = series_add(b, qd, prec)
        new_c = a
        new_d = b

        new_ap = series_add(series_add(qc, ap, prec), qcp, prec)
        new_bp = series_add(series_add(qd, bp, prec), qdp, prec)
        new_cp = ap
        new_dp = bp

        a, b, c, d = new_a, new_b, new_c, new_d
        ap, bp, cp, dp = new_ap, new_bp, new_cp, new_dp

        if k < m:
            qpow = series_mul(qpow, q_s, prec, mod_poly)

    return ((a, b, c, d), (ap, bp, cp, dp))


def check_2_lemma_P325_and_theorem_258():
    """Check 2: Exact verification of Lemma P325 and Theorem 258 in R_r[pi]
    for odd m = 5^a r up to m = 175 (including a = 1, 2, 3 and both r == +-1, +-2 mod 5).
    """
    print("\n=== Check 2: Lemma P325 & Theorem 258 in R_r[pi] (odd m = 5^a r) ===")
    test_cases = [
        (5, 1, 1),
        (15, 1, 3),
        (25, 2, 1),
        (35, 1, 7),
        (45, 1, 9),
        (55, 1, 11),
        (65, 1, 13),
        (75, 2, 3),
        (125, 3, 1),
        (175, 2, 7),
    ]
    for m, a, r in test_cases:
        assert m == (5**a) * r
        d_a = 2 * (5 ** (a - 1))
        prec = d_a + 1  # need up to pi^{d_a}

        # Compute T_r(1; z) and S_{r-1}(1; z) in R_r (using prec=1)
        (Sr, Tr, Srm1, Trm1), _ = compute_N_and_Nprime_mod5(r, r, 1)
        Tr_z = Tr[0]
        Srm1_z = Srm1[0]
        mod_poly = cyclotomic_mod5(r)
        # Verify S_{r-1}(1; z) * T_r(1; z) == 1 in R_r
        prod_unit = poly_mul_mod5(Srm1_z, Tr_z, mod_poly)
        assert prod_unit == [1], f"r={r}: S_{{r-1}}*T_r = {prod_unit} != 1"

        # Compute N_m(1; q) and N'_m(1; q) in R_r[pi]/(pi^{d_a + 1})
        (Sm, Tm, Smm1, Tmm1), (Smp, Tmp, Smm1p, Tmm1p) = compute_N_and_Nprime_mod5(m, r, prec)

        # Expected D_r = (r/5) * diag(1, -1) = r^2 * diag(1, -1) mod 5
        leg = (r * r) % 5  # 1 or 4
        # Check N_m(1; q) = 3I + pi^{d_a} D_r + O(pi^{d_a + 1})
        assert Sm[0] == [3] and Tmm1[0] == [3] and Tm[0] == [0] and Smm1[0] == [0]
        for k in range(1, d_a):
            assert Sm[k] == [0] and Tm[k] == [0] and Smm1[k] == [0] and Tmm1[k] == [0], (
                f"m={m}: nonzero coeff of N_m at pi^{k}"
            )
        assert Sm[d_a] == [leg], f"m={m}: Sm[d_a]={Sm[d_a]} != {[leg]}"
        assert Tmm1[d_a] == [(-leg) % 5], f"m={m}: Tmm1[d_a]={Tmm1[d_a]}"
        assert Tm[d_a] == [0] and Smm1[d_a] == [0], f"m={m}: off-diag at pi^{d_a} nonzero"

        # Check N'_m(1; q) = pi^{d_a - 1} K_r + O(pi^{d_a})
        for k in range(0, d_a - 1):
            assert Smp[k] == [0] and Tmp[k] == [0] and Smm1p[k] == [0] and Tmm1p[k] == [0], (
                f"m={m}: nonzero coeff of N'_m at pi^{k}"
            )
        exp_12 = poly_scale_mod5(Tr_z, r)
        exp_21 = poly_scale_mod5(Srm1_z, -r)
        assert Smp[d_a - 1] == [0] and Tmm1p[d_a - 1] == [0], f"m={m}: diag of K_r nonzero"
        assert Tmp[d_a - 1] == exp_12, f"m={m}: Tmp[d_a-1]={Tmp[d_a-1]} != {exp_12}"
        assert Smm1p[d_a - 1] == exp_21, f"m={m}: Smm1p[d_a-1]={Smm1p[d_a-1]} != {exp_21}"

        # Since d_a - 1 < 4 * 5^{a-1} and exp_21, exp_12 are units in R_r,
        # exact p_5-valuation is d_a - 1.
        assert d_a - 1 < 4 * (5 ** (a - 1))
        print(
            f"  m={m:3d} (5^{a}*{r:2d}): N_m = 3I + pi^{d_a:2d}*D_r + O(pi^{d_a+1}), "
            f"N'_m = pi^{d_a-1:2d}*K_r + O(pi^{d_a}), v_p5(S'_{{m-1}}) = {d_a-1:2d}: PASS"
        )


def check_3_psi0_asymptotics():
    """Check 3: Theorem 259 — direct v234 evaluation of |g(y) V_1| in all 4 odd classes mod 5,
    plus high-precision radial asymptotics of psi_0(zeta e^{-t}) at odd and even roots of unity.
    """
    print("\n=== Check 3: Theorem 259 (psi_0 radial asymptotics at odd and even roots) ===")
    mp.mp.dps = 50
    phi = (1 + mp.sqrt(5)) / 2
    w = 1 / phi
    beta = mp.sqrt(5) * w

    def amp_and_g(m, h, z):
        zeta = mp.exp(2j * mp.pi * h / m)
        y = phi ** (-mp.mpf(1) / m)
        A = mp.mpc(0)
        prod = mp.mpc(1)
        for r in range(m):
            if r > 0:
                prod *= z * y * (1 + zeta**r * y)
            A += zeta ** (r * (r + 1) // 2) * prod
        g = mp.sqrt(y)
        for rho in range(1, m + 1):
            g *= ((1 + zeta**rho * y) / (1 + zeta**rho)) ** (mp.mpf(rho) / m - mp.mpf("0.5"))
        return A, g, y, zeta

    # 3a. Verify |g(y) V_1| / sqrt(m/2) across all odd m <= 35 and all coprime h
    max_err_V1 = mp.mpf(0)
    tested_fracs = 0
    for m in range(1, 36, 2):
        for h in range(1, m + 1):
            if math.gcd(h, m) != 1:
                continue
            zeta = mp.exp(2j * mp.pi * h / m)
            W1, g, y, _ = amp_and_g(m, h, zeta)
            V1 = y * zeta * W1
            val = abs(g * V1) / mp.sqrt(mp.mpf(m) / 2)
            if m % 5 in (1, 4):
                exp_val = 1 / phi
            elif m % 5 in (2, 3):
                exp_val = mp.mpf(1)
            elif h % 5 in (2, 3):
                exp_val = mp.sqrt(mp.sqrt(5) / phi)
            else:
                exp_val = mp.mpf(0)
            err = abs(val - exp_val)
            if err > max_err_V1:
                max_err_V1 = err
            assert err < mp.mpf("1e-42"), f"m={m}, h={h}: err={err}"
            tested_fracs += 1
    print(f"  3a. |g(y) V_1|/sqrt(m/2) exact across all {tested_fracs} odd fractions m <= 35 (max err {float(max_err_V1):.2e}): PASS")

    # 3b. Verify Theorem 245(d) step for 5 | m, h == +-2 (mod 5):
    # W1 * conj(W_{-1}) == m(w + phi)/((1+w)*zeta*y*(1+y)) and W_{-1} = y^2 * zeta * W1
    max_err_step = mp.mpf(0)
    for m in [5, 15, 25, 35]:
        for h in range(1, m):
            if math.gcd(h, m) != 1 or (h % 5 not in (2, 3)):
                continue
            zeta = mp.exp(2j * mp.pi * h / m)
            W1, _, y, _ = amp_and_g(m, h, zeta)
            Wm1, _, _, _ = amp_and_g(m, h, zeta**(-1))
            err1 = abs(Wm1 - y**2 * zeta * W1)
            rhs = m * (w + phi) / ((1 + w) * zeta * y * (1 + y))
            err2 = abs(W1 * mp.conj(Wm1) - rhs)
            max_err_step = max(max_err_step, err1, err2)
            assert err1 < mp.mpf("1e-42") and err2 < mp.mpf("1e-42")
    print(f"  3b. Direct v234 identities for 5|m, h==+-2 (m=5,15,25,35; max err {float(max_err_step):.2e}): PASS")

    # 3c. Numerical radial asymptotics of psi_0(zeta e^{-t}) at odd cusps (all 4 classes mod 5)
    def psi0_val(q):
        # psi_0(q) = sum_{n>=0} q^{(n+1)(n+2)/2} (-q; q)_n
        s = mp.mpc(0)
        poch = mp.mpc(1)
        n = 0
        while True:
            term = q ** ((n + 1) * (n + 2) // 2) * poch
            s += term
            if n > 20 and abs(term) < mp.mpf("1e-45") * max(mp.mpf(1), abs(s)):
                break
            n += 1
            poch *= (1 + q**n)
        return s

    odd_cusps = [
        (1, 0, "m==1 mod 5"),
        (11, 2, "m==1 mod 5"),
        (9, 2, "m==4 mod 5"),
        (3, 1, "m==3 mod 5"),
        (7, 2, "m==2 mod 5"),
        (5, 2, "5|m, h==2 mod 5"),
        (15, 2, "5|m, h==2 mod 5"),
        (5, 1, "5|m, h==1 mod 5"),
        (15, 4, "5|m, h==4 mod 5"),
    ]
    for m, h, label in odd_cusps:
        zeta = mp.exp(2j * mp.pi * h / m)
        W1, g, y, _ = amp_and_g(m, h, zeta)
        V1 = y * zeta * W1
        if m % 5 == 0 and h % 5 in (1, 4):
            # Bounded class: limit is -(psi_0)_{[m]}(zeta)
            lim = mp.mpc(0)
            poch = mp.mpc(1)
            for n in range(m):
                lim += zeta ** ((n + 1) * (n + 2) // 2) * poch
                poch *= (1 + zeta ** (n + 1))
            lim = -lim
            errs = []
            for T in (mp.mpf("0.04"), mp.mpf("0.02")):
                t = T / (m * m)
                q = zeta * mp.exp(-t)
                errs.append(abs(psi0_val(q) - lim) / t)
            ratio = errs[0] / errs[1]
            assert 0.95 < ratio < 1.05, f"m={m}, h={h}: ratio={ratio}"
            print(f"  3c. Odd bounded {h:2d}/{m:2d} ({label:15s}): |psi_0 - lim|/t = {float(errs[0]):.4f}, {float(errs[1]):.4f}: PASS")
        else:
            # Growing classes: check complex leading term with O(t) relative error
            errs = []
            for T in (mp.mpf("0.01"), mp.mpf("0.005")):
                t = T / (m * m)
                q = zeta * mp.exp(-t)
                pred = mp.sqrt(2 * mp.pi / (m * m * t * beta)) * mp.exp(mp.pi**2 / (60 * m * m * t)) * g * V1
                val = psi0_val(q)
                errs.append(abs(val / pred - 1) / t)
            ratio = errs[0] / errs[1]
            assert 0.95 < ratio < 1.05, f"m={m}, h={h}: ratio={ratio}"
            print(f"  3c. Odd growing {h:2d}/{m:2d} ({label:15s}): |psi_0/L - 1|/t = {float(errs[0]):.4f}, {float(errs[1]):.4f}: PASS")

    # 3d. Even roots of unity: psi_0(zeta e^{-t}) = psi_0(zeta) + O(t)
    even_cusps = [(2, 1), (4, 1), (4, 3), (6, 1), (8, 3), (10, 3)]
    for m, h in even_cusps:
        zeta = mp.exp(2j * mp.pi * h / m)
        lim = mp.mpc(0)
        poch = mp.mpc(1)
        for n in range(m // 2):
            lim += zeta ** ((n + 1) * (n + 2) // 2) * poch
            poch *= (1 + zeta ** (n + 1))
        errs = []
        for T in (mp.mpf("0.04"), mp.mpf("0.02")):
            t = T / (m * m)
            q = zeta * mp.exp(-t)
            errs.append(abs(psi0_val(q) - lim) / t)
        ratio = errs[0] / errs[1]
        assert 0.9 < ratio < 1.1, f"Even m={m}, h={h}: ratio={ratio}"
        print(f"  3d. Even root   {h:2d}/{m:2d}: |psi_0 - psi_0(zeta)|/t = {float(errs[0]):.4f}, {float(errs[1]):.4f}: PASS")


def main():
    t0 = time.time()
    check_1_ordered_sums_and_K_identity()
    check_2_lemma_P325_and_theorem_258()
    check_3_psi0_asymptotics()
    dt = time.time() - t0
    print(f"\nALL 3 CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
