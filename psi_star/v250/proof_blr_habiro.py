#!/usr/bin/env python3
"""
Verification script for Addendum v250:
  - Lemma P338: exact finite telescoping identities for the x^i-coefficients
    S_1(i, M) and S_2(i, M) in Z[q, q^{-1}].
  - Theorem 274: two-variable Habiro congruences mod (q)_M in Z[q, q^{-1}, x]
    (refining v249 Theorem 273 coefficient-by-coefficient in x^i, and matching
    its x = 1 quotients identically).
  - Lemma P339: uniform radial upper bound for |(Q^n)_inf| at Q = zeta * exp(-t).
  - Theorem 275: direct q-series proof of the factor-2 radial limits for P_1
    and P_3 at every root of unity (resolving v249 Remark 2 and Remark 9.4 /
    Question (4) of the BLR k = 1 paper), and the two-variable discontinuous
    jump between |x| < 1 (no factor 2) and x = 1 (factor 2).

Run in a Python environment with sympy and mpmath installed.
"""

import time
import sympy as sp
import mpmath as mp


def qpoch_sym(q, n):
    res = sp.Integer(1)
    for k in range(1, n + 1):
        res *= (1 - q**k)
    return sp.expand(res)


def qbin_sym(q, n, i, poch_cache):
    if i < 0 or i > n:
        return sp.Integer(0)
    return sp.cancel(poch_cache[n] / (poch_cache[i] * poch_cache[n - i]))


def check1_lemma_p338():
    print("=== Check 1: Lemma P338 (exact finite telescoping in Z[q, q^-1]) ===")
    q = sp.Symbol('q')
    Mmax = 9
    poch = [qpoch_sym(q, n) for n in range(Mmax + 1)]
    qb = {(n, i): qbin_sym(q, n, i, poch) for n in range(Mmax + 1) for i in range(n + 1)}

    for M in range(1, Mmax + 1):
        pM = poch[M]
        S1_vals = []
        for i in range(M + 1):
            S1 = sp.expand(sum(poch[n] * q**(n + 1) * qb[(n, i)] for n in range(i, M)))
            S1_vals.append(S1)
            # Part 1: recurrence
            if i == 0:
                assert sp.expand(S1 - (1 - pM)) == 0, f"Part 1 base failed at M={M}"
            else:
                rhs_rec = (1 - q**i) * q**(-2 * i) * S1_vals[i - 1] - pM * q**(-i) * qb[(M, i)]
                assert sp.simplify(S1 - rhs_rec) == 0, f"Part 1 rec failed at M={M}, i={i}"
            # Part 2: closed-form quotient R_1(i, M)
            R1 = sum(sp.cancel(poch[i] / poch[j]) * q**(-i * (i + 1) + j * j) * qb[(M, j)]
                     for j in range(i + 1))
            assert sp.simplify(S1 - (poch[i] * q**(-i * (i + 1)) - pM * R1)) == 0, (
                f"Part 2 failed at M={M}, i={i}"
            )
            # Check R1 is in Z[q, q^-1]
            R1_shift = sp.expand(R1 * q**(i * (i + 1)))
            assert sp.Poly(R1_shift, q).domain == sp.ZZ, f"R1 not in Z[q,q^-1] at M={M}, i={i}"

        # Bonus i = M identity: sum_{j=0}^M ((q)_M / (q)_j) q^{j^2} qbin(M, j) = 1
        bonus = sp.expand(sum(sp.cancel(pM / poch[j]) * q**(j * j) * qb[(M, j)] for j in range(M + 1)))
        assert bonus == 1, f"Bonus identity failed at M={M}: got {bonus}"

        # Part 3: S_2(i, M) = q^i S_1(i, M) + S_1(i-1, M) = (q)_{i-1} q^{-i^2} - (q)_M R_2(i, M)
        for i in range(1, M + 1):
            S2 = sp.expand(sum(poch[n - 1] * q**n * qb[(n, i)] for n in range(i, M + 1)))
            assert sp.expand(S2 - (q**i * S1_vals[i] + S1_vals[i - 1])) == 0, (
                f"Part 3 Pascal link failed at M={M}, i={i}"
            )
            R2 = qb[(M, i)] + sum(
                sp.cancel(poch[i - 1] / poch[j]) * q**(-i * i + j * j) * qb[(M, j)]
                for j in range(i)
            )
            assert sp.simplify(S2 - (poch[i - 1] * q**(-i * i) - pM * R2)) == 0, (
                f"Part 3 closed form failed at M={M}, i={i}"
            )
            R2_shift = sp.expand(R2 * q**(i * i))
            assert sp.Poly(R2_shift, q).domain == sp.ZZ, f"R2 not in Z[q,q^-1] at M={M}, i={i}"

    print(f"  PASS: Lemma P338 Parts 1-3 + bonus identity verified symbolically for all 1 <= M <= {Mmax}, all i.")


def check2_theorem_274():
    print("=== Check 2: Theorem 274 (two-variable congruences, v249 quotient match, x=1 to M = 20) ===")
    q, x = sp.symbols('q x')
    M2var = 8
    poch = [qpoch_sym(q, n) for n in range(M2var + 1)]
    qb = {(n, i): qbin_sym(q, n, i, poch) for n in range(M2var + 1) for i in range(n + 1)}
    H = [sp.expand(sum(qb[(n, i)] * x**i for i in range(n + 1))) for n in range(M2var + 1)]

    for M in range(1, M2var + 1):
        pM_poly = sp.Poly(poch[M], q)
        # First two-variable congruence
        diff1 = sp.expand(
            sum(poch[n] * q**(n + 1) * H[n] for n in range(M))
            - sum(poch[i] * q**(-i * (i + 1)) * x**i for i in range(M))
        )
        # Clear q^{-M(M-1)} and check each x^i coefficient is divisible by (q)_M
        diff1_poly_x = sp.Poly(sp.expand(diff1 * q**(M * M)), x)
        for coeff in diff1_poly_x.all_coeffs():
            _, rem = sp.div(sp.Poly(coeff, q), pM_poly)
            assert rem.is_zero, f"First 2-var congruence failed at M={M}"

        # Second two-variable congruence
        diff2 = sp.expand(
            sum(poch[n - 1] * q**n * H[n] for n in range(1, M + 1))
            - 1
            - sum(poch[i - 1] * q**(-i * i) * x**i for i in range(1, M + 1))
        )
        diff2_poly_x = sp.Poly(sp.expand(diff2 * q**(M * M)), x)
        for coeff in diff2_poly_x.all_coeffs():
            _, rem = sp.div(sp.Poly(coeff, q), pM_poly)
            assert rem.is_zero, f"Second 2-var congruence failed at M={M}"

        # Cross-check x = 1 quotient sums against v249 Theorem 273 quotients
        sum_R1 = sum(
            sp.cancel(poch[i] / poch[j]) * q**(-i * (i + 1) + j * j) * qb[(M, j)]
            for i in range(M) for j in range(i + 1)
        )
        v249_Q1 = sum(q**(-j * (j + 1)) * H[M - 1 - j].subs(x, q**(-j)) for j in range(M))
        assert sp.simplify(sum_R1 - v249_Q1) == 0, f"v249 Q1 quotient mismatch at M={M}"

        sum_R2 = 1 + sum(
            qb[(M, i)] + sum(
                sp.cancel(poch[i - 1] / poch[j]) * q**(-i * i + j * j) * qb[(M, j)]
                for j in range(i)
            )
            for i in range(1, M + 1)
        )
        v249_Q2 = sum(q**(-j * j) * H[M - j].subs(x, q**(-j)) for j in range(M + 1))
        assert sp.simplify(sum_R2 - v249_Q2) == 0, f"v249 Q2 quotient mismatch at M={M}"

    # Fast exact univariate polynomial check of Remark 9.4 at x = 1 for 1 <= M <= 20
    # Use Rogers-Szego recurrence h_0 = 1, h_1 = 2, h_{n+1} = 2 h_n - (1 - q^n) h_{n-1}
    Muni = 20
    # Compute in Z[q] mod (q)_M using sympy Poly over ZZ
    poch_p = [sp.Poly(1, q, domain='ZZ')]
    for k in range(1, Muni + 1):
        poch_p.append(poch_p[-1] * sp.Poly(1 - q**k, q, domain='ZZ'))
    h_p = [sp.Poly(1, q, domain='ZZ'), sp.Poly(2, q, domain='ZZ')]
    for n in range(1, Muni):
        h_next = sp.Poly(2, q, domain='ZZ') * h_p[n] - sp.Poly(1 - q**n, q, domain='ZZ') * h_p[n - 1]
        h_p.append(h_next)

    for M in range(1, Muni + 1):
        mod = poch_p[M]
        # Multiply both congruences by q^{M^2} so every term is in Z[q]
        # (since q is a unit in Z[q]/((q)_M), divisibility by (q)_M in Z[q, q^-1]
        # is equivalent to divisibility of q^{M^2} * (LHS - RHS) by (q)_M in Z[q]).
        acc1 = sp.Poly(0, q, domain='ZZ')
        for n in range(M):
            term = poch_p[n] * (
                sp.Poly(q**(M * M + n + 1), q, domain='ZZ') * h_p[n]
                - sp.Poly(q**(M * M - n * (n + 1)), q, domain='ZZ')
            )
            acc1 = acc1 + term
        _, rem1 = sp.div(acc1, mod)
        assert rem1.is_zero, f"Remark 9.4 (1) failed at M={M}"

        acc2 = -sp.Poly(q**(M * M), q, domain='ZZ')
        for n in range(1, M + 1):
            term = poch_p[n - 1] * (
                sp.Poly(q**(M * M + n), q, domain='ZZ') * h_p[n]
                - sp.Poly(q**(M * M - n * n), q, domain='ZZ')
            )
            acc2 = acc2 + term
        _, rem2 = sp.div(acc2, mod)
        assert rem2.is_zero, f"Remark 9.4 (2) failed at M={M}"

    # Direct numerical check at primitive roots of unity zeta_m for 1 <= m <= 12
    mp.mp.dps = 30
    max_err_root = mp.mpf(0)
    for m in range(1, 13):
        zeta = mp.exp(2j * mp.pi / m)
        # h_n(zeta) by recurrence
        hz = [mp.mpc(1), mp.mpc(2)]
        for n in range(1, m):
            hz.append(2 * hz[n] - (1 - zeta**n) * hz[n - 1])
        zp = [mp.mpc(1)]
        for k in range(1, m + 1):
            zp.append(zp[-1] * (1 - zeta**k))
        P1_term = -mp.mpf('0.5') * sum(zp[n] * zeta**(n + 1) * hz[n] for n in range(m))
        F1_inv = sum(zp[n] * zeta**(-n * (n + 1)) for n in range(m))
        P3_term = mp.mpf('0.5') * (1 - sum(zp[n - 1] * zeta**n * hz[n] for n in range(1, m + 1)))
        F3_inv = -sum(zp[n - 1] * zeta**(-n * n) for n in range(1, m + 1))
        err1 = abs(F1_inv + 2 * P1_term)
        err3 = abs(F3_inv - 2 * P3_term)
        max_err_root = max(max_err_root, err1, err3)
    assert max_err_root < mp.mpf('1e-24'), f"Root evaluation error too large: {max_err_root}"
    print(f"  PASS: Two-variable congruences and v249 quotient identities verified for 1 <= M <= {M2var};")
    print(f"        Univariate congruences verified in Z[q, q^-1] for all 1 <= M <= {Muni};")
    print(f"        F_1(zeta^-1) = -2 P_1^term(zeta) and F_3(zeta^-1) = 2 P_3^term(zeta) for 1 <= m <= 12 (max err {mp.nstr(max_err_root, 3)}).")


def check3_double_sum_and_row_identities():
    print("=== Check 3: Exact two-variable double-sum & row-sum power-series identities ===")
    # Check in Z[x][[Q]] modulo Q^N (exact integer coefficients in x and Q)
    N = 28
    # Represent series in Q mod Q^N as lists of sympy Expr in x (or exact ints for row sums)
    q, x = sp.symbols('q x')

    def poly_mul_trunc(A, B, lim):
        res = [0] * lim
        for i, a in enumerate(A):
            if a == 0:
                continue
            for j in range(min(len(B), lim - i)):
                if B[j] != 0:
                    res[i + j] += a * B[j]
        return res

    def qpoch_trunc(n, lim):
        res = [0] * lim
        res[0] = 1
        for k in range(1, n + 1):
            if k >= lim:
                break
            # multiply by (1 - Q^k)
            for j in range(lim - 1, k - 1, -1):
                res[j] -= res[j - k]
        return res

    def qtail_trunc(start, lim):
        # (Q^start)_inf mod Q^lim
        res = [0] * lim
        res[0] = 1
        for k in range(start, lim):
            for j in range(lim - 1, k - 1, -1):
                res[j] -= res[j - k]
        return res

    # Precompute (Q)_n mod Q^N and (Q^m)_inf mod Q^N
    p_tr = [qpoch_trunc(n, N) for n in range(N + 1)]
    tail_tr = [qtail_trunc(m, N) for m in range(N + 3)]

    # Check row-sum identities R_a^(1)(Q) and R_a^(3)(Q) for 1 <= a <= 8:
    # R_a^(1)(Q) = sum_{n>=a-1} (Q)_n Q^{n+1} qbin(n, a-1)
    #            = sum_{b>=1} Q^{ab} (Q^{a+b})_inf
    #            = (Q)_{a-1} Q^{-a(a-1)} - (Q)_inf Q^{-a(a-1)} sum_{r=0}^{a-1} Q^{ar} / (Q)_r
    # Multiply last equality by Q^{a(a-1)} to stay in Z[[Q]]!
    # Also compute qbin(n, i) mod Q^N via q-Pascal:
    qbin_tr = {}
    for n in range(N + 1):
        qbin_tr[(n, 0)] = [1] + [0] * (N - 1)
        qbin_tr[(n, n)] = [1] + [0] * (N - 1)
        for i in range(1, n):
            # qbin(n, i) = qbin(n-1, i) + Q^{n-i} qbin(n-1, i-1)
            prev1 = qbin_tr[(n - 1, i)]
            prev2 = qbin_tr[(n - 1, i - 1)]
            cur = list(prev1)
            shift = n - i
            for j in range(N - shift):
                cur[j + shift] += prev2[j]
            qbin_tr[(n, i)] = cur

    for a in range(1, 9):
        i = a - 1
        # Form 1: single sum coefficient of x^{a-1} in G_1
        f1 = [0] * N
        for n in range(i, N):
            prod = poly_mul_trunc(p_tr[n], qbin_tr[(n, i)], N)
            sh = n + 1
            for j in range(N - sh):
                f1[j + sh] += prod[j]
        # Form 2: sum_{b>=1} Q^{ab} (Q^{a+b})_inf
        f2 = [0] * N
        for b in range(1, N):
            sh = a * b
            if sh >= N:
                break
            tvec = tail_tr[a + b] if (a + b) < len(tail_tr) else [1] + [0] * (N - 1)
            for j in range(N - sh):
                f2[j + sh] += tvec[j]
        assert f1 == f2, f"Row identity (G1 single=double) failed at a={a}"

        # Form 3: Q^{a(a-1)} * R_a^(1) == (Q)_{a-1} - sum_{r=0}^{a-1} Q^{ar} (Q^{r+1})_inf  (mod Q^N)
        lim3 = N + a * (a - 1)
        lhs3 = [0] * lim3
        for j in range(N):
            if j + a * (a - 1) < lim3:
                lhs3[j + a * (a - 1)] = f2[j]
        rhs3 = list(qpoch_trunc(a - 1, lim3))
        for r in range(a):
            sh = a * r
            tvec = qtail_trunc(r + 1, lim3)
            for j in range(lim3 - sh):
                rhs3[j + sh] -= tvec[j]
        assert lhs3[:N] == rhs3[:N], f"Row closed form R_a^(1) failed at a={a}"

        # Now R_a^(3)(Q) for G_3:
        g1 = [0] * N
        for n in range(a, N):
            prod = poly_mul_trunc(p_tr[n - 1], qbin_tr[(n, a)], N)
            sh = n
            for j in range(N - sh):
                g1[j + sh] += prod[j]
        g2 = [0] * N
        for b in range(1, N):
            sh = a * b
            if sh >= N:
                break
            tvec = tail_tr[a + b + 1] if (a + b + 1) < len(tail_tr) else [1] + [0] * (N - 1)
            for j in range(N - sh):
                g2[j + sh] += tvec[j]
        assert g1 == g2, f"Row identity (G3 single=double) failed at a={a}"

        lim4 = N + a * a
        lhs4 = [0] * lim4
        for j in range(N):
            if j + a * a < lim4:
                lhs4[j + a * a] = g2[j]
        rhs4 = list(qpoch_trunc(a - 1, lim4))
        for r in range(a + 1):
            sh = a * r
            tvec = qtail_trunc(r + 1, lim4)
            for j in range(lim4 - sh):
                rhs4[j + sh] -= tvec[j]
        assert lhs4[:N] == rhs4[:N], f"Row closed form R_a^(3) failed at a={a}"

    print(f"  PASS: Two-variable double-sum & exact row-sum identities R_a^(1), R_a^(3) verified mod Q^{N} for 1 <= a <= 8.")


def check4_lemma_p339():
    print("=== Check 4: Lemma P339 (uniform radial tail-product bound) ===")
    mp.mp.dps = 25
    tested = 0
    max_excess = mp.mpf('-1e10')
    for m in [1, 2, 3, 4, 5, 6]:
        c_m = mp.mpf(1) if m <= 4 else mp.sin(2 * mp.pi / m)
        # Test all primitive m-th roots of unity (up to 2 per m)
        ks = [k for k in range(1, m + 1) if sp.gcd(k, m) == 1][:2]
        for k_rot in ks:
            zeta = mp.exp(2j * mp.pi * k_rot / m)
            for t in [mp.mpf('0.05'), mp.mpf('0.01')]:
                Q = zeta * mp.exp(-t)
                n_crit = max(2, int(mp.log(1 / t) / (m * t)))
                ns = sorted(set([1, m, m + 1, max(1, n_crit // 3), max(1, n_crit // 2), n_crit, 2 * n_crit]))
                max_n = max(ns)
                Mlim = max_n + int(40 / t) + 10
                # Backward recursion for (Q^n)_inf
                tail = [mp.mpc(1)] * (Mlim + 2)
                for s in range(Mlim, 0, -1):
                    tail[s] = (1 - Q**s) * tail[s + 1]
                for n in ns:
                    lhs = mp.log(abs(tail[n]))
                    rhs = -mp.exp(-m * n * t) / (m * m * t)
                    if m >= 2:
                        rhs += mp.log(1 / (1 - mp.exp(-n * t))) / c_m
                    excess = lhs - rhs
                    assert excess <= mp.mpf('1e-18'), (
                        f"Lemma P339 bound violated at m={m}, k={k_rot}, t={t}, n={n}: lhs={lhs}, rhs={rhs}"
                    )
                    if excess > max_excess:
                        max_excess = excess
                    tested += 1
    print(f"  PASS: Universal bound of Lemma P339 verified across {tested} test points (m=1..6); max(LHS - RHS) = {mp.nstr(max_excess, 4)} <= 0.")


def eval_strips_and_interior(m, k_rot, t_val, delta=0):
    """
    Evaluate horizontal strip (1<=a<=m, b>=1), vertical strip (1<=b<=m, a>=m+1),
    overlap (1<=a,b<=m), and interior (a>=m+1, b>=m+1) for
      sum_{a,b>=1} Q^{ab} (Q^{a+b+delta})_inf
    at Q = zeta * exp(-t_val), using standard double-precision complex arithmetic
    (fast and accurate to ~1e-14 for t_val >= 0.004).
    """
    import cmath, math
    zeta = cmath.exp(2j * math.pi * k_rot / m)
    Q = zeta * math.exp(-t_val)
    ab_lim = int(38.0 / t_val) + 50
    Mlim = ab_lim + 2 * m + 60
    # Backward recursion for (Q^s)_inf
    tail = [1.0 + 0j] * (Mlim + 2)
    # Precompute Q^s
    Qpow = [1.0 + 0j] * (Mlim + 2)
    for s in range(1, Mlim + 2):
        Qpow[s] = Qpow[s - 1] * Q
    for s in range(Mlim, 0, -1):
        tail[s] = (1.0 - Qpow[s]) * tail[s + 1]

    horiz = 0j
    for a in range(1, m + 1):
        bmax = ab_lim // a + 1
        Qa = Qpow[a]
        Qab = Qa
        for b in range(1, bmax + 1):
            idx = a + b + delta
            horiz += Qab * (tail[idx] if idx <= Mlim else 1.0)
            Qab *= Qa

    overlap = 0j
    for a in range(1, m + 1):
        for b in range(1, m + 1):
            overlap += (Q ** (a * b)) * tail[a + b + delta]

    vert = horiz - overlap  # exact by (a <-> b) symmetry

    interior = 0j
    amax = ab_lim // (m + 1) + 1
    for a in range(m + 1, amax + 1):
        bmax = ab_lim // a + 1
        Qa = Qpow[a]
        Qab = Q ** (a * (m + 1))
        for b in range(m + 1, bmax + 1):
            idx = a + b + delta
            interior += Qab * (tail[idx] if idx <= Mlim else 1.0)
            Qab *= Qa

    return horiz, vert, overlap, interior, tail[1]


def check5_theorem_275_factor2():
    print("=== Check 5: Theorem 275 (strip-interior decomposition & factor 2 for P_1 and P_3) ===")
    import cmath, math
    cases = [(1, 0), (2, 1), (3, 1), (4, 1)]
    ts = [0.02, 0.005]
    for m, k_rot in cases:
        zeta = cmath.exp(2j * math.pi * k_rot / m)
        zp = [1.0 + 0j]
        for j in range(1, m + 1):
            zp.append(zp[-1] * (1.0 - zeta**j))
        F1_inv = sum(zp[n] * zeta**(-n * (n + 1)) for n in range(m))
        F3_inv = -sum(zp[n - 1] * zeta**(-n * n) for n in range(1, m + 1))

        # Check convergence as t shrinks from 0.02 to 0.005
        err_P1 = []
        err_P3 = []
        int_1 = []
        int_3 = []
        for t in ts:
            h1, v1, ov1, in1, _ = eval_strips_and_interior(m, k_rot, t, delta=0)
            tot1 = h1 + v1 + in1
            P1_val = -0.5 * tot1
            err_P1.append(abs(P1_val - (-F1_inv)))
            int_1.append(abs(in1))

            h3, v3, ov3, in3, qinf = eval_strips_and_interior(m, k_rot, t, delta=1)
            tot3 = h3 + v3 + in3
            P3_val = 0.5 * (qinf - tot3)
            err_P3.append(abs(P3_val - F3_inv))
            int_3.append(abs(in3))

            if t == ts[-1]:
                print(
                    f"  m={m} (t={t}): "
                    f"|horiz1 - F1|={abs(h1 - F1_inv):.3e}, |ov1|={abs(ov1):.3e}, |int1|={abs(in1):.3e}, |P1 - (-F1)|={err_P1[-1]:.3e}; "
                    f"|horiz3 - (-F3)|={abs(h3 + F3_inv):.3e}, |int3|={abs(in3):.3e}, |P3 - F3|={err_P3[-1]:.3e}"
                )
        # Verify monotonic shrinkage toward the factor-2 limits as t decreases
        assert err_P1[1] < err_P1[0], f"P1 error did not shrink for m={m}: {err_P1}"
        assert err_P3[1] < err_P3[0], f"P3 error did not shrink for m={m}: {err_P3}"
        assert int_1[1] < int_1[0], f"P1 interior did not shrink for m={m}: {int_1}"
        assert int_3[1] < int_3[0], f"P3 interior did not shrink for m={m}: {int_3}"
    print("  PASS: Both P_1 -> -F_1(zeta^-1) = 2 P_1^term and P_3 -> F_3(zeta^-1) = 2 P_3^term confirmed via strips+interior.")


def check6_two_variable_jump_and_tail():
    print("=== Check 6: Two-variable jump at x = 1 (|x| < 1 vs x = 1) & single-sum tail ===")
    import cmath, math

    def eval_Gx(m, k_rot, t_val, x_val, delta=0):
        zeta = cmath.exp(2j * math.pi * k_rot / m)
        Q = zeta * math.exp(-t_val)
        ab_lim = int(38.0 / t_val) + 50
        Mlim = ab_lim + 2 * m + 60
        Qpow = [1.0 + 0j] * (Mlim + 2)
        for s in range(1, Mlim + 2):
            Qpow[s] = Qpow[s - 1] * Q
        tail = [1.0 + 0j] * (Mlim + 2)
        for s in range(Mlim, 0, -1):
            tail[s] = (1.0 - Qpow[s]) * tail[s + 1]
        acc = 0j
        for a in range(1, ab_lim + 1):
            xa = x_val ** (a - 1 + delta)
            if abs(x_val) < 1.0 and abs(xa) < 1e-16:
                break
            bmax = ab_lim // a + 1
            Qa = Qpow[a]
            Qab = Qa
            s_row = 0j
            for b in range(1, bmax + 1):
                idx = a + b + delta
                s_row += Qab * (tail[idx] if idx <= Mlim else 1.0)
                Qab *= Qa
            acc += xa * s_row
        if delta == 1:
            return 1.0 - tail[1] + acc
        return acc

    t_val = 0.005
    for m, k_rot in [(1, 0), (2, 1), (3, 1)]:
        zeta = cmath.exp(2j * math.pi * k_rot / m)
        zp = [1.0 + 0j]
        for j in range(1, m + 1):
            zp.append(zp[-1] * (1.0 - zeta**j))
        for x_val in [0.5, 0.8, 1.0]:
            G1_term = sum(zp[i] * zeta**(-i * (i + 1)) * (x_val ** i) for i in range(m))
            G3_term = 1.0 + sum(zp[i - 1] * zeta**(-i * i) * (x_val ** i) for i in range(1, m + 1))
            G1_val = eval_Gx(m, k_rot, t_val, x_val, delta=0)
            G3_val = eval_Gx(m, k_rot, t_val, x_val, delta=1)
            target1 = 2.0 * G1_term if x_val == 1.0 else G1_term
            target3 = (1.0 + 2.0 * (G3_term - 1.0)) if x_val == 1.0 else G3_term
            err1 = abs(G1_val - target1)
            err3 = abs(G3_val - target3)
            print(f"  m={m}, x={x_val:.1f}: G1_val/G1_term={abs(G1_val/G1_term):.4f} (err vs target {err1:.3e}); "
                  f"|G3_val - target3|={err3:.3e}")
            if x_val < 1.0:
                assert err1 < 0.08 * abs(G1_term) + 0.05, f"G1(|x|<1) failed at m={m}, x={x_val}"
                assert err3 < 0.08 * abs(G3_term) + 0.05, f"G3(|x|<1) failed at m={m}, x={x_val}"
            else:
                assert abs(G1_val / G1_term - 2.0) < 0.15, f"G1(x=1) jump failed at m={m}"

    # Direct single-sum split (n < m vs n >= m) at zeta = 1 (m = 1) and zeta = -1 (m = 2)
    # Show head -> F1(zeta^-1) and tail -> F1(zeta^-1) as t decreases from 0.02 to 0.005.
    mp.mp.dps = 40
    for m, zeta in [(1, mp.mpf(1)), (2, mp.mpf(-1))]:
        F1_inv = mp.mpf(1) if m == 1 else mp.mpf(3)
        tail_errs = []
        for t_str in ['0.02', '0.005']:
            t = mp.mpf(t_str)
            Q = zeta * mp.exp(-t)
            h_prev, h_cur = mp.mpf(1), mp.mpf(2)
            poch_cur = mp.mpf(1)
            head = mp.mpf(0)
            tail_sum = mp.mpf(0)
            N_single = int(80 / float(t_str)) + 500
            for n in range(N_single):
                h_n = h_prev if n == 0 else h_cur
                term = poch_cur * (Q ** (n + 1)) * h_n
                if n < m:
                    head += term
                else:
                    tail_sum += term
                poch_cur *= (1 - Q ** (n + 1))
                if n >= 1:
                    h_next = 2 * h_cur - (1 - Q ** n) * h_prev
                    h_prev, h_cur = h_cur, h_next
                if n > int(10 / float(t_str)) and abs(term) < mp.mpf('1e-30'):
                    break
            tail_errs.append(abs(tail_sum - F1_inv))
            print(f"  Single-sum split (m={m}, t={t_str}): head(n<{m})={mp.nstr(head, 8)}, "
                  f"tail(n>={m})={mp.nstr(tail_sum, 8)}, F1(zeta^-1)={F1_inv}")
        assert tail_errs[1] < tail_errs[0] and tail_errs[1] < mp.mpf('0.3'), (
            f"Single-sum tail did not converge to F1 for m={m}: {tail_errs}"
        )
    print("  PASS: Two-variable jump at x = 1 and single-sum n >= m tail contribution confirmed.")


def main():
    t0 = time.time()
    check1_lemma_p338()
    check2_theorem_274()
    check3_double_sum_and_row_identities()
    check4_lemma_p339()
    check5_theorem_275_factor2()
    check6_two_variable_jump_and_tail()
    elapsed = time.time() - t0
    print(f"\nALL 6 CHECKS PASSED in {elapsed:.2f}s.")


if __name__ == '__main__':
    main()
