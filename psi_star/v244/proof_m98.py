"""
Verification script for Addendum v244:
Proof of Observation M98 of v235 (Theorem 263, Lemmas P329-P331, Corollary 106).

Runs 7 checks:
  1. Lemma P329: symbolic proof of the polynomial recurrences S_r = R_r^(1), T_r = R_r^(0)
     (r <= 12) and direct check of both Bailey pairs (n <= 10, exact to q^150).
  2. Lemma P329: exact Hecke-Rogers identities in Z[[q]] for theta_4*psi_0, theta_4*psi_1,
     -F_3(1,1;q), and F_1(1,1;q) to q^1000.
  3. Lemma P330: exact rational verification in Q of
       sum_{y in Z} (-1)^y H(D - 15 y^2) = sum_{15y^2 - x^2 = D, y>0, 0<x<3y} (-1)^{y-1}(3y - x)
     for all D <= 2000 with D == 3 (mod 4) and (D/5) = +1 (Sturm bound is B = 480).
  4. Lemma P330: numerical modularity verification in mpmath of H_hat(tau) on Gamma_0(4),
     F_15(tau) = pi_hol(theta_4(15 tau) H_hat(tau)) on Gamma_0(240) with char chi_60 (all 16
     coprime classes d mod 60), and the projected test form in M_2(Gamma_0(1200), chi_60).
  5. Lemma P331: parity check H(D - 15 y^2) in 2Z for all D <= 6000 (D == 11, 59 mod 60)
     and all odd y with 15 y^2 < D.
  6. Theorem 263: exact pointwise sign identity on all lattice points of 15y^2 - x^2 = D
     with D <= 60000 (D == 11, 59 mod 60).
  7. Theorem 263: direct end-to-end verification of (M0) and (M1) for n <= 1000.
"""

import math
import time
from fractions import Fraction
import sympy as sp
import mpmath as mp


def jacobi(a, n):
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def kronecker(D, n):
    if n == 1:
        return 1
    res = 1
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0:
            return 0
        if D % 8 in (3, 5):
            res = -res
    return res if n == 1 else res * jacobi(D, n)


def build_hurwitz_table(Dmax):
    """Exact Hurwitz class numbers H(D) as Fractions for 0 <= D <= Dmax via reduced forms."""
    H = [Fraction(0)] * (Dmax + 1)
    H[0] = Fraction(-1, 12)
    amax = int(math.isqrt(Dmax // 3)) + 2
    for a in range(1, amax):
        for b in range(-a + 1, a + 1):
            cmax = (Dmax + b * b) // (4 * a)
            for c in range(a, cmax + 1):
                if a == c and b < 0:
                    continue
                D = 4 * a * c - b * b
                if D <= 0 or D > Dmax:
                    continue
                if a == c and b == 0:
                    H[D] += Fraction(1, 2)
                elif a == c and b == a:
                    H[D] += Fraction(1, 3)
                else:
                    H[D] += Fraction(1)
    return H


def poly_div_1_minus_qk(p, k, N):
    res = p[:]
    for i in range(k, N):
        res[i] += res[i - k]
    return res


def check_1_bailey_pairs():
    t0 = time.time()
    q = sp.Symbol('q')

    def qpoch(n):
        res = sp.Integer(1)
        for k in range(1, n + 1):
            res *= (1 - q**k)
        return res

    def W(N, M):
        return sp.expand(
            sum(
                sp.cancel(qpoch(N - k) / qpoch(k)) * ((-1) ** k) * q ** (k * (k - 1) // 2)
                for k in range(M + 1)
            )
        )

    def R1(r):
        return sp.expand(
            q ** (2 * r * r + r)
            * sum(((-1) ** (s % 2)) * q ** (-s * (3 * s + 1) // 2) for s in range(-r, r + 1))
        )

    def R0(r):
        return sp.expand(
            -q ** (2 * r * r - r)
            * sum(((-1) ** (s % 2)) * q ** (-s * (3 * s + 1) // 2) for s in range(-r, r))
        )

    # Symbolic check of W(2r, r) == R1(r), W(2r-1, r-1) == R0(r), and coupled recurrences for r <= 12
    assert W(0, 0) == R1(0)
    for r in range(1, 13):
        S_r = W(2 * r, r)
        T_r = W(2 * r - 1, r - 1)
        assert S_r == R1(r), f"S_{r} mismatch"
        assert T_r == R0(r), f"T_{r} mismatch"
        assert sp.expand(S_r + q ** (2 * r) * T_r - ((-1) ** r) * q ** (r * (r + 1) // 2)) == 0
        assert sp.expand(T_r + q ** (2 * r - 1) * R1(r - 1) + ((-1) ** r) * q ** (r * (r - 1) // 2)) == 0

    # Direct check of both Bailey pairs up to n = 10 to order q^150
    M = 150
    A_list = []
    for r in range(11):
        p = [0] * M
        for s in range(-r, r + 1):
            e = 2 * r * r + r - s * (3 * s + 1) // 2
            if 0 <= e < M:
                p[e] += 1 if s % 2 == 0 else -1
        qsum = [0] * M
        for j in range(2 * r + 1):
            for i in range(M - j):
                qsum[i + j] += p[i]
        A_list.append(qsum)

    for n in range(11):
        tot = [0] * M
        for r in range(n + 1):
            term = A_list[r][:]
            for k in range(1, n - r + 1):
                term = poly_div_1_minus_qk(term, k, M)
            for k in range(2, n + r + 2):
                term = poly_div_1_minus_qk(term, k, M)
            for i in range(M):
                tot[i] += term[i]
        assert tot[0] == 1 and all(x == 0 for x in tot[1:]), f"Bailey pair (a=q) failed at n={n}"

    B_list = [[0] * M]
    for r in range(1, 11):
        p = [0] * M
        for s in range(-r, r):
            e = 2 * r * r - r - s * (3 * s + 1) // 2
            sgn = 1 if s % 2 == 0 else -1
            if 0 <= e + 2 * r < M:
                p[e + 2 * r] += sgn
            if 0 <= e < M:
                p[e] -= sgn
        B_list.append(p)

    for n in range(11):
        tot = [0] * M
        for r in range(n + 1):
            term = B_list[r][:]
            for k in range(1, n - r + 1):
                term = poly_div_1_minus_qk(term, k, M)
            for k in range(1, n + r + 1):
                term = poly_div_1_minus_qk(term, k, M)
            for i in range(M):
                tot[i] += term[i]
        exp0 = 0 if n == 0 else 1
        assert tot[0] == exp0 and all(x == 0 for x in tot[1:]), f"Bailey pair (a=1) failed at n={n}"

    print(f"Check 1 PASSED (Lemma P329: symbolic recurrences r<=12 + both Bailey pairs n<=10 to q^{M}) [{time.time()-t0:.2f}s]")


def check_2_hecke_rogers():
    t0 = time.time()
    N = 1001

    # Compute psi_0, psi_1, F_3(1,1), F_1(1,1) directly from q-hypergeometric definitions
    psi0 = [0] * N
    psi1 = [0] * N
    prod_p = [0] * N
    prod_p[0] = 1
    for m in range(N):
        e1 = m * (m + 1) // 2
        e0 = (m + 1) * (m + 2) // 2
        if e1 >= N:
            break
        for k in range(N - e1):
            psi1[e1 + k] += prod_p[k]
        if e0 < N:
            for k in range(N - e0):
                psi0[e0 + k] += prod_p[k]
        step = m + 1
        for k in range(N - 1, step - 1, -1):
            prod_p[k] += prod_p[k - step]

    F1 = [0] * N
    negF3 = [0] * N
    prod_m = [0] * N
    prod_m[0] = 1
    for m in range(N):
        e1 = m * (m + 1) // 2
        e0 = (m + 1) * (m + 2) // 2
        if e1 >= N:
            break
        sgn = 1 if m % 2 == 0 else -1
        for k in range(N - e1):
            F1[e1 + k] += sgn * prod_m[k]
        if e0 < N:
            for k in range(N - e0):
                negF3[e0 + k] += sgn * prod_m[k]
        step = m + 1
        for k in range(N - 1, step - 1, -1):
            prod_m[k] -= prod_m[k - step]

    # Multiply psi0, psi1 by theta_4(0, q)
    th4 = [0] * N
    th4[0] = 1
    for k in range(1, int(math.isqrt(N)) + 2):
        if k * k < N:
            th4[k * k] = 2 * (1 if k % 2 == 0 else -1)

    def mul_th4(seq):
        out = [0] * N
        for i in range(N):
            v = seq[i]
            if v == 0:
                continue
            out[i] += v
            k = 1
            while i + k * k < N:
                out[i + k * k] += (2 if k % 2 == 0 else -2) * v
                k += 1
        return out

    tpsi0 = mul_th4(psi0)
    tpsi1 = mul_th4(psi1)

    # Build cone sums directly over 3|10r + alpha| > 5|6s + 1|
    hr_tpsi0 = [0] * N
    hr_negF3 = [0] * N
    hr_tpsi1 = [0] * N
    hr_F1 = [0] * N

    # alpha = 1: r >= 1 and r <= -1, -|r| <= s <= |r| - 1
    for m in range(1, 200):
        # min exponent at s = -m: (5m^2 - m)/2 - (3m^2 - m)/2 = m^2
        if m * m >= N:
            break
        for s in range(-m, m):
            sgn_s = 1 if s % 2 == 0 else -1
            sgn_m = 1 if m % 2 == 0 else -1
            es = s * (3 * s + 1) // 2
            # r = +m (X > 0)
            ep = m * (5 * m + 1) // 2 - es
            if ep < N:
                hr_tpsi0[ep] += sgn_s
                hr_negF3[ep] += sgn_m * sgn_s
            # r = -m (X < 0)
            em = m * (5 * m - 1) // 2 - es
            if em < N:
                hr_tpsi0[em] -= sgn_s
                hr_negF3[em] += sgn_m * sgn_s

    # alpha = 3: r = m >= 0 and r = -(m+1) <= -1, -m <= s <= m
    for m in range(0, 200):
        # min exponent at s = m: (5m^2 + 3m)/2 - (3m^2 + m)/2 = m^2 + m
        if m * (m + 1) >= N:
            break
        for s in range(-m, m + 1):
            sgn_s = 1 if s % 2 == 0 else -1
            sgn_m = 1 if m % 2 == 0 else -1
            es = s * (3 * s + 1) // 2
            # r = +m (X > 0)
            ep = m * (5 * m + 3) // 2 - es
            if ep < N:
                hr_tpsi1[ep] += sgn_s
                hr_F1[ep] += sgn_m * sgn_s
            # r = -(m+1) (X < 0)
            em = (5 * m * m + 7 * m + 2) // 2 - es
            if em < N:
                hr_tpsi1[em] -= sgn_s
                hr_F1[em] -= sgn_m * sgn_s

    assert tpsi0 == hr_tpsi0, "theta_4*psi_0 mismatch"
    assert tpsi1 == hr_tpsi1, "theta_4*psi_1 mismatch"
    assert negF3 == hr_negF3, "-F_3(1,1) mismatch"
    assert F1 == hr_F1, "F_1(1,1) mismatch"

    print(f"Check 2 PASSED (Lemma P329: all 4 exact Hecke-Rogers identities to q^{N-1}, 0 mismatches) [{time.time()-t0:.2f}s]")


def check_3_sturm_bound_exact():
    t0 = time.time()
    DMAX = 2000
    H = build_hurwitz_table(DMAX)

    checked = 0
    for D in range(3, DMAX + 1, 4):
        if D % 5 not in (1, 4):
            continue
        checked += 1
        lhs = Fraction(0)
        ymax = int(math.isqrt(D // 15))
        for y in range(-ymax, ymax + 1):
            lhs += (1 if y % 2 == 0 else -1) * H[D - 15 * y * y]
        rhs = Fraction(0)
        for y in range(1, int(math.isqrt(D // 6)) + 5):
            x2 = 15 * y * y - D
            if x2 <= 0:
                continue
            x = math.isqrt(x2)
            if x * x == x2 and 0 < x < 3 * y:
                rhs += (1 if (y - 1) % 2 == 0 else -1) * (3 * y - x)
        assert lhs == rhs, f"Lemma P330 mismatch at D={D}: {lhs} != {rhs}"

    print(f"Check 3 PASSED (Lemma P330: exact rational identity for all {checked} values D <= {DMAX} with D==3(4), (D/5)=+1; Sturm bound = 480) [{time.time()-t0:.2f}s]")
    return H


def check_4_modularity_numerical(H_table):
    t0 = time.time()
    mp.mp.dps = 22

    # 4a. H_hat(tau) vs theta_3(tau)^3 on Gamma_0(4)
    def th3(tau, M=80):
        q = mp.exp(2j * mp.pi * tau)
        s = mp.mpc(1)
        for n in range(1, M):
            s += 2 * (q ** (n * n))
        return s

    def beta_fn(t):
        if t == 0:
            return mp.mpf(2)
        return 2 * mp.exp(-t) - 2 * mp.sqrt(mp.pi * t) * mp.erfc(mp.sqrt(t))

    H_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in H_table[:401]]

    def H_hat(tau):
        q = mp.exp(2j * mp.pi * tau)
        v = mp.im(tau)
        hol = mp.mpc(0)
        qn = mp.mpc(1)
        for c in H_mp:
            if c:
                hol += c * qn
            qn *= q
        nonhol = beta_fn(0)
        for m in range(1, 25):
            t = 4 * mp.pi * m * m * v
            nonhol += 2 * beta_fn(t) * mp.exp(-2j * mp.pi * m * m * tau)
        return hol + nonhol / (16 * mp.pi * mp.sqrt(v))

    tau0 = mp.mpc('0.07', '0.35')
    max_err_4a = mp.mpf(0)
    for a, b, c, d in [(1, 0, 4, 1), (3, 1, 8, 3), (5, 1, 4, 1), (1, 1, 4, 5), (3, 2, 4, 3)]:
        tau1 = (a * tau0 + b) / (c * tau0 + d)
        rH = H_hat(tau1) / (H_hat(tau0) * (c * tau0 + d) ** (mp.mpf(3) / 2))
        rT = (th3(tau1) ** 3) / ((th3(tau0) ** 3) * (c * tau0 + d) ** (mp.mpf(3) / 2))
        max_err_4a = max(max_err_4a, abs(rH / rT - 1))
    assert max_err_4a < mp.mpf('1e-11'), f"4a error too large: {max_err_4a}"

    # 4b. F_15(tau) = pi_hol(theta_4(15 tau) H_hat(tau)) on Gamma_0(240) with char chi_60
    N = 2000
    F15 = [Fraction(0)] * (N + 1)
    F15[0] = Fraction(-1, 12)
    for D in range(1, N + 1):
        if D % 4 == 1:
            continue
        s = Fraction(0)
        ymax = int(math.isqrt(D // 15))
        for y in range(-ymax, ymax + 1):
            s += (1 if y % 2 == 0 else -1) * H_table[D - 15 * y * y]
        for y in range(1, int(math.isqrt(D // 6)) + 5):
            x2 = 15 * y * y - D
            if x2 < 0:
                continue
            x = math.isqrt(x2)
            if x * x == x2 and x <= 3 * y:
                w = Fraction(1, 2) if (x == 0 or x == 3 * y) else Fraction(1)
                sgn = 1 if y % 2 == 0 else -1
                s += w * sgn * ((3 * y - x) if D % 4 == 3 else (5 * y - x))
        F15[D] = s

    F15_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in F15]

    def eval_series(coeffs, tau):
        q = mp.exp(2j * mp.pi * tau)
        s = mp.mpc(0)
        qn = mp.mpc(1)
        for c in coeffs:
            if c:
                s += c * qn
            qn *= q
        return s

    max_err_4b = mp.mpf(0)
    coprime_60 = [d for d in range(1, 60) if math.gcd(d, 60) == 1]
    for d in coprime_60:
        a = pow(d, -1, 240)
        b = (a * d - 1) // 240
        c = 240
        tau_a = mp.mpc(-d, 1) / c
        tau_b = (a * tau_a + b) / (c * tau_a + d)
        ratio = eval_series(F15_mp, tau_b) / (eval_series(F15_mp, tau_a) * (c * tau_a + d) ** 2)
        err = abs(ratio - kronecker(60, d))
        max_err_4b = max(max_err_4b, err)
    assert max_err_4b < mp.mpf('1e-16'), f"4b error too large: {max_err_4b}"

    # 4c. Level-1200 projection test on f = theta_4(15 tau) theta_3(tau)^3
    N2 = 5000
    t3 = [0] * (N2 + 1)
    t3[0] = 1
    for m in range(1, int(math.isqrt(N2)) + 2):
        if m * m <= N2:
            t3[m * m] = 2
    t3_2 = [0] * (N2 + 1)
    for i in range(N2 + 1):
        if t3[i]:
            for j in range(N2 + 1 - i):
                if t3[j]:
                    t3_2[i + j] += t3[i] * t3[j]
    t3_3 = [0] * (N2 + 1)
    for i in range(N2 + 1):
        if t3_2[i]:
            for j in range(N2 + 1 - i):
                if t3[j]:
                    t3_3[i + j] += t3_2[i] * t3[j]
    h_test = [0] * (N2 + 1)
    for y in range(-int(math.isqrt(N2 // 15)) - 2, int(math.isqrt(N2 // 15)) + 3):
        e = 15 * y * y
        if e > N2:
            continue
        sgn = 1 if y % 2 == 0 else -1
        for i in range(N2 + 1 - e):
            D = i + e
            if D % 4 == 3 and D % 5 in (1, 4):
                h_test[D] += sgn * t3_3[i]

    max_err_4c = mp.mpf(0)
    for d in [1, 7, 11, 13, 17, 19, 29]:
        a = pow(d, -1, 1200)
        b = (a * d - 1) // 1200
        c = 1200
        tau_a = mp.mpc(-d, 1) / c
        tau_b = (a * tau_a + b) / (c * tau_a + d)
        ratio = eval_series(h_test, tau_b) / (eval_series(h_test, tau_a) * (c * tau_a + d) ** 2)
        err = abs(ratio - kronecker(60, d))
        max_err_4c = max(max_err_4c, err)
    assert max_err_4c < mp.mpf('1e-7'), f"4c error too large: {max_err_4c}"

    print(
        f"Check 4 PASSED (Lemma P330 modularity: H_hat err={mp.nstr(max_err_4a, 3)}, "
        f"F_15 on Gamma_0(240) all 16 classes err={mp.nstr(max_err_4b, 3)}, "
        f"proj on Gamma_0(1200) err={mp.nstr(max_err_4c, 3)}) [{time.time()-t0:.2f}s]"
    )


def check_5_odd_y_parity():
    t0 = time.time()
    DMAX = 6000
    H = build_hurwitz_table(DMAX)
    tested = 0
    for D in range(11, DMAX + 1):
        if D % 60 not in (11, 59):
            continue
        y = 1
        while 15 * y * y < D:
            val = H[D - 15 * y * y]
            assert val.denominator == 1 and val.numerator % 2 == 0, f"Odd/non-int H({D - 15*y*y})={val} at D={D}, y={y}"
            tested += 1
            y += 2
    print(f"Check 5 PASSED (Lemma P331: H(D - 15 y^2) in 2Z for all {tested} pairs with D <= {DMAX}, D==11,59 mod 60, y odd) [{time.time()-t0:.2f}s]")
    return H


def check_6_pointwise_sign():
    t0 = time.time()
    DMAX = 60000
    pts = 0
    for y in range(1, int(math.isqrt(DMAX // 6)) + 5):
        for x in range(1, 3 * y):
            D = 15 * y * y - x * x
            if D <= 0 or D > DMAX:
                continue
            r60 = D % 60
            if r60 not in (11, 59):
                continue
            pts += 1
            alpha = 1 if r60 == 59 else 3
            Xt = 5 * y - x
            Yt = 3 * y - x
            eps_X = 1 if Xt % 10 == alpha else -1
            eps_Y = 1 if Yt % 6 == 1 else -1
            X = eps_X * Xt
            Y = eps_Y * Yt
            r = (X - alpha) // 10
            s = (Y - 1) // 6
            # Lemma P329 sign: (-1)^s * sgn(X) = (-1)^s * eps_X
            sig1 = (1 if s % 2 == 0 else -1) * eps_X
            # Lemma P330 weight: (-1)^{y-1} * (3y - x)
            w_A = (1 if (y - 1) % 2 == 0 else -1) * Yt
            # Algebraic identity: sig1 - w_A == 1 - (-1)^{(alpha+1)/2} * (-1)^{r+s} (mod 4)
            sign_alpha = -1 if alpha == 1 else 1
            rhs = 1 - sign_alpha * (1 if (r + s) % 2 == 0 else -1)
            assert (sig1 - w_A - rhs) % 4 == 0, f"Sign mismatch at (x,y)=({x},{y}), D={D}"
            # Also verify against x mod 30 definitions of A_0 and B_1
            if alpha == 1:
                in_A0 = 1 if (x % 30) in (1, 4, 26, 29) else 0
                assert (rhs % 4) == (2 * in_A0), f"A_0 indicator mismatch at ({x},{y})"
            else:
                in_B1 = 1 if (x % 30) in (8, 13, 17, 22) else 0
                assert (rhs % 4) == (2 * in_B1), f"B_1 indicator mismatch at ({x},{y})"
    print(f"Check 6 PASSED (Theorem 263: exact pointwise sign identity on all {pts} lattice points D <= {DMAX}) [{time.time()-t0:.2f}s]")


def check_7_end_to_end():
    t0 = time.time()
    N = 1001
    DMAX = 60 * N + 20
    H = build_hurwitz_table(DMAX)

    psi0 = [0] * N
    psi1 = [0] * N
    prod = [0] * N
    prod[0] = 1
    for m in range(N):
        e1 = m * (m + 1) // 2
        e0 = (m + 1) * (m + 2) // 2
        if e1 >= N:
            break
        for k in range(N - e1):
            psi1[e1 + k] += prod[k]
        if e0 < N:
            for k in range(N - e0):
                psi0[e0 + k] += prod[k]
        step = m + 1
        for k in range(N - 1, step - 1, -1):
            prod[k] += prod[k - step]

    A0 = [0] * N
    B1 = [0] * N
    for y in range(1, int(math.isqrt(DMAX // 6)) + 5):
        for x in range(1, 3 * y):
            D = 15 * y * y - x * x
            if D <= 0 or D > DMAX:
                continue
            if D % 60 == 59 and (x % 30) in (1, 4, 26, 29):
                n = (D + 1) // 60
                if n < N:
                    A0[n] += 1
            elif D % 60 == 11 and (x % 30) in (8, 13, 17, 22):
                n = (D - 11) // 60
                if n < N:
                    B1[n] += 1

    for n in range(1, N):
        Hval = H[60 * n - 1]
        assert Hval.denominator == 1
        assert (psi0[n] - Hval.numerator - 2 * A0[n]) % 4 == 0, f"(M0) failed at n={n}"
    for n in range(0, N):
        Hval = H[60 * n + 11]
        assert Hval.denominator == 1
        assert (psi1[n] - Hval.numerator - 2 * B1[n]) % 4 == 0, f"(M1) failed at n={n}"

    print(f"Check 7 PASSED (Theorem 263: end-to-end (M0) and (M1) for n <= {N-1}, 2001 values, 0 mismatches) [{time.time()-t0:.2f}s]")


if __name__ == "__main__":
    t_all = time.time()
    check_1_bailey_pairs()
    check_2_hecke_rogers()
    H2000 = check_3_sturm_bound_exact()
    check_4_modularity_numerical(H2000)
    check_5_odd_y_parity()
    check_6_pointwise_sign()
    check_7_end_to_end()
    print(f"\nALL 7 CHECKS PASSED in {time.time() - t_all:.2f}s")
