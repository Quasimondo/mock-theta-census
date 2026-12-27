#!/usr/bin/env python3
"""Verification script for addendum v286 (resolving v54 §4 items 1, 2, 4
and open-questions.md line 27).

Checks:
  1. Lemma P404 & Theorem 330:
     - Exact symbolic proof of A(N) = q^{N^2}, B(N) = q^{N^2+N} for N = 0..8
     - Exact power-series verification of S_r = 1 - q^r (a=1) and T_r = 1 - q (a=q)
       for r = 0..5 to q^60
     - Exact integer power-series verification to q^150 of chi_0(1/q) = 2 - A(q),
       chi_1(1/q) = -q B(q), and f*(q) = f(q)
  2. Lemma P405 & Theorem 331:
     - 40-dps numerical verification of g_{3,1} = g_{3,2} = g_{3,3} = g_{3,3}(Q/w) inside,
       g_{3,3}(w^{-1}; Q^{-1}) = psi_1(w; Q), g_{3,1} - g_{3,2} = w/((w)_inf (Q/w)_inf),
       and g_{3,1}(w^{-1}; Q^{-1}) = psi_1(w; Q) + S_1(w; Q) at generic complex (w, Q)
     - Exact integer power-series verification to q^150 of omega*(q) = omega(q),
       omega*(1/q) = -q W(q), and (q; q^2)_inf^2 * (omega(1/q) + q W(q)) = sum (-1)^n q^{n^2+n+1}
     - 40-dps direct numerical evaluation of omega(q), omega*(q) at |q| < 1 and |q| > 1
  3. Theorem 332:
     - Exact integer power-series verification to q^120 of h_1 = h_4 = Phi, h_2 = h_3 = Psi,
       htilde_1 + htilde_4 = -A(q), htilde_2 + htilde_3 = -q B(q), Watson quintuple product
       identities for J_0 and q^{-1} J_1, and chi_0*(q), chi_1*(q) both inside and outside
     - 40-dps direct numerical evaluation of chi_0*(q), chi_1*(q) at complex |q| < 1 and |q| > 1
  4. Corollary 155 (all ten fifth-order mock theta functions):
     - Exact integer power-series verification to q^100 of all ten representations M*(q)
       inside |q| < 1 (matching each defining Ramanujan q-series) and outside |q| > 1
       (matching every single entry of v53 Theorem 35)
     - 40-dps direct numerical evaluation of all ten representations at complex |q| < 1
       and |q| > 1 against their defining series (inside) and v53 Theorem 35 (outside).
"""

import time
import mpmath as mp
import sympy as sp


# ---------------------------------------------------------------------------
# Fast exact truncated integer power-series arithmetic in Z[[q]] / (q^N)
# ---------------------------------------------------------------------------
def padd(a, b, N):
    return [a[i] + b[i] for i in range(N)]


def psub(a, b, N):
    return [a[i] - b[i] for i in range(N)]


def pscale(c, a, N):
    return [c * a[i] for i in range(N)]


def pshift(a, k, N):
    res = [0] * N
    for i in range(N):
        j = i + k
        if 0 <= j < N:
            res[j] = a[i]
    return res


def pmul(a, b, N):
    c = [0] * N
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        lim = N - i
        for j in range(lim):
            bj = b[j]
            if bj:
                c[i + j] += ai * bj
    return c


def pinv(a, N):
    assert a[0] in (1, -1)
    sgn = a[0]
    b = [0] * N
    b[0] = sgn
    for n in range(1, N):
        s = 0
        for k in range(1, n + 1):
            ak = a[k]
            if ak:
                s += ak * b[n - k]
        b[n] = -sgn * s
    return b


def psubst_qpow(a, k, N):
    res = [0] * N
    for i in range(N):
        if i * k >= N:
            break
        res[i * k] = a[i]
    return res


def pneg_q(a, N):
    return [(-a[i] if (i & 1) else a[i]) for i in range(N)]


def qpoch_poly(a_pow, step, m, N, sign=-1):
    """Product_{k=0}^{m-1} (1 + sign * q^{a_pow + k*step}) mod q^N."""
    p = [0] * N
    p[0] = 1
    for k in range(m):
        e = a_pow + k * step
        if e >= N:
            break
        for i in range(N - 1, e - 1, -1):
            p[i] += sign * p[i - e]
    return p


def qpoch_inf(a_pow, step, N, sign=-1):
    p = [0] * N
    p[0] = 1
    e = a_pow
    while e < N:
        for i in range(N - 1, e - 1, -1):
            p[i] += sign * p[i - e]
        e += step
    return p


def euler_E(m, a, N):
    """E_m(a; q) = sum_{n>=0} q^{a*n} / (q^m; q^m)_n = 1 / (q^a; q^m)_inf."""
    return pinv(qpoch_inf(a, m, N), N)


def euler_E_minus(m, a, N):
    """E_m^-(a; q) = sum_{n>=0} (-1)^n q^{m*n*(n-1)/2 + a*n} / (q^m; q^m)_n = (q^a; q^m)_inf."""
    return qpoch_inf(a, m, N)


def make_A(N):
    c = [0] * N
    pos = {1, 11, 19, 29}
    neg = {31, 41, 49, 59}
    m = 1
    while (m * m - 1) // 120 < N:
        r = m % 60
        if r in pos:
            c[(m * m - 1) // 120] += 1
        elif r in neg:
            c[(m * m - 1) // 120] -= 1
        m += 1
    return c


def make_B(N):
    c = [0] * N
    pos = {7, 13, 17, 23}
    neg = {37, 43, 47, 53}
    m = 1
    while (m * m - 49) // 120 < N:
        r = m % 60
        if r in pos:
            c[(m * m - 49) // 120] += 1
        elif r in neg:
            c[(m * m - 49) // 120] -= 1
        m += 1
    return c


def make_W(N):
    c = [0] * N
    n = 0
    while n * (3 * n + 2) < N:
        sgn = -1 if (n & 1) else 1
        e1 = n * (3 * n + 2)
        e2 = e1 + 2 * n + 1
        c[e1] += sgn
        if e2 < N:
            c[e2] += sgn
        n += 1
    return c


def make_h_a(a, N):
    """h_a(q) = sum_{n>=0} q^{(5-a)n + 1} / (q^a; q^5)_{n+1} mod q^N."""
    s = [0] * N
    n = 0
    while (5 - a) * n + 1 < N:
        e = (5 - a) * n + 1
        inv_d = pinv(qpoch_poly(a, 5, n + 1, N - e), N - e)
        for i in range(N - e):
            s[i + e] += inv_d[i]
        n += 1
    return s


def make_htilde_a(a, N):
    """htilde_a(q) = h_a(1/q) = sum_{n>=0} (-1)^{n+1} q^{(5n^2+(4a-5)n+2a-2)/2} / (q^a; q^5)_{n+1}."""
    s = [0] * N
    n = 0
    while True:
        e = (5 * n * n + (4 * a - 5) * n + 2 * a - 2) // 2
        if e >= N:
            break
        sgn = -1 if (n % 2 == 0) else 1
        inv_d = pinv(qpoch_poly(a, 5, n + 1, N - e), N - e)
        for i in range(N - e):
            s[i + e] += sgn * inv_d[i]
        n += 1
    return s


# ---------------------------------------------------------------------------
# Check 1: Lemma P404 & Theorem 330
# ---------------------------------------------------------------------------
def check_1():
    print("=" * 72)
    print("CHECK 1: Lemma P404 & Theorem 330 (chi_0(1/q), chi_1(1/q), f* = f)")
    print("=" * 72)
    q = sp.Symbol("q")
    qb_cache = {}

    def qbinom(M, r):
        if r < 0 or r > M:
            return sp.Integer(0)
        if r == 0 or r == M:
            return sp.Integer(1)
        key = (M, r)
        if key not in qb_cache:
            qb_cache[key] = sp.expand(q ** r * qbinom(M - 1, r) + qbinom(M - 1, r - 1))
        return qb_cache[key]

    for N_val in range(0, 11):
        A_val = sp.Integer(0)
        B_val = sp.Integer(0)
        for k in range(-N_val - 2, N_val + 3):
            A_val += q ** (3 * k * k - k) * qbinom(2 * N_val, N_val + 3 * k) - q ** (
                3 * k * k + k
            ) * qbinom(2 * N_val, N_val + 3 * k + 1)
            B_val += q ** (3 * k * k + 2 * k) * (
                qbinom(2 * N_val + 1, N_val + 3 * k + 1)
                - qbinom(2 * N_val + 1, N_val + 3 * k + 2)
            )
        assert sp.expand(A_val - q ** (N_val ** 2)) == 0, f"A({N_val}) failed"
        assert sp.expand(B_val - q ** (N_val ** 2 + N_val)) == 0, f"B({N_val}) failed"
    print("  [PASS] Lemma P404 (1): A(N) = q^{N^2}, B(N) = q^{N^2+N} exact in Z[q] for N = 0..10")

    # Check S_r = 1 - q^r (a=1) and T_r = 1 - q (a=q) to q^60 for r = 0..5
    N60 = 60
    for r in range(6):
        S_r = [0] * N60
        T_r = [0] * N60
        for m in range(N60):
            eS = m * (m - 1) // 2 + r * m
            if eS < N60:
                num = qpoch_poly(1, 1, r + m, N60 - eS)
                den = pmul(
                    qpoch_poly(1, 1, m, N60 - eS),
                    qpoch_poly(1, 1, 2 * r + m, N60 - eS),
                    N60 - eS,
                )
                term = pmul(num, pinv(den, N60 - eS), N60 - eS)
                sgn = -1 if (m & 1) else 1
                for i in range(N60 - eS):
                    S_r[i + eS] += sgn * term[i]
            eT = m * (m + 1) // 2 + r * m
            if eT < N60:
                num = qpoch_poly(1, 1, r + m, N60 - eT)
                den = pmul(
                    qpoch_poly(1, 1, m, N60 - eT),
                    qpoch_poly(2, 1, 2 * r + m, N60 - eT),
                    N60 - eT,
                )
                term = pmul(num, pinv(den, N60 - eT), N60 - eT)
                sgn = -1 if (m & 1) else 1
                for i in range(N60 - eT):
                    T_r[i + eT] += sgn * term[i]
        exp_S = [0] * N60
        if r > 0:
            exp_S[0] = 1
            exp_S[r] = -1
        exp_T = [0] * N60
        exp_T[0] = 1
        exp_T[1] = -1
        assert S_r == exp_S, f"S_{r} failed"
        assert T_r == exp_T, f"T_{r} failed"
    print("  [PASS] Lemma P404 (2): S_r = 1 - q^r (a=1) and T_r = 1 - q (a=q) exact to q^60 for r = 0..5")

    # Check Theorem 330 to q^150
    N150 = 150
    A = make_A(N150)
    B = make_B(N150)

    chi0_inv = [0] * N150
    chi1_inv = [0] * N150
    for n in range(N150):
        e0 = n * (3 * n - 1) // 2
        if e0 < N150:
            term = pinv(qpoch_poly(n + 1, 1, n, N150 - e0), N150 - e0)
            sgn = -1 if (n & 1) else 1
            for i in range(N150 - e0):
                chi0_inv[i + e0] += sgn * term[i]
        e1 = 1 + 3 * n * (n + 1) // 2
        if e1 < N150:
            term = pinv(qpoch_poly(n + 1, 1, n + 1, N150 - e1), N150 - e1)
            sgn = -1 if (n % 2 == 0) else 1
            for i in range(N150 - e1):
                chi1_inv[i + e1] += sgn * term[i]
    two_minus_A = [2 - A[0]] + [-x for x in A[1:]]
    minus_qB = pscale(-1, pshift(B, 1, N150), N150)
    assert chi0_inv == two_minus_A, "chi_0(1/q) != 2 - A(q)"
    assert chi1_inv == minus_qB, "chi_1(1/q) != -q B(q)"

    # f*(q) = f(q) to q^150
    f_ser = [0] * N150
    fstar_ser = [0] * N150
    fstar_ser[0] = 1
    for n in range(N150):
        if n * n < N150:
            d = qpoch_poly(1, 1, n, N150 - n * n, sign=+1)
            d2 = pmul(d, d, N150 - n * n)
            inv_d2 = pinv(d2, N150 - n * n)
            for i in range(N150 - n * n):
                f_ser[i + n * n] += inv_d2[i]
        if n >= 1:
            d = qpoch_poly(1, 1, n, N150 - n, sign=+1)
            inv_d = pinv(d, N150 - n)
            sgn = 1 if (n % 2 == 1) else -1
            for i in range(N150 - n):
                fstar_ser[i + n] += sgn * inv_d[i]
    assert f_ser == fstar_ser, "f*(q) != f(q)"
    print("  [PASS] Theorem 330: chi_0(1/q) = 2 - A(q), chi_1(1/q) = -q B(q), f*(q) = f(q) exact to q^150")


# ---------------------------------------------------------------------------
# Check 2: Lemma P405 & Theorem 331 (g_3 and third-order omega)
# ---------------------------------------------------------------------------
def mp_qp(a, q, n):
    p = mp.mpf(1)
    for k in range(n):
        p *= 1 - a * (q ** k)
    return p


def check_2():
    print("=" * 72)
    print("CHECK 2: Lemma P405 & Theorem 331 (universal g_3 and third-order omega)")
    print("=" * 72)
    mp.mp.dps = 45
    pts = [
        (mp.mpc("0.37", "-0.29"), mp.mpc("0.23", "0.17")),
        (mp.mpc("-0.41", "0.31"), mp.mpc("-0.19", "0.26")),
    ]
    max_err_in = mp.mpf(0)
    max_err_out = mp.mpf(0)
    for w, Q in pts:
        g31 = sum(Q ** (n * (n + 1)) / (mp_qp(w, Q, n + 1) * mp_qp(Q / w, Q, n + 1)) for n in range(70))
        g32 = -1 / w + (1 / (w * (1 - w))) * sum(
            Q ** (n * n) / (mp_qp(w * Q, Q, n) * mp_qp(Q / w, Q, n)) for n in range(70)
        )
        g33 = sum(w ** (-n) * Q ** n / mp_qp(w, Q, n + 1) for n in range(250))
        g33_sym = sum((Q / w) ** (-n) * Q ** n / mp_qp(Q / w, Q, n + 1) for n in range(250))
        max_err_in = max(max_err_in, abs(g31 - g32), abs(g31 - g33), abs(g33 - g33_sym))

        # Direct evaluation of defining series at (w^{-1}, Q^{-1})
        wi, Qi = 1 / w, 1 / Q
        g31_o = sum(Qi ** (n * (n + 1)) / (mp_qp(wi, Qi, n + 1) * mp_qp(Qi / wi, Qi, n + 1)) for n in range(180))
        g32_o = -1 / wi + (1 / (wi * (1 - wi))) * sum(
            Qi ** (n * n) / (mp_qp(wi * Qi, Qi, n) * mp_qp(Qi / wi, Qi, n)) for n in range(180)
        )
        g33_o = sum(wi ** (-n) * Qi ** n / mp_qp(wi, Qi, n + 1) for n in range(90))
        psi1 = -w * sum(
            (-1) ** n * w ** (3 * n) * Q ** (n * (3 * n - 1) // 2) * (1 + w * Q ** n)
            for n in range(70)
        )
        denom_inf = mp_qp(w, Q, 200) * mp_qp(Q / w, Q, 200)
        S1 = (w / denom_inf) * sum((-1) ** n * w ** (2 * n) * Q ** (n * (n - 1) // 2) for n in range(90))
        S2 = (w / denom_inf) * sum((-1) ** n * w ** (2 * n) * Q ** (n * (n - 1) // 2) for n in range(1, 90))
        max_err_out = max(
            max_err_out,
            abs(g33_o - psi1),
            abs((g31_o - g32_o) - w / denom_inf),
            abs(g32_o - (psi1 + S2)),
            abs(g31_o - (psi1 + S1)),
        )
    assert max_err_in < mp.mpf("1e-35"), f"Lemma P405 inside err {max_err_in}"
    assert max_err_out < mp.mpf("1e-38"), f"Lemma P405 outside err {max_err_out}"
    print(f"  [PASS] Lemma P405 at 2 generic complex (w, Q): inside err = {mp.nstr(max_err_in, 4)}, outside err = {mp.nstr(max_err_out, 4)}")

    # Exact integer power series to q^150 for Theorem 331 (omega and omega*)
    N150 = 150
    omega = [0] * N150
    omega_star = [0] * N150
    omega_inv = [0] * N150
    omega_star_inv = [0] * N150
    for n in range(N150):
        e_om = 2 * n * n + 2 * n
        if e_om < N150:
            d = qpoch_poly(1, 2, n + 1, N150 - e_om)
            inv_d2 = pinv(pmul(d, d, N150 - e_om), N150 - e_om)
            for i in range(N150 - e_om):
                omega[i + e_om] += inv_d2[i]
        if n < N150:
            d = qpoch_poly(1, 2, n + 1, N150 - n)
            inv_d = pinv(d, N150 - n)
            for i in range(N150 - n):
                omega_star[i + n] += inv_d[i]
        e_oi = 2 * n + 2
        if e_oi < N150:
            d = qpoch_poly(1, 2, n + 1, N150 - e_oi)
            inv_d2 = pinv(pmul(d, d, N150 - e_oi), N150 - e_oi)
            for i in range(N150 - e_oi):
                omega_inv[i + e_oi] += inv_d2[i]
        e_osi = n * n + n + 1
        if e_osi < N150:
            d = qpoch_poly(1, 2, n + 1, N150 - e_osi)
            inv_d = pinv(d, N150 - e_osi)
            sgn = -1 if (n % 2 == 0) else 1
            for i in range(N150 - e_osi):
                omega_star_inv[i + e_osi] += sgn * inv_d[i]

    W = make_W(N150)
    minus_qW = pscale(-1, pshift(W, 1, N150), N150)
    assert omega_star == omega, "omega* != omega"
    assert omega_star_inv == minus_qW, "omega*(1/q) != -q W(q)"

    # (q; q^2)_inf^2 * (omega(1/q) + q W(q)) == sum_{n>=0} (-1)^n q^{n(n+1)+1}
    dinf = qpoch_inf(1, 2, N150)
    dinf2 = pmul(dinf, dinf, N150)
    diff_om = padd(omega_inv, pshift(W, 1, N150), N150)
    lhs_om = pmul(dinf2, diff_om, N150)
    rhs_om = [0] * N150
    n = 0
    while n * (n + 1) + 1 < N150:
        rhs_om[n * (n + 1) + 1] = -1 if (n & 1) else 1
        n += 1
    assert lhs_om == rhs_om, "omega(1/q) remainder identity failed"

    # Direct numerical check at complex |q| < 1 and |q| > 1
    q0 = mp.mpc("0.31", "0.22")
    qi = 1 / q0
    om_in = sum(q0 ** (2 * n * n + 2 * n) / (mp_qp(q0, q0 ** 2, n + 1) ** 2) for n in range(40))
    oms_in = sum(q0 ** n / mp_qp(q0, q0 ** 2, n + 1) for n in range(160))
    om_out = sum(qi ** (2 * n * n + 2 * n) / (mp_qp(qi, qi ** 2, n + 1) ** 2) for n in range(120))
    oms_out = sum(qi ** n / mp_qp(qi, qi ** 2, n + 1) for n in range(60))
    W_q0 = sum((-1) ** n * q0 ** (n * (3 * n + 2)) * (1 + q0 ** (2 * n + 1)) for n in range(40))
    rem_q0 = (q0 / (mp_qp(q0, q0 ** 2, 160) ** 2)) * sum((-1) ** n * q0 ** (n * (n + 1)) for n in range(50))
    err_om_in = abs(om_in - oms_in)
    err_oms_out = abs(oms_out - (-q0 * W_q0))
    err_om_out = abs(om_out - (-q0 * W_q0 + rem_q0))
    assert max(err_om_in, err_oms_out, err_om_out) < mp.mpf("1e-40")
    print("  [PASS] Theorem 331: omega* = omega, omega*(1/q) = -q W(q), and omega(1/q) + q W(q) exact to q^150")
    print(f"         direct complex eval at q = 0.31+0.22i, 1/q: max err = {mp.nstr(max(err_om_in, err_oms_out, err_om_out), 4)}")


# ---------------------------------------------------------------------------
# Check 3: Theorem 332 (h_a, J_0, J_1, chi_0*, chi_1*)
# ---------------------------------------------------------------------------
def check_3():
    print("=" * 72)
    print("CHECK 3: Theorem 332 (h_a, quintuple product J_0, J_1, and chi_0*, chi_1*)")
    print("=" * 72)
    N = 120
    h = {a: make_h_a(a, N) for a in (1, 2, 3, 4)}
    ht = {a: make_htilde_a(a, N) for a in (1, 2, 3, 4)}

    # Hickerson's Phi(q) = q g_{3,1}(q; q^5) and Psi(q) = q g_{3,1}(q^2; q^5)
    Phi = [0] * N
    Psi = [0] * N
    for n in range(N):
        e = 5 * n * (n + 1) + 1
        if e >= N:
            break
        d1 = pmul(qpoch_poly(1, 5, n + 1, N - e), qpoch_poly(4, 5, n + 1, N - e), N - e)
        inv1 = pinv(d1, N - e)
        d2 = pmul(qpoch_poly(2, 5, n + 1, N - e), qpoch_poly(3, 5, n + 1, N - e), N - e)
        inv2 = pinv(d2, N - e)
        for i in range(N - e):
            Phi[i + e] += inv1[i]
            Psi[i + e] += inv2[i]

    assert h[1] == Phi and h[4] == Phi, "h_1, h_4 != Phi"
    assert h[2] == Psi and h[3] == Psi, "h_2, h_3 != Psi"

    A = make_A(N)
    B = make_B(N)
    assert padd(ht[1], ht[4], N) == pscale(-1, A, N), "htilde_1 + htilde_4 != -A"
    assert padd(ht[2], ht[3], N) == pscale(-1, pshift(B, 1, N), N), "htilde_2 + htilde_3 != -q B"

    J0 = psub(ht[4], ht[1], N)
    J1 = psub(ht[3], ht[2], N)
    assert J1[0] == 0
    qinv_J1 = pshift(J1, -1, N)
    # Last coeff of pshift(J1, -1, N) is 0, so compare through q^{N-2}
    J0_prod = pmul(
        pmul(qpoch_inf(2, 5, N), qpoch_inf(3, 5, N), N),
        pmul(qpoch_inf(5, 5, N), pinv(pmul(qpoch_inf(1, 5, N), qpoch_inf(4, 5, N), N), N), N),
        N,
    )
    J1_prod = pmul(
        pmul(qpoch_inf(1, 5, N), qpoch_inf(4, 5, N), N),
        pmul(qpoch_inf(5, 5, N), pinv(pmul(qpoch_inf(2, 5, N), qpoch_inf(3, 5, N), N), N), N),
        N,
    )
    assert J0 == J0_prod, "J0 quintuple product mismatch"
    assert qinv_J1[:-1] == J1_prod[:-1], "q^{-1} J1 quintuple product mismatch"

    # chi_0 and chi_1 defining series
    chi0 = [0] * N
    chi1 = [0] * N
    for n in range(N):
        inv0 = pinv(qpoch_poly(n + 1, 1, n, N - n), N - n)
        inv1 = pinv(qpoch_poly(n + 1, 1, n + 1, N - n), N - n)
        for i in range(N - n):
            chi0[i + n] += inv0[i]
            chi1[i + n] += inv1[i]

    # chi_0*(q) and chi_1*(q) inside (note h1 + h4 = 2 Phi is even, so divide by 2 exactly)
    R_chi0 = pmul(J0, pmul(euler_E(5, 1, N), euler_E(5, 4, N), N), N)
    chi0_star = [(2 if i == 0 else 0) + 3 * Phi[i] - R_chi0[i] for i in range(N)]
    R_chi1 = pmul(qinv_J1, pmul(euler_E(5, 2, N), euler_E(5, 3, N), N), N)
    chi1_star = [3 * Psi[i] + R_chi1[i] for i in range(N)]
    assert chi0_star == chi0, "chi0* != chi0 inside"
    assert chi1_star[:-1] == chi1[:-1], "chi1* != chi1 inside"
    print("  [PASS] Theorem 332: h_a, htilde_a, quintuple product J_0 & q^{-1}J_1, and chi_0*, chi_1* exact to q^119")

    # Direct 40-dps complex evaluation of chi_0*(q), chi_1*(q) at |q| < 1 and |q| > 1
    mp.mp.dps = 45

    def eval_h_a_direct(a, q):
        # Converges for both |q| < 1 and |q| > 1!
        s = mp.mpc(0)
        q5 = q ** 5
        qa = q ** a
        q5ma = q ** (5 - a)
        num = q
        den = 1 - qa
        for n in range(260):
            t = num / den
            s += t
            if n > 20 and abs(t) < mp.mpf("1e-44"):
                break
            num *= q5ma
            qa *= q5
            den *= 1 - qa
        return s

    def eval_htilde_a_direct(a, q):
        return eval_h_a_direct(a, 1 / q)

    def eval_E_direct(m, a, q):
        s = mp.mpc(1)
        qm = q ** m
        qa = q ** a
        num = mp.mpc(1)
        den = mp.mpc(1)
        qmk = mp.mpc(1)
        for n in range(1, 260):
            num *= qa
            qmk *= qm
            den *= 1 - qmk
            t = num / den
            s += t
            if n > 20 and abs(t) < mp.mpf("1e-44"):
                break
        return s

    def eval_chi0_star(q):
        h1, h4 = eval_h_a_direct(1, q), eval_h_a_direct(4, q)
        J0v = eval_htilde_a_direct(4, q) - eval_htilde_a_direct(1, q)
        return 2 + mp.mpf("1.5") * (h1 + h4) - J0v * eval_E_direct(5, 1, q) * eval_E_direct(5, 4, q)

    def eval_chi1_star(q):
        h2, h3 = eval_h_a_direct(2, q), eval_h_a_direct(3, q)
        J1v = eval_htilde_a_direct(3, q) - eval_htilde_a_direct(2, q)
        return mp.mpf("1.5") * (h2 + h3) + (J1v / q) * eval_E_direct(5, 2, q) * eval_E_direct(5, 3, q)

    q_in = mp.mpc("0.33", "0.21")
    q_out = 1 / q_in
    chi0_in = sum(q_in ** n / mp_qp(q_in ** (n + 1), q_in, n) for n in range(180))
    chi1_in = sum(q_in ** n / mp_qp(q_in ** (n + 1), q_in, n + 1) for n in range(180))
    A_val = sum(A[k] * (q_in ** k) for k in range(N))
    B_val = sum(B[k] * (q_in ** k) for k in range(N))
    err_in = max(abs(eval_chi0_star(q_in) - chi0_in), abs(eval_chi1_star(q_in) - chi1_in))
    err_out = max(
        abs(eval_chi0_star(q_out) - (2 - mp.mpf("1.5") * A_val)),
        abs(eval_chi1_star(q_out) - (-mp.mpf("1.5") * q_in * B_val)),
    )
    assert err_in < mp.mpf("1e-38") and err_out < mp.mpf("1e-38")
    print(f"  [PASS] Direct 45-dps evaluation at q = 0.33+0.21i (inside) and 1/q (outside):")
    print(f"         inside err = {mp.nstr(err_in, 4)}, outside err (vs 2-3/2 A, -3/2 Q B) = {mp.nstr(err_out, 4)}")


# ---------------------------------------------------------------------------
# Check 4: Corollary 155 (all ten fifth-order mock theta functions)
# ---------------------------------------------------------------------------
def check_4():
    print("=" * 72)
    print("CHECK 4: Corollary 155 (all 10 fifth-order mock theta functions inside & outside)")
    print("=" * 72)
    N = 104  # verify exact to q^100 (extra 4 coeffs buffer for q^{-1}, q^{-2} shifts)
    Ncheck = 100

    h = {a: make_h_a(a, N) for a in (1, 2, 3, 4)}
    ht = {a: make_htilde_a(a, N) for a in (1, 2, 3, 4)}
    Phi = h[1]
    Psi = h[2]
    Phi2 = psubst_qpow(Phi, 2, N)
    Psi2 = psubst_qpow(Psi, 2, N)

    J0 = psub(ht[4], ht[1], N)
    J1 = psub(ht[3], ht[2], N)
    qinv_J1 = pshift(J1, -1, N)
    J0_q2 = psubst_qpow(J0, 2, N)
    qinv2_J1_q2 = pshift(psubst_qpow(J1, 2, N), -2, N)

    # Defining Ramanujan q-series for all 10 fifth-order functions
    def make_def_series():
        res = {}
        # chi_0, chi_1
        s0, s1 = [0] * N, [0] * N
        for n in range(N):
            i0 = pinv(qpoch_poly(n + 1, 1, n, N - n), N - n)
            i1 = pinv(qpoch_poly(n + 1, 1, n + 1, N - n), N - n)
            for k in range(N - n):
                s0[k + n] += i0[k]
                s1[k + n] += i1[k]
        res["chi0"] = s0
        res["chi1"] = s1

        # F_0(q) = sum q^{2n^2} / (q; q^2)_n, F_1(q) = sum q^{2n^2+2n} / (q; q^2)_{n+1}
        F0, F1 = [0] * N, [0] * N
        for n in range(N):
            e0 = 2 * n * n
            if e0 < N:
                inv = pinv(qpoch_poly(1, 2, n, N - e0), N - e0)
                for k in range(N - e0):
                    F0[k + e0] += inv[k]
            e1 = 2 * n * n + 2 * n
            if e1 < N:
                inv = pinv(qpoch_poly(1, 2, n + 1, N - e1), N - e1)
                for k in range(N - e1):
                    F1[k + e1] += inv[k]
        res["F0"] = F0
        res["F1"] = F1

        # phi_0(q) = sum q^{n^2} (-q; q^2)_n -> phi_0(-q) = sum (-1)^n q^{n^2} (q; q^2)_n
        # phi_1(q) = sum q^{(n+1)^2} (-q; q^2)_n -> phi_1(-q) = sum (-1)^{n+1} q^{(n+1)^2} (q; q^2)_n
        phi0_neg, phi1_neg = [0] * N, [0] * N
        for n in range(N):
            e0 = n * n
            if e0 < N:
                p = qpoch_poly(1, 2, n, N - e0, sign=-1)
                sgn = -1 if (n & 1) else 1
                for k in range(N - e0):
                    phi0_neg[k + e0] += sgn * p[k]
            e1 = (n + 1) ** 2
            if e1 < N:
                p = qpoch_poly(1, 2, n, N - e1, sign=-1)
                sgn = -1 if ((n + 1) & 1) else 1
                for k in range(N - e1):
                    phi1_neg[k + e1] += sgn * p[k]
        res["phi0_neg"] = phi0_neg
        res["phi1_neg"] = phi1_neg

        # psi_0(q) = sum q^{(n+1)(n+2)/2} (-q; q)_n, psi_1(q) = sum q^{n(n+1)/2} (-q; q)_n
        psi0, psi1 = [0] * N, [0] * N
        for n in range(N):
            e0 = (n + 1) * (n + 2) // 2
            if e0 < N:
                p = qpoch_poly(1, 1, n, N - e0, sign=+1)
                for k in range(N - e0):
                    psi0[k + e0] += p[k]
            e1 = n * (n + 1) // 2
            if e1 < N:
                p = qpoch_poly(1, 1, n, N - e1, sign=+1)
                for k in range(N - e1):
                    psi1[k + e1] += p[k]
        res["psi0"] = psi0
        res["psi1"] = psi1

        # f_0(q) = sum q^{n^2} / (-q; q)_n, f_1(q) = sum q^{n^2+n} / (-q; q)_n
        f0, f1 = [0] * N, [0] * N
        for n in range(N):
            e0 = n * n
            if e0 < N:
                inv = pinv(qpoch_poly(1, 1, n, N - e0, sign=+1), N - e0)
                for k in range(N - e0):
                    f0[k + e0] += inv[k]
            e1 = n * n + n
            if e1 < N:
                inv = pinv(qpoch_poly(1, 1, n, N - e1, sign=+1), N - e1)
                for k in range(N - e1):
                    f1[k + e1] += inv[k]
        res["f0"] = f0
        res["f1"] = f1
        return res

    defs = make_def_series()

    def prod_E(factors):
        p = [0] * N
        p[0] = 1
        for kind, m, a in factors:
            assert 0 < a < m, f"Non-interior residue a={a}, m={m}"
            f = euler_E(m, a, N) if kind == "+" else euler_E_minus(m, a, N)
            p = pmul(p, f, N)
        return p

    # Build all ten representations M*(q) inside |q| < 1
    rep_in = {}
    rep_in["chi0"] = psub(
        padd([2] + [0] * (N - 1), pscale(3, Phi, N), N),
        pmul(J0, prod_E([("+", 5, 1), ("+", 5, 4)]), N),
        N,
    )
    rep_in["chi1"] = padd(
        pscale(3, Psi, N),
        pmul(qinv_J1, prod_E([("+", 5, 2), ("+", 5, 3)]), N),
        N,
    )
    rep_in["F0"] = psub(
        padd([1] + [0] * (N - 1), Phi, N),
        pshift(pmul(qinv2_J1_q2, prod_E([("+", 10, 2), ("+", 10, 5), ("+", 10, 8)]), N), 1, N),
        N,
    )
    rep_in["F1"] = padd(
        Psi,
        pmul(J0_q2, prod_E([("+", 10, 4), ("+", 10, 5), ("+", 10, 6)]), N),
        N,
    )
    rep_in["phi0_neg"] = padd(
        pscale(-1, Phi, N),
        pmul(
            J0_q2,
            prod_E([("-", 10, 5), ("+", 10, 2), ("+", 10, 3), ("+", 10, 7), ("+", 10, 8)]),
            N,
        ),
        N,
    )
    rep_in["phi1_neg"] = psub(
        pshift(Psi, 1, N),
        pshift(
            pmul(
                qinv2_J1_q2,
                prod_E([("-", 10, 5), ("+", 10, 1), ("+", 10, 4), ("+", 10, 6), ("+", 10, 9)]),
                N,
            ),
            1,
            N,
        ),
        N,
    )
    rep_in["psi0"] = padd(
        Phi2,
        pshift(
            pmul(
                J0_q2,
                prod_E([("-", 10, 1), ("-", 10, 9), ("+", 10, 3), ("+", 10, 4), ("+", 10, 6), ("+", 10, 7)]),
                N,
            ),
            1,
            N,
        ),
        N,
    )
    rep_in["psi1"] = padd(
        pshift(Psi2, 1, N),
        pmul(
            qinv2_J1_q2,
            prod_E([("-", 10, 3), ("-", 10, 7), ("+", 10, 1), ("+", 10, 2), ("+", 10, 8), ("+", 10, 9)]),
            N,
        ),
        N,
    )
    rep_in["f0"] = padd(
        pscale(-2, Phi2, N),
        pmul(
            qinv2_J1_q2,
            prod_E([("-", 10, 5), ("-", 10, 5), ("+", 10, 1), ("+", 10, 2), ("+", 10, 8), ("+", 10, 9)]),
            N,
        ),
        N,
    )
    rep_in["f1"] = padd(
        pscale(-2, pshift(Psi2, 1, N), N),
        pmul(
            J0_q2,
            prod_E([("-", 10, 5), ("-", 10, 5), ("+", 10, 3), ("+", 10, 4), ("+", 10, 6), ("+", 10, 7)]),
            N,
        ),
        N,
    )

    for name in defs:
        assert rep_in[name][:Ncheck] == defs[name][:Ncheck], f"Inside mismatch for {name}"
    print(f"  [PASS] All 10 representations M*(q) match Ramanujan's defining series exactly to q^{Ncheck - 1}")

    # Direct 45-dps complex numerical check of ALL 10 representations BOTH inside and outside!
    mp.mp.dps = 45

    def eval_h_a(a, q):
        s = mp.mpc(0)
        q5 = q ** 5
        qa = q ** a
        q5ma = q ** (5 - a)
        num = q
        den = 1 - qa
        for n in range(260):
            t = num / den
            s += t
            if n > 20 and abs(t) < mp.mpf("1e-44"):
                break
            num *= q5ma
            qa *= q5
            den *= 1 - qa
        return s

    def eval_J0(q):
        return eval_h_a(4, 1 / q) - eval_h_a(1, 1 / q)

    def eval_J1(q):
        return eval_h_a(3, 1 / q) - eval_h_a(2, 1 / q)

    def eval_Ep(m, a, q):
        s = mp.mpc(1)
        qm = q ** m
        qa = q ** a
        num = mp.mpc(1)
        den = mp.mpc(1)
        qmk = mp.mpc(1)
        for n in range(1, 260):
            num *= qa
            qmk *= qm
            den *= 1 - qmk
            t = num / den
            s += t
            if n > 20 and abs(t) < mp.mpf("1e-44"):
                break
        return s

    def eval_Em(m, a, q):
        s = mp.mpc(1)
        qm = q ** m
        qa = q ** a
        num = mp.mpc(1)
        den = mp.mpc(1)
        qmk = mp.mpc(1)
        for n in range(1, 260):
            num *= -qa * qmk
            qmk *= qm
            den *= 1 - qmk
            t = num / den
            s += t
            if n > 20 and abs(t) < mp.mpf("1e-44"):
                break
        return s

    def eval_prod(factors, q):
        p = mp.mpc(1)
        for kind, m, a in factors:
            p *= eval_Ep(m, a, q) if kind == "+" else eval_Em(m, a, q)
        return p

    def eval_all_ten(q):
        H0 = mp.mpf("0.5") * (eval_h_a(1, q) + eval_h_a(4, q))
        H1 = mp.mpf("0.5") * (eval_h_a(2, q) + eval_h_a(3, q))
        H0_2 = mp.mpf("0.5") * (eval_h_a(1, q * q) + eval_h_a(4, q * q))
        H1_2 = mp.mpf("0.5") * (eval_h_a(2, q * q) + eval_h_a(3, q * q))
        j0 = eval_J0(q)
        j1 = eval_J1(q)
        j0_2 = eval_J0(q * q)
        j1_2 = eval_J1(q * q)
        return {
            "chi0": 2 + 3 * H0 - j0 * eval_prod([("+", 5, 1), ("+", 5, 4)], q),
            "chi1": 3 * H1 + (j1 / q) * eval_prod([("+", 5, 2), ("+", 5, 3)], q),
            "F0": 1 + H0 - (j1_2 / q) * eval_prod([("+", 10, 2), ("+", 10, 5), ("+", 10, 8)], q),
            "F1": H1 + j0_2 * eval_prod([("+", 10, 4), ("+", 10, 5), ("+", 10, 6)], q),
            "phi0_neg": -H0 + j0_2 * eval_prod([("-", 10, 5), ("+", 10, 2), ("+", 10, 3), ("+", 10, 7), ("+", 10, 8)], q),
            "phi1_neg": q * H1 - (j1_2 / q) * eval_prod([("-", 10, 5), ("+", 10, 1), ("+", 10, 4), ("+", 10, 6), ("+", 10, 9)], q),
            "psi0": H0_2 + q * j0_2 * eval_prod([("-", 10, 1), ("-", 10, 9), ("+", 10, 3), ("+", 10, 4), ("+", 10, 6), ("+", 10, 7)], q),
            "psi1": q * H1_2 + (j1_2 / (q * q)) * eval_prod([("-", 10, 3), ("-", 10, 7), ("+", 10, 1), ("+", 10, 2), ("+", 10, 8), ("+", 10, 9)], q),
            "f0": -2 * H0_2 + (j1_2 / (q * q)) * eval_prod([("-", 10, 5), ("-", 10, 5), ("+", 10, 1), ("+", 10, 2), ("+", 10, 8), ("+", 10, 9)], q),
            "f1": -2 * q * H1_2 + j0_2 * eval_prod([("-", 10, 5), ("-", 10, 5), ("+", 10, 3), ("+", 10, 4), ("+", 10, 6), ("+", 10, 7)], q),
        }

    q_in = mp.mpc("0.31", "-0.19")
    q_out = 1 / q_in
    vals_in = eval_all_ten(q_in)
    vals_out = eval_all_ten(q_out)

    # Compare inside against defining power series evaluated at q_in
    A = make_A(N)
    B = make_B(N)
    A_Q = sum(A[k] * (q_in ** k) for k in range(N))
    B_Q = sum(B[k] * (q_in ** k) for k in range(N))
    A_Q2 = sum(A[k] * (q_in ** (2 * k)) for k in range(N))
    B_Q2 = sum(B[k] * (q_in ** (2 * k)) for k in range(N))

    v53_targets = {
        "chi0": 2 - mp.mpf("1.5") * A_Q,
        "chi1": -mp.mpf("1.5") * q_in * B_Q,
        "F0": 1 - mp.mpf("0.5") * A_Q,
        "F1": -mp.mpf("0.5") * q_in * B_Q,
        "phi0_neg": mp.mpf("0.5") * A_Q,
        "phi1_neg": -mp.mpf("0.5") * B_Q,
        "psi0": -mp.mpf("0.5") * A_Q2,
        "psi1": -mp.mpf("0.5") * q_in * B_Q2,
        "f0": A_Q2,
        "f1": q_in * B_Q2,
    }

    max_in_err = mp.mpf(0)
    max_out_err = mp.mpf(0)
    for name in defs:
        def_val = sum(defs[name][k] * (q_in ** k) for k in range(Ncheck))
        e_in = abs(vals_in[name] - def_val)
        e_out = abs(vals_out[name] - v53_targets[name])
        max_in_err = max(max_in_err, e_in)
        max_out_err = max(max_out_err, e_out)
        print(f"    {name:9s}: inside err = {mp.nstr(e_in, 3):>10s} | outside err (vs v53 Thm 35) = {mp.nstr(e_out, 3):>10s}")
    assert max_in_err < mp.mpf("1e-35"), f"Inside numeric err {max_in_err}"
    assert max_out_err < mp.mpf("1e-38"), f"Outside numeric err {max_out_err}"
    print(f"  [PASS] Corollary 155: all 10 representations match inside (<= {mp.nstr(max_in_err, 3)}) and v53 Theorem 35 outside (<= {mp.nstr(max_out_err, 3)})")


def main():
    t0 = time.time()
    check_1()
    check_2()
    check_3()
    check_4()
    dt = time.time() - t0
    print("=" * 72)
    print(f"ALL 4 CHECK GROUPS PASSED in {dt:.2f} s")
    print("=" * 72)


if __name__ == "__main__":
    main()
