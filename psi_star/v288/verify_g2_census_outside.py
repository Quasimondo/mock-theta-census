#!/usr/bin/env python3
"""Verification script for Addendum v288:
The g_2 census hits C_1(q) = H(-omega; q) and C_2(q) = H(omega; q)
outside the unit disc via Bringmann-Folsom-Rhoades Theorem 4.2,
Appell-Lerch / Zwegers completion, pure-false-theta convergent-both-sides
representations H^*, C_1^*, C_2^*, and radial asymptotics.
"""
import mpmath as mp

# =============================================================================
# Exact integer power series helpers (mod q^N)
# =============================================================================
def poly_mul(a, b, N):
    res = [0] * N
    for i in range(N):
        ai = a[i]
        if ai:
            for j in range(N - i):
                res[i + j] += ai * b[j]
    return res

def poly_inv(a, N):
    assert a[0] == 1
    res = [0] * N
    res[0] = 1
    for n in range(1, N):
        s = 0
        for k in range(1, n + 1):
            ak = a[k]
            if ak:
                s += ak * res[n - k]
        res[n] = -s
    return res

def qp_series(a, shift, step, n, N):
    """Exact truncated power series of (a * q^shift; q^step)_n mod q^N."""
    p = [0] * N
    p[0] = 1
    for k in range(n):
        e = shift + k * step
        if e == 0:
            p = [x * (1 - a) for x in p]
        elif e < N:
            for i in range(N - 1, e - 1, -1):
                p[i] -= a * p[i - e]
    return p

def qp_inf_series(a, shift, step, N):
    """Exact truncated power series of (a * q^shift; q^step)_inf mod q^N."""
    p = [0] * N
    p[0] = 1
    k = 0
    while shift + k * step < N:
        e = shift + k * step
        for i in range(N - 1, e - 1, -1):
            p[i] -= a * p[i - e]
        k += 1
    return p

def leg3(n):
    r = n % 3
    return 0 if r == 0 else (1 if r == 1 else -1)

def chi_m4_6(m):
    if m % 2 == 0 or m % 3 == 0:
        return 0
    return 1 if m % 4 == 1 else -1

def chi_m3_6(m):
    if m % 2 == 0 or m % 3 == 0:
        return 0
    return leg3(m)

def kr12(n):
    r = n % 12
    if r in (1, 11):
        return 1
    if r in (5, 7):
        return -1
    return 0

# =============================================================================
# High-precision mpmath helpers
# =============================================================================
def qpm_inf(a, q, M=260):
    r = mp.mpc(1)
    ak = a
    for _ in range(M):
        r *= (1 - ak)
        ak *= q
    return r

def H_in(x, q, N=140):
    s = mp.mpc(0)
    num = mp.mpc(1)
    den = mp.mpc(1)
    for n in range(N):
        s += q**(n * (n - 1) // 2) * num / den
        num *= (1 + q**(n + 1))
        den *= (1 - x * q**(n + 1)) * (1 - q**(n + 1) / x)
    return s

def H_out(x, q, N=260):
    s = mp.mpc(0)
    num = mp.mpc(1)
    den = mp.mpc(1)
    for n in range(N):
        s += q**n * num / den
        num *= (1 + q**(n + 1))
        den *= (1 - x * q**(n + 1)) * (1 - q**(n + 1) / x)
    return s

def O2_in(x, q, N=140):
    s = mp.mpc(0)
    num = mp.mpc(1)
    den = mp.mpc(1)
    for n in range(N):
        s += q**(n * (n + 1) // 2) * num / den
        num *= (1 + q**n)
        den *= (1 - x * q**(n + 1)) * (1 - q**(n + 1) / x)
    return s

def O2_out(x, q, N=260):
    s = mp.mpc(0)
    num = mp.mpc(1)
    den = mp.mpc(1)
    for n in range(N):
        s += q**n * num / den
        num *= (1 + q**n)
        den *= (1 - x * q**(n + 1)) * (1 - q**(n + 1) / x)
    return s

def g21_in(w, q, N=140):
    s = mp.mpc(0)
    num = mp.mpc(1)
    den = (1 - w) * (1 - q / w)
    for n in range(N):
        s += q**(n * (n + 1) // 2) * num / den
        num *= (1 + q**(n + 1))
        den *= (1 - w * q**(n + 1)) * (1 - q**(n + 2) / w)
    return s

def g21_out(w, q, N=260):
    s = mp.mpc(0)
    num = mp.mpc(1)
    den = (1 - 1 / w) * (1 - w * q)
    for n in range(N):
        s += q**(n + 1) * num / den
        num *= (1 + q**(n + 1))
        den *= (1 - q**(n + 1) / w) * (1 - w * q**(n + 2))
    return s

def g22_in(w, q, N=140):
    return (1 + w) / (2 * w * (1 - w)) * O2_in(w, q, N) - 1 / (2 * w)

def g22_out(w, q, N=260):
    return (1 + w) / (2 * w * (1 - w)) * O2_out(w, q, N) - 1 / (2 * w)

def H2_in(x, q, N=140):
    return (1 + x)**2 / (2 * x) * O2_in(x, q, N) - (1 - x)**2 / (2 * x)

def H2_out(x, q, N=260):
    return (1 + x)**2 / (2 * x) * O2_out(x, q, N) - (1 - x)**2 / (2 * x)

def g33_in(w, q, N=260):
    s = mp.mpc(0)
    den = 1 - w
    for n in range(N):
        s += (q / w)**n / den
        den *= (1 - w * q**(n + 1))
    return s

def g33_out(w, q, N=120):
    s = mp.mpc(0)
    den = 1 - 1 / w
    for n in range(N):
        s += ((-1)**(n + 1)) * w**(-2 * n - 1) * q**(n * (n - 1) // 2) / den
        den *= (1 - q**(n + 1) / w)
    return s

def psi1(w, q, N=160):
    return -w - w**2 * sum(
        kr12(n) * w**((n - 1) // 2) * q**((n * n - 1) // 24)
        for n in range(1, N) if kr12(n) != 0
    )

def psi3(w, q, N=100):
    return sum((-1)**(n + 1) * w**(2 * n + 1) * q**(n * n) for n in range(N))

def psi4(w, q, N=100):
    return sum(w**(3 * n - 2) * q**((3 * n * n - n) // 2) * (1 - w * q**n) for n in range(1, N))

def S1(w, q):
    return qpm_inf(-q, q) / (qpm_inf(-1 / w, q) * qpm_inf(-w * q, q)) * (psi1(w, q) / w + 1)

def S4(w, q):
    return qpm_inf(-q, q) / (qpm_inf(w * q, q) * qpm_inf(1 / w, q)) * psi4(w, q)

def theta_Z(v, tau, N=60):
    s = mp.mpc(0)
    for m in range(-N, N + 1):
        n = m + mp.mpf('0.5')
        s += mp.exp(mp.pi * 1j * n * n * tau + 2 * mp.pi * 1j * n * (v + mp.mpf('0.5')))
    return s

def mu_Z(u, v, tau, N=60):
    qq = mp.exp(2 * mp.pi * 1j * tau)
    eu = mp.exp(2 * mp.pi * 1j * u)
    ev = mp.exp(2 * mp.pi * 1j * v)
    s = mp.mpc(0)
    for n in range(-N, N + 1):
        s += ((-1)**n) * qq**(n * (n + 1) // 2) * (ev**n) / (1 - eu * qq**n)
    return mp.exp(mp.pi * 1j * u) / theta_Z(v, tau, N) * s

def R_Z(z, tau, N=100):
    y = mp.im(tau)
    a = mp.im(z) / y
    s = mp.mpc(0)
    for m in range(-N, N + 1):
        nu = m + mp.mpf('0.5')
        w = mp.sqrt(mp.pi) * (nu + a) * mp.sqrt(2 * y)
        fac = mp.erfc(w) if nu > 0 else -mp.erfc(-w)
        s += fac * ((-1)**m) * mp.exp(
            -mp.pi * 1j * nu * nu * tau - 2 * mp.pi * 1j * nu * z
        )
    return s

def L_neg(m, f, chi_fn):
    return -(mp.mpf(f)**m / (m + 1)) * sum(
        chi_fn(r) * mp.bernpoly(m + 1, mp.mpf(r) / f) for r in range(1, f + 1)
    )


def main():
    mp.mp.dps = 45
    om = mp.exp(2 * mp.pi * 1j / 3)

    # =========================================================================
    # CHECK 1: Lemma P408 (telescoping outside disc + H^(2) companion) & BFR 4.2
    # =========================================================================
    print("=== CHECK 1: Lemma P408 & BFR Theorem 4.2 (45 dps) ===")
    pts = [
        (mp.mpc('0.41', '0.62'), mp.mpc('0.23', '0.17')),
        (mp.mpc('-0.73', '0.29'), mp.mpc('-0.19', '0.24')),
        (om, mp.mpc('0.23', '0.17')),
        (-om, mp.mpc('0.23', '0.17')),
    ]
    max_e1 = mp.mpf(0)
    for x, q in pts:
        P_x = qpm_inf(-q, q) / (qpm_inf(x * q, q) * qpm_inf(q / x, q))
        e_in1 = abs(H_in(x, q) - ((1 - x**2) * g21_in(x, q) + 1 - x))
        e_in2 = abs(H_in(x, q) - H2_in(x, q))
        e_out_tel = abs(H_out(x, q) - ((1 - x**2) * g21_out(x, q) + (1 - x) + x * P_x))
        e_diff_H = abs((H2_out(x, q) - H_out(x, q)) - P_x)
        e_diff_g = abs((g22_out(x, q) - g21_out(x, q)) - P_x / (1 - x))
        e_bfr46 = abs(g21_out(x, q) - (-x**(-2) * psi3(x, q) - 1 / x + S4(x, q)))
        e_bfr47 = abs(g22_out(x, q) - (psi3(1 / x, q) + S1(-1 / x, q)))
        e_rem = abs(psi4(x, q) - (1 / x - 1 / x**2 + psi1(-x, q) / x**3))
        e_H_bfr = abs(
            H_out(x, q) - (
                (1 - 1 / x) + (1 - x**(-2)) * psi3(x, q)
                + P_x * (x - x * (1 + x) * psi4(x, q))
            )
        )
        m = max(e_in1, e_in2, e_out_tel, e_diff_H, e_diff_g, e_bfr46, e_bfr47, e_rem, e_H_bfr)
        max_e1 = max(max_e1, m)
        print(f"  x={mp.nstr(x, 6)}, q={mp.nstr(q, 6)}: max_err = {float(m):.3e}")
    assert max_e1 < mp.mpf('1e-40'), f"Check 1 failed: {max_e1}"

    # =========================================================================
    # CHECK 2: Theorem 335 — Exact Z[[q]] identities to q^120
    # =========================================================================
    N = 121
    print(f"\n=== CHECK 2: Theorem 335 exact Z[[q]] verification through q^{N - 1} ===")
    C1_in_s = [0] * N
    C2_in_s = [0] * N
    C1_2_in_s = [0] * N
    C2_2_in_s = [0] * N
    C1_out_s = [0] * N
    C2_out_s = [0] * N
    C1_2_out_s = [0] * N
    C2_2_out_s = [0] * N

    C1_2_in_s[0] = 2
    C2_2_in_s[0] = 2
    C1_2_out_s[0] = 2
    C2_2_out_s[0] = 2

    # Incremental Pochhammer polynomials
    nq1 = [0] * N; nq1[0] = 1      # (-q;q)_n
    dq3 = [0] * N; dq3[0] = 1      # (-q^3;q^3)_n
    nq2 = [0] * N; nq2[0] = 1      # (q^2;q^2)_n
    dp3 = [0] * N; dp3[0] = 1      # (q^3;q^3)_n

    for n in range(N):
        nq1_prev = list(nq1)
        nq2_prev = list(nq2)
        if n > 0:
            if n < N:
                for i in range(N - 1, n - 1, -1):
                    nq1[i] += nq1[i - n]
            if 3 * n < N:
                for i in range(N - 1, 3 * n - 1, -1):
                    dq3[i] += dq3[i - 3 * n]
                    dp3[i] -= dp3[i - 3 * n]
            if 2 * n < N:
                for i in range(N - 1, 2 * n - 1, -1):
                    nq2[i] -= nq2[i - 2 * n]

        inv_dq3 = poly_inv(dq3, N)
        inv_dp3 = poly_inv(dp3, N)
        t1 = poly_mul(poly_mul(nq1, nq1, N), inv_dq3, N)
        t2 = poly_mul(nq2, inv_dp3, N)

        e_in = n * (n - 1) // 2
        if e_in < N:
            for i in range(N - e_in):
                C1_in_s[i + e_in] += t1[i]
                C2_in_s[i + e_in] += t2[i]
        for i in range(N - n):
            C1_out_s[i + n] += t1[i]
            C2_out_s[i + n] += t2[i]

        if n > 0:
            t1b = poly_mul(poly_mul(nq1_prev, nq1, N), inv_dq3, N)
            num2b = list(nq2_prev)
            if n < N:
                for i in range(N - 1, n - 1, -1):
                    num2b[i] -= num2b[i - n]
            t2b = poly_mul(num2b, inv_dp3, N)
            e_in2 = n * (n + 1) // 2
            if e_in2 < N:
                for i in range(N - e_in2):
                    C1_2_in_s[i + e_in2] += 3 * t1b[i]
                    C2_2_in_s[i + e_in2] += t2b[i]
            for i in range(N - n):
                C1_2_out_s[i + n] += 3 * t1b[i]
                C2_2_out_s[i + n] += t2b[i]

    P1_s = poly_mul(poly_mul(qp_inf_series(-1, 1, 1, N), qp_inf_series(-1, 1, 1, N), N), poly_inv(qp_inf_series(-1, 3, 3, N), N), N)
    P2_s = poly_mul(qp_inf_series(1, 2, 2, N), poly_inv(qp_inf_series(1, 3, 3, N), N), N)

    F_s = [0] * N
    for n in range(1, N):
        if n * n < N:
            F_s[n * n] = ((-1)**n) * leg3(n)

    Psi3_s = [0] * N
    Psi4_s = [0] * N
    for m in range(1, 200):
        e = (m * m - 1) // 24
        if e >= N:
            break
        Psi3_s[e] += chi_m3_6(m)
        Psi4_s[e] += chi_m4_6(m)

    # Check equivalent pentagonal-tail forms of Psi3 and Psi4
    Psi3_alt = [0] * N; Psi3_alt[0] = 1
    Psi4_alt = [0] * N; Psi4_alt[0] = 1
    for n in range(1, N):
        e1 = (3 * n * n - n) // 2
        e2 = (3 * n * n + n) // 2
        if e1 < N:
            Psi3_alt[e1] -= 1
            Psi4_alt[e1] -= (-1)**n
        if e2 < N:
            Psi3_alt[e2] += 1
            Psi4_alt[e2] += (-1)**n
    assert Psi3_s == Psi3_alt, "Psi3 character vs pentagonal-tail mismatch"
    assert Psi4_s == Psi4_alt, "Psi4 character vs pentagonal-tail mismatch"

    rhs1_s = poly_mul(P1_s, [3 * x - (2 if i == 0 else 0) for i, x in enumerate(Psi4_s)], N)
    rhs1_s[0] += 1
    for i in range(N):
        rhs1_s[i] += 3 * F_s[i]

    rhs2_s = [-x for x in poly_mul(P2_s, [(2 if i == 0 else 0) - x for i, x in enumerate(Psi3_s)], N)]
    rhs2_s[0] += 3
    for i in range(N):
        rhs2_s[i] -= 3 * F_s[i]

    assert C1_in_s == C1_2_in_s, "C1 != C1^(2) inside"
    assert C2_in_s == C2_2_in_s, "C2 != C2^(2) inside"
    assert [2 * x for x in C1_out_s] == rhs1_s, "2*C1(1/q) formula failed"
    assert [2 * x for x in C2_out_s] == rhs2_s, "2*C2(1/q) formula failed"
    assert [C1_2_out_s[i] - C1_out_s[i] for i in range(N)] == P1_s, "C1^(2) - C1 != P1"
    assert [C2_2_out_s[i] - C2_out_s[i] for i in range(N)] == P2_s, "C2^(2) - C2 != P2"

    # Vanishing imaginary part identity
    th4_s = [0] * N; th4_s[0] = 1
    th4_9_s = [0] * N; th4_9_s[0] = 1
    for n in range(1, N):
        if n * n < N:
            th4_s[n * n] = 2 * ((-1)**n)
        if 9 * n * n < N:
            th4_9_s[9 * n * n] = 2 * ((-1)**n)
    pent_plus_s = [0] * N; pent_plus_s[0] = 1
    for n in range(1, N):
        e1 = (3 * n * n - n) // 2
        e2 = (3 * n * n + n) // 2
        if e1 < N:
            pent_plus_s[e1] += 1
        if e2 < N:
            pent_plus_s[e2] += 1
    lhs_im = [(3 * th4_9_s[i] - th4_s[i]) // 2 for i in range(N)]
    assert lhs_im == poly_mul(P2_s, pent_plus_s, N), "Im(C2)=0 cubic theta failed"
    assert lhs_im == poly_mul(P1_s, qp_inf_series(1, 1, 1, N), N), "Im(C1)=0 cubic theta failed"

    print(f"  All exact Z[[q]] identities of Theorem 335 verified through q^{N - 1}!")
    print(f"  C1(q)   [:12] = {C1_in_s[:12]}")
    print(f"  C2(q)   [:12] = {C2_in_s[:12]}")
    print(f"  C1(1/q) [:12] = {C1_out_s[:12]}")
    print(f"  C2(1/q) [:12] = {C2_out_s[:12]}")

    # =========================================================================
    # CHECK 3: Lemma P409 — Appell-Lerch, modular sum C1+C2, Zwegers completion
    # =========================================================================
    print("\n=== CHECK 3: Lemma P409 (Appell-Lerch, C1+C2, Zwegers completion) ===")
    # Exact Z[[q]] check of C1(q) + C2(q) = 2 + 2*(-q)_inf/(q)_inf * (q^2)_inf^3/(q^6)_inf
    eta_sum = poly_mul(
        poly_mul(qp_inf_series(-1, 1, 1, N), poly_inv(qp_inf_series(1, 1, 1, N), N), N),
        poly_mul(
            poly_mul(qp_inf_series(1, 2, 2, N), qp_inf_series(1, 2, 2, N), N),
            poly_mul(qp_inf_series(1, 2, 2, N), poly_inv(qp_inf_series(1, 6, 6, N), N), N),
            N,
        ),
        N,
    )
    rhs_sum_s = [2 * x + (2 if i == 0 else 0) for i, x in enumerate(eta_sum)]
    assert [C1_in_s[i] + C2_in_s[i] for i in range(N)] == rhs_sum_s, "C1 + C2 modular identity failed"
    print(f"  C1(q) + C2(q) = 2 + 2*(-q;q)_inf/(q;q)_inf * (q^2;q^2)_inf^3/(q^6;q^6)_inf EXACT to q^{N - 1}!")

    x_g = mp.mpc('0.41', '0.62')
    q_g = mp.mpc('0.23', '0.17')
    AL_g = (qpm_inf(-q_g, q_g) / qpm_inf(q_g, q_g)) * sum(
        ((-1)**n) * q_g**(n * n + n) / (1 - x_g * q_g**n) for n in range(-60, 61)
    )
    e_AL = abs(g21_in(x_g, q_g) - AL_g)
    e_Hsum = abs(
        (H_in(x_g, q_g) + H_in(-x_g, q_g))
        - (
            2
            + 2 * (qpm_inf(-q_g, q_g) / qpm_inf(q_g, q_g))
            * qpm_inf(q_g**2, q_g**2)**2
            / (qpm_inf(x_g**2 * q_g**2, q_g**2) * qpm_inf(q_g**2 / x_g**2, q_g**2))
        )
    )
    print(f"  |g2 - Appell-Lerch| (generic x, q) = {float(e_AL):.3e}")
    print(f"  |H(x) + H(-x) - eta_quotient|      = {float(e_Hsum):.3e}")

    tau = mp.mpc('0.17', '0.43')
    q_t = mp.exp(2 * mp.pi * 1j * tau)
    y = mp.im(tau)
    D_val = H_in(-om, q_t) - H_in(om, q_t)
    D_mu = 2j * mp.exp(-mp.pi * 1j * tau / 2) * (
        mu_Z(mp.mpf(2) / 3, tau, 2 * tau) - mu_Z(mp.mpf(1) / 3, tau, 2 * tau)
    )
    R_diff = -mp.exp(-mp.pi * 1j * tau / 2) * (
        R_Z(mp.mpf(2) / 3 - tau, 2 * tau, N=100) - R_Z(mp.mpf(1) / 3 - tau, 2 * tau, N=100)
    )
    R_exact = 1 - 3 * sum(
        ((-1)**n) * leg3(n) * mp.erfc(2 * n * mp.sqrt(mp.pi * y)) * mp.exp(-2 * mp.pi * 1j * n * n * tau)
        for n in range(1, 100)
    )
    g_shadow = lambda z: sum((-1)**n * leg3(n) * n * mp.exp(2 * mp.pi * 1j * n * n * z) for n in range(1, 80))
    I_eich = mp.quad(lambda s: g_shadow(-mp.conj(tau) + 1j * s) / mp.sqrt(2 * y + s), [0, mp.inf])

    e_mu = abs(D_val - D_mu)
    e_R = abs(R_diff - R_exact)
    e_I = abs((R_exact - 1) - (-3 * mp.sqrt(2) * I_eich))
    print(f"  |(C1 - C2) - 2i q^(-1/4)(mu(2/3) - mu(1/3))| = {float(e_mu):.3e}")
    print(f"  |R_diff - R_exact|                           = {float(e_R):.3e}")
    print(f"  |(R_exact - 1) - (-3*sqrt(2)*I_Eichler)|     = {float(e_I):.3e}")
    assert max(e_AL, e_Hsum, e_mu, e_R, e_I) < mp.mpf('1e-38')

    # =========================================================================
    # CHECK 4: Theorem 336 — Pure-false-theta convergent-both-sides series H^*, C1^*, C2^*
    # =========================================================================
    print("\n=== CHECK 4: Theorem 336 (H^*, C1^*, C2^* inside and outside |q|=1) ===")
    for name, xv in [
        ("generic |x|=1", mp.exp(1j * mp.mpf('1.234'))),
        ("omega", om),
        ("-omega", -om),
    ]:
        Hin = H_in(xv, q_g); H2in = H2_in(xv, q_g)
        Hout = H_out(xv, q_g); H2out = H2_out(xv, q_g)
        fac_in = -1 / xv + (1 + xv) / xv**2 * g33_in(-1 / xv, q_g)
        fac_out = -1 / xv + (1 + xv) / xv**2 * g33_out(-1 / xv, q_g)
        Hs_in = Hin + (H2in - Hin) * fac_in
        Hs_out = Hout + (H2out - Hout) * fac_out
        pure_out = (1 - 1 / xv) + (1 - 1 / xv**2) * psi3(xv, q_g)
        ei = abs(Hs_in - Hin)
        eo = abs(Hs_out - pure_out)
        print(f"  H^* ({name:13s}): |in - H| = {float(ei):.3e}, |out - pure_psi3| = {float(eo):.3e}")
        assert max(ei, eo) < mp.mpf('1e-40')

    # Symmetrized real-coefficient C1^*(q), C2^*(q)
    F_qg = sum((-1)**n * leg3(n) * q_g**(n * n) for n in range(1, 100))
    C1s_in = H_in(-om, q_g) + (H2_in(-om, q_g) - H_in(-om, q_g)) * (
        -mp.mpf('0.5') + (1j * mp.sqrt(3) / 2) * (g33_in(om**2, q_g) - g33_in(om, q_g))
    )
    C1s_out = H_out(-om, q_g) + (H2_out(-om, q_g) - H_out(-om, q_g)) * (
        -mp.mpf('0.5') + (1j * mp.sqrt(3) / 2) * (g33_out(om**2, q_g) - g33_out(om, q_g))
    )
    C2s_in = H_in(om, q_g) + (H2_in(om, q_g) - H_in(om, q_g)) * (
        mp.mpf('0.5') - mp.mpf('0.5') * (g33_in(-om**2, q_g) + g33_in(-om, q_g))
    )
    C2s_out = H_out(om, q_g) + (H2_out(om, q_g) - H_out(om, q_g)) * (
        mp.mpf('0.5') - mp.mpf('0.5') * (g33_out(-om**2, q_g) + g33_out(-om, q_g))
    )
    e_c1s = max(abs(C1s_in - H_in(-om, q_g)), abs(C1s_out - (mp.mpf('0.5') + mp.mpf('1.5') * F_qg)))
    e_c2s = max(abs(C2s_in - H_in(om, q_g)), abs(C2s_out - (mp.mpf('1.5') - mp.mpf('1.5') * F_qg)))
    print(f"  C1^* max err (in & out) = {float(e_c1s):.3e}")
    print(f"  C2^* max err (in & out) = {float(e_c2s):.3e}")
    assert max(e_c1s, e_c2s) < mp.mpf('1e-40')

    # =========================================================================
    # CHECK 5: Corollary 157 — Radial limits, Bernoulli asymptotics & growth
    # =========================================================================
    print("\n=== CHECK 5: Corollary 157 (radial limits, asymptotics & growth) ===")
    chi6 = lambda n: ((-1)**n) * leg3(n)
    chi3 = lambda n: leg3(n)
    t0 = mp.mpf('0.005')
    qt0 = mp.exp(-t0)
    c2_in0 = H_in(om, qt0, N=500)
    c2_out0 = H_out(om, qt0, N=2600)
    c1_in0 = H_in(-om, -qt0, N=500)
    c1_out0 = H_out(-om, -qt0, N=2600)
    c2_m1_in0 = H_in(om, -qt0, N=500)
    c2_m1_out0 = H_out(om, -qt0, N=2600)

    asymp_c2_out = mp.mpf('1.5') - mp.mpf('1.5') * sum(((-1)**k) * L_neg(2 * k, 6, chi6) * (t0**k) / mp.factorial(k) for k in range(6))
    asymp_c2_in = mp.mpf('1.5') - mp.mpf('1.5') * sum(L_neg(2 * k, 6, chi6) * (t0**k) / mp.factorial(k) for k in range(6))
    asymp_c1_out = mp.mpf('0.5') + mp.mpf('1.5') * sum(((-1)**k) * L_neg(2 * k, 3, chi3) * (t0**k) / mp.factorial(k) for k in range(6))
    asymp_c1_in = mp.mpf('0.5') + mp.mpf('1.5') * sum(L_neg(2 * k, 3, chi3) * (t0**k) / mp.factorial(k) for k in range(6))
    asymp_c2m1_out = mp.mpf('1.5') - mp.mpf('1.5') * sum(((-1)**k) * L_neg(2 * k, 3, chi3) * (t0**k) / mp.factorial(k) for k in range(6))
    asymp_c2m1_in = mp.mpf('1.5') - mp.mpf('1.5') * sum(L_neg(2 * k, 3, chi3) * (t0**k) / mp.factorial(k) for k in range(6))

    print(f"  t=0.005 (6-term Bernoulli expansion):")
    print(f"    |C2(e^-t)  - asymp(-t)| = {float(abs(c2_in0 - asymp_c2_in)):.3e},  |C2(e^+t)  - asymp(t)| = {float(abs(c2_out0 - asymp_c2_out)):.3e}")
    print(f"    |C1(-e^-t) - asymp(-t)| = {float(abs(c1_in0 - asymp_c1_in)):.3e},  |C1(-e^+t) - asymp(t)| = {float(abs(c1_out0 - asymp_c1_out)):.3e}")
    print(f"    |C2(-e^-t) - asymp(-t)| = {float(abs(c2_m1_in0 - asymp_c2m1_in)):.3e},  |C2(-e^+t) - asymp(t)| = {float(abs(c2_m1_out0 - asymp_c2m1_out)):.3e}")
    assert abs(c2_in0 - asymp_c2_in) < mp.mpf('2e-8')
    assert abs(c2_out0 - asymp_c2_out) < mp.mpf('2e-8')
    assert abs(c1_in0 - asymp_c1_in) < mp.mpf('2e-12')
    assert abs(c1_out0 - asymp_c1_out) < mp.mpf('2e-12')

    # Contrasting growth of C1 at q = e^{-t} -> 1^- vs outside
    t1 = mp.mpf('0.02')
    qt1 = mp.exp(-t1)
    c1_in_1 = mp.re(H_in(-om, qt1, N=500))
    c1_out_1 = mp.re(H_out(-om, qt1, N=2500))
    c1_2_out_1 = mp.re(H2_out(-om, qt1, N=2500))
    pred_in = mp.sqrt(3 * mp.pi / t1) * mp.exp(mp.pi**2 / (36 * t1))
    pred_out = mp.exp(5 * mp.pi**2 / (36 * t1)) / (2 * mp.sqrt(2))
    pred_out2 = 3 * pred_out
    print(f"  At t=0.02 (q -> 1):")
    print(f"    C1(e^-t)     / (sqrt(3pi/t) e^(pi^2/(36t)))      = {float(c1_in_1 / pred_in):.8f}")
    print(f"    C1(e^+t)     / ((1/(2sqrt(2))) e^(5pi^2/(36t)))  = {float(c1_out_1 / pred_out):.8f}")
    print(f"    C1^(2)(e^+t) / ((3/(2sqrt(2))) e^(5pi^2/(36t)))  = {float(c1_2_out_1 / pred_out2):.8f}")

    # Decay of completed harmonic Maass forms at cusps 0 and 1/2
    for label, tau_c, which in [
        ("C2_hat(i*0.015)", mp.mpc(0, '0.015'), 2),
        ("C1_hat(1/2+i*0.015)", mp.mpc('0.5', '0.015'), 1),
        ("C2_hat(1/2+i*0.015)", mp.mpc('0.5', '0.015'), 2),
    ]:
        qc = mp.exp(2 * mp.pi * 1j * tau_c)
        yc = mp.im(tau_c)
        rdc = 1 - 3 * sum((-1)**n * leg3(n) * mp.erfc(2 * n * mp.sqrt(mp.pi * yc)) * mp.exp(-2 * mp.pi * 1j * n * n * tau_c) for n in range(1, 220))
        val = (H_in(-om, qc, N=450) - 1 + rdc / 2) if which == 1 else (H_in(om, qc, N=450) - 1 - rdc / 2)
        tc = 2 * mp.pi * yc
        print(f"    {label:20s}: |val| = {float(abs(val)):.4e}, -t*log|val| = {float(-tc * mp.log(abs(val))):.6f}")

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
