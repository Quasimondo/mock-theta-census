"""Verification script for Addendum v242:
  - Lemma P326: exact Fermat-curve product identity for T_m(x_1, x_2; q)^m on
    (1 - x_1^m)(1 - x_2^m) = 1, two-variable reversal/telescoping identities,
    and the tangent logarithmic derivative identity L_EM = C_0 + 3(1/2 - A/B) R
  - Lemma P327: Poisson-summation exponential decay |AL_eps(X, Q)| = O(exp(-pi^2/(18 T)))
    at the boundary ||alpha|| = 1/6 (and sharper rate 2*pi^2*(1/6 - ||alpha|| + ||alpha||^2)/T)
  - Theorem 260 & Corollary 104: complete radial limit of g_3(zeta_b^a q^A, q^B) - (1/2) M_eps(q)
    at all boundary points alpha in {1/6, 5/6}, covering odd/even k', 3|k' and 3 nmid k',
    hB' == 1 and hB' != 1 (mod k'), negative A, A = 0, 0 < A < B, A > B, and X <-> Q/X symmetry
"""

import math
import time
import mpmath as mp


def j_func(x, q, tol):
    s = mp.mpc(0)
    n = 0
    while True:
        t1 = ((-1) ** n) * (q ** (n * (n - 1) // 2)) * (x**n)
        t2 = ((-1) ** (-n - 1)) * (q ** ((-n - 1) * (-n - 2) // 2)) * (x ** (-n - 1))
        s += t1 + t2
        if n > 15 and max(abs(t1), abs(t2)) < tol * max(mp.mpf(1), abs(s)):
            break
        n += 1
    return s


def poch_inf(q, tol):
    s = mp.mpc(1)
    n = 1
    while True:
        t1 = ((-1) ** n) * (q ** (n * (3 * n - 1) // 2))
        t2 = ((-1) ** n) * (q ** (n * (3 * n + 1) // 2))
        s += t1 + t2
        if max(abs(t1), abs(t2)) < tol:
            break
        n += 1
    return s


def g3_val(X, Q, tol):
    s = mp.mpc(0)
    d1 = 1 - X
    d2 = 1 - Q / X
    n = 0
    while True:
        term = (Q ** (n * (n + 1))) / (d1 * d2)
        s += term
        if n > 25 and abs(term) < tol * max(mp.mpf(1), abs(s)):
            break
        n += 1
        d1 *= 1 - X * (Q**n)
        d2 *= 1 - (Q ** (n + 1)) / X
    return s


def M_eps(X, Q, Qh, tol):
    pinf = poch_inf(Q, tol)
    return (pinf**2) * (j_func(Qh, Q, tol) ** 2) / (X * (j_func(X * Qh, Q, tol) ** 2) * j_func(X, Q, tol))


def AL_eps(X, Q, Qh, tol):
    pref = j_func(X, Q, tol) / ((X**3) * poch_inf(Q, tol) * j_func(X * Qh, Q, tol))
    s = mp.mpc(0)
    n = 0
    while True:
        t1 = ((-X) ** n) * (Qh ** (n * n)) / (1 - (Q**n) / (X * Qh))
        s += t1
        if n > 0:
            m = -n
            t2 = ((-X) ** m) * (Qh ** (m * m)) / (1 - (Q**m) / (X * Qh))
            s += t2
        else:
            t2 = mp.mpc(0)
        if n > 20 and max(abs(t1), abs(t2)) < tol * max(mp.mpf(1), abs(s)):
            break
        n += 1
    return pref * s


def G_m_exact(x, q, m):
    s = mp.mpc(0)
    for j in range(1, m + 1):
        s += ((-1) ** j) * (q ** (-(3 * j + 1) * j // 2)) * (x ** (3 * j - 2)) * (q**j + x)
    return s / (1 + x ** (3 * m))


def laurent_G_exact(X0, Q0, kp):
    """Exact algebraic residue R and constant term C_0 of G_{kp}(X_0 e^u; Q_0) = R/u + C_0 + O(u)
    via Schneider's formula G_{kp}(x; Q_0) = -T_{kp}(x, x^{-1}) / (1 - Delta_{kp}(x)).
    """
    # Compute T_{kp}(X0, X0^{-1}) and D_- T_{kp} = (x1 d/dx1 - x2 d/dx2) T_{kp} exactly
    T0 = mp.mpc(0)
    DmT = mp.mpc(0)
    prod = mp.mpc(1)
    dlog = mp.mpc(0)
    for r in range(kp):
        T0 += (Q0**r) * prod
        DmT += (Q0**r) * prod * dlog
        z1 = X0 * (Q0**r)
        z2 = (Q0 ** (r + 1)) / X0
        prod *= (1 - z1) * (1 - z2)
        dlog += (-z1 / (1 - z1)) - (-z2 / (1 - z2))
    # X0^kp = 1/2 + sigma * i*sqrt(3)/2
    sigma = mp.mpf(1) if (X0**kp).imag > 0 else mp.mpf(-1)
    R = sigma * 1j * T0 / (mp.sqrt(3) * kp)
    C0 = sigma * 1j * DmT / (mp.sqrt(3) * kp) - T0 / 6
    return R, C0, T0


def check_1_fermat_curve_identity():
    """Check 1: Lemma P326(a) — Fermat-curve product identity for T_m(x_1, x_2; q)^m
    on (1 - x_1^m)(1 - x_2^m) = 1 across m = 1..10 and multiple primitive roots q,
    plus two-variable reversal and telescoping identities.
    """
    print("=== Check 1: Lemma P326(a) Fermat-curve product identity & two-variable identities ===")
    mp.mp.dps = 50
    max_err_prod = mp.mpf(0)
    max_err_rev = mp.mpf(0)
    max_err_tel = mp.mpf(0)
    tested = 0

    for m in range(1, 11):
        for h in range(1, m + 1):
            if math.gcd(h, m) != 1:
                continue
            if m >= 7 and h > 2:
                continue
            q = mp.exp(2j * mp.pi * h / m)
            C_exact = ((-1) ** (m * (m + 1) // 2)) * (q ** (m * (m + 1) * (2 * m + 1) // 6))
            for i in range(1, m):
                C_exact *= (1 - q**i) ** i
            assert abs(abs(C_exact) - mp.mpf(m) ** (mp.mpf(m) / 2)) < mp.mpf("1e-44") * max(mp.mpf(1), abs(C_exact))

            p1 = m * (m - 3) // 2
            p2 = m * (m + 1) // 2
            for x1 in (mp.mpc("0.71", "0.37"), mp.mpc("0.53", "-0.41")):
                x2 = (1 - x1 ** (-m)) ** (-mp.mpf(1) / m)
                # T_m(x1, x2)
                T = mp.mpc(0)
                prod = mp.mpc(1)
                for r in range(m):
                    T += (q**r) * prod
                    prod *= (1 - x1 * (q**r)) * (1 - x2 * (q ** (r + 1)))
                P = mp.mpc(1)
                for i in range(m):
                    P *= ((1 - x1 * (q**i)) ** i) * ((1 - x2 * (q ** (i + 1))) ** (i + 1))
                lhs = (T**m) * P
                rhs = C_exact * (x1**p1) * (x2**p2)
                err = abs(lhs - rhs) / max(mp.mpf(1), abs(rhs))
                max_err_prod = max(max_err_prod, err)
                assert err < mp.mpf("1e-42"), f"m={m}, h={h}: err={err}"

            # Two-variable reversal & telescoping at off-curve generic (X0, Y)
            X0 = mp.exp(2j * mp.pi / (6 * m))
            Y = mp.mpf("0.83")
            SfY = sum(
                (q ** (j * (j + 1))) * (Y ** (2 * j + 1))
                / (mp.qp(X0 * Y, q, j + 1) * mp.qp(q * Y / X0, q, j + 1))
                for j in range(m)
            )
            Tinv = sum(
                (q**r) * mp.qp(X0 / Y, q, r) * mp.qp(q / (X0 * Y), q, r)
                for r in range(m)
            )
            DelInv = (1 - (X0 / Y) ** m) * (1 - (1 / (X0 * Y)) ** m)
            err_r = abs(SfY - (1 / Y) * Tinv / DelInv)
            max_err_rev = max(max_err_rev, err_r)
            assert err_r < mp.mpf("1e-44")

            x1g, x2g = X0 * Y, Y / X0
            Sm2 = sum(mp.qp(q * x2g, q, j - 1) * mp.qp(x1g, q, j) * (q**j) for j in range(1, m + 1))
            Tm2 = sum((q**r) * mp.qp(x1g, q, r) * mp.qp(q * x2g, q, r) for r in range(m))
            Del2 = (1 - x1g**m) * (1 - x2g**m)
            err_t = abs(x2g * Sm2 - ((1 - Del2) - x1g * Tm2))
            max_err_tel = max(max_err_tel, err_t)
            assert err_t < mp.mpf("1e-44")
            tested += 1

    print(
        f"  Verified {tested} pairs (m, h) for m = 1..10: "
        f"product rel err <= {float(max_err_prod):.2e}, "
        f"reversal err <= {float(max_err_rev):.2e}, "
        f"telescoping err <= {float(max_err_tel):.2e}: PASS"
    )


def check_2_tangent_pde_and_laurent():
    """Check 2: Lemma P326(b) — exact tangent logarithmic derivative identity
    L_EM == C_0(X_0; Q_0) + 3(1/2 - A/B) R(X_0; Q_0) for both alpha = 1/6 and 5/6,
    and verification that exact algebraic (R, C_0) matches G_{k'}(X_0 e^u; Q_0).
    """
    print("\n=== Check 2: Lemma P326(b) exact algebraic identity L_EM = C_0 + 3(1/2 - A/B) R ===")
    mp.mp.dps = 65
    max_err_em = mp.mpf(0)
    max_err_laurent = mp.mpf(0)
    tested = 0

    for m in range(1, 10):
        for h in range(1, m + 1):
            if math.gcd(h, m) != 1:
                continue
            if m >= 6 and h > 2:
                continue
            Q0 = mp.exp(2j * mp.pi * h / m)
            for al_num in (1, 5):
                X0 = mp.exp(2j * mp.pi * al_num / (6 * m))
                R, C0, T0 = laurent_G_exact(X0, Q0, m)

                # Verify (R, C0) against G_m(X0 * e^u; Q0) at small u
                u = mp.mpf("1e-16")
                gp = G_m_exact(X0 * mp.exp(u), Q0, m)
                gm = G_m_exact(X0 * mp.exp(-u), Q0, m)
                err_l = max(abs((gp + gm) / 2 - C0), abs((gp - gm) * u / 2 - R))
                max_err_laurent = max(max_err_laurent, err_l)
                assert err_l < mp.mpf("1e-26"), f"m={m}, h={h}, al={al_num}: err_l={err_l}"

                # Compute L_EM from explicit D_+ T_m, s_A, s_B
                sA = sum(
                    X0 * Q0**i / (1 - X0 * Q0**i) - (Q0 ** (i + 1) / X0) / (1 - Q0 ** (i + 1) / X0)
                    for i in range(m)
                )
                sB = sum(
                    i * X0 * Q0**i / (1 - X0 * Q0**i) + (i + 1) * (Q0 ** (i + 1) / X0) / (1 - Q0 ** (i + 1) / X0)
                    for i in range(m)
                )
                DpT = mp.mpc(0)
                prod = mp.mpc(1)
                dlog_p = mp.mpc(0)
                for r in range(m):
                    DpT += (Q0**r) * prod * dlog_p
                    z1 = X0 * (Q0**r)
                    z2 = (Q0 ** (r + 1)) / X0
                    prod *= (1 - z1) * (1 - z2)
                    dlog_p += (-z1 / (1 - z1)) + (-z2 / (1 - z2))

                for A, B in ((0, 1), (1, 2), (2, 3), (-3, 5)):
                    L_em = (
                        DpT / m
                        + (-mp.mpf(5) / 3 + mp.mpf(1) / m - (sB * B + sA * A) / (m * m * B)) * T0
                    )
                    L_form = C0 + 3 * (mp.mpf("0.5") - mp.mpf(A) / B) * R
                    err_e = abs(L_em - L_form)
                    max_err_em = max(max_err_em, err_e)
                    assert err_e < mp.mpf("1e-44"), f"m={m}, h={h}, al={al_num}: err={err_e}"
                    tested += 1

    print(
        f"  Verified {tested} boundary tuples (m = 1..9, both alpha = 1/6, 5/6): "
        f"L_EM err <= {float(max_err_em):.2e}, Laurent err <= {float(max_err_laurent):.2e}: PASS"
    )


def check_3_AL_exponential_decay():
    """Check 3: Lemma P327 — Poisson-summation exponential decay
    |AL_eps(X, Q)| = O(exp(-pi^2 / (18 (k')^2 B t))) at ||alpha|| = 1/6.
    """
    print("\n=== Check 3: Lemma P327 exponential decay of AL_eps at ||alpha|| = 1/6 ===")
    mp.mp.dps = 65
    tol = mp.mpf("1e-58")
    rate_target = mp.pi**2 / 18  # 0.5483113556...

    cases = [
        (1, 6, 0, 1, 1, 1, "k'=1, hB'=1, al=1/6"),
        (1, 6, 0, 1, 2, 5, "k'=5, hB'=2, al=5/6"),
        (1, 18, 0, 1, 2, 3, "k'=3, hB'=2 (3|k'), al=1/6"),
        (1, 12, 0, 1, 1, 2, "k'=2 (even), hB'=1, al=1/6"),
        (1, 3, 1, 2, 3, 8, "k'=4 (even), hB'=3(!=1), al=5/6"),
        (1, 6, -2, 3, 2, 5, "k'=5, A=-2<0, hB'=6==1, al=5/6"),
    ]
    for a, b, A, B, h, k, desc in cases:
        kp = k // math.gcd(k, B)
        Bp = B // math.gcd(k, B)
        eps = (-1) ** (h * Bp - 1)
        alpha = (kp * (mp.mpf(a) / b + mp.mpf(A * h) / k)) % 1
        assert min(abs(alpha - mp.mpf(1) / 6), abs(alpha - mp.mpf(5) / 6)) < mp.mpf("1e-40")

        vals = []
        for T in (mp.mpf("0.08"), mp.mpf("0.04")):
            t = T / (kp * kp * B)
            tau = mp.mpf(h) / k + 1j * t / (2 * mp.pi)
            q = mp.exp(2j * mp.pi * tau)
            Q = q**B
            Qh = eps * mp.exp(1j * mp.pi * B * tau)
            X = mp.exp(2j * mp.pi * a / b) * (q**A)
            vals.append(abs(AL_eps(X, Q, Qh, tol)))
        # Slope between T = 0.08 and T = 0.04: log(|AL(0.08)|/|AL(0.04)|) / (1/0.04 - 1/0.08)
        slope = mp.log(vals[0] / vals[1]) / (mp.mpf(25) - mp.mpf("12.5"))
        rel = abs(slope - rate_target) / rate_target
        assert rel < mp.mpf("0.02"), f"{desc}: slope={float(slope)}, target={float(rate_target)}"
        print(
            f"  {desc:32s}: |AL(.08)|={float(vals[0]):.2e}, |AL(.04)|={float(vals[1]):.2e}, "
            f"rate={float(slope):.5f} (pi^2/18={float(rate_target):.5f}): PASS"
        )


def check_4_theorem_260_radial_limits():
    """Check 4: Theorem 260 — direct numerical radial limit
    g_3(zeta_b^a q^A, q^B) - (1/2) M_eps(q) -> C_0(X_0; Q_0) + 3(1/2 - A/B) R(X_0; Q_0)
    across 10 diverse boundary cusps (odd/even k', 3|k', hB' != 1, A < 0, A = 0, A > B, alpha = 1/6 & 5/6),
    confirming O(t) convergence and exact X <-> Q/X symmetry.
    """
    print("\n=== Check 4: Theorem 260 direct radial limits of g_3 - (1/2) M_eps at ||alpha|| = 1/6 ===")
    mp.mp.dps = 80
    tol = mp.mpf("1e-70")

    cases = [
        (1, 6, 0, 1, 1, 1, "k'=1, hB'=1, A=0, al=1/6"),
        (1, 6, 1, 2, 1, 1, "k'=1, hB'=1, A/B=1/2, al=1/6"),
        (1, 6, 2, 3, 1, 1, "k'=1, hB'=1, A/B=2/3, al=1/6"),
        (1, 6, 0, 1, 2, 5, "k'=5, hB'=2(!=1), al=5/6"),
        (1, 6, 0, 1, 3, 5, "k'=5, hB'=3(!=1), al=5/6"),
        (1, 6, 0, 1, 2, 7, "k'=7, hB'=2(!=1), al=1/6"),
        (1, 18, 0, 1, 2, 3, "k'=3 (3|k'), hB'=2(!=1), al=1/6"),
        (1, 12, 0, 1, 1, 2, "k'=2 (even), hB'=1, al=1/6"),
        (1, 3, 1, 2, 3, 8, "k'=4 (even), hB'=3(!=1), al=5/6"),
        (1, 6, -1, 2, 2, 5, "k'=5, A=-1<0, hB'=4(!=1), al=5/6"),
        (1, 6, 4, 3, 1, 5, "k'=5, A=4>B=3, hB'=3(!=1), al=5/6"),
    ]

    for a, b, A, B, h, k, desc in cases:
        kp = k // math.gcd(k, B)
        Bp = B // math.gcd(k, B)
        eps = (-1) ** (h * Bp - 1)
        Q0 = mp.exp(2j * mp.pi * h * Bp / kp)
        X0 = mp.exp(2j * mp.pi * (mp.mpf(a) / b + mp.mpf(A * h) / k))
        alpha = (kp * (mp.mpf(a) / b + mp.mpf(A * h) / k)) % 1
        assert min(abs(alpha - mp.mpf(1) / 6), abs(alpha - mp.mpf(5) / 6)) < mp.mpf("1e-40"), (desc, float(alpha))

        R, C0, _ = laurent_G_exact(X0, Q0, kp)
        L_pred = C0 + 3 * (mp.mpf("0.5") - mp.mpf(A) / B) * R

        # Also check X <-> Q/X symmetry of L_pred
        R_sym, C0_sym, _ = laurent_G_exact(Q0 / X0, Q0, kp)
        L_sym = C0_sym + 3 * (mp.mpf("0.5") - mp.mpf(B - A) / B) * R_sym
        assert abs(L_pred - L_sym) < mp.mpf("1e-44"), f"Symmetry failed for {desc}"

        errs = []
        for T in (mp.mpf("0.08"), mp.mpf("0.04")):
            t = T / (kp * kp * B)
            tau = mp.mpf(h) / k + 1j * t / (2 * mp.pi)
            q = mp.exp(2j * mp.pi * tau)
            Q = q**B
            Qh = eps * mp.exp(1j * mp.pi * B * tau)
            X = mp.exp(2j * mp.pi * a / b) * (q**A)
            val = g3_val(X, Q, tol) - M_eps(X, Q, Qh, tol) / 2
            errs.append(abs(val - L_pred))
        ratio = errs[0] / errs[1]
        assert mp.mpf("1.92") < ratio < mp.mpf("2.08"), f"{desc}: errs={errs}, ratio={ratio}"
        print(
            f"  {desc:36s}: |err(.08)|={float(errs[0]):.2e}, |err(.04)|={float(errs[1]):.2e}, "
            f"ratio={float(ratio):.4f}: PASS"
        )


def main():
    t0 = time.time()
    check_1_fermat_curve_identity()
    check_2_tangent_pde_and_laurent()
    check_3_AL_exponential_decay()
    check_4_theorem_260_radial_limits()
    dt = time.time() - t0
    print(f"\nALL 4 CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
