#!/usr/bin/env python3
"""Verification script for Addendum v289:
Cohen's sigma at e(-h/N) for ALL N (even and odd) and ALL coprime h >= 1,
derived directly from Cohen's Maass form u(z) via the exact Fricke involution
law f(-1/(2z)) + sqrt(2)*z*f(-z) = H_{W_2}(z), with exact Artin L-values,
Gevrey-1 remainder bounds, and non-vanishing of leading coefficients.
"""
import cmath
import math
from fractions import Fraction
import mpmath as mp


# =============================================================================
# Exact rational formal series sigma_hat(t) and f_hat(t) = e^{-t/24} sigma_hat(t)
# =============================================================================
def compute_formal_series(J_max):
    fact = [1] * (J_max + 2)
    for i in range(1, J_max + 2):
        fact[i] = fact[i - 1] * i

    def poly_mul(a, b):
        r = [Fraction(0)] * J_max
        for i in range(J_max):
            ai = a[i]
            if ai:
                for j in range(J_max - i):
                    r[i + j] += ai * b[j]
        return r

    sigma_hat = [Fraction(0)] * J_max
    poch = [Fraction(0)] * J_max
    poch[0] = Fraction(1)
    for n in range(J_max):
        sgn = 2 * ((-1)**n)
        for i in range(J_max):
            sigma_hat[i] += sgn * poch[i]
        fac = [Fraction(0)] * J_max
        for m in range(1, J_max):
            fac[m] = Fraction(((-1)**(m - 1)) * ((n + 1)**m), fact[m])
        poch = poly_mul(poch, fac)

    exp_m = [Fraction((-1)**m, (24**m) * fact[m]) for m in range(J_max)]
    f_hat = poly_mul(exp_m, sigma_hat)
    return sigma_hat, f_hat


# =============================================================================
# Exact Fourier coefficients T(n) of Cohen's Maass form u(z)
# =============================================================================
def compute_T_coeffs(M_q):
    def inv_s(a, N):
        r = [0] * N
        r[0] = 1
        for n in range(1, N):
            s = 0
            for k in range(1, n + 1):
                ak = a[k]
                if ak:
                    s += ak * r[n - k]
            r[n] = -s
        return r

    sig = [0] * M_q
    den = [0] * M_q
    den[0] = 1
    for m in range(M_q):
        e = m * (m + 1) // 2
        if e >= M_q:
            break
        if m > 0:
            for i in range(M_q - 1, m - 1, -1):
                den[i] += den[i - m]
        t = inv_s(den, M_q)
        for i in range(M_q - e):
            sig[i + e] += t[i]

    sig_star = [0] * M_q
    den2 = [0] * M_q
    den2[0] = 1
    for m in range(1, M_q):
        e = m * m
        if e >= M_q:
            break
        step = 2 * m - 1
        if step < M_q:
            for i in range(M_q - 1, step - 1, -1):
                den2[i] -= den2[i - step]
        t = inv_s(den2, M_q)
        sgn = 2 * ((-1)**m)
        for i in range(M_q - e):
            sig_star[i + e] += sgn * t[i]

    T_list = [(24 * k + 1, sig[k]) for k in range(M_q) if sig[k] != 0] + [
        (1 - 24 * k, sig_star[k]) for k in range(1, M_q) if sig_star[k] != 0
    ]
    T_list.sort(key=lambda pair: abs(pair[0]))
    return T_list


def sigma_rat(p, q):
    g = math.gcd(abs(p), q)
    p //= g
    q //= g
    zeta = mp.exp(2 * mp.pi * 1j * p / q)
    s = mp.mpc(0)
    poch = mp.mpc(1)
    for n in range(q):
        s += ((-1)**n) * poch
        poch *= (1 - zeta**(n + 1))
    return 2 * s


def f_rat(p, q):
    return mp.exp(2 * mp.pi * 1j * p / (24 * q)) * sigma_rat(p, q)


def main():
    mp.mp.dps = 40
    sigma_hat, f_hat = compute_formal_series(18)
    T_list = compute_T_coeffs(350)
    print(f"Loaded {len(T_list)} nonzero T(n) coefficients (max |n| <= {24 * 350 + 1}).")
    print(f"sigma_hat[:7] = {[str(c) for c in sigma_hat[:7]]}")
    print(f"f_hat[:7]     = {[str(c) for c in f_hat[:7]]}")

    t0 = 1 / mp.sqrt(2)

    def u_ux_direct(t):
        sqt = mp.sqrt(t)
        su = mp.mpf(0)
        sux = mp.mpf(0)
        c = mp.pi * t / 12
        for n, Tn in T_list:
            arg = c * abs(n)
            if arg > 100:
                break
            val = Tn * mp.besselk(0, arg)
            su += val
            sux += n * val
        return sqt * su, (mp.pi / 12) * sqt * sux

    # Precompute double-exponential trapezoidal grid on v in [0, 7.2], s = t0 * exp(v)
    h_step = mp.mpf('0.045')
    K_grid = 165
    grid = []
    for k in range(K_grid + 1):
        v = k * h_step
        s = t0 * mp.exp(v)
        u, uxi = u_ux_direct(s)
        wt = h_step * (mp.mpf('0.5') if k == 0 else mp.mpf(1))
        grid.append((s, wt * s, u, uxi))

    def H_W2_eval(z):
        I_re = mp.mpc(0)
        I_im = mp.mpc(0)
        for s, wds, u, uxi in grid:
            sq = mp.sqrt(s)
            d1 = z * z + s * s
            d2 = 4 * z * z * s * s + 1
            kr = sq / mp.sqrt(d1) + mp.sqrt(2) * sq / mp.sqrt(d2)
            ki = z * sq / (d1 * mp.sqrt(d1)) + 2 * mp.sqrt(2) * z * sq / (d2 * mp.sqrt(d2))
            I_re += wds * kr * uxi
            I_im += wds * ki * u
        return (mp.sqrt(2) * z / mp.pi) * (I_re - 1j * I_im)

    # =========================================================================
    # CHECK 1: Single-mode Green's integral & Lemma P410 (Fricke involution)
    # =========================================================================
    print("\n=== CHECK 1: Single-mode Green's integral & Lemma P410 ===")
    alpha = mp.mpf('1.7')
    y0 = mp.mpf('0.8')

    def single_mode_upper(eps):
        # Even function of theta with double-exponential decay -> uniform trapezoidal rule on [0, 7]
        h_th = mp.mpf('0.05')
        acc = mp.mpf(0)
        for j in range(150):
            th = j * h_th
            y = y0 * mp.cosh(th)
            arg = alpha * y
            if arg > 105:
                break
            sqy = mp.sqrt(y)
            K0 = mp.besselk(0, arg)
            K1 = mp.besselk(1, arg)
            u = sqy * K0
            up = K0 / (2 * sqy) - alpha * sqy * K1
            val = (-mp.mpf('0.5') * (eps * alpha * u - up) + (y0 - y) / (4 * y * (y + y0)) * u) * sqy
            acc += val * (mp.mpf('0.5') if j == 0 else mp.mpf(1))
        return -(2 / mp.pi) * h_th * acc

    def single_mode_lower(eps):
        h_th = mp.mpf('0.05')
        acc = mp.mpf(0)
        for j in range(150):
            th = j * h_th
            y = y0 * mp.cosh(th)
            arg = alpha * y
            if arg > 105:
                break
            sqy = mp.sqrt(y)
            K0 = mp.besselk(0, arg)
            K1 = mp.besselk(1, arg)
            u = sqy * K0
            up = K0 / (2 * sqy) - alpha * sqy * K1
            val = (-(y - y0) / (4 * y * (y + y0)) * u + mp.mpf('0.5') * (eps * alpha * u + up)) * sqy
            acc += val * (mp.mpf('0.5') if j == 0 else mp.mpf(1))
        return (2 / mp.pi) * h_th * acc

    e_up_p = abs(single_mode_upper(+1) - mp.exp(-alpha * y0))
    e_up_m = abs(single_mode_upper(-1))
    e_lo_p = abs(single_mode_lower(+1))
    e_lo_m = abs(single_mode_lower(-1) + mp.exp(-alpha * y0))
    print(f"  Single-mode upper (+1, -1): {float(e_up_p):.2e}, {float(e_up_m):.2e}")
    print(f"  Single-mode lower (+1, -1): {float(e_lo_p):.2e}, {float(e_lo_m):.2e}")
    assert max(e_up_p, e_up_m, e_lo_p, e_lo_m) < mp.mpf('1e-35')

    u1, ux1 = u_ux_direct(mp.mpf('0.5'))
    u2, ux2 = u_ux_direct(mp.mpf('1.0'))
    e_fr_u = abs(u1 - u2)
    e_fr_ux = abs(ux1 - 2 * ux2)
    print(f"  Fricke symmetry at t=0.5 vs 1.0: |u-u'|={float(e_fr_u):.2e}, |ux-2ux'|={float(e_fr_ux):.2e}")
    assert max(e_fr_u, e_fr_ux) < mp.mpf('1e-35')

    # Complex z in H with Re z > 0
    for zc in [mp.mpc('0.4', '0.7'), mp.mpc('1.1', '0.6')]:
        z_dual = -1 / (2 * zc)
        fz_dual = sum(Tn * mp.exp(2 * mp.pi * 1j * n * z_dual / 24) for n, Tn in T_list if n > 0)
        f_negz = -sum(Tn * mp.exp(2 * mp.pi * 1j * n * (-zc) / 24) for n, Tn in T_list if n < 0)
        err_c = abs((fz_dual + mp.sqrt(2) * zc * f_negz) - H_W2_eval(zc))
        print(f"  Complex Fricke z={zc}: |lhs - H_W2(z)| = {float(err_c):.3e}")
        assert err_c < mp.mpf('1e-28')

    # Rationals x = p/q > 0 (covering even N, odd N, h = 1, 2, 3, 5, 7)
    max_rat_err = mp.mpf(0)
    rat_tests = [(1, 1), (5, 2), (5, 1), (9, 2), (11, 4), (29, 6), (20, 1), (41, 6), (51, 10), (73, 14)]
    for p, q in rat_tests:
        x = mp.mpf(p) / q
        lhs_r = f_rat(-q, 2 * p) + mp.sqrt(2) * x * mp.conj(f_rat(p, q))
        rhs_r = H_W2_eval(x)
        err_r = abs(lhs_r - rhs_r)
        max_rat_err = max(max_rat_err, err_r)
    print(f"  Rational Fricke ({len(rat_tests)} points x=p/q): max |lhs - H_W2(x)| = {float(max_rat_err):.3e}")
    assert max_rat_err < mp.mpf('1e-33')

    # =========================================================================
    # CHECK 2: Lemma P411 — Moments, Artin L-values & Gevrey-1 remainder bound
    # =========================================================================
    print("\n=== CHECK 2: Lemma P411 (moments, Artin L-values, Gevrey-1 bound) ===")
    for k in range(5):
        M_re = sum(wds * (s**(2 * k + mp.mpf('0.5')) + (2 * s)**(-2 * k - mp.mpf('0.5'))) * uxi for s, wds, u, uxi in grid)
        M_im = sum(wds * (s**(2 * k + mp.mpf('0.5')) + mp.mpf(2)**(-2 * k - mp.mpf('1.5')) * s**(-2 * k - mp.mpf('2.5'))) * u for s, wds, u, uxi in grid)
        A_2k = (mp.sqrt(2) / mp.pi) * mp.binomial(mp.mpf('-0.5'), k) * M_re
        A_2k1 = -(mp.sqrt(2) / mp.pi) * mp.binomial(mp.mpf('-1.5'), k) * M_im
        fh_2k = mp.mpf(f_hat[2 * k].numerator) / f_hat[2 * k].denominator * ((-1)**k) * (mp.pi**(2 * k))
        fh_2k1 = mp.mpf(f_hat[2 * k + 1].numerator) / f_hat[2 * k + 1].denominator * ((-1)**k) * (mp.pi**(2 * k + 1))
        e_even = abs(A_2k - fh_2k)
        e_odd = abs(A_2k1 - fh_2k1)
        re_even = e_even / abs(fh_2k)
        re_odd = e_odd / abs(fh_2k1)
        print(f"  k={k}: rel_err(A_{2*k}) = {float(re_even):.2e},  rel_err(A_{2*k+1}) = {float(re_odd):.2e}")
        assert max(re_even, re_odd) < mp.mpf('1e-30')

    # Direct Artin L-value check for k = 1, 2, 3 and large-order ratio of f_hat_m
    for k in range(1, 4):
        L_odd_d = sum((1 if n > 0 else -1) * Tn * mp.mpf(abs(n))**(-(2 * k + 1)) for n, Tn in T_list)
        L_even_d = sum(Tn * mp.mpf(abs(n))**(-(2 * k + 2)) for n, Tn in T_list)
        fh2k = mp.mpf(f_hat[2 * k].numerator) / f_hat[2 * k].denominator
        fh2k1 = mp.mpf(f_hat[2 * k + 1].numerator) / f_hat[2 * k + 1].denominator
        L_odd_th = (mp.pi**(4 * k + 2)) / (mp.sqrt(2) * (12**(2 * k + 1)) * mp.factorial(2 * k)) * fh2k
        L_even_th = -(mp.pi**(4 * k + 4)) / (mp.sqrt(2) * (12**(2 * k + 2)) * mp.factorial(2 * k + 1)) * fh2k1
        print(f"  L_odd({2*k+1}) err={float(abs(L_odd_d - L_odd_th)):.2e},  L_even({2*k+2}) err={float(abs(L_even_d - L_even_th)):.2e}")
    fh16 = mp.mpf(f_hat[16].numerator) / f_hat[16].denominator
    asymp16 = mp.sqrt(2) * mp.factorial(16) * (12 / mp.pi**2)**17
    print(f"  Large-order ratio at m=16: f_hat_16 / (sqrt(2)*16!*(12/pi^2)^17) - 1 = {float(fh16 / asymp16 - 1):.3e} (expect ~ 2/23^17 = {2/23**17:.3e})")
    assert abs(fh16 / asymp16 - 1) < mp.mpf('1e-20')

    # Explicit Gevrey-1 remainder bound check
    L_abs = lambda s: sum(abs(Tn) * mp.mpf(abs(n))**(-s) for n, Tn in T_list)
    print("  Explicit Gevrey-1 remainder bound B_K(x) vs actual |H_W2(x) - f_hat_{2K}(pi*i/x)|:")
    for x_val in [mp.mpf(10), mp.mpf(50)]:
        h_v = H_W2_eval(x_val)
        tau_v = mp.pi * 1j / x_val
        for K in [1, 2, 3]:
            approx = sum((mp.mpf(f_hat[m].numerator) / f_hat[m].denominator) * (tau_v**m) for m in range(2 * K))
            actual = abs(h_v - approx)
            B_K = (
                mp.sqrt(2) * mp.factorial(2 * K) * (12 / (mp.pi * x_val))**(2 * K) * (12 / mp.pi**2)
                * (L_abs(2 * K + 1) + 12 * (2 * K + 1) / (mp.pi * x_val) * L_abs(2 * K + 2))
            )
            print(f"    x={int(x_val):2d}, K={K}: actual={float(actual):.4e} <= B_K={float(B_K):.4e} (ratio={float(actual / B_K):.4f})")
            assert actual <= B_K

    # =========================================================================
    # CHECK 3: Theorem 337 — Odd N, even N, and general h > 1 to all orders
    # =========================================================================
    print("\n=== CHECK 3: Theorem 337 (odd N, even N, general h > 1) ===")
    # Use high precision for large N (terms reach e^{0.16 N} ~ 10^{70} at N = 1000)
    mp.mp.dps = 180

    def check_root(h, N, Js=(0, 1, 2, 3, 4, 5)):
        sig_v = sigma_rat(-h, N)
        r = N % (2 * h)
        f_r = f_rat(r, 2 * h)
        main = -(mp.mpf(N) / (h * mp.sqrt(2))) * mp.conj(f_r) * mp.exp(
            2 * mp.pi * 1j * (-(N - r) / (mp.mpf(48) * h) + mp.mpf(h) / (24 * N))
        )
        rem = sig_v - main
        tau = 2 * mp.pi * 1j * h / N
        ratios = []
        for J in Js:
            ser = sum((mp.mpf(sigma_hat[m].numerator) / sigma_hat[m].denominator) * (tau**m) for m in range(J))
            err = abs(rem - ser)
            s_J = abs(mp.mpf(sigma_hat[J].numerator) / sigma_hat[J].denominator)
            next_term = s_J * (2 * mp.pi * h / N)**J
            ratios.append(float(err / next_term))
        return ratios

    cases = [
        (1, 501), (1, 1001),       # odd N, h = 1
        (1, 500), (1, 1000),       # even N, h = 1 (v277 Thm 309)
        (2, 501), (2, 1001),       # h = 2, odd N
        (3, 500), (3, 1001),       # h = 3, even & odd N
        (5, 502), (5, 1003),       # h = 5, even & odd N
        (7, 1000), (7, 1003),      # h = 7, even & odd N
    ]
    for h, N in cases:
        ratios = check_root(h, N)
        print(f"  e(-{h}/{N:4d}) |rem_J / next_term| for J=0..5: " + " ".join(f"{r:.5f}" for r in ratios))
        assert all(0.80 < r < 1.05 for r in ratios), f"Ratio out of range at -{h}/{N}: {ratios}"

    # Verify h = 1 unified formula (-1)^{N+1} sqrt(2)*N*e(-N/48 + 1/(24N)) at odd N = 1001
    sig_1001 = sigma_rat(-1, 1001)
    main_1001 = mp.sqrt(2) * 1001 * mp.exp(2 * mp.pi * 1j * (mp.mpf(-1001) / 48 + mp.mpf(1) / (24 * 1001)))
    tau_1001 = 2 * mp.pi * 1j / 1001
    ser_1001 = sum((mp.mpf(sigma_hat[m].numerator) / sigma_hat[m].denominator) * (tau_1001**m) for m in range(6))
    err_1001 = abs(sig_1001 - main_1001 - ser_1001)
    next6_1001 = abs(mp.mpf(sigma_hat[6].numerator) / sigma_hat[6].denominator) * (2 * mp.pi / 1001)**6
    print(f"  Odd N=1001 direct unified check (J=6): |err| = {float(err_1001):.3e}, |err|/next_term = {float(err_1001 / next6_1001):.6f}")
    assert abs(err_1001 / next6_1001 - 1) < mp.mpf('0.005')

    # =========================================================================
    # CHECK 4: Corollary 158 — Non-vanishing of sigma(e(p/q)) & v187 sum at h > 1
    # =========================================================================
    print("\n=== CHECK 4: Corollary 158 (non-vanishing for q <= 100 & v187 sum) ===")
    min_abs = 1e9
    min_pq = None
    for q in range(1, 101):
        for p in range(1, q + 1):
            if math.gcd(p, q) == 1:
                z = cmath.exp(2j * math.pi * p / q)
                s = 0j
                poch = 1 + 0j
                for n in range(q):
                    s += ((-1)**n) * poch
                    poch *= (1 - z**(n + 1))
                val = abs(2 * s)
                if val < min_abs:
                    min_abs = val
                    min_pq = (p, q)
    print(f"  min |sigma(e(p/q))| over all reduced p/q with 1 <= q <= 100: {min_abs:.6f} at {min_pq}")
    assert min_abs > 1.999999

    # Check v187 sum sum_{i<M} (-zeta; zeta)_i = -sigma(zeta)/2 at h = 3, 5 and even N = 400
    mp.mp.dps = 120
    for h, N in [(3, 400), (5, 402)]:
        M = N // 2
        zeta = mp.exp(-2 * mp.pi * 1j * h / N)
        # sum_{i=0}^{M-1} (-zeta; zeta)_i
        S_P = mp.mpc(0)
        p_i = mp.mpc(1)
        for i in range(M):
            S_P += p_i
            p_i *= (1 + zeta**(i + 1))
        sig_v = sigma_rat(-h, N)
        e_rem46 = abs(S_P + sig_v / 2)
        r = N % (2 * h)
        f_r = f_rat(r, 2 * h)
        main_P = (mp.mpf(N) / (2 * h * mp.sqrt(2))) * mp.conj(f_r) * mp.exp(
            2 * mp.pi * 1j * (-(N - r) / (mp.mpf(48) * h) + mp.mpf(h) / (24 * N))
        )
        tau = 2 * mp.pi * 1j * h / N
        ser_P = -mp.mpf('0.5') * sum((mp.mpf(sigma_hat[m].numerator) / sigma_hat[m].denominator) * (tau**m) for m in range(5))
        e_asymp = abs(S_P - main_P - ser_P)
        s5 = abs(mp.mpf(sigma_hat[5].numerator) / sigma_hat[5].denominator) / 2
        next5 = s5 * (2 * mp.pi * h / N)**5
        print(f"  v187 sum at e(-{h}/{N}): |S_P + sigma/2| = {float(e_rem46):.2e},  |asymp err|/next_term(J=5) = {float(e_asymp / next5):.5f}")
        assert e_rem46 < mp.mpf('1e-90')
        assert 0.80 < float(e_asymp / next5) < 1.05

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
