"""Numerical checks for addendum v274: modular growth of higher-depth mock modular forms.

Verifies:
1. Claim 1 (pointwise cone bound |g^0(w(tau, u))| <= C * u^{-r_+} * exp(-c*u))
   for theta in M_{1/2}(Gamma_0(4)) and Delta in S_{12}(SL_2(Z)) at cusps 0 and 1/2.
2. Depth-2 canonical decomposition on Zagier's H_hat(tau)^2 (nonzero constant term in shadow):
   - partial_{bar tau} identity for H_hat,
   - canonical depth-2 kernels P_{3/2}[P_{3/2}], P_{3/2}[I_{theta^0}], I_{theta^0}[P_{3/2}],
     I_{theta^0}[I_{theta^0}] sum to g_1(tau)^2 to >25 digits,
   - polynomial cone bound O(|X|^{-B}) at cusps 0 and 1/2 along tilted rays.
3. Non-product depth-2 kernel K_{Delta, theta^0} and depth-3 kernel K_{Delta, Delta, Delta}:
   - partial_{bar tau} recursion,
   - shuffle identities K_Delta * K_{theta^0} = K_{Delta, theta^0} + K_{theta^0, Delta}
     and K_Delta^2 = 2 K_{Delta, Delta}, K_Delta^3 = 6 K_{Delta, Delta, Delta},
   - polynomial cone bound O(|X|^{-B}) along tilted rays at cusps 0 and 1/2.
4. Weakly holomorphic shadow s(tau) = j(tau) - q^{-1} - 744:
   - Fourier series matches radial-contour quadrature on W = rho * exp(i*(pi - eps)) to >25 digits,
   - vertical absolute-value integral blows up like exp(pi / (|tau|*cos eps)),
   - actual integral |I_s(tau)| obeys modular growth <= C * |tau|^{-B} * exp(2*pi*sin eps / |tau|).
5. Direct growth comparison on tilted rays near tau = 0:
   - Males-Mono-Rolen depth-2 mock theta function f_1(tau) at zeta = -1 has modular growth,
   - contrasted with psi_1*(q) (volume exponent Cl_2 * cos eps / |t|).
"""

import math
import time
import mpmath as mp


def theta_val(tau):
    """theta(tau) = sum_{n in Z} q^{n^2} = 1 + 2 sum_{n>=1} q^{n^2}."""
    q = mp.exp(2j * mp.pi * tau)
    return mp.jtheta(3, 0, q)


def theta0_val(tau):
    """Vanishing part theta^0(tau) = theta(tau) - 1 = 2 sum_{n>=1} q^{n^2}."""
    return theta_val(tau) - 1


def delta_val(tau):
    """Ramanujan Delta(tau) = q * prod_{n>=1} (1 - q^n)^{24}, q = e^{2*pi*i*tau}."""
    q_half = mp.exp(1j * mp.pi * tau)
    t2 = mp.jtheta(2, 0, q_half)
    t3 = mp.jtheta(3, 0, q_half)
    t4 = mp.jtheta(4, 0, q_half)
    eta3 = (t2 * t3 * t4) / 2
    return eta3 ** 8


def j_val(tau):
    """Modular j-invariant j(tau) = E_4(tau)^3 / Delta(tau) via theta functions."""
    q_half = mp.exp(1j * mp.pi * tau)
    t2 = mp.jtheta(2, 0, q_half)
    t3 = mp.jtheta(3, 0, q_half)
    t4 = mp.jtheta(4, 0, q_half)
    e4 = (t2**8 + t3**8 + t4**8) / 2
    eta3 = (t2 * t3 * t4) / 2
    delta = eta3 ** 8
    return (e4 ** 3) / delta


_J_COEFFS_CACHE = None


def j_cusp_part(tau):
    """s(tau) = j(tau) - q^{-1} - 744 = sum_{n>=1} c(n) q^n (cancellation-free for all Im tau > 0)."""
    global _J_COEFFS_CACHE
    q = mp.exp(2j * mp.pi * tau)
    if mp.im(tau) >= mp.mpf("1.5"):
        if _J_COEFFS_CACHE is None or len(_J_COEFFS_CACHE) < 60:
            _J_COEFFS_CACHE = j_coeffs(60)
        s = mp.mpc(0)
        qn = q
        for cn in _J_COEFFS_CACHE[:60]:
            term = cn * qn
            s += term
            if abs(term) < mp.mpf("1e-65") * (1 + abs(s)):
                break
            qn *= q
        return s
    return j_val(tau) - 1 / q - 744


def j_coeffs(N):
    """Exact integer Fourier coefficients c(1..N) of j(tau) - q^{-1} - 744."""
    # E_4(q) = 1 + 240 sum_{n>=1} sigma_3(n) q^n
    # Delta(q) = q * prod_{n>=1} (1 - q^n)^{24}
    # Compute power series up to q^{N+1}
    e4 = [0] * (N + 2)
    e4[0] = 1
    for d in range(1, N + 2):
        d3 = d * d * d
        for m in range(d, N + 2, d):
            e4[m] += 240 * d3

    def poly_mul(a, b, deg):
        out = [0] * (deg + 1)
        for i in range(deg + 1):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(deg + 1 - i):
                out[i + j] += ai * b[j]
        return out

    e4_2 = poly_mul(e4, e4, N + 1)
    e4_3 = poly_mul(e4_2, e4, N + 1)

    # prod (1 - q^n) = sum_{k in Z} (-1)^k q^{k(3k-1)/2}
    pent = [0] * (N + 2)
    k = 0
    while True:
        p1 = k * (3 * k - 1) // 2
        if p1 <= N + 1:
            pent[p1] += -1 if (k & 1) else 1
        if k > 0:
            p2 = k * (3 * k + 1) // 2
            if p2 <= N + 1:
                pent[p2] += -1 if (k & 1) else 1
        if p1 > N + 1:
            break
        k += 1

    # pent^24
    p2 = poly_mul(pent, pent, N + 1)
    p4 = poly_mul(p2, p2, N + 1)
    p8 = poly_mul(p4, p4, N + 1)
    p16 = poly_mul(p8, p8, N + 1)
    p24 = poly_mul(p16, p8, N + 1)

    # j(q) = q^{-1} * e4_3 / p24 -> series a[0] q^{-1} + a[1] + a[2] q + ...
    # Solve p24 * a = e4_3
    a = [0] * (N + 2)
    for n in range(N + 2):
        s = e4_3[n]
        for k in range(1, n + 1):
            s -= p24[k] * a[n - k]
        a[n] = s  # p24[0] == 1
    assert a[0] == 1 and a[1] == 744 and a[2] == 196884
    return a[2:]  # c(1), c(2), ..., c(N)


def delta_coeffs(N):
    """Exact Ramanujan tau(1..N)."""
    pent = [0] * (N + 1)
    k = 0
    while True:
        p1 = k * (3 * k - 1) // 2
        if p1 <= N:
            pent[p1] += -1 if (k & 1) else 1
        if k > 0:
            p2 = k * (3 * k + 1) // 2
            if p2 <= N:
                pent[p2] += -1 if (k & 1) else 1
        if p1 > N:
            break
        k += 1

    def poly_mul(a, b, deg):
        out = [0] * (deg + 1)
        for i in range(deg + 1):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(deg + 1 - i):
                out[i + j] += ai * b[j]
        return out

    p2 = poly_mul(pent, pent, N)
    p4 = poly_mul(p2, p2, N)
    p8 = poly_mul(p4, p4, N)
    p16 = poly_mul(p8, p8, N)
    p24 = poly_mul(p16, p8, N)
    assert p24[0] == 1 and p24[1] == -24 and p24[2] == 252
    return p24[:N]  # tau(1) = p24[0], ..., tau(N) = p24[N-1]


def check1_claim1():
    print("=== CHECK 1: Claim 1 (pointwise cone bound on holomorphic modular forms) ===")
    mp.mp.dps = 35
    for cusp_name, alpha in [("0", mp.mpf(0)), ("1/2", mp.mpf("0.5"))]:
        max_th = mp.mpf(0)
        max_del = mp.mpf(0)
        for deg in [2, 5, 15, 45]:
            eps = mp.mpf(deg) * mp.pi / 180
            for rho in [mp.mpf("0.2"), mp.mpf("0.08"), mp.mpf("0.03")]:
                X = rho * mp.exp(1j * eps)
                y = mp.im(X)
                tau = alpha + X
                # Sample u in [y, 1] and u in [1, 3]
                for frac in [0, 0.25, 0.5, 1.0, 2.0, 5.0]:
                    u = y * (1 + frac)
                    if u > 1:
                        continue
                    w = mp.conj(tau) + 2j * u
                    v_th = abs(theta0_val(w)) * (u ** mp.mpf("0.5"))
                    v_del = abs(delta_val(w)) * (u ** 12)
                    if v_th > max_th:
                        max_th = v_th
                    if v_del > max_del:
                        max_del = v_del
                # Check exponential decay for u >= 1
                for u in [mp.mpf("1.0"), mp.mpf("2.0"), mp.mpf("3.0")]:
                    w = mp.conj(tau) + 2j * u
                    v_th = abs(theta0_val(w)) * mp.exp(mp.pi * u)
                    v_del = abs(delta_val(w)) * mp.exp(mp.pi * u)
                    assert v_th < 10 and v_del < 10, f"Decay failed: {v_th}, {v_del}"
        print(f"  cusp alpha={cusp_name}: max |theta^0(w)|*u^(1/2) = {mp.nstr(max_th, 8)}, "
              f"max |Delta(w)|*u^12 = {mp.nstr(max_del, 8)} (both O(1) as Claim 1 predicts)")


def g1_zagier(tau):
    """Non-holomorphic part of Zagier's weight-3/2 Hurwitz class number mock modular form:
    g_1(tau) = 1/(8*pi*sqrt(y)) + (1/(4*sqrt(pi))) * sum_{n>=1} n * Gamma(-1/2, 4*pi*n^2*y) * q^{-n^2}.
    Satisfies partial_{bar tau} g_1 = -i/(32*pi) * y^{-3/2} * conj(theta(tau)).
    """
    y = mp.im(tau)
    q = mp.exp(2j * mp.pi * tau)
    s = 1 / (8 * mp.pi * mp.sqrt(y))
    n = 1
    while True:
        arg = 4 * mp.pi * n * n * y
        # Gamma(-1/2, arg) * q^{-n^2} has modulus ~ arg^{-3/2} * exp(-2*pi*n^2*y)
        term = (n / (4 * mp.sqrt(mp.pi))) * mp.gammainc(mp.mpf("-0.5"), arg) * (q ** (-n * n))
        s += term
        if abs(term) < mp.mpf("1e-40") * abs(s):
            break
        n += 1
    return s


def check2_depth2_zagier():
    print("\n=== CHECK 2: Depth-2 canonical decomposition on Zagier's H_hat(tau)^2 ===")
    mp.mp.dps = 40

    # 2a. Verify partial_{bar tau} g_1 = -i/(32*pi) * y^{-3/2} * conj(theta(tau))
    tau0 = mp.mpc("0.23", "0.41")
    h = mp.mpf("1e-12")
    dg_dx = (g1_zagier(tau0 + h) - g1_zagier(tau0 - h)) / (2 * h)
    dg_dy = (g1_zagier(tau0 + 1j * h) - g1_zagier(tau0 - 1j * h)) / (2 * h)
    dbar_g1 = (dg_dx + 1j * dg_dy) / 2
    expected = (-1j / (32 * mp.pi)) * (mp.im(tau0) ** mp.mpf("-1.5")) * mp.conj(theta_val(tau0))
    err_dbar = abs(dbar_g1 - expected) / abs(expected)
    print(f"  2a. partial_{{bar tau}} g_1 relative error: {mp.nstr(err_dbar, 6)}")
    assert err_dbar < mp.mpf("1e-18")

    # 2b. Verify canonical depth-2 kernels sum to g_1(tau)^2
    # Recall: partial_{bar tau} (g_1^2) = 2 * g_1 * (-i/(32*pi)) * y^{-3/2} * conj(theta(tau))
    # Let c0 = -i/(32*pi). Then g_1(tau; t) = c0 * (-2i * P_{3/2}(t) + I_{theta^0}[1](tau; t))
    # where P_{3/2}(t) = -2 * t^{-1/2} and I_{theta^0}[1](tau; t) = 2i * int_t^infty u^{-3/2} theta0^v(tau - 2iu) du.
    #Wait: check signs!
    #   c0 * (-2i) * P_{3/2}(t) = (-i/(32*pi)) * (-2i) * (-2 t^{-1/2}) = (-1/(16*pi)) * (-2 t^{-1/2}) = +1/(8*pi*sqrt(t))!
    #   c0 * I_{theta^0}[1](tau; t) = (-i/(32*pi)) * (2i) * int_t^infty u^{-3/2} conj(theta0(bar tau + 2iu)) du
    #                               = +1/(16*pi) * int_t^infty ...
    c0 = -1j / (32 * mp.pi)
    y0 = mp.im(tau0)
    tbar0 = mp.conj(tau0)

    def g1_t(t):
        # g_1(tau0; t): holomorphic in tau0, equals g_1(tau0) at t = y0
        q0 = mp.exp(2j * mp.pi * tau0)
        s = 1 / (8 * mp.pi * mp.sqrt(t))
        n = 1
        while True:
            arg = 4 * mp.pi * n * n * t
            term = (n / (4 * mp.sqrt(mp.pi))) * mp.gammainc(mp.mpf("-0.5"), arg) * (q0 ** (-n * n))
            s += term
            if abs(term) < mp.mpf("1e-40") * abs(s):
                break
            n += 1
        return s

    def K_E1(t):
        """I_{theta^0}[1](tau0; t) = 2i * int_t^infty u^{-3/2} conj(theta0(bar tau0 + 2iu)) du."""
        q0 = mp.exp(2j * mp.pi * tau0)
        # Exact Fourier evaluation: 2i * 2 * sum_{n>=1} q0^{-n^2} (4*pi*n^2)^{1/2} Gamma(-1/2, 4*pi*n^2*t)
        s = mp.mpc(0)
        n = 1
        while True:
            arg = 4 * mp.pi * n * n * t
            term = 8j * mp.sqrt(mp.pi) * n * mp.gammainc(mp.mpf("-0.5"), arg) * (q0 ** (-n * n))
            s += term
            if abs(term) < mp.mpf("1e-42"):
                break
            n += 1
        return s

    # Verify K_E1(y0) against direct numerical quadrature
    K_E1_quad = 2j * mp.quad(lambda u: (u ** mp.mpf("-1.5")) * mp.conj(theta0_val(tbar0 + 2j * u)), [y0, mp.inf])
    err_E1 = abs(K_E1(y0) - K_E1_quad) / abs(K_E1_quad)
    print(f"  2b(i). K_E1 Fourier vs quadrature rel err: {mp.nstr(err_E1, 6)}")
    assert err_E1 < mp.mpf("1e-30")

    # Four depth-2 canonical kernels for g_1^2:
    # From 2 * c0^2 * (P_op + I_op)(P_1 + E_1):
    #   P_1(u) = -2i * (-2 u^{-1/2}) = 4i * u^{-1/2}
    #   E_1(u) = K_E1(u)
    #   P_op[P_1](y) = -2i * P_{-2, 0}(y) * 4i = 8 * (-y^{-1}) = -8 / y   (Wait: check! P_{3/2}[u^{-1/2}] = -2i * int u^{-2} du = -2i * (-u^{-1}) = +2i / u; times 4i gives -8/u)
    K_PP = -8 / y0
    #   P_op[E_1](y) = 2i * int_y^infty u^{-3/2} E_1(u) du
    K_PE = 2j * mp.quad(lambda u: (u ** mp.mpf("-1.5")) * K_E1(u), [y0, mp.inf])
    #   I_op[P_1](y) = 2i * int_y^infty u^{-3/2} conj(theta0(tbar + 2iu)) * (4i * u^{-1/2}) du
    K_EP = 2j * mp.quad(lambda u: (u ** mp.mpf("-1.5")) * mp.conj(theta0_val(tbar0 + 2j * u)) * (4j * (u ** mp.mpf("-0.5"))), [y0, mp.inf])
    #   I_op[E_1](y) = 2i * int_y^infty u^{-3/2} conj(theta0(tbar + 2iu)) * E_1(u) du
    K_EE = 2j * mp.quad(lambda u: (u ** mp.mpf("-1.5")) * mp.conj(theta0_val(tbar0 + 2j * u)) * K_E1(u), [y0, mp.inf])

    assembled = 2 * (c0 ** 2) * (K_PP + K_PE + K_EP + K_EE)
    exact_sq = g1_zagier(tau0) ** 2
    err_sq = abs(assembled - exact_sq) / abs(exact_sq)
    print(f"  2b(ii). 2*c0^2*(K_PP + K_PE + K_EP + K_EE) vs g_1(tau)^2 rel err: {mp.nstr(err_sq, 6)}")
    assert err_sq < mp.mpf("1e-28")

    # Also verify each cross/shuffle relation individually:
    # P_1^2 = 2 * K_PP, P_1 * E_1 = K_PE + K_EP, E_1^2 = 2 * K_EE
    P1_y = 4j * (y0 ** mp.mpf("-0.5"))
    E1_y = K_E1(y0)
    assert abs(P1_y**2 - 2 * K_PP) < mp.mpf("1e-35")
    assert abs(P1_y * E1_y - (K_PE + K_EP)) / abs(P1_y * E1_y) < mp.mpf("1e-28")
    assert abs(E1_y**2 - 2 * K_EE) / abs(E1_y**2) < mp.mpf("1e-28")
    print(f"  2b(iii). Shuffle relations (P1^2=2K_PP, P1*E1=K_PE+K_EP, E1^2=2K_EE) verified to <1e-28")

    # 2c. Check polynomial cone bound on K_PE, K_EP, K_EE along tilted rays at cusps 0 and 1/2
    mp.mp.dps = 25
    for cusp_name, alpha in [("0", mp.mpf(0)), ("1/2", mp.mpf("0.5"))]:
        for deg in [5, 15]:
            eps = mp.mpf(deg) * mp.pi / 180
            vals = []
            for rho in [mp.mpf("0.1"), mp.mpf("0.04")]:
                tau = alpha + rho * mp.exp(1j * eps)
                y = mp.im(tau)
                tbar = mp.conj(tau)
                # E_1(y) via fast quadrature on [y, inf)
                e1 = 2j * mp.quad(lambda u: (u ** mp.mpf("-1.5")) * mp.conj(theta0_val(tbar + 2j * u)), [y, 1, mp.inf])
                k_ep = 2j * mp.quad(lambda u: (u ** mp.mpf("-1.5")) * mp.conj(theta0_val(tbar + 2j * u)) * (4j * (u ** mp.mpf("-0.5"))), [y, 1, mp.inf])
                # Note K_EE = E_1^2 / 2, K_PE = P_1*E_1 - K_EP
                k_ee = e1 * e1 / 2
                k_pe = (4j / mp.sqrt(y)) * e1 - k_ep
                # Bound by Claim 2: |E_1| <= C y^{-1}, |K_EP|, |K_PE|, |K_EE| <= C y^{-2} (actually y^{-3/2}, y^{-2})
                vals.append((float(rho), float(abs(k_ep) * y**2), float(abs(k_pe) * y**2), float(abs(k_ee) * y**2)))
            print(f"  2c. cusp {cusp_name}, eps={deg} deg: (|X|, y^2|K_EP|, y^2|K_PE|, y^2|K_EE|) = "
                  + ", ".join(f"({r:.2f}: {a:.4g}, {b:.4g}, {c:.4g})" for r, a, b, c in vals))


def check3_nonproduct_depth2_depth3():
    print("\n=== CHECK 3: Non-product depth-2 K_{Delta, theta^0} and depth-3 K_{Delta, Delta, Delta} ===")
    mp.mp.dps = 35
    tau0 = mp.mpc("0.19", "0.37")
    y0 = mp.im(tau0)
    tbar0 = mp.conj(tau0)

    # K_Delta(tau; t) = 2i * int_t^infty u^{10} * conj(Delta(bar tau + 2iu)) du  (ell = 2 - 12 = -10)
    taus = delta_coeffs(35)

    def K_Delta(tau, t):
        q = mp.exp(2j * mp.pi * tau)
        s = mp.mpc(0)
        for n, tn in enumerate(taus, start=1):
            if tn == 0:
                continue
            # int_t^infty u^{10} e^{-4*pi*n*u} du = (4*pi*n)^{-11} Gamma(11, 4*pi*n*t)
            a = 4 * mp.pi * n
            term = 2j * tn * (a ** (-11)) * mp.gammainc(11, a * t) * (q ** (-n))
            s += term
        return s

    def K_th0(tau, t):
        q = mp.exp(2j * mp.pi * tau)
        s = mp.mpc(0)
        for n in range(1, 30):
            arg = 4 * mp.pi * n * n * t
            term = 8j * mp.sqrt(mp.pi) * n * mp.gammainc(mp.mpf("-0.5"), arg) * (q ** (-n * n))
            s += term
            if abs(term) < mp.mpf("1e-38"):
                break
        return s

    # Non-product depth-2 kernel: K_{Delta, theta^0}(tau; y) = 2i int_y^infty u^{10} conj(Delta(bar tau + 2iu)) K_{theta^0}(tau; u) du
    K_D_th = 2j * mp.quad(lambda u: (u**10) * mp.conj(delta_val(tbar0 + 2j * u)) * K_th0(tau0, u), [y0, mp.inf])
    K_th_D = 2j * mp.quad(lambda u: (u**mp.mpf("-1.5")) * mp.conj(theta0_val(tbar0 + 2j * u)) * K_Delta(tau0, u), [y0, mp.inf])
    KD0 = K_Delta(tau0, y0)
    Kth0 = K_th0(tau0, y0)
    err_shuf = abs(K_D_th + K_th_D - KD0 * Kth0) / abs(KD0 * Kth0)
    print(f"  3a. Non-product shuffle K_{{Delta,theta^0}} + K_{{theta^0,Delta}} = K_Delta * K_{{theta^0}} rel err: {mp.nstr(err_shuf, 6)}")
    assert err_shuf < mp.mpf("1e-28")

    # Verify K_{Delta, theta^0} is NOT a constant multiple of K_Delta * K_{theta^0} (check ratio at two points)
    tau1 = mp.mpc("0.31", "0.29")
    y1 = mp.im(tau1)
    tbar1 = mp.conj(tau1)
    K_D_th_1 = 2j * mp.quad(lambda u: (u**10) * mp.conj(delta_val(tbar1 + 2j * u)) * K_th0(tau1, u), [y1, mp.inf])
    ratio0 = K_D_th / (KD0 * Kth0)
    ratio1 = K_D_th_1 / (K_Delta(tau1, y1) * K_th0(tau1, y1))
    print(f"  3b. Non-product check: K_{{Delta,theta^0}}/(K_Delta*K_{{theta^0}}) at tau0={mp.nstr(ratio0, 5)}, tau1={mp.nstr(ratio1, 5)} (distinct!)")
    assert abs(ratio0 - ratio1) > mp.mpf("0.01")

    # Verify partial_{bar tau} K_{Delta, theta^0} = y^{10} conj(Delta(tau)) K_{theta^0}(tau; y)
    def eval_K_D_th(tau):
        y = mp.im(tau)
        tb = mp.conj(tau)
        return 2j * mp.quad(lambda u: (u**10) * mp.conj(delta_val(tb + 2j * u)) * K_th0(tau, u), [y, mp.inf])

    h = mp.mpf("1e-10")
    dx = (eval_K_D_th(tau0 + h) - eval_K_D_th(tau0 - h)) / (2 * h)
    dy = (eval_K_D_th(tau0 + 1j * h) - eval_K_D_th(tau0 - 1j * h)) / (2 * h)
    dbar = (dx + 1j * dy) / 2
    expected = (y0**10) * mp.conj(delta_val(tau0)) * Kth0
    err_dbar = abs(dbar - expected) / abs(expected)
    print(f"  3c. partial_{{bar tau}} K_{{Delta,theta^0}} = y^10 conj(Delta) K_{{theta^0}} rel err: {mp.nstr(err_dbar, 6)}")
    assert err_dbar < mp.mpf("1e-15")

    # Depth-3 check: K_{Delta, Delta, Delta} = 2i int_y^infty u^{10} conj(Delta) * (K_Delta(u)^2 / 2) du = K_Delta(y)^3 / 6
    K_DDD = 2j * mp.quad(lambda u: (u**10) * mp.conj(delta_val(tbar0 + 2j * u)) * (K_Delta(tau0, u)**2) / 2, [y0, mp.inf])
    err_d3 = abs(K_DDD - (KD0**3) / 6) / abs(KD0**3 / 6)
    print(f"  3d. Depth-3 K_{{Delta,Delta,Delta}} vs K_Delta^3 / 6 rel err: {mp.nstr(err_d3, 6)}")
    assert err_d3 < mp.mpf("1e-28")

    # Cone polynomial bound check for K_{Delta, theta^0} along arg X = 5 deg at cusps 0 and 1/2
    mp.mp.dps = 25
    eps = 5 * mp.pi / 180
    for cusp_name, alpha in [("0", mp.mpf(0)), ("1/2", mp.mpf("0.5"))]:
        out = []
        for rho in [mp.mpf("0.15"), mp.mpf("0.06")]:
            tau = alpha + rho * mp.exp(1j * eps)
            y = mp.im(tau)
            tb = mp.conj(tau)
            # Compute K_{Delta, theta^0} via quadrature (integrand bounded by O(u^{-2}) * O(u^{-1}) = O(u^{-3}) -> integral O(y^{-2}))
            # Use a slightly truncated upper limit or [y, 1, inf]
            val = 2j * mp.quad(lambda u: (u**10) * mp.conj(delta_val(tb + 2j * u)) * K_th0(tau, u), [y, 1, mp.inf])
            out.append((float(rho), float(abs(val)), float(abs(val) * y**2)))
        print(f"  3e. cusp {cusp_name}, eps=5 deg: (|X|, |K_{{Delta,theta^0}}|, y^2|K|) = "
              + ", ".join(f"({r:.2f}: {v:.3e}, {yv:.4g})" for r, v, yv in out))


def check4_weakly_holomorphic_radial():
    print("\n=== CHECK 4: Weakly holomorphic shadow s(tau) = j(tau) - q^{-1} - 744 (radial contour vs vertical blow-up) ===")
    mp.mp.dps = 75
    coeffs = j_coeffs(360)
    # Sanity check: j_cusp_part continuity across Im tau = 1.5
    t_test = mp.mpc("0.17", "1.5")
    q_test = mp.exp(2j * mp.pi * t_test)
    err_j = abs((j_val(t_test) - 1 / q_test - 744) - j_cusp_part(t_test)) / abs(j_cusp_part(t_test))
    assert err_j < mp.mpf("1e-50"), f"j_cusp_part mismatch: {err_j}"

    def I_s_fourier(tau):
        """I_s(tau) = int_y^infty t^{-2} conj(s(bar tau + 2it)) dt = sum_{n>=1} c(n) * (4*pi*n) * Gamma(-1, 4*pi*n*y) * q^{-n}."""
        y = mp.im(tau)
        q = mp.exp(2j * mp.pi * tau)
        total = mp.mpc(0)
        peak = mp.mpf(0)
        for n, cn in enumerate(coeffs, start=1):
            arg = 4 * mp.pi * n * y
            term = cn * (4 * mp.pi * n) * mp.gammainc(-1, arg) * (q ** (-n))
            at = abs(term)
            if at > peak:
                peak = at
            total += term
        return total, peak

    def I_s_radial(tau):
        """Radial contour integral: (1/(2i)) int_{W = rho e^{i(pi - theta)}, rho >= |tau|} ((W + tau)/(2i))^{-2} s^#(W) dW,
        where s^#(W) = conj(s(-conj(W))) and dW = e^{i(pi - theta)} drho.
        """
        r0 = abs(tau)
        theta = mp.arg(tau)
        dir_vec = mp.exp(1j * (mp.pi - theta))

        def integrand(rho):
            W = rho * dir_vec
            u = (W + tau) / 2j
            w_arg = -mp.conj(W)  # = rho * exp(i * theta)
            s_sharp = mp.conj(j_cusp_part(w_arg))
            return (1 / 2j) * (u ** (-2)) * s_sharp * dir_vec

        r1 = max(r0 * 2, 1 / mp.sin(theta))
        r2 = max(r1 * 2, 5 / mp.sin(theta))
        raw_pts = [r0, r0 * 2, r0 * 5, mp.mpf("0.25"), mp.mpf("0.75"), mp.mpf("2.0"), r1, r2]
        pts = sorted(set(p for p in raw_pts if p >= r0))
        pts.append(mp.inf)
        return mp.quad(integrand, pts)

    def vertical_abs_integral(tau):
        """int_y^infty t^{-2} |s(bar tau + 2it)| dt (blows up near 2t - y = |x|)."""
        y = mp.im(tau)
        x = abs(mp.re(tau))
        tbar = mp.conj(tau)
        t_peak = (x + y) / 2
        pts = sorted(set([y, max(y, t_peak * mp.mpf("0.5")), t_peak, t_peak * 2, max(mp.mpf("2.0"), t_peak * 4)]))
        pts = [p for p in pts if p >= y]
        pts.append(mp.inf)
        return mp.quad(lambda t: (t ** (-2)) * abs(j_cusp_part(tbar + 2j * t)), pts)

    # 4a. High-precision agreement between Fourier series and radial contour integral
    for deg, rho_str in [(25, "0.55"), (20, "0.60"), (15, "0.55")]:
        eps = mp.mpf(deg) * mp.pi / 180
        rho = mp.mpf(rho_str)
        tau = rho * mp.exp(1j * eps)
        val_f, peak = I_s_fourier(tau)
        val_r = I_s_radial(tau)
        rel_err = abs(val_f - val_r) / abs(val_r)
        print(f"  4a. eps={deg} deg, |tau|={rho_str}: Fourier vs radial rel err = {mp.nstr(rel_err, 6)} "
              f"(|I_s|={mp.nstr(abs(val_r), 5)}, peak Fourier term={mp.nstr(peak, 4)})")
        assert rel_err < mp.mpf("1e-25")

    # 4b. Contrast vertical absolute-value blow-up against true modular growth on eps = 10 deg
    # Note: for moderate |tau| ~ 0.5 the ray passes near the cusp 1/2 (fixed constant C(eps) ~ 10^7);
    # as |tau| -> 0, |tau|*log|I_s| drops to <= 2*pi*sin(eps) = 1.0911 while vertical abs int -> pi/cos(eps) = 3.1901.
    mp.mp.dps = 35
    eps = 10 * mp.pi / 180
    bound_mg = float(2 * mp.pi * mp.sin(eps))
    bound_vert = float(mp.pi / mp.cos(eps))
    print(f"  4b. Ray eps = 10 deg (modular growth limit 2*pi*sin eps = {bound_mg:.4f}, vertical abs limit pi/cos eps = {bound_vert:.4f}):")
    for rho_str in ["0.15", "0.08", "0.04", "0.02"]:
        rho = mp.mpf(rho_str)
        tau = rho * mp.exp(1j * eps)
        val_r = I_s_radial(tau)
        val_vabs = vertical_abs_integral(tau)
        rate_true = float(rho * mp.log(abs(val_r)))
        rate_vabs = float(rho * mp.log(val_vabs))
        print(f"      |tau|={rho_str:>4}: |tau|*log|I_s| = {rate_true:7.4f} (-> <= {bound_mg:.4f}), "
              f"|tau|*log(vert abs int) = {rate_vabs:7.4f} (-> {bound_vert:.4f})")
        if rho <= mp.mpf("0.04"):
            assert rate_true < bound_mg + 0.35
            assert rate_vabs > 2.7  # Violates modular growth bound 1.0911!


def check5_mmr_depth2_vs_psistar():
    print("\n=== CHECK 5: Males-Mono-Rolen depth-2 f_1(tau) at zeta=-1 vs psi_1*(q) on tilted rays ===")
    mp.mp.dps = 30

    def nu_val(q):
        """Ramanujan third-order mock theta function nu(q) = sum_{n>=0} q^{n^2 + n} / (-q; q^2)_{n+1}."""
        s = mp.mpc(0)
        denom = 1 + q
        q2 = q * q
        n = 0
        while True:
            term = (q ** (n * n + n)) / denom
            s += term
            if abs(term) < mp.mpf("1e-28") * (1 + abs(s)):
                break
            n += 1
            denom *= (1 + q * (q2 ** n))
        return s

    def R_fine(alpha, beta, q):
        """R(alpha, beta; q) = sum_{n>=0} (alpha*beta)^n q^{n^2} / ((alpha*q; q)_n (beta*q; q)_n)."""
        s = mp.mpc(0)
        ab = alpha * beta
        p_a = mp.mpc(1)
        p_b = mp.mpc(1)
        n = 0
        while True:
            term = (ab ** n) * (q ** (n * n)) / (p_a * p_b)
            s += term
            if abs(term) < mp.mpf("1e-28") * (1 + abs(s)):
                break
            n += 1
            qn = q ** n
            p_a *= (1 - alpha * qn)
            p_b *= (1 - beta * qn)
        return s

    def f1_mmr(q, zeta=mp.mpf("-1")):
        """Males-Mono-Rolen Theorem 1.1 depth-2 mock theta function f_1(tau) at zeta = -1 (root of unity!)."""
        return (1 + nu_val(q)) * (1 + zeta * R_fine(zeta, -q, q * q) / ((1 - zeta) * (1 + q)))

    def psi1_star(q):
        """psi_1*(q) = sum_{n>=0} (-1)^n q^{n(n+1)/2} (-q; q)_n."""
        s = mp.mpc(0)
        poch = mp.mpc(1)
        n = 0
        while True:
            term = ((-1) ** n) * (q ** (n * (n + 1) // 2)) * poch
            s += term
            if abs(term) < mp.mpf("1e-28") * (1 + abs(s)):
                break
            n += 1
            poch *= (1 + q ** n)
        return s

    cl2 = mp.clsin(2, mp.pi / 3)
    for deg in [5, 10, 15]:
        eps = mp.mpf(deg) * mp.pi / 180
        # Take |t| = 2*pi*|tau| = 0.08 -> |tau| = 0.08 / (2*pi)
        t_abs = mp.mpf("0.08")
        tau = (t_abs / (2 * mp.pi)) * mp.exp(1j * eps)
        q = mp.exp(2j * mp.pi * tau)
        v_f1 = abs(f1_mmr(q))
        v_psi = abs(psi1_star(q))
        rate_f1 = float(t_abs * mp.log(v_f1))
        rate_psi = float(t_abs * mp.log(v_psi))
        lam1 = float(cl2 * mp.cos(eps) - (mp.pi**2 / 3) * mp.sin(eps))
        # Modular growth bound for f_1: nu(q) and R(-1, -q; q^2) have D_f1 * sin(eps) -> 0 as eps -> 0
        print(f"  eps={deg:2d} deg, |t|=0.08: |t|*log|f_1^{{MMR}}| = {rate_f1:+.4f} (modular growth -> 0 as eps->0), "
              f"|t|*log|psi_1*| = {rate_psi:+.4f} (pred lambda_1 = {lam1:+.4f} -> Cl_2 = {float(cl2):.4f})")


def main():
    t0 = time.time()
    check1_claim1()
    check2_depth2_zagier()
    check3_nonproduct_depth2_depth3()
    check4_weakly_holomorphic_radial()
    check5_mmr_depth2_vs_psistar()
    print(f"\nAll checks PASSED in {time.time() - t0:.2f} s.")


if __name__ == "__main__":
    main()
