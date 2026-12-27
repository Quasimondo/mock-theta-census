#!/usr/bin/env python3
"""
Addendum v290 verification & 128-bit Arb certification script:
Exact Borel summability and Stokes multiplier at q = -1 for odd-even partitions
(Lemmas P412-P414, Theorems 338-339, Corollary 159).

Checks:
  1. Lemma P412: Faddeev/Borel-Laplace identity, overlap agreement across strips,
     exact continuation of I_+ and I_- to Re(tau) > 0, and exact matrix identities
     between (K_+, K_-) and (J_1, J_{-1}).
  2. Lemma P414: 128-bit python-flint Arb certification of the 14 straight-line
     descent patches for I_- on [-88 deg, 268 deg] and 15 patches for I_+ on
     [0.2 deg, 235.5 deg] (with strict overlap checks), plus numerical verification
     of every intermediate bound in the pure-paper (0 deg, 0.2 deg] proof.
  3. Theorem 338: I_- = K_- analytic continuation across arg(tau) = 90 deg and 180 deg,
     all-orders expansion with coefficients conj(beta_j) (J = 1..6), and exact match
     against Pade-Borel sums S_-^{B, psi} across all quadrants (45, 90, 135, 180, 225 deg).
  4. Theorem 339: I_+ = K_+ + i K_- and K_+ = I_+ - i I_- matched against both lateral
     Pade-Borel sums S_+^{B, 135 deg} and S_+^{B, 45 deg} across Re(tau) > 0, ON the
     imaginary axis (phi = 90 deg), and in Re(tau) < 0 (phi = 135 deg), confirming the
     exact Stokes multiplier +i.
  5. Corollary 159: Exact resurgent dual-factor law for G(+-i; q) and O(-q) in the
     upper half-plane (|p| up to 0.076) and lower-half-plane J_1, J_{-1} identities.
"""
import math
import os
import sys
import time
import mpmath as mp
from flint import acb, arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "v214"))
sys.path.insert(0, os.path.join(HERE, "..", "v45"))
from large_orders import engine

T0 = time.time()


def G_series(s, tau):
    """G(s; e^{-tau}) = sum_{m>=0} s^m q^{m(m+1)/2} / (q^2; q^2)_m."""
    Q = mp.exp(-2 * tau)
    tot = mp.mpc(0)
    poch = mp.mpc(1)
    m = 0
    while True:
        term = (s ** m) * mp.exp(-tau * m * (m + 1) / 2) / poch
        tot += term
        if m > 25 and abs(term) < mp.mpf("1e-60") * abs(tot):
            break
        m += 1
        poch *= (1 - Q ** m)
    return tot


def eo_parts(p, max_deg=400):
    """Return e1, o1, e2, o2 at dual nome p."""
    e1 = o1 = e2 = o2 = mp.mpc(0)
    poch = mp.mpc(1)
    n = 0
    while n * (n + 1) // 2 <= max_deg:
        if n > 0:
            poch *= (1 - p ** (2 * n))
        t1 = (1j) ** n * (p ** (n * (n + 1) // 2)) / poch
        t2 = (1j) ** n * (p ** (n * (n + 3) // 2)) / poch
        if n % 2 == 0:
            e1 += t1
            e2 += t2
        else:
            o1 += t1
            o2 += t2
        if n > 15 and abs(t1) < mp.mpf("1e-60"):
            break
        n += 1
    return e1, o1, e2, o2


def make_faddeev_evaluator(b, target_bits=55):
    """Precompute optimal-strip trapezoidal nodes for log Phi_b(x) at fixed b (Re(b) > 0)."""
    c_b = (b + 1 / b) / 2
    # Choose lim = 0.52 * Re(c_b) > 0.5 * min(Re(b), Re(1/b)) so shifting always lands inside [-lim, lim]
    lim = c_b.real * mp.mpf("0.52")
    eps = min(mp.pi * b.real, mp.pi * (1 / b).real) * mp.mpf("0.48")
    min_rate = (b.real + (1 / b).real) - 2 * lim  # = 0.48 * (Re(b) + Re(1/b))
    L = mp.mpf(target_bits) / min_rate
    h = 2 * mp.pi * eps / mp.mpf(target_bits)
    N = int(mp.ceil(L / h))
    # Precompute inv_D_pos[k] (k = 0..N) and inv_D_neg[k] (k = 1..N) for recurrence evaluation
    inv_D_pos = []
    for k in range(0, N + 1):
        w = k * h + 1j * eps
        inv_D_pos.append(h / (4 * w * mp.sinh(b * w) * mp.sinh(w / b)))
    inv_D_neg = []
    for k in range(1, N + 1):
        w = -k * h + 1j * eps
        inv_D_neg.append(h / (4 * w * mp.sinh(b * w) * mp.sinh(w / b)))
    step = b if b.real <= (1 / b).real else (1 / b)

    def eval_phi(x):
        fac = mp.mpc(1)
        while x.imag > lim:
            fac /= (1 + mp.exp(2 * mp.pi * step * (x - 1j * step / 2)))
            x -= 1j * step
        while x.imag < -lim:
            fac *= (1 + mp.exp(2 * mp.pi * step * (x + 1j * step / 2)))
            x += 1j * step
        # Geometric progression: exp(-2i x (k h + i eps)) = base * mul^k
        base = mp.exp(2 * x * eps)
        mul_p = mp.exp(-2j * x * h)
        mul_m = 1 / mul_p
        s = base * inv_D_pos[0]
        p = base
        for d in inv_D_pos[1:]:
            p *= mul_p
            s += p * d
        p = base
        for d in inv_D_neg:
            p *= mul_m
            s += p * d
        return fac * mp.exp(s)

    return eval_phi


def eval_I(is_minus, tau, th_deg, L=8.0, N=150, target_bits=55):
    r"""
    Evaluate I_+(tau) or I_-(tau) along u_hat = u_hat_s + lam * exp(i*th)
    using Faddeev's Phi_b(x(u_hat, tau)) and trapezoidal quadrature on [-L, L].
    Uses the exact cut-plane square root tau^{1/2} = exp(i*pi/4)*sqrt(pi)*b on C \ i R_{<=0}.
    """
    b = mp.sqrt(-1j * tau / mp.pi)  # principal root, Re(b) > 0 for -90 < arg(tau) < 270
    phi_fn = make_faddeev_evaluator(b, target_bits=target_bits)
    th = mp.radians(th_deg)
    eth = mp.exp(1j * th)
    u_hat_s = 5 * mp.pi / 3 if is_minus else mp.pi / 3
    tau_sqrt = mp.exp(1j * mp.pi / 4) * mp.sqrt(mp.pi) * b
    c0 = mp.exp(tau / 8) / (mp.sqrt(2 * mp.pi) * tau_sqrt)
    pref = (-1j * c0) if is_minus else c0
    h = mp.mpf(2 * L) / N
    total = mp.mpc(0)
    for k in range(-N // 2, N // 2 + 1):
        lam = k * h
        u_hat = u_hat_s + lam * eth
        u = u_hat - mp.pi / 2
        x = (1j * (u_hat - mp.pi) + tau) / (2 * mp.pi * b)
        expo = -u ** 2 / (2 * tau) + 1j * u / 2
        if is_minus:
            expo += mp.pi * (u_hat - mp.pi) / tau
        val = mp.exp(expo) * phi_fn(x) * eth
        total += val
    return pref * total * h


# ==============================================================================
# CHECK 1: Lemma P412
# ==============================================================================
def check_1():
    print("=== CHECK 1: Lemma P412 (Faddeev identity, continuation, matrix conjugation) ===")
    mp.mp.dps = 30
    # 1a. Faddeev Phi_b shift & exact match with (z_tilde_0; p^2)_inf / (z; Q)_inf
    tau = mp.mpf("0.3") * mp.exp(1j * mp.radians(60))
    b = mp.sqrt(-1j * tau / mp.pi)
    Q = mp.exp(-2 * tau)
    p = mp.exp(-mp.pi ** 2 / tau)
    max_phi_err = mp.mpf(0)
    phi_fn = make_faddeev_evaluator(b, target_bits=68)
    for u_hat in [mp.mpc("1.2", "0.3"), mp.mpc("5.2", "-0.6"), mp.mpc("0.5", "1.5")]:
        z = mp.exp(1j * u_hat)
        zt0 = mp.exp(-mp.pi * u_hat / tau)
        poch_num = mp.mpc(1)
        poch_den = mp.mpc(1)
        t1, t2 = zt0, z
        for _ in range(300):
            poch_num *= (1 - t1)
            poch_den *= (1 - t2)
            t1 *= p ** 2
            t2 *= Q
            if abs(t1) < mp.mpf("1e-35") and abs(t2) < mp.mpf("1e-35"):
                break
        ratio = poch_num / poch_den
        x = (1j * (u_hat - mp.pi) + tau) / (2 * mp.pi * b)
        val = phi_fn(x)
        err = abs(ratio / val - 1)
        max_phi_err = max(max_phi_err, err)
    print(f"  1a. Faddeev Phi_b vs Pochhammer ratio (incl. shifted x): max rel err = {float(max_phi_err):.2e}")
    assert max_phi_err < mp.mpf("1e-22")

    # 1b. Exact match of I_+(tau) = K_+ + i K_- and I_-(tau) = K_- on Re(tau) > 0,
    #     and exact matrix conjugation identities
    max_ip_err = mp.mpf(0)
    max_im_err = mp.mpf(0)
    max_mat_err = mp.mpf(0)
    for phi_deg, th_p, th_m in [(-30, None, 18), (0, None, 30), (45, 20, 45), (85, 25, 55)]:
        tau = mp.mpf("0.25") * mp.exp(1j * mp.radians(phi_deg))
        p = mp.exp(-mp.pi ** 2 / tau)
        gp = G_series(1j, tau)
        gm = G_series(-1j, tau)
        e1, o1, e2, o2 = eo_parts(p)
        Kp = e2 * gp + o2 * gm
        Km = o1 * gp + e1 * gm
        J1 = e1 * gp - o1 * gm
        Jm1 = -o2 * gp + e2 * gm
        # Matrix identity
        err_mat = abs(Kp - ((e2 ** 2 + o2 ** 2) * J1 + (e2 * o1 + o2 * e1) * Jm1))
        # Conjugation check
        tau_c = mp.conj(tau)
        pc = mp.exp(-mp.pi ** 2 / tau_c)
        gpc = G_series(1j, tau_c)
        gmc = G_series(-1j, tau_c)
        e1c, o1c, e2c, o2c = eo_parts(pc)
        err_conj = max(abs(J1 - mp.conj(o1c * gpc + e1c * gmc)), abs(Jm1 - mp.conj(e2c * gpc + o2c * gmc)))
        max_mat_err = max(max_mat_err, err_mat, err_conj)
        # Integral I_-
        Im_val = eval_I(True, tau, th_m, L=9.0, N=260)
        err_im = abs(Im_val / Km - 1)
        max_im_err = max(max_im_err, err_im)
        if th_p is not None:
            Ip_val = eval_I(False, tau, th_p, L=9.0, N=260)
            err_ip = abs(Ip_val / (Kp + 1j * Km) - 1)
            max_ip_err = max(max_ip_err, err_ip)
    print(f"  1b. Matrix & conjugation identities: max err = {float(max_mat_err):.2e}")
    print(f"  1c. I_- == K_- on Re(tau) > 0 (phi = -30, 0, 45, 85 deg): max rel err = {float(max_im_err):.2e}")
    print(f"  1d. I_+ == K_+ + i K_- on Re(tau) > 0 (phi = 45, 85 deg): max rel err = {float(max_ip_err):.2e}")
    assert max_mat_err < mp.mpf("1e-24")
    assert max_im_err < mp.mpf("1e-13")
    assert max_ip_err < mp.mpf("1e-18")


# ==============================================================================
# CHECK 2: Lemma P414 (128-bit Arb certification + pure-paper (0, 0.2 deg] check)
# ==============================================================================
def check_2():
    print("\n=== CHECK 2: Lemma P414 (128-bit Arb descent patches + pure-paper (0, 0.2 deg]) ===")
    ctx.prec = 128
    UNIT = arb(0, 1)
    II = acb(0, 1)
    PI = arb.pi()
    Vb = (II * PI / 3).exp().polylog(2).imag

    def lo(x):
        return x.mid() - x.rad()

    def ball(a, b):
        a = arb(a)
        b = arb(b)
        return (a + b) / 2 + (b - a) / 2 * UNIT

    def cont(uh, below):
        if not below:
            z = (II * uh).exp()
            return z.polylog(2), (1 - z).log()
        zi = (-II * uh).exp()
        return -zi.polylog(2) - PI * PI / 6 + (uh - PI) ** 2 / 2, II * (uh - PI) + (1 - zi).log()

    def make_funcs(is_minus, th_deg):
        TH = arb(th_deg) * PI / 180
        ETH = (II * TH).exp()
        u_hat_s = 5 * PI / 3 if is_minus else PI / 3

        def h2_ball(phi, lam):
            al = 2 * TH - phi
            Y = lam * TH.sin()
            X = u_hat_s + lam * TH.cos()
            return 3 * al.cos() / 4 + (al.cos() * Y.sinh() - al.sin() * X.sin()) / (4 * (Y.cosh() - X.cos()))

        def h_ball(phi, lam, below):
            uh = u_hat_s + acb(lam) * ETH
            u = uh - PI / 2
            L, _ = cont(uh, below)
            if is_minus:
                f = (-II * Vb / 2) - (-u * u / 2 + L / 2 + PI * uh - PI * PI)
            else:
                f = (II * Vb / 2) - (-u * u / 2 + L / 2)
            return ((-II * phi).exp() * f).real

        def h1_ball(phi, lam, below):
            uh = u_hat_s + acb(lam) * ETH
            u = uh - PI / 2
            _, lg = cont(uh, below)
            dF = -u - II * lg / 2 + (PI if is_minus else 0)
            return ((II * (TH - phi)).exp() * (-dF)).real

        return h2_ball, h_ball, h1_ball

    def certify_1d(fun, a, b, n0=30):
        stack = [(a + (b - a) * i / n0, a + (b - a) * (i + 1) / n0) for i in range(n0)]
        n = 0
        while stack:
            la, lb = stack.pop()
            n += 1
            v = fun(la, lb)
            if v > 0:
                continue
            if lb - la < 1e-6 or n > 120000:
                return False, n
            m = (la + lb) / 2
            stack.append((la, m))
            stack.append((m, lb))
        return True, n

    def certify_table(label, is_minus, patches):
        t_start = time.time()
        # Verify strict consecutive overlaps
        for i in range(len(patches) - 1):
            th1, _, p_mid, _, _ = patches[i]
            th2, p_mid2, _, _, _ = patches[i + 1]
            assert p_mid == p_mid2
            assert 0 < th1 < th2 < 180 and (th2 - th1) < 90
            # Check in exact Arb at p_mid
            for th_d in (th1, th2):
                c1 = ((arb(p_mid) - arb(th_d)) * PI / 180).cos()
                c2 = ((2 * arb(th_d) - arb(p_mid)) * PI / 180).cos()
                assert lo(c1) > 0 and lo(c2) > 0, f"Overlap fail at {p_mid}"
        tot_boxes = 0
        for th_deg, p1_deg, p2_deg, kap, lam0 in patches:
            TH = arb(th_deg) * PI / 180
            sin_th = float(TH.sin().mid())
            # Choose integer lam1 so tail h'' >= 0 holds in Arb
            lam1 = 10.0
            for pdeg in (p1_deg, p2_deg):
                al = math.radians(2 * th_deg - pdeg)
                ca, sa = math.cos(al), abs(math.sin(al))
                Y = 1.0
                while Y < 80 and (ca * (0.75 - 0.25 / math.tanh(Y / 2)) - sa / (4 * (math.cosh(Y) - 1))) <= 1e-3:
                    Y += 0.5
                lam1 = max(lam1, math.ceil(Y / sin_th) + 1.0)
            h2, h, h1 = make_funcs(is_minus, th_deg)
            p_boxes = 0
            for pdeg in (p1_deg, p2_deg):
                phi = arb(pdeg) * PI / 180
                # Rigorous Arb check of cos(phi - th) > 0 and tail h''(lam) > 0 for |lam| >= lam1
                assert lo((phi - TH).cos()) > 0
                al = 2 * TH - phi
                Y0 = arb(lam1) * TH.sin()
                tail_lb = al.cos() * (arb(3) / 4 - (Y0 / 2).coth() / 4) - abs(al.sin()) / (4 * (Y0.cosh() - 1))
                assert lo(tail_lb) > 0
                ok0, n0 = certify_1d(lambda la, lb: lo(h2(phi, ball(la, lb)) - arb(2 * kap)), -lam0, lam0, 16)
                assert ok0, f"{label} h2 fail at th={th_deg}, phi={pdeg}"

                def g(la, lb, sgn):
                    lam = ball(la, lb)
                    M = max(abs(la), abs(lb))
                    tgt = arb(M) * arb(M) if M <= 1 else arb(M)
                    return lo(h(phi, lam, sgn < 0) - arb(kap) * tgt)

                okp, np_ = certify_1d(lambda la, lb: g(la, lb, 1), lam0, lam1, 40)
                okm, nm_ = certify_1d(lambda la, lb: g(la, lb, -1), -lam1, -lam0, 40)
                assert okp and okm, f"{label} h fail at th={th_deg}, phi={pdeg}"
                dp = h1(phi, arb(lam1), False)
                dm = -h1(phi, arb(-lam1), True)
                assert lo(dp) > kap and lo(dm) > kap, f"{label} h1 fail at th={th_deg}, phi={pdeg}"
                p_boxes += n0 + np_ + nm_
            tot_boxes += p_boxes
        dt = time.time() - t_start
        print(f"  {label}: {len(patches)} patches [{patches[0][1]} deg, {patches[-1][2]} deg] CERTIFIED ({tot_boxes} intervals in {dt:.2f}s)")
        return tot_boxes

    km_patches = [
        (0.5,    -88.0, -84.0, 0.01,  0.4),
        (1.5,    -84.0, -76.0, 0.02,  0.4),
        (4.0,    -76.0, -55.0, 0.05,  0.4),
        (12.0,   -55.0,  10.0, 0.10,  0.4),
        (45.0,    10.0, 100.0, 0.10,  0.4),
        (90.0,   100.0, 175.0, 0.10,  0.4),
        (128.0,  175.0, 215.0, 0.10,  0.4),
        (145.0,  215.0, 232.0, 0.08,  0.4),
        (157.0,  232.0, 244.0, 0.05,  0.4),
        (165.0,  244.0, 253.0, 0.04,  0.4),
        (171.0,  253.0, 260.0, 0.02,  0.4),
        (174.5,  260.0, 264.0, 0.015, 0.4),
        (176.8,  264.0, 266.5, 0.01,  0.4),
        (178.1,  266.5, 268.0, 0.005, 0.4),
    ]
    ip_patches = [
        (0.1,      0.2,   1.0, 0.0008, 0.4),
        (0.5,      1.0,  10.0, 0.004,  0.4),
        (3.0,     10.0,  35.0, 0.02,   0.4),
        (15.0,    35.0,  90.0, 0.05,   0.4),
        (50.0,    90.0, 130.0, 0.10,   0.4),
        (75.0,   130.0, 160.0, 0.10,   0.4),
        (95.0,   160.0, 183.0, 0.10,   0.4),
        (110.0,  183.0, 198.0, 0.08,   0.4),
        (121.0,  198.0, 209.0, 0.05,   0.4),
        (130.0,  209.0, 218.0, 0.03,   0.4),
        (137.0,  218.0, 225.0, 0.015,  0.2),
        (140.5,  225.0, 229.0, 0.008,  0.1),
        (143.0,  229.0, 232.0, 0.004,  0.08),
        (145.0,  232.0, 234.5, 0.002,  0.05),
        (146.2,  234.5, 235.5, 0.0005, 0.02),
    ]
    certify_table("I_- (K_-)", True, km_patches)
    certify_table("I_+ (K_+ + i K_-)", False, ip_patches)

    # Pure-paper (0, 0.2 deg] verification for I_+ with theta = phi/2
    min_ratio = 1e9
    for phi_deg in [0.2, 0.1, 0.05, 0.01]:
        phi = arb(phi_deg) * PI / 180
        _, h_fn, _ = make_funcs(False, phi_deg / 2.0)
        for k in range(1, 500):
            r = 0.01 * k
            val = float(h_fn(phi, arb(-r), True).mid())
            ratio = val / (math.radians(phi_deg) * min(r * r, r))
            min_ratio = min(min_ratio, ratio)
    print(f"  Pure-paper I_+ on (0, 0.2 deg] with theta=phi/2: min h(-r)/(phi*min(r^2,r)) = {min_ratio:.4f} (> 0.38 proved)")
    assert min_ratio > 0.45


# ==============================================================================
# CHECKS 3, 4, 5: Theorems 338-339 & Corollary 159 (Borel sums & Stokes jump)
# ==============================================================================
def checks_3_4_5():
    print("\n=== CHECKS 3-5: Theorems 338-339 & Corollary 159 (Borel sums, analytic continuation, Stokes jump) ===")
    NB = 80
    co = engine(-1, NB)
    mp.mp.dps = 160
    V = mp.clsin(2, mp.pi / 3)
    y0 = mp.mpc("-0.5", -mp.sqrt(3) / 2)
    c3 = mp.sqrt(2 / mp.sqrt(3))
    beta = [(mp.mpf(u.numerator) / u.denominator + (mp.mpf(v.numerator) / v.denominator) * y0) * mp.mpf(2) ** j
            for j, (u, v) in enumerate(co)]
    Bp = [beta[j] / mp.factorial(j) for j in range(len(beta))]
    Bm = [mp.conj(beta[j]) / mp.factorial(j) for j in range(len(beta))]
    L = NB // 2
    pn_p, qn_p = mp.pade(Bp[:2 * L + 1], L, L)
    pn_p, qn_p = pn_p[::-1], qn_p[::-1]
    pn_m, qn_m = mp.pade(Bm[:2 * L + 1], L, L)
    pn_m, qn_m = pn_m[::-1], qn_m[::-1]

    mp.mp.dps = 35

    def borel_sum(pn, qn, tau, psi_deg):
        d = mp.exp(1j * mp.radians(psi_deg))
        a = abs(tau)
        f = lambda r: mp.exp(-r * d / tau) * mp.polyval(pn, r * d) / mp.polyval(qn, r * d)
        # Ensure Re(d/tau) > 0
        c = mp.re(d / tau)
        assert c > 0, f"Re(d/tau) <= 0 for psi={psi_deg}, arg(tau)={float(mp.degrees(mp.arg(tau)))}"
        sc = 1 / c
        pts = [0, 0.5 * sc, 2 * sc, 5 * sc, 10 * sc, 20 * sc, 40 * sc, 80 * sc]
        return (d / tau) * mp.quad(f, pts)

    # --- CHECK 3: Theorem 338 (K_- across all quadrants: 45, 90, 135, 180, 225 deg) ---
    print("  -- Check 3 (Theorem 338: K_- all-orders & exact Borel sum across 45..225 deg) --")
    # 3a. All-orders check for conj(beta_j) at phi = 90 deg (ON the imaginary axis!) and phi = 135 deg
    for phi_deg, th_m in [(90, 45), (135, 90)]:
        tau = mp.mpf("0.08") * mp.exp(1j * mp.radians(phi_deg))
        Im_val = eval_I(True, tau, th_m, L=5.5, N=140)
        norm = Im_val / (c3 * mp.exp(-1j * V / (2 * tau)))
        ratios = []
        for J in range(1, 7):
            s = sum(mp.conj(beta[j]) * tau ** j for j in range(J))
            rem = abs(norm - s)
            nxt = abs(mp.conj(beta[J]) * tau ** J)
            ratios.append(float(rem / nxt))
        print(f"    I_- at |tau|=0.08, phi={phi_deg:3d} deg: |rem_J / next_term| (J=1..6) = " +
              " ".join(f"{r:.4f}" for r in ratios))
        assert all(0.65 < r < 1.15 for r in ratios)

    # 3b. Exact Borel sum S_-^{B, psi} == I_- across all quadrants (incl. Re(tau) <= 0!)
    for phi_deg, th_m, psi_deg in [(45, 45, 45), (90, 45, 90), (135, 90, 135), (180, 128, 135), (225, 145, 165)]:
        tau = mp.mpf("0.20") * mp.exp(1j * mp.radians(phi_deg))
        Im_val = eval_I(True, tau, th_m, L=8.5, N=220)
        Sb_m = c3 * mp.exp(-1j * V / (2 * tau)) * borel_sum(pn_m, qn_m, tau, psi_deg)
        rel = abs(Im_val / Sb_m - 1)
        print(f"    phi={phi_deg:3d} deg (psi={psi_deg:3d} deg): |I_- / S_-^B - 1| = {float(rel):.2e}")
        assert rel < mp.mpf("1e-16")

    # --- CHECK 4: Theorem 339 (Both lateral Borel sums of S_+ & exact Stokes jump +i) ---
    print("  -- Check 4 (Theorem 339: I_+ == S_+^{B,135}, K_+ == S_+^{B,45/60}, Stokes jump = +i) --")
    for phi_deg, th_p, th_m, psi_lo, tol_lo in [
        (85,  25,  55, 45, "1e-14"),
        (90,  50,  55, 45, "1e-14"),
        (135, 75,  90, 60, "1e-7"),
        (180, 95, 128, None, None),
    ]:
        tau = mp.mpf("0.20") * mp.exp(1j * mp.radians(phi_deg))
        Ip_val = eval_I(False, tau, th_p, L=8.5, N=240)
        Im_val = eval_I(True, tau, th_m, L=8.5, N=240)
        Kp_cont = Ip_val - 1j * Im_val
        Ep = c3 * mp.exp(1j * V / (2 * tau))
        Sb_up = Ep * borel_sum(pn_p, qn_p, tau, 135)
        rel_up = abs(Ip_val / Sb_up - 1)
        msg = f"    phi={phi_deg:3d} deg: |I_+ / S_+^{{B,135}} - 1| = {float(rel_up):.2e}"
        assert rel_up < mp.mpf("1e-14")
        if psi_lo is not None:
            Sb_lo = Ep * borel_sum(pn_p, qn_p, tau, psi_lo)
            rel_lo = abs(Kp_cont / Sb_lo - 1)
            stokes = (Sb_up - Sb_lo) / Im_val
            msg += f",  |K_+ / S_+^{{B,{psi_lo}}} - 1| = {float(rel_lo):.2e},  jump/K_- = {complex(stokes):.12f}"
            assert rel_lo < mp.mpf(tol_lo)
            assert abs(stokes - 1j) < mp.mpf(tol_lo) * 100
        print(msg)

    # --- CHECK 5: Corollary 159 (Exact resurgent dual-factor law & lower half-plane J_1, J_{-1}) ---
    print("  -- Check 5 (Corollary 159: Exact resurgent dual-factor law & lower half-plane) --")
    for phi_deg in [85, 87]:
        tau = mp.mpf("0.20") * mp.exp(1j * mp.radians(phi_deg))
        p = mp.exp(-mp.pi ** 2 / tau)
        gp = G_series(1j, tau)
        gm = G_series(-1j, tau)
        O_mq = (1 + 1j) / 2 * gp + (1 - 1j) / 2 * gm
        e1, o1, e2, o2 = eo_parts(p)
        O_mp = e1 + 1j * o1
        A3_p = e2 - 1j * o2
        Sp = c3 * mp.exp(1j * V / (2 * tau)) * borel_sum(pn_p, qn_p, tau, 45)
        Sm = c3 * mp.exp(-1j * V / (2 * tau)) * borel_sum(pn_m, qn_m, tau, 45)
        e_gp = abs(gp - (e1 * Sp - o2 * Sm)) / abs(gp)
        e_gm = abs(gm - (-o1 * Sp + e2 * Sm)) / abs(gm)
        e_O = abs(O_mq - ((1 + 1j) / 2 * O_mp * Sp + (1 - 1j) / 2 * A3_p * Sm)) / abs(O_mq)
        print(f"    phi=+{phi_deg} deg (|p|={float(abs(p)):.4f}): rel err G(i)={float(e_gp):.2e}, G(-i)={float(e_gm):.2e}, O(-q)={float(e_O):.2e}")
        assert max(e_gp, e_gm, e_O) < mp.mpf("1e-15")

    # Lower half-plane: J_1 = S_+^{B, -45}, J_{-1} = S_-^{B, -45}
    tau_lo = mp.mpf("0.20") * mp.exp(-1j * mp.radians(85))
    p_lo = mp.exp(-mp.pi ** 2 / tau_lo)
    gp = G_series(1j, tau_lo)
    gm = G_series(-1j, tau_lo)
    e1, o1, e2, o2 = eo_parts(p_lo)
    J1 = e1 * gp - o1 * gm
    Jm1 = -o2 * gp + e2 * gm
    Sp_lo = c3 * mp.exp(1j * V / (2 * tau_lo)) * borel_sum(pn_p, qn_p, tau_lo, -45)
    Sm_lo = c3 * mp.exp(-1j * V / (2 * tau_lo)) * borel_sum(pn_m, qn_m, tau_lo, -45)
    e_J1 = abs(J1 / Sp_lo - 1)
    e_Jm1 = abs(Jm1 / Sm_lo - 1)
    print(f"    phi=-85 deg (|p|={float(abs(p_lo)):.4f}): |J_1 / S_+^{{B,-45}} - 1| = {float(e_J1):.2e}, |J_{{-1}} / S_-^{{B,-45}} - 1| = {float(e_Jm1):.2e}")
    assert max(e_J1, e_Jm1) < mp.mpf("1e-15")


if __name__ == "__main__":
    check_1()
    check_2()
    checks_3_4_5()
    print(f"\nALL CHECKS PASSED in {time.time() - T0:.2f}s.")
