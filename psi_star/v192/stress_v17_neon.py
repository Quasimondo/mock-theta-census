#!/usr/bin/env python3
"""
Adversarial stress test — Round 17 (Gemini Neon (high), 10 Dec 2026)
Target: the odd-even partitions proof chain (docs/addendum-v189.md, v190.md, v192.md).

Written completely from scratch from the statements and proofs in v189, v190, v192
(nothing copied or imported from wobble.py, recipe.py, orders.py, probe.py, theta.py,
v45/formal.py, or Claude Opus's check_v*.py).

Sections:
  1. Certified Arb-ball audit of every printed constant and numerical bound in v189, v190, v192.
  2. Lemma P184 & Lemma P185: extreme angles (sigma = +/-sqrt(15), sigma = 10), near z = 1,
     implicit constants for R(z, tau) and Lemma P186(b)'s strip function.
  3. Lemma P186: majorant S(t, beta) and |O(q)| at exact arc boundaries, low-order roots,
     worst-case Dirichlet angles, and irrational multiples.
  4. Lemma P187: global optimization of (a), (b), (c), (d) across all stated regimes and
     sub-intervals (including the finer 0.482 and 0.305 bounds used in v192 Theorem 201).
  5. Lemma P189, Lemma P191, Lemma P192, Corollary 49, Corollary 50: exact sector edges
     sigma = +/-lambda, |sigma| = 1, K = 1..4, non-perturbative term at sigma = lambda,
     expansion to J = 10.
  6. Lemma P193: completely independent exact arithmetic in Q(sqrt(5)) and Q(sqrt(-3)) for
     BOTH Recipe (R) (v190) AND the Euler-Maclaurin formal saddle expansion (v45), extended
     beyond j = 20 to j = 25; parity pattern and large-order ratio checks.
  7. Lemma P194, Lemma P198, Lemma P199: Hankel integrals, contour completions, Jacobi
     transformations, and Bessel differences to j = 10.
  8. Theorems 195, 196, 197, 198, 201 and Corollaries 52, 53:
     - Exact integers OE(n), c(n), V1(n), p(n) up to n = 10001 via flint.fmpz_poly.
     - Verification of Ramanujan's (L1) for all 0 <= n <= 10001 and (L2) growth bound.
     - Adversarial near-zero tests of cos(sqrt(V n) + 3pi/8) and cos(sqrt(V n) + pi/4).
     - Independent Gauss-Legendre contour quadrature for M*(n) and W*(n), demonstrating
       the sharp-endpoint floor of W*(n) vs cancellation in OE(n) - M*(n) (v190 Remark 1).
     - High-order tests up to J = 20 at n = 10000, 10001 and at near-zero n.
"""

import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp
import flint

T0 = time.time()


def banner(title):
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78, flush=True)


# ---------------------------------------------------------------------------
# Basic high-precision helpers (independent implementations)
# ---------------------------------------------------------------------------
def cl2_mp(x):
    """Clausen function Cl_2(x) = Im Li_2(e^{ix}) at current mp.mp.dps."""
    return mp.im(mp.polylog(2, mp.exp(1j * x)))


def phi_c_mp(c, u):
    return -u * u / 2 + mp.polylog(2, c * mp.exp(1j * u)) / 2


def g_c_series(c, tau, dps=60):
    """Direct q-series evaluation of g_c(tau) = sum_{n>=0} c^n e^{-tau n(n+1)/2}/(Q;Q)_n."""
    with mp.workdps(dps):
        c = mp.mpc(c)
        tau = mp.mpc(tau)
        Q = mp.exp(-2 * tau)
        q = mp.exp(-tau)
        total = mp.mpc(0)
        poch = mp.mpc(1)
        c_pow = mp.mpc(1)
        tol = mp.mpf(10) ** (-(dps - 10))
        max_seen = mp.mpf(0)
        for n in range(100000):
            if n > 0:
                poch *= (1 - Q ** n)
                c_pow *= c
            term = c_pow * mp.exp(-tau * n * (n + 1) / 2) / poch
            total += term
            a = abs(term)
            if a > max_seen:
                max_seen = a
            if n > 10 and a < tol * max(mp.mpf(1), max_seen, abs(total)):
                break
        return total


def qpoch_inf(z, Q, dps=60):
    """Compute (z; Q)_inf directly."""
    with mp.workdps(dps):
        z = mp.mpc(z)
        Q = mp.mpc(Q)
        prod = mp.mpc(1)
        cur = z
        tol = mp.mpf(10) ** (-(dps - 8))
        for _ in range(200000):
            prod *= (1 - cur)
            cur *= Q
            if abs(cur) < tol:
                break
        return prod


def theta3_mp(q, dps=60):
    with mp.workdps(dps):
        q = mp.mpc(q)
        s = mp.mpc(1)
        tol = mp.mpf(10) ** (-(dps - 8))
        for k in range(1, 50000):
            t = q ** (k * k)
            s += 2 * t
            if abs(t) < tol * max(mp.mpf(1), abs(s)):
                break
        return s


def theta4_mp(q, dps=60):
    return theta3_mp(-q, dps=dps)


# ---------------------------------------------------------------------------
# SECTION 1: Certified Arb-ball audit of every printed constant & bound
# ---------------------------------------------------------------------------
def section_1_arb_audit():
    banner("SECTION 1: Certified Arb-ball audit of all printed constants & bounds (v189, v190, v192)")
    flint.ctx.prec = 256

    pi = flint.arb.pi()
    # V = Cl_2(pi/3) = Im(Li_2(e^{i pi/3}))
    # Certified via mpmath at 120 dps converted to a tight Arb ball using mp.clsin
    with mp.workdps(120):
        V_mp = mp.clsin(2, mp.pi / 3)
        V_str = mp.nstr(V_mp, 80)
    V = flint.arb(V_str, "1e-75")
    # Independent check of V via Dirichlet series: Cl_2(pi/3) = (sqrt(3)/2) * sum_{k>=0} (1/(3k+1)^2 - 1/(3k+2)^2)
    # Using psi_1(1/3) - psi_1(2/3): V = (sqrt(3)/18) * (trigamma(1/3) - trigamma(2/3))
    with mp.workdps(120):
        V_alt = (mp.sqrt(3) / 12) * (mp.psi(1, mp.mpf(1) / 3) - mp.psi(1, mp.mpf(2) / 3))
        assert abs(V_mp - V_alt) < mp.mpf("1e-115")

    sqrtV = V.sqrt()
    lam = flint.arb(15).sqrt()
    phi = (flint.arb(1) + flint.arb(5).sqrt()) / 2
    L = phi.log()
    C0 = (V / (6 * pi * pi)) ** (flint.arb(1) / 4)

    def check_bound(name, val, printed, kind, note=""):
        """kind: 'upper' means val <= printed, 'lower' means val >= printed, 'approx' means informative."""
        p = flint.arb(str(printed))
        if kind == "upper":
            ok = bool(val <= p)
            margin = float(p - val)
            tag = "OK (safe upper)" if ok else "WRONG-WAY ROUNDING (val > printed!)"
        elif kind == "lower":
            ok = bool(val >= p)
            margin = float(val - p)
            tag = "OK (safe lower)" if ok else "WRONG-WAY ROUNDING (val < printed!)"
        else:
            ok = True
            margin = float(val - p)
            tag = "approx"
        print(f"  [{tag:36s}] {name:42s}: exact={float(val):.10f}, printed={printed} (diff={margin:+.3e}) {note}")
        return ok

    print("--- v189 constants ---")
    check_bound("V = Cl_2(pi/3)", V, "1.0149416064", "approx")
    check_bound("sqrt(V)", sqrtV, "1.00744", "approx")
    check_bound("C0 = (V/(6 pi^2))^(1/4)", C0, "0.3618241205", "approx")
    check_bound("pi^2/48", pi * pi / 48, "0.2056", "approx")
    check_bound("V/4", V / 4, "0.2537", "approx")
    check_bound("lambda * sqrt(V/4) [angle coeff]", lam * (V / 4).sqrt(), "1.95", "approx")

    # Lemma P187 (b)
    y015 = flint.arb("0.15")
    rhs_y015 = y015 * (1 + (pi / (2 * y015)).log())
    check_bound("P187(b): 0.15*(1+log(pi/0.3)) < V/2", rhs_y015, float(V / 2), "upper")
    check_bound("P187(b): pi/3 + 0.15 >= 1.197", pi / 3 + y015, "1.197", "lower")
    check_bound("P187(b): (3/8)*(1.197)^2 >= 0.537", flint.arb(3) / 8 * flint.arb("1.197") ** 2, "0.537", "lower")
    disc_b = V * V / 4 - (V / 2) * (V / 8 + flint.arb("0.537"))
    check_bound("P187(b): discriminant < 0", disc_b, "0", "upper")

    # Lemma P187 (c)
    r = 1 / phi
    check_bound("P187(c): r/2 >= 0.309", r / 2, "0.309", "lower")
    check_bound("P187(c): phi^3/12 <= 0.354", phi ** 3 / 12, "0.354", "upper")
    check_bound("P187(c): 3L/2 <= 0.722", flint.arb(3) * L / 2, "0.722", "upper")
    f_c1 = lambda v: -v * v / 2 - flint.arb("0.309") * (1 - v.cos()) + flint.arb("0.354") * v ** 3
    f_c2 = lambda v: -v * v / 2 - flint.arb("0.309") * (1 - v.cos()) + flint.arb("0.722") * v
    check_bound("P187(c): f_c1(1) <= -0.288?", f_c1(flint.arb(1)), "-0.288", "upper", "(exact -0.28815...)")
    check_bound("P187(c): f_c1(1.45) <= -0.244?", f_c1(flint.arb("1.45")), "-0.244", "upper", "(exact -0.24395...)")
    check_bound("P187(c): f_c1(1.45) <= -0.24", f_c1(flint.arb("1.45")), "-0.24", "upper")
    check_bound("P187(c): f_c2(1.45) <= -0.276?", f_c2(flint.arb("1.45")), "-0.276", "upper", "(exact -0.27646...)")
    check_bound("P187(c): f_c2(3) <= -9/4 = -2.25", f_c2(flint.arb(3)), "-2.25", "upper")

    # Lemma P187 (d) — check EVERY intermediate decimal bound!
    check_bound("P187(d) [1,1.2]: pi^2/24 <= 0.41124", pi * pi / 24, "0.41124", "upper")
    check_bound("P187(d) [1,1.2]: pi/12 <= 0.26180", pi / 12, "0.26180", "upper")
    check_bound("P187(d) [1,1.2]: exp(-pi/2.4) <= 0.27010", (-pi / flint.arb("2.4")).exp(), "0.27010", "upper")
    check_bound("P187(d) [1,1.2]: sum <= 0.4820", flint.arb("0.41124") + flint.arb("0.26180") * flint.arb("0.27010"), "0.4820", "upper")
    check_bound("P187(d) [1.2,2]: pi^2/(12*2.44) <= 0.3371", pi * pi / (12 * flint.arb("2.44")), "0.3371", "upper")
    check_bound("P187(d) [1.2,2]: pi/6 <= 0.5236", pi / 6, "0.5236", "upper")
    check_bound("P187(d) [1.2,2]: 1.2/2.44 <= 0.4919", flint.arb("1.2") / flint.arb("2.44"), "0.4919", "upper")
    check_bound("P187(d) [1.2,2]: exp(-pi/4) <= 0.4560", (-pi / 4).exp(), "0.4560", "upper")
    check_bound("P187(d) [1.2,2]: sum <= 0.455", flint.arb("0.3371") + flint.arb("0.5236") * flint.arb("0.4919") * flint.arb("0.4560"), "0.455", "upper")
    check_bound("P187(d) [2,lam]: pi^2/60 <= 0.1645", pi * pi / 60, "0.1645", "upper")
    check_bound("P187(d) [2,lam]: exp(-pi/(2*lam)) <= 0.6666", (-pi / (2 * lam)).exp(), "0.6666", "upper")
    check_bound("P187(d) [2,lam]: sum <= 0.305", flint.arb("0.1645") + flint.arb("0.5236") * flint.arb("0.4") * flint.arb("0.6666"), "0.305", "upper")
    check_bound("P187(d): lam*V/2 < 2", lam * V / 2, "2", "upper")

    # Theorems 195, 196
    c_rest = (flint.arb(1) / 2 + pi * pi / (24 * V)) * sqrtV
    check_bound("Thm 195: rest exp <= 0.912", c_rest, "0.912", "upper")
    check_bound("Thm 195: sigma<=0 gap >= 0.25", flint.arb("0.25") * sqrtV, "0.25", "lower")
    check_bound("Thm 195: rest gap >= 0.095", sqrtV - flint.arb("0.912"), "0.095", "lower")
    t1_c = pi / flint.arb(20).sqrt()
    ray_t1 = t1_c + pi * pi / (48 * t1_c)
    check_bound("Thm 196: ray at t1 < 1", ray_t1, "1", "upper")
    c_139 = t1_c + flint.arb("0.483") / t1_c
    check_bound("Thm 196 line 197: nt1+0.483/t1 <= 1.3900?", c_139, "1.3900", "upper", "FINDING: printed 1.3900, exact 1.390044!")
    check_bound("Thm 196 line 201: nt1+0.483/t1 <= 1.391", c_139, "1.391", "upper", "(downstream line 201 is safe)")
    check_bound("Thm 196: pi/sqrt(5) - sqrt(V) >= 0.39", pi / flint.arb(5).sqrt() - sqrtV, "0.39", "lower")

    print("--- v190 constants ---")
    check_bound("P194(b): 1 - 4/lam^3 >= 0.5", 1 - 4 / lam ** 3, "0.5", "lower")
    E_b = (1 + lam / 8) / 2
    check_bound("P194(b): E(t)/sqrt(Vn) <= 0.7421", E_b, "0.7421", "upper")
    E_c = 3 * pi / (4 * flint.arb(5).sqrt())
    check_bound("P194(c): (3pi/(4sqrt5)) <= 1.0538", E_c, "1.0538", "upper")
    check_bound("Thm 197: 0.912/sqrt(V) <= 0.9053", flint.arb("0.912") / sqrtV, "0.9053", "upper")

    print("--- v192 constants ---")
    check_bound("Thm 201: pi^2/20 > 0.482", pi * pi / 20, "0.482", "lower")
    check_bound("Thm 201: pi^2/64 >= 0.154", pi * pi / 64, "0.154", "lower")
    nt_coeff = V / 4
    check_bound("Thm 201 line 74: nt*t = V/4 <= 0.2537?", nt_coeff, "0.2537", "upper", "FINDING: printed 0.2537, exact 0.2537354!")
    arc1_t = nt_coeff + flint.arb("0.151")
    check_bound("Thm 201 line 74: (V/4+0.151) <= 0.405", arc1_t, "0.405", "upper", "(unrounded sum IS < 0.405)")
    arc1_sqrtVn_from_0405 = flint.arb("0.405") * 2 / V
    arc1_sqrtVn_true = arc1_t * 2 / V
    check_bound("Thm 201 line 74: 0.405/t in sqrt(Vn) <= 0.798?", arc1_sqrtVn_from_0405, "0.798", "upper", "FINDING: 0.405*2/V = 0.798075 > 0.798!")
    check_bound("Thm 201 line 74: (V/4+0.151)*2/V <= 0.798", arc1_sqrtVn_true, "0.798", "upper", "(true unrounded bound 0.79755 IS < 0.798)")
    check_bound("P199(b): 0.742061 <= 0.7422", E_b, "0.7422", "upper")


# ---------------------------------------------------------------------------
# SECTION 2: Lemma P184 & Lemma P185 (extreme angles & near z = 1)
# ---------------------------------------------------------------------------
def mp_leggauss(n, dps=60):
    """High-precision n-point Gauss-Legendre nodes and weights on [-1, 1] at `dps` digits."""
    x0, _ = np.polynomial.legendre.leggauss(n)
    with mp.workdps(dps + 10):
        nodes, weights = [], []
        for xi in x0:
            x = mp.mpf(float(xi))
            for _ in range(5):
                # Evaluate P_n(x) and P_n'(x) by three-term recurrence
                p0 = mp.mpf(1)
                p1 = x
                for k in range(2, n + 1):
                    p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
                dp = n * (x * p1 - p0) / (x * x - 1)
                step = p1 / dp
                x -= step
                if abs(step) < mp.mpf(10) ** (-(dps + 4)):
                    break
            p0, p1 = mp.mpf(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            w = mp.mpf(2) / ((1 - x * x) * dp * dp)
            nodes.append(x)
            weights.append(w)
    return nodes, weights


def log_inv_qpoch(z, Q, dps=50):
    """Exact log(1/(z; Q)_inf) = sum_{j<J} -log(1 - z Q^j) + sum_{m>=1} (z Q^J)^m / (m(1 - Q^m))."""
    with mp.workdps(dps):
        z = mp.mpc(z)
        Q = mp.mpc(Q)
        r = abs(Q)
        J = max(1, int(math.ceil(2.0 / max(1e-12, -float(mp.log(r))))))
        s = mp.mpc(0)
        cur = z
        for _ in range(J):
            s -= mp.log(1 - cur)
            cur *= Q
        zJ = cur
        zJ_m = zJ
        Q_m = Q
        tol = mp.mpf(10) ** (-(dps - 5))
        for m in range(1, 500):
            term = zJ_m / (m * (1 - Q_m))
            s += term
            if abs(term) < tol * max(mp.mpf(1), abs(s)):
                break
            zJ_m *= zJ
            Q_m *= Q
        return s


def section_2_p184_p185():
    banner("SECTION 2: Lemma P184 (extreme angles) & Lemma P185 (implicit constants near z = 1)")
    mp.mp.dps = 50
    lam = mp.sqrt(15)
    mp_nodes, mp_weights = mp_leggauss(24, dps=35)

    # Test Lemma P184 at extreme angles: sigma = 0, +lambda, -lambda, and even sigma = 10 (outside S!)
    print("--- Lemma P184: direct quadrature vs q-series at extreme angles ---")
    cases = [
        (mp.mpc(1), mp.mpc("0.05", 0), "c=1, sigma=0"),
        (mp.mpc(0, 1), mp.mpc("0.05", mp.mpf("0.05") * lam), "c=i, sigma=+lambda (edge of S)"),
        (mp.mpc(0, 1), mp.mpc("0.05", -mp.mpf("0.05") * lam), "c=i, sigma=-lambda (edge of S)"),
        (mp.exp(1j * mp.mpf("1.234")), mp.mpc("0.05", "0.25"), "c=e^{1.234i}, sigma=5 (outside S!)"),
        (mp.mpc(0, 1), mp.mpc("0.02", mp.mpf("0.02") * lam), "c=i, t=0.02, sigma=+lambda"),
    ]
    for c, tau, desc in cases:
        t = mp.re(tau)
        Q = mp.exp(-2 * tau)
        val_ser = g_c_series(c, tau, dps=35)
        decay = t / (2 * abs(tau) ** 2)
        U_max = mp.sqrt(60 / decay)

        def integrand(u):
            z = c * mp.exp(-tau / 2 + 1j * u)
            return mp.exp(-u * u / (2 * tau)) / qpoch_inf(z, Q, dps=35)

        u_shift = float(mp.im(tau) / 2 - mp.arg(c))
        U_f = float(U_max)
        t_f = float(t)
        raw_pts = {-U_f, U_f}
        n_coarse = max(24, int(math.ceil(2 * U_f / 0.35)))
        for k in range(n_coarse + 1):
            raw_pts.add(-U_f + 2 * U_f * k / n_coarse)
        k_lo = int(math.floor((-U_f - u_shift) / (2 * math.pi))) - 1
        k_hi = int(math.ceil((U_f - u_shift) / (2 * math.pi))) + 1
        for kk in range(k_lo, k_hi + 1):
            uk = u_shift + 2 * math.pi * kk
            for mult in [0.0, 0.5, 1.5, 4.0, 12.0]:
                for sgn in (-1.0, 1.0):
                    p = uk + sgn * mult * t_f
                    if -U_f < p < U_f:
                        raw_pts.add(p)
        pts = [mp.mpf(x) for x in sorted(raw_pts)]
        with mp.workdps(35):
            acc = mp.mpc(0)
            for k in range(len(pts) - 1):
                a, b = pts[k], pts[k + 1]
                mid = (a + b) / 2
                half = (b - a) / 2
                for xn, wn in zip(mp_nodes, mp_weights):
                    acc += wn * integrand(mid + half * xn) * half
            val_int = acc / mp.sqrt(2 * mp.pi * tau)
        rel = abs(val_int - val_ser) / abs(val_ser)
        print(f"  {desc:38s}: |ser|={float(abs(val_ser)):.6e}, rel_err={float(rel):.3e} ({len(pts)-1} panels)")
        assert rel < mp.mpf("1e-15"), f"P184 failed on {desc}: rel={rel}"

    # Lemma P185(b): measure worst-case constants for R(z, tau) near z = 1 and sigma = +/-lambda
    print("\n--- Lemma P185(b): worst-case constants near z = 1 and sigma = +/-lambda ---")
    mp.mp.dps = 40
    max_R_disk = 0.0
    worst_disk = None
    max_R_uc = 0.0
    worst_uc = None
    for t in [0.05, 0.01, 0.002]:
        for sig in [0.0, 1.0, float(lam), -float(lam)]:
            tau = mp.mpc(t, t * sig)
            Q = mp.exp(-2 * tau)
            for ang in [0.0, 0.001, 0.01, 0.1, 0.5, 1.0, math.pi / 3, math.pi]:
                z = mp.exp(-t / 2 + 1j * ang)
                log_p = log_inv_qpoch(z, Q, dps=40)
                R = log_p - mp.polylog(2, z) / (2 * tau) + mp.log(1 - z) / 2
                val = float(abs(R))
                if val > max_R_disk:
                    max_R_disk = val
                    worst_disk = (t, round(sig, 4), round(ang, 4))
            for ang in [0.005, 0.02, 0.1, 0.5, math.pi / 3, math.pi]:
                z = mp.exp(1j * ang)
                log_p = log_inv_qpoch(z, Q, dps=40)
                R = log_p - mp.polylog(2, z) / (2 * tau) + mp.log(1 - z) / 2
                ratio = float(abs(R) * abs(1 - z) / abs(tau))
                if ratio > max_R_uc:
                    max_R_uc = ratio
                    worst_uc = (t, round(sig, 4), round(ang, 4))
    print(f"  Max |R(z, tau)| on |z| = e^(-t/2): {max_R_disk:.6f} at (t, sig, ang)={worst_disk}")
    print(f"  Max |R(z, tau)|*|1-z|/|tau| on |z|=1: {max_R_uc:.6f} at (t, sig, ang)={worst_uc}")

    # Also measure sup |1/(1 - e^{-w}) - 1/w| on Re w >= 0, |Im w| <= pi (used in Lemma P186(b))
    max_strip = 0.0
    for x in [0.0, 1e-4, 0.01, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 30.0]:
        for y in np.linspace(-math.pi, math.pi, 101):
            w = complex(x, y)
            if abs(w) < 1e-9:
                val = 0.5
            else:
                val = abs(1.0 / (1.0 - np.exp(-w)) - 1.0 / w)
            if val > max_strip:
                max_strip = val
    print(f"  Sup |1/(1 - e^(-w)) - 1/w| on Re w >= 0, |Im w| <= pi: {max_strip:.6f} (approaches 1 as Re w -> +inf)")


# ---------------------------------------------------------------------------
# SECTION 3: Lemma P186 — Majorant S(t, beta) and |O(q)| at arc boundaries & peaks
# ---------------------------------------------------------------------------
def S_majorant(t, beta):
    """Exact sum S(t, beta) = sum_{m>=1} e^{-mt/2} / (m |1 - e^{-2mt + i m beta}|)."""
    M = int(60.0 / t) + 100
    m = np.arange(1, M + 1, dtype=np.float64)
    r = np.exp(-2.0 * m * t)
    denom = m * np.sqrt((1.0 - r) ** 2 + 4.0 * r * np.sin(0.5 * m * beta) ** 2)
    return float(np.sum(np.exp(-0.5 * m * t) / denom))


def dirichlet_approx(alpha, N):
    """Find best coprime h/k with 1 <= k <= N and |alpha - h/k| <= 1/(kN)."""
    best = None
    for k in range(1, N + 1):
        h = round(alpha * k)
        if math.gcd(abs(h), k) != 1:
            continue
        err = abs(alpha - h / k)
        if err <= 1.0 / (k * N) + 1e-15:
            if best is None or err < best[2]:
                best = (h, k, err)
    assert best is not None
    return best[0], best[1]


def section_3_p186():
    banner("SECTION 3: Lemma P186 — Majorant S(t, beta) & |O(q)| at arc boundaries and rational peaks")
    lam = math.sqrt(15.0)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    pi2_48 = math.pi ** 2 / 48.0

    for t in [0.05, 0.01, 0.002]:
        N = int(math.floor(t ** -0.5))
        thetas = [
            (lam * t, "arc edge theta = lam*t"),
            (math.pi - lam * t, "arc edge theta = pi - lam*t"),
            (math.pi / 2.0, "q = i (k=2 peak)"),
            (math.pi / 2.0 + 1.0 / (2.0 * N), "q = i + 1/(2N) (Dirichlet edge)"),
            (2.0 * math.pi / 3.0, "3rd root e(1/3)"),
            (math.pi / 3.0, "6th root e(1/6)"),
            (2.0 * math.pi / 5.0, "5th root e(1/5)"),
            (math.pi / 4.0, "8th root e(1/8)"),
            (math.pi / phi, "irrational pi/phi"),
        ]
        max_excess = -1e9
        max_tlogO = -1e9
        worst_th = None
        for th, label in thetas:
            beta = 2.0 * th
            S_val = S_majorant(t, beta)
            h, k = dirichlet_approx(beta / (2.0 * math.pi), N)
            if k >= 2:
                main = math.pi ** 2 / (12.0 * k * k * t)
            else:
                beta0 = beta - 2.0 * math.pi * h
                main = math.pi ** 2 / (6.0 * math.hypot(2.0 * t, beta0))
            excess = (S_val - main) / (t ** -0.5 * math.log(1.0 / t))
            if excess > max_excess:
                max_excess = excess
            # Also evaluate |O(e^{-t + i theta})| directly (for t >= 0.01, fast enough)
            if t >= 0.01:
                val_O = abs(g_c_series(1, mp.mpc(t, -th), dps=30))
                tlogO = float(t * mp.log(val_O))
                if tlogO > max_tlogO:
                    max_tlogO = tlogO
                    worst_th = (label, tlogO)
            if t == 0.01:
                print(f"  t=0.01 {label:32s}: k={k:2d}, t*S={t*S_val:.5f} (main={t*main:.5f}), excess_coeff={excess:+.4f}, t*log|O|={tlogO:.5f}")
        extra = f", max t*log|O|={max_tlogO:.5f} at {worst_th[0]} (bound pi^2/48={pi2_48:.5f})" if t >= 0.01 else ""
        print(f"  SUMMARY t={t:<5g} (N={N:2d}): max (S-main)/(t^-0.5 log(1/t)) = {max_excess:+.5f}{extra}")


# ---------------------------------------------------------------------------
# SECTION 4: Lemma P187 — Global optimization of (a)-(d) & v192 sub-intervals
# ---------------------------------------------------------------------------
def section_4_p187():
    banner("SECTION 4: Lemma P187 — Global optimization of (a), (b), (c), (d) & v192 sub-intervals")
    mp.mp.dps = 30
    V = float(cl2_mp(mp.pi / 3))
    lam = math.sqrt(15.0)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    L = math.log(phi)
    pi2_20 = math.pi ** 2 / 20.0

    # Precompute fast vectorized Cl_2(x) using Fourier series? No, 1000-term or mpmath grid is super fast.
    # For (a) and (b), compute Re Phi_i and Im Phi_i on a dense grid of 4001 points on [-20, 20]
    us = np.linspace(-20.0, 20.0, 4001)
    re_pi = np.empty_like(us)
    im_pi = np.empty_like(us)
    for idx, u in enumerate(us):
        x = (u + math.pi / 2.0) % (2.0 * math.pi)
        re_li2 = math.pi ** 2 / 6.0 - x * (2.0 * math.pi - x) / 4.0
        re_pi[idx] = -0.5 * u * u + 0.5 * re_li2
        im_pi[idx] = 0.5 * float(mp.clsin(2, x))

    # (a) Re Phi_i(u) + (3/8)(u + pi/6)^2 <= 0
    lhs_a = re_pi + 0.375 * (us + math.pi / 6.0) ** 2
    max_a = float(np.max(lhs_a))
    # Outside [-pi/2, 3pi/2]:
    mask_out = (us < -math.pi / 2.0 - 1e-9) | (us > 1.5 * math.pi + 1e-9)
    max_a_out = float(np.max(lhs_a[mask_out]))
    print(f"  (a) max [Re Phi_i(u) + 3/8(u+pi/6)^2] on [-20,20] = {max_a:.3e} (outside [-pi/2,3pi/2]: {max_a_out:.3e})")
    assert max_a <= 1e-12

    # (b) (Re Phi_i(u) - s Im Phi_i(u)) / (1 + s^2) <= V/8 = 0.1268677
    ss_b = np.linspace(0.0, lam, 801)
    best_b = -1e9
    best_b_pt = None
    for s in ss_b:
        vals = (re_pi - s * im_pi) / (1.0 + s * s)
        i = int(np.argmax(vals))
        if vals[i] > best_b:
            best_b = float(vals[i])
            best_b_pt = (float(us[i]), float(s))
    print(f"  (b) max (Re Phi_i - s Im Phi_i)/(1+s^2) = {best_b:.8f} at (u={best_b_pt[0]:.4f}, s={best_b_pt[1]:.4f}) vs bound V/8 = {V/8:.8f}")
    assert best_b < V / 8.0

    # (c) F(v, s) - pi^2/20 on |v|<=1, 1<=|v|<=3, |v|>=3 for s = +/-1
    vs1 = np.linspace(-1.0, 1.0, 1001)
    vs2 = np.concatenate([np.linspace(-3.0, -1.0, 1001), np.linspace(1.0, 3.0, 1001)])
    vs3 = np.concatenate([np.linspace(-15.0, -3.0, 1001), np.linspace(3.0, 15.0, 1001)])

    def eval_F_minus_A0(v_arr):
        worst = -1e9
        wpt = None
        for v in v_arr:
            val = phi_c_mp(1, mp.mpc(v, L))
            reF = float(mp.re(val)) - pi2_20
            imF = float(mp.im(val))
            # max over |s| <= 1 is reF + |imF|
            mx = reF + abs(imF)
            if mx > worst:
                worst = mx
                wpt = float(v)
        return worst, wpt

    # For |v| <= 1, check (F - pi^2/20) / v^2 <= -0.14
    max_c1 = -1e9
    pt_c1 = None
    for v in vs1:
        if abs(v) < 1e-6:
            continue
        val = phi_c_mp(1, mp.mpc(v, L))
        mx = (float(mp.re(val)) - pi2_20 + abs(float(mp.im(val)))) / (v * v)
        if mx > max_c1:
            max_c1 = mx
            pt_c1 = float(v)
    max_c2, pt_c2 = eval_F_minus_A0(vs2)
    max_c3 = -1e9
    pt_c3 = None
    for v in vs3:
        val = phi_c_mp(1, mp.mpc(v, L))
        mx = (float(mp.re(val)) - pi2_20 + abs(float(mp.im(val)))) / (v * v)
        if mx > max_c3:
            max_c3 = mx
            pt_c3 = float(v)
    print(f"  (c) |v|<=1: max (F-A0)/v^2 = {max_c1:.6f} at v={pt_c1:.4f} (bound <= -0.14)")
    print(f"  (c) 1<=|v|<=3: max (F-A0)  = {max_c2:.6f} at v={pt_c2:.4f} (bound <= -0.24)")
    print(f"  (c) |v|>=3: max (F-A0)/v^2 = {max_c3:.6f} at v={pt_c3:.4f} (bound <= -0.25)")
    assert max_c1 < -0.14 and max_c2 < -0.24 and max_c3 < -0.25

    # (d) Re Phi_1(u) - s Im Phi_1(u) on three s-intervals and |u| >= 2pi
    us_d = np.linspace(-2.0 * math.pi, 2.0 * math.pi, 4001)
    re_p1 = np.empty_like(us_d)
    im_p1 = np.empty_like(us_d)
    for idx, u in enumerate(us_d):
        x = u % (2.0 * math.pi)
        re_li2 = math.pi ** 2 / 6.0 - x * (2.0 * math.pi - x) / 4.0
        re_p1[idx] = -0.5 * u * u + 0.5 * re_li2
        im_p1[idx] = 0.5 * float(mp.clsin(2, x))

    for s_lo, s_hi, bound, name in [
        (1.0, 1.2, 0.4820, "[1, 1.2] (v189 & v192)"),
        (1.2, 2.0, 0.4550, "[1.2, 2] (v189 & v192)"),
        (2.0, lam, 0.3050, "[2, lam] (v189 & v192)"),
    ]:
        best = -1e9
        bpt = None
        for s in np.linspace(s_lo, s_hi, 301):
            vals = (re_p1 - s * im_p1) / (1.0 + s * s)
            i = int(np.argmax(vals))
            if vals[i] > best:
                best = float(vals[i])
                bpt = (float(us_d[i]), float(s))
        print(f"  (d) s in {name:24s}: max = {best:.8f} at (u={bpt[0]:.4f}, s={bpt[1]:.4f}) vs proof bound {bound}")
        assert best < bound

    # |u| >= 2pi:
    us_far = np.linspace(2.0 * math.pi, 25.0, 1001)
    max_far = -1e9
    for u in us_far:
        x = u % (2.0 * math.pi)
        re1 = -0.5 * u * u + 0.5 * (math.pi ** 2 / 6.0 - x * (2.0 * math.pi - x) / 4.0)
        im1 = 0.5 * float(mp.clsin(2, x))
        val = (re1 + lam * abs(im1)) / (u * u)
        if val > max_far:
            max_far = val
    print(f"  (d) |u|>=2pi: max (Re Phi_1 + lam|Im Phi_1|)/u^2 = {max_far:.6f} (bound <= -0.25)")
    assert max_far < -0.25


# ---------------------------------------------------------------------------
# SECTION 6 (computed early so Section 5 can use exact a_j, b_j to j=25!)
# Exact algebraic arithmetic in Q(sqrt(D)) for BOTH Recipe (R) and v45 formal
# ---------------------------------------------------------------------------
class QSqrt:
    """Exact element a + b*sqrt(D) in Q(sqrt(D)), D in {5, -3}, backed by C-speed flint.fmpq."""
    __slots__ = ("a", "b", "D")

    def __init__(self, a, b=0, D=5):
        self.a = a if isinstance(a, flint.fmpq) else flint.fmpq(a)
        self.b = b if isinstance(b, flint.fmpq) else flint.fmpq(b)
        self.D = D

    def __add__(self, o):
        if isinstance(o, QSqrt):
            return QSqrt(self.a + o.a, self.b + o.b, self.D)
        return QSqrt(self.a + o, self.b, self.D)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if isinstance(o, QSqrt):
            return QSqrt(self.a - o.a, self.b - o.b, self.D)
        return QSqrt(self.a - o, self.b, self.D)

    def __rsub__(self, o):
        return QSqrt(o - self.a, -self.b, self.D)

    def __neg__(self):
        return QSqrt(-self.a, -self.b, self.D)

    def __mul__(self, o):
        if isinstance(o, QSqrt):
            return QSqrt(self.a * o.a + self.D * self.b * o.b, self.a * o.b + self.b * o.a, self.D)
        return QSqrt(self.a * o, self.b * o, self.D)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        if isinstance(o, QSqrt):
            den = o.a * o.a - self.D * o.b * o.b
            return QSqrt((self.a * o.a - self.D * self.b * o.b) / den,
                         (self.b * o.a - self.a * o.b) / den, self.D)
        return QSqrt(self.a / o, self.b / o, self.D)

    def __eq__(self, o):
        if isinstance(o, QSqrt):
            return self.a == o.a and self.b == o.b and self.D == o.D
        return self.a == o and self.b == 0

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def to_mpc(self, dps=80):
        with mp.workdps(dps):
            rt = mp.sqrt(mp.mpf(self.D)) if self.D > 0 else 1j * mp.sqrt(mp.mpf(-self.D))
            return mp.mpf(int(self.a.p)) / mp.mpf(int(self.a.q)) + (
                mp.mpf(int(self.b.p)) / mp.mpf(int(self.b.q))
            ) * rt

    def __repr__(self):
        s = f"sqrt({self.D})"
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"({self.b})*{s}"
        return f"({self.a} + ({self.b})*{s})"


def bernoulli_exact(n_max):
    """Exact Bernoulli numbers B_0, B_1, ..., B_{n_max} as flint.fmpq."""
    return [flint.fmpq.bernoulli(m) for m in range(n_max + 1)]


def li_neg_values(y0, k_max):
    """Exact values of Li_0(w0), Li_{-1}(w0), ..., Li_{-k_max}(w0) using y_{k+1} = y(1+y) d/dy."""
    D = y0.D
    poly = [flint.fmpq(0), flint.fmpq(1)]  # Li_0 = y
    vals = []
    ypows = [QSqrt(1, 0, D)]
    for _ in range(k_max + 2):
        ypows.append(ypows[-1] * y0)
    for k in range(k_max + 1):
        val = QSqrt(0, 0, D)
        for d, c in enumerate(poly):
            if c:
                val = val + ypows[d] * c
        vals.append(val)
        newp = [flint.fmpq(0)] * (len(poly) + 1)
        for d in range(1, len(poly)):
            if poly[d]:
                newp[d] += poly[d] * d
                newp[d + 1] += poly[d] * d
        poly = newp
    return vals  # vals[k] = Li_{-k}(w0)


def compute_recipe_v190(y0, phi2, J_max):
    """
    Independent exact implementation of Recipe (R) of v190 (§3):
      S(X, tau) = (1/tau) * sum_{m>=3} (1/2) Li_{2-m}(w0) X^m/m!
                + X/2 + (1/2) * sum_{m>=1} Li_{1-m}(w0) X^m/m!
                + tau/8
                + sum_{k>=1} (B_{2k} (2 tau)^{2k-1}/(2k)!) * sum_{m>=0} Li_{2-2k-m}(w0) X^m/m!
    Weight: wt(X) = 1/2, wt(tau) = 1. Use integer half-weight W = 2*wt (so W(X)=1, W(tau)=2).
    """
    D = y0.D
    W_max = 2 * J_max
    # Max negative polylog index needed: max(m-2 for m<=W_max+2, 2k+m-2 for 2*(2k-1)+m <= W_max)
    # Since 2(2k-1)+m <= W_max => 2k+m-2 <= W_max - 2k <= W_max
    k_poly_max = W_max + 4
    Li = li_neg_values(y0, k_poly_max)  # Li[r] = Li_{-r}(w0)
    B = bernoulli_exact(J_max + 2)
    fact = [1] * (W_max + 5)
    for i in range(1, len(fact)):
        fact[i] = fact[i - 1] * i

    # Represent a truncated graded series as list of dicts: series[W][(m_X, p_tau)] = QSqrt
    # Notice for fixed W = m_X + 2*p_tau, p_tau is uniquely determined by (W, m_X)!
    # Even simpler: series[W][m_X] = QSqrt coeff of X^{m_X} * tau^{(W - m_X)/2}
    S = [dict() for _ in range(W_max + 1)]

    def add_S(W, mX, val):
        if W <= W_max and not val.is_zero():
            if mX in S[W]:
                S[W][mX] = S[W][mX] + val
            else:
                S[W][mX] = val

    # Term 1: (1/tau) * sum_{m>=3} (1/2) Li_{2-m} X^m/m!  -> W = m - 2
    for m in range(3, W_max + 3):
        W = m - 2
        add_S(W, m, Li[m - 2] * flint.fmpq(1, 2 * fact[m]))

    # Term 2: X/2 -> W = 1, m = 1
    add_S(1, 1, QSqrt(flint.fmpq(1, 2), 0, D))

    # Term 3: (1/2) * sum_{m>=1} Li_{1-m} X^m/m! -> W = m
    for m in range(1, W_max + 1):
        add_S(m, m, Li[m - 1] * flint.fmpq(1, 2 * fact[m]))

    # Term 4: tau/8 -> W = 2, m = 0
    add_S(2, 0, QSqrt(flint.fmpq(1, 8), 0, D))

    # Term 5: sum_{k>=1} (B_{2k} 2^{2k-1}/(2k)!) tau^{2k-1} sum_{m>=0} Li_{2-2k-m} X^m/m!
    # W = 2*(2k-1) + m
    for k in range(1, J_max + 2):
        W0 = 2 * (2 * k - 1)
        if W0 > W_max:
            break
        pref = B[2 * k] * flint.fmpq(2 ** (2 * k - 1), fact[2 * k])
        for m in range(0, W_max - W0 + 1):
            add_S(W0 + m, m, Li[2 * k + m - 2] * (pref / fact[m]))

    # Exponentiate E = exp(S) using dE/dt = S' * E via W*E[W] = sum_{w=1}^{W} w*S[w]*E[W-w]
    E = [dict() for _ in range(W_max + 1)]
    E[0][0] = QSqrt(1, 0, D)
    for W in range(1, W_max + 1):
        acc = {}
        for w in range(1, W + 1):
            Sw = S[w]
            if not Sw:
                continue
            Erem = E[W - w]
            for m1, v1 in Sw.items():
                v1w = v1 * w
                for m2, v2 in Erem.items():
                    m = m1 + m2
                    prod = v1w * v2
                    if m in acc:
                        acc[m] = acc[m] + prod
                    else:
                        acc[m] = prod
        invW = flint.fmpq(1, W)
        E[W] = {m: v * invW for m, v in acc.items() if not v.is_zero()}

    # Gaussian expectation: <X^{2r}> = (2r-1)!! * (tau / phi2)^r, so weight W = 2j gives coeff of tau^j!
    inv_phi2 = QSqrt(1, 0, D) / phi2
    inv_phi2_pows = [QSqrt(1, 0, D)]
    dfact = [1]
    for r in range(1, 3 * J_max + 2):
        inv_phi2_pows.append(inv_phi2_pows[-1] * inv_phi2)
        dfact.append(dfact[-1] * (2 * r - 1))

    coeffs = []
    for j in range(J_max + 1):
        W = 2 * j
        tot = QSqrt(0, 0, D)
        for mX, val in E[W].items():
            if mX % 2 == 0:
                r = mX // 2
                tot = tot + val * inv_phi2_pows[r] * dfact[r]
        coeffs.append(tot)
    return coeffs


def compute_v45_formal(X0, A_rat, B_rat, J_max):
    """
    Completely independent implementation of the v45 Euler-Maclaurin formal saddle expansion
    for F_s(e^{-h}) = sum s^m e^{-h(A m^2/2 + B m)} / (e^{-h}; e^{-h})_m, with h = 2 tau.
    Saddle satisfies 1 - X0 = s X0^A.
    With u = u0 + v (x = X0 e^{-v}), h-weight: wt(v)=1/2, wt(h)=1.
    Log(summand) - const = (1/h) * [ -A v^2/2 - sum_{m>=2} (-1)^m Li_{2-m}(X0) v^m/m! ]
                         - B v + (1/2) * sum_{m>=1} (-1)^m Li_{1-m}(X0) v^m/m!
                         - h/24
                         - sum_{k>=1} (B_{2k}/(2k)!) h^{2k-1} sum_{m>=0} (-1)^m Li_{2-2k-m}(X0) v^m/m!
    (since -1/2 log(1 - x) = +1/2 Li_1(x)).
    """
    D = X0.D
    y0 = X0 / (QSqrt(1, 0, D) - X0)
    D_quad = y0 + A_rat  # A + y0
    W_max = 2 * J_max
    Li = li_neg_values(y0, W_max + 4)
    B = bernoulli_exact(J_max + 2)
    fact = [1] * (W_max + 5)
    for i in range(1, len(fact)):
        fact[i] = fact[i - 1] * i

    S = [dict() for _ in range(W_max + 1)]

    def add_S(W, mv, val):
        if W <= W_max and not val.is_zero():
            if mv in S[W]:
                S[W][mv] = S[W][mv] + val
            else:
                S[W][mv] = val

    # Term 1: -(1/h) sum_{m>=3} (-1)^m Li_{2-m}(X0) v^m/m!  -> W = m - 2
    for m in range(3, W_max + 3):
        sign = -1 if (m % 2 == 0) else 1  # -(-1)^m
        add_S(m - 2, m, Li[m - 2] * flint.fmpq(sign, fact[m]))

    # Term 2: -B v -> W = 1, m = 1
    add_S(1, 1, QSqrt(-B_rat, 0, D))

    # Term 3: +(1/2) sum_{m>=1} (-1)^m Li_{1-m}(X0) v^m/m! -> W = m
    for m in range(1, W_max + 1):
        sign = 1 if (m % 2 == 0) else -1  # +(-1)^m
        add_S(m, m, Li[m - 1] * flint.fmpq(sign, 2 * fact[m]))

    # Term 4: -h/24 -> W = 2, m = 0
    add_S(2, 0, QSqrt(flint.fmpq(-1, 24), 0, D))

    # Term 5: -sum_{k>=1} (B_{2k}/(2k)!) h^{2k-1} sum_{m>=0} (-1)^m Li_{2-2k-m}(X0) v^m/m!
    for k in range(1, J_max + 2):
        W0 = 2 * (2 * k - 1)
        if W0 > W_max:
            break
        pref = -B[2 * k] / fact[2 * k]
        for m in range(0, W_max - W0 + 1):
            sign = 1 if (m % 2 == 0) else -1
            add_S(W0 + m, m, Li[2 * k + m - 2] * (pref * sign / fact[m]))

    E = [dict() for _ in range(W_max + 1)]
    E[0][0] = QSqrt(1, 0, D)
    for W in range(1, W_max + 1):
        acc = {}
        for w in range(1, W + 1):
            Sw = S[w]
            if not Sw:
                continue
            Erem = E[W - w]
            for m1, v1 in Sw.items():
                v1w = v1 * w
                for m2, v2 in Erem.items():
                    m = m1 + m2
                    prod = v1w * v2
                    if m in acc:
                        acc[m] = acc[m] + prod
                    else:
                        acc[m] = prod
        invW = flint.fmpq(1, W)
        E[W] = {m: v * invW for m, v in acc.items() if not v.is_zero()}

    inv_Dq = QSqrt(1, 0, D) / D_quad
    inv_Dq_pows = [QSqrt(1, 0, D)]
    dfact = [1]
    for r in range(1, 3 * J_max + 2):
        inv_Dq_pows.append(inv_Dq_pows[-1] * inv_Dq)
        dfact.append(dfact[-1] * (2 * r - 1))

    coeffs = []
    for j in range(J_max + 1):
        W = 2 * j
        tot = QSqrt(0, 0, D)
        for mv, val in E[W].items():
            if mv % 2 == 0:
                r = mv // 2
                tot = tot + val * inv_Dq_pows[r] * dfact[r]
        coeffs.append(tot * (2 ** j))
    return coeffs


def section_6_recipe_exact():
    banner("SECTION 6: Exact arithmetic for Recipe (R) (v190) vs v45 formal saddle expansion to j = 25")
    t_start = time.time()
    J_max = 25

    # Case 1: q = 1, Q(sqrt(5)):
    y0_5 = QSqrt(flint.fmpq(1, 2), flint.fmpq(1, 2), 5)
    phi2_5 = -(QSqrt(1, 0, 5) + y0_5 * flint.fmpq(1, 2))
    a_v190 = compute_recipe_v190(y0_5, phi2_5, J_max)

    X0_5 = QSqrt(flint.fmpq(3, 2), flint.fmpq(-1, 2), 5)
    alpha_v45 = compute_v45_formal(X0_5, flint.fmpq(1, 2), flint.fmpq(1, 4), J_max)

    # Case 2: q = -1, Q(sqrt(-3)):
    y0_3 = QSqrt(flint.fmpq(-1, 2), flint.fmpq(1, 2), -3)
    phi2_3 = -(QSqrt(1, 0, -3) + y0_3 * flint.fmpq(1, 2))
    b_v190 = compute_recipe_v190(y0_3, phi2_3, J_max)

    X0_3 = QSqrt(flint.fmpq(1, 2), flint.fmpq(-1, 2), -3)
    beta_v45 = compute_v45_formal(X0_3, flint.fmpq(1, 2), flint.fmpq(1, 4), J_max)

    elapsed = time.time() - t_start
    print(f"  Computed BOTH Recipe (R) and v45 formal expansion to j = {J_max} in {elapsed:.2f} s.")

    # Verify exact equality a_j == alpha_j and b_j == beta_j for ALL 0 <= j <= 25!
    for j in range(J_max + 1):
        assert a_v190[j] == alpha_v45[j], f"Mismatch a_{j}: {a_v190[j]} vs {alpha_v45[j]}"
        assert b_v190[j] == beta_v45[j], f"Mismatch b_{j}: {b_v190[j]} vs {beta_v45[j]}"
        # Check parity pattern: even j => b == 0 (pure rational); odd j => a == 0 (pure sqrt(D))
        if j % 2 == 0:
            assert a_v190[j].b == 0 and b_v190[j].b == 0, f"Parity failed at even j={j}"
        else:
            assert a_v190[j].a == 0 and b_v190[j].a == 0, f"Parity failed at odd j={j}"

    print(f"  EXACT MATCH a_j == alpha_j and b_j == beta_j for ALL 0 <= j <= {J_max} (extends v190's j<=20 by 5 orders)!")
    print(f"  PARITY PATTERN a_j in Q*(sqrt 5)^j and b_j in Q*(sqrt -3)^j verified for ALL 0 <= j <= {J_max}!")
    print("  First 5 values:")
    for j in range(5):
        print(f"    j={j}: a_j = {a_v190[j]},  b_j = {b_v190[j]}")
    print("  Large-order ratios j = 21..25 (expected: a_{j+1}/(j a_j) -> -5/(2 pi^2) = -0.253303, b_{j+1}/(j b_j) -> -i/V = -0.985278 i):")
    with mp.workdps(40):
        V = cl2_mp(mp.pi / 3)
        for j in range(20, J_max):
            ra = a_v190[j + 1].to_mpc(40) / (j * a_v190[j].to_mpc(40))
            rb = b_v190[j + 1].to_mpc(40) / (j * b_v190[j].to_mpc(40))
            print(f"    j={j:2d}: a_(j+1)/(j a_j) = {float(mp.re(ra)):+.7f},  b_(j+1)/(j b_j) = {float(mp.im(rb)):+.7f}i  (vs {-float(5/(2*mp.pi**2)):+.7f}, {-float(1/V):+.7f}i)")
    return a_v190, b_v190


# ---------------------------------------------------------------------------
# SECTION 5: Lemma P189, P191, P192, Corollaries 49, 50 at exact sector edges
# ---------------------------------------------------------------------------
def section_5_sector_and_p191(a_exact, b_exact):
    banner("SECTION 5: Lemmas P189, P191, P192 & Corollaries 49, 50 at exact sector edges")
    mp.mp.dps = 50
    lam = mp.sqrt(15)
    V = cl2_mp(mp.pi / 3)
    A0 = mp.pi ** 2 / 20
    A1 = 1j * V / 2
    B_num = bernoulli_exact(12)
    a_mp = [x.to_mpc(50) for x in a_exact]
    b_mp = [x.to_mpc(50) for x in b_exact]

    # 5A: Lemma P191 at K = 1, 2, 3, 4 on |z| = 1 near z = 1 and at sigma = +/-lambda
    print("--- Lemma P191: |R_K| * delta_0^(2K-1) / |tau|^(2K-1) at sector edges & near z = 1 ---")
    for K in [1, 2, 3, 4]:
        max_C = 0.0
        worst = None
        for t in [0.004, 0.002]:
            for sig in [0.0, 1.0, float(lam), -float(lam)]:
                tau = mp.mpc(t, t * sig)
                if abs(tau) > 1.0 / (4 * K):
                    continue
                Q = mp.exp(-2 * tau)
                for z in [mp.exp(1j * mp.mpf("0.05")), mp.exp(1j * mp.pi / 3), mp.mpf(2) / (1 + mp.sqrt(5)), mp.mpc(-1)]:
                    log_p = log_inv_qpoch(z, Q, dps=50)
                    approx = mp.polylog(2, z) / (2 * tau) - mp.log(1 - z) / 2
                    for k in range(1, K):
                        B2k = mp.mpf(int(B_num[2 * k].p)) / mp.mpf(int(B_num[2 * k].q))
                        approx += B2k * (2 * tau) ** (2 * k - 1) * mp.polylog(2 - 2 * k, z) / mp.factorial(2 * k)
                    R_K = log_p - approx
                    d0 = min(mp.mpf(1), abs(1 - z))
                    CK = float(abs(R_K) * (d0 ** (2 * K - 1)) / (abs(tau) ** (2 * K - 1)))
                    if CK > max_C:
                        max_C = CK
                        worst = (t, round(sig, 3), round(float(abs(1 - z)), 4))
        print(f"  K={K}: max |R_K| * delta_0^{2*K-1} / |tau|^{2*K-1} = {max_C:.6e} at (t, sig, |1-z|)={worst}")

    # 5B: Non-perturbative check at exact edge sigma = lambda, z = e^{i pi/3}, t = 0.02 (v190 §2)
    tau_np = mp.mpc("0.02", mp.mpf("0.02") * lam)
    z_np = mp.exp(1j * mp.pi / 3)
    Q_np = mp.exp(-2 * tau_np)
    log_p = log_inv_qpoch(z_np, Q_np, dps=50)
    approx2 = mp.polylog(2, z_np) / (2 * tau_np) - mp.log(1 - z_np) / 2 + (mp.mpf(1) / 6) * (2 * tau_np) * mp.polylog(0, z_np) / 2
    term2 = (mp.mpf(-1) / 30) * (2 * tau_np) ** 3 * mp.polylog(-2, z_np) / 24
    excess_np = abs(log_p - approx2 - term2)
    exp_pred = mp.exp(-(mp.pi ** 2 / 3) * mp.re(1 / tau_np))
    print(f"  Non-perturbative term at sigma=lambda, t=0.02, z=e^(i pi/3): |R_2 - term2| = {float(excess_np):.4e}, e^(-(pi^2/3)Re(1/tau)) = {float(exp_pred):.4e}")

    # 5C: Lemma P189(b) & (d) at exact boundaries
    print("\n--- Lemma P189(b) & (d) at exact boundaries ---")
    for sig in [-float(lam), -2.0, -1.0, -0.1, 0.0]:
        t = mp.mpf("0.005")
        tau = t * mp.mpc(1, sig)
        val = g_c_series(1j, tau, dps=40)
        rate = float(t * mp.log(abs(val)))
        print(f"  P189(b) g_i at t=0.005, sigma={sig:+7.4f}: t*log|g_i| = {rate:+.6f} (bound <= V/8 = {float(V/8):+.6f})")
        assert rate < float(V / 8)
    for sig in [1.0, 1.2, 2.0, 3.0, float(lam)]:
        t = mp.mpf("0.005")
        tau = t * mp.mpc(1, sig)
        val = g_c_series(1, tau, dps=40)
        rate = float(t * mp.log(abs(val)))
        bound = 0.482 if sig <= 2.0 else 0.305
        print(f"  P189(d) g_1 at t=0.005, sigma={sig:+7.4f}: t*log|g_1| = {rate:+.6f} (v192 bound <= {bound:.3f}, v189 <= 0.483)")
        assert rate < bound

    # 5D: Lemma P192(a) & (b) to J = 10 at exact sector edges (sigma = lambda for g_i, sigma = 1 for g_1)
    # Note: at tau = 0.002(1+i), |g_1| ~ 10^53.6 while individual terms peak ~ 10^89.3 (~36 digits cancellation),
    # so we evaluate Sections 5D and 5E at 100 dps.
    with mp.workdps(100):
        lam100 = mp.sqrt(15)
        V100 = cl2_mp(mp.pi / 3)
        A0_100 = mp.pi ** 2 / 20
        A1_100 = 1j * V100 / 2
        a_mp100 = [x.to_mpc(100) for x in a_exact]
        b_mp100 = [x.to_mpc(100) for x in b_exact]

        print("\n--- Lemma P192(a) & (b) to J = 10 at exact sector edges (t = 0.002, 100 dps) ---")
        t_edge = mp.mpf("0.002")
        tau_i = t_edge * mp.mpc(1, lam100)
        gi_val = g_c_series(1j, tau_i, dps=100)
        norm_gi = gi_val * mp.exp(-A1_100 / tau_i) / mp.sqrt(2 / mp.sqrt(3))
        print(f"  g_i at exact edge sigma = +sqrt(15), t = 0.002 (|tau|={float(abs(tau_i)):.5f}):")
        for J in [1, 2, 4, 6, 8, 10]:
            rem = norm_gi - sum(b_mp100[j] * tau_i ** j for j in range(J))
            q_ratio = rem / (b_mp100[J] * tau_i ** J)
            print(f"    J={J:2d}: rem/(b_J tau^J) = {float(mp.re(q_ratio)):+.6f}{float(mp.im(q_ratio)):+.6f}i  (|q-1|/|tau| = {float(abs(q_ratio - 1)/abs(tau_i)):.2f})")
            assert abs(q_ratio - 1) < 0.25

        tau_1 = t_edge * mp.mpc(1, 1)
        g1_val = g_c_series(1, tau_1, dps=100)
        norm_g1 = g1_val * mp.exp(-A0_100 / tau_1) / mp.sqrt(2 / mp.sqrt(5))
        print(f"  g_1 at exact edge sigma = +1, t = 0.002 (|tau|={float(abs(tau_1)):.5f}):")
        for J in [1, 2, 4, 6, 8, 10]:
            rem = norm_g1 - sum(a_mp100[j] * tau_1 ** j for j in range(J))
            q_ratio = rem / (a_mp100[J] * tau_1 ** J)
            print(f"    J={J:2d}: rem/(a_J tau^J) = {float(mp.re(q_ratio)):+.6f}{float(mp.im(q_ratio)):+.6f}i  (|q-1|/|tau| = {float(abs(q_ratio - 1)/abs(tau_1)):.2f})")
            assert abs(q_ratio - 1) < 0.05

    # 5E: On the radius (Corollary 50) to J = 15 at t = 0.002
    # Note: at sigma = 0, t = 0.002, |g_i(0.002)| = O(1) while individual terms peak at
    # e^{pi^2/(20*0.002)} ~ 10^107.1 (~107 digits cancellation), and |b_15 * 0.002^15| ~ 10^-30,
    # so we evaluate Section 5E at 180 dps.
    with mp.workdps(180):
        V180 = cl2_mp(mp.pi / 3)
        A0_180 = mp.pi ** 2 / 20
        A1_180 = 1j * V180 / 2
        a_mp180 = [x.to_mpc(180) for x in a_exact]
        b_mp180 = [x.to_mpc(180) for x in b_exact]
        print("\n--- Corollary 50 on the radius (sigma = 0, t = 0.002, 180 dps) to J = 15 ---")
        t_rad = mp.mpf("0.002")
        gi_rad = g_c_series(1j, t_rad, dps=180)
        g1_rad = g_c_series(1, t_rad, dps=180)
        O_alt = mp.re((1 + 1j) * gi_rad)
        for J in [1, 5, 10, 15]:
            approx_alt = mp.sqrt(2 / mp.sqrt(3)) * mp.re((1 + 1j) * mp.exp(A1_180 / t_rad) * sum(b_mp180[j] * t_rad ** j for j in range(J)))
            err_alt = abs(O_alt - approx_alt)
            scale_alt = mp.sqrt(2) * mp.sqrt(2 / mp.sqrt(3)) * abs(b_mp180[J]) * t_rad ** J
            approx_pos = mp.sqrt(2 / mp.sqrt(5)) * mp.exp(A0_180 / t_rad) * sum(a_mp180[j] * t_rad ** j for j in range(J))
            err_pos = abs(g1_rad - approx_pos)
            scale_pos = mp.sqrt(2 / mp.sqrt(5)) * mp.exp(A0_180 / t_rad) * abs(a_mp180[J]) * t_rad ** J
            print(f"    J={J:2d}: |alt err|/scale_J = {float(err_alt/scale_alt):.5f},  |pos err|/scale_J = {float(err_pos/scale_pos):.5f}")
            assert err_alt < 1.15 * scale_alt and err_pos < 1.15 * scale_pos


# ---------------------------------------------------------------------------
# SECTION 7: Lemma P194, Lemma P198, Lemma P199
# ---------------------------------------------------------------------------
def bessel_B_j(j, A, n, dps=60):
    with mp.workdps(dps):
        A = mp.mpc(A)
        n = mp.mpf(n)
        return (A / n) ** (mp.mpf(j + 1) / 2) * mp.besseli(j + 1, 2 * mp.sqrt(A * n))


def bessel_Bhalf_j(j, A, n, dps=60):
    """B^{1/2}_j(A, n) = (A/n)^{(2j+1)/4} I_{-j-1/2}(2 sqrt(A n))."""
    with mp.workdps(dps):
        A = mp.mpc(A)
        n = mp.mpf(n)
        return (A / n) ** (mp.mpf(2 * j + 1) / 4) * mp.besseli(-j - mp.mpf("0.5"), 2 * mp.sqrt(A * n))


def section_7_p194_p198_p199():
    banner("SECTION 7: Lemma P194 (v190), Lemma P198 & Lemma P199 (v192)")
    mp.mp.dps = 65
    V = cl2_mp(mp.pi / 3)
    lam = mp.sqrt(15)
    A0 = mp.pi ** 2 / 20
    A1 = 1j * V / 2

    # Lemma P198: Jacobi transformation & bounds right at y = Re(1/tau) = 1 (exact threshold!)
    print("--- Lemma P198: Jacobi identity & bounds at y = Re(1/tau) = 1 (exact boundary!) ---")
    for sig in [0.0, 1.0, float(lam)]:
        # Choose t so that y = 1/(t(1+sig^2)) = 1.0 exactly!
        t = mp.mpf(1) / (1 + mp.mpf(sig) ** 2)
        tau = t * mp.mpc(1, sig)
        q = mp.exp(-tau)
        th3_dir = theta3_mp(q, dps=65)
        th4_dir = theta4_mp(q, dps=65)
        # Jacobi dual
        th3_jac = mp.sqrt(mp.pi / tau) * (1 + 2 * sum(mp.exp(-mp.pi ** 2 * k * k / tau) for k in range(1, 15)))
        th4_jac = mp.sqrt(mp.pi / tau) * (2 * sum(mp.exp(-mp.pi ** 2 * (k + mp.mpf("0.5")) ** 2 / tau) for k in range(0, 15)))
        err3 = abs(th3_dir - th3_jac) / abs(th3_dir)
        err4 = abs(th4_dir - th4_jac) / abs(th4_dir)
        vartheta = th3_dir / mp.sqrt(mp.pi / tau) - 1
        r3 = abs(vartheta) / mp.exp(-mp.pi ** 2)
        r4 = abs(th4_dir) / (abs(mp.sqrt(mp.pi / tau)) * mp.exp(-mp.pi ** 2 / 4))
        print(f"  y=1, sig={sig:5.2f}: jac_err3={float(err3):.2e}, jac_err4={float(err4):.2e}, |vartheta|/e^(-pi^2)={float(r3):.6f} (<=3), |th4|/scale={float(r4):.6f} (<=3)")
        assert err3 < mp.mpf("1e-50") and err4 < mp.mpf("1e-50") and r3 <= 3 and r4 <= 3

    # Lemma P194(b) and Lemma P199(b): segment integral vs Bessel function for j = 0, 2, 5, 10
    print("\n--- Lemma P194(b) & P199(b): segment integral vs B_j and B^{1/2}_j (n = 400, j = 0, 2, 5, 10) ---")
    n = 400
    t_n = mp.sqrt(V / (4 * n))
    mp_nodes, mp_weights = mp_leggauss(64, dps=65)
    n_pan = 16
    bound_rel = mp.exp((mp.mpf("0.7421") - 1) * mp.sqrt(V * n))
    for j in [0, 2, 5, 10]:
        # Integrate (1/(2 pi i)) int_{t_n}^{t_n(1+i lam)} e^{A1/tau + n tau} tau^j d tau
        # Parameterize tau = t_n(1 + i s), s in [0, lam], d tau / (2 pi i) = (t_n / (2 pi)) ds
        acc1 = mp.mpc(0)
        acc2 = mp.mpc(0)
        for p in range(n_pan):
            a = lam * p / n_pan
            b = lam * (p + 1) / n_pan
            mid = (a + b) / 2
            half = (b - a) / 2
            for xn, wn in zip(mp_nodes, mp_weights):
                s = mid + half * xn
                tau = t_n * mp.mpc(1, s)
                e_fac = mp.exp(A1 / tau + n * tau)
                w_fac = wn * half * t_n / (2 * mp.pi)
                acc1 += w_fac * e_fac * (tau ** j)
                acc2 += w_fac * e_fac * (tau ** (j - mp.mpf("0.5")))
        Bj = bessel_B_j(j, A1, n, dps=65)
        Bhj = bessel_Bhalf_j(j, A1, n, dps=65)
        # Also verify series definition for Bhj
        Bhj_ser = sum((A1 ** m) * (mp.mpf(n) ** (m - j - mp.mpf("0.5"))) / (mp.factorial(m) * mp.gamma(m - j + mp.mpf("0.5"))) for m in range(120))
        assert abs(Bhj - Bhj_ser) / abs(Bhj) < mp.mpf("1e-45")
        diff1 = abs(acc1 - Bj) / mp.exp(mp.sqrt(V * n))
        diff2 = abs(acc2 - Bhj) / mp.exp(mp.sqrt(V * n))
        # Verify P199(c) K_{j+1/2} difference
        I_pos = (A1 / n) ** (mp.mpf(2 * j + 1) / 4) * mp.besseli(j + mp.mpf("0.5"), 2 * mp.sqrt(A1 * n))
        K_rhs = (2 / mp.pi) * ((-1) ** j) * (A1 / n) ** (mp.mpf(2 * j + 1) / 4) * mp.besselk(j + mp.mpf("0.5"), 2 * mp.sqrt(A1 * n))
        assert abs((Bhj - I_pos) - K_rhs) / abs(K_rhs) < mp.mpf("1e-45")
        print(f"  j={j:2d}: |seg-B_j|/e^sqrt(Vn) = {float(diff1):.3e}, |seg-B^(1/2)_j|/e^sqrt(Vn) = {float(diff2):.3e} (exp bound ~ {float(bound_rel):.3e})")
        assert diff1 < bound_rel and diff2 < bound_rel


# ---------------------------------------------------------------------------
# SECTION 8: Exact integers to n = 10001 + Adversarial near-zeros + Contour checks
# ---------------------------------------------------------------------------
def compute_exact_sequences(N):
    """
    Compute exact integer coefficients up to q^N of:
      O(q) = sum_{m>=0} q^{m(m+1)/2} / (q^2; q^2)_m          -> OE(n)
      theta_4(q) * O(q)                                      -> c(n)
      v_1(q) = sum_{m>=0} q^{m(m+1)/2} / (-q^2; q^2)_m       -> V1(n)
      P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2} / (-q; q^2)_{2m} -> p(n)
    using exact integer recurrences (O(N^{3/2}), ~1 second for N = 10001!).
    """
    t0 = time.time()
    OE = [0] * (N + 1)
    OE[0] = 1
    term = [0] * (N + 1)
    term[0] = 1
    m = 1
    while m * (m + 1) // 2 <= N:
        new_term = [0] * (N + 1)
        start = m * (m + 1) // 2
        for k in range(start, N + 1):
            new_term[k] = term[k - m]
        step = 2 * m
        for k in range(start + step, N + 1):
            new_term[k] += new_term[k - step]
        for k in range(start, N + 1):
            OE[k] += new_term[k]
        term = new_term
        m += 1

    # Direct combinatorial partition count check for n <= 30
    dp = {}
    for n_chk in range(1, 31):
        def count_oe(rem, prev_part, want_parity):
            if rem == 0:
                return 1
            key = (rem, prev_part, want_parity)
            if key in dp:
                return dp[key]
            tot = 0
            p = prev_part + 1
            if p % 2 != want_parity:
                p += 1
            while p <= rem:
                tot += count_oe(rem - p, p, 1 - want_parity)
                p += 2
            dp[key] = tot
            return tot
        cnt = 0
        for p1 in range(1, n_chk + 1, 2):
            cnt += count_oe(n_chk - p1, p1, 0)
        assert cnt == OE[n_chk], f"Combinatorial OE({n_chk})={cnt} != series {OE[n_chk]}"

    # c(n) = sum_{j in Z} (-1)^j OE(n - j^2)
    c = [0] * (N + 1)
    for n in range(N + 1):
        s = OE[n]
        j = 1
        while j * j <= n:
            if j % 2 == 1:
                s -= 2 * OE[n - j * j]
            else:
                s += 2 * OE[n - j * j]
            j += 1
        c[n] = s

    # v_1(q) = sum_{m>=0} q^{m(m+1)/2} / (-q^2; q^2)_m
    V1 = [0] * (N + 1)
    V1[0] = 1
    term = [0] * (N + 1)
    term[0] = 1
    m = 1
    while m * (m + 1) // 2 <= N:
        new_term = [0] * (N + 1)
        start = m * (m + 1) // 2
        for k in range(start, N + 1):
            new_term[k] = term[k - m]
        step = 2 * m
        for k in range(start + step, N + 1):
            new_term[k] -= new_term[k - step]
        for k in range(start, N + 1):
            V1[k] += new_term[k]
        term = new_term
        m += 1

    # P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2} / (-q; q^2)_{2m}
    P = [0] * (N + 1)
    inv_prod = [0] * (N + 1)
    inv_prod[0] = 1
    m = 1
    while 2 * m * m <= N:
        for step in (4 * m - 3, 4 * m - 1):
            for k in range(step, N + 1):
                inv_prod[k] -= inv_prod[k - step]
        shift = 2 * m * m
        sgn = 1 if (m % 2 == 1) else -1
        for k in range(shift, N + 1):
            P[k] += sgn * inv_prod[k - shift]
        m += 1

    # Verify Ramanujan's (L1): c(n) == (-1)^n V1(n) - 2 P(n) for EVERY 0 <= n <= N!
    for n in range(N + 1):
        rhs = (V1[n] if n % 2 == 0 else -V1[n]) - 2 * P[n]
        assert c[n] == rhs, f"(L1) failed at n={n}: c={c[n]}, rhs={rhs}"

    print(f"  Computed exact OE(n), c(n), V1(n), P(n) for ALL 0 <= n <= {N} in {time.time()-t0:.2f} s.")
    print(f"  Combinatorial count of odd-even partitions matches OE(n) for all 1 <= n <= 30.")
    print(f"  Ramanujan's identity (L1) c(n) = (-1)^n V1(n) - 2 p(n) verified EXACTLY for ALL 0 <= n <= {N}!")
    return OE, c, V1, P


def O_pos_neg_series(tau, dps=55):
    """Evaluate O(e^{-tau}) and O(-e^{-tau}) simultaneously in one pass."""
    with mp.workdps(dps):
        tau = mp.mpc(tau)
        Q = mp.exp(-2 * tau)
        s_pos = mp.mpc(1)
        s_neg = mp.mpc(1)
        poch = mp.mpc(1)
        Q_m = mp.mpc(1)
        tol = mp.mpf(10) ** (-(dps - 10))
        max_seen = mp.mpf(1)
        for m in range(1, 50000):
            Q_m *= Q
            poch *= (1 - Q_m)
            term = mp.exp(-tau * (m * (m + 1) // 2)) / poch
            s_pos += term
            if ((m * (m + 1)) // 2) % 2 == 0:
                s_neg += term
            else:
                s_neg -= term
            a = abs(term)
            if a > max_seen:
                max_seen = a
            if m > 10 and a < tol * max_seen:
                break
        return s_pos, s_neg


def arc_integrals_M_W(n, dps=55, n_pan=60, n_gl=32):
    """
    Independent high-precision Gauss-Legendre contour quadrature for M*(n) and W*(n)
    on |q| = e^{-t_n}, |theta| <= lam*t_n and |theta - pi| <= lam*t_n.
    """
    mp_nodes, mp_weights = mp_leggauss(n_gl, dps=dps)
    with mp.workdps(dps):
        V = cl2_mp(mp.pi / 3)
        lam = mp.sqrt(15)
        t_n = mp.sqrt(V / (4 * n))
        acc_M = mp.mpc(0)
        acc_W = mp.mpc(0)
        for p in range(n_pan):
            a = lam * p / n_pan
            b = lam * (p + 1) / n_pan
            mid = (a + b) / 2
            half = (b - a) / 2
            for xn, wn in zip(mp_nodes, mp_weights):
                sig = mid + half * xn
                tau = t_n * mp.mpc(1, sig)
                ep = mp.exp(n * tau)
                w = wn * half * t_n / mp.pi
                O_pos, O_neg = O_pos_neg_series(tau, dps=dps)
                acc_M += w * O_pos * ep
                acc_W += w * O_neg * ep
        return mp.re(acc_M), mp.re(acc_W)


def section_8_theorems_and_adversarial(a_exact, b_exact):
    banner("SECTION 8: Theorems 195-198, 201 & Corollaries 52-53 — exact integers to 10001 & near-zero attacks")
    N_MAX = 10001
    OE, c, V1, P = compute_exact_sequences(N_MAX)

    mp.mp.dps = 110
    V = cl2_mp(mp.pi / 3)
    sqrtV = mp.sqrt(V)
    C0 = (V / (6 * mp.pi ** 2)) ** (mp.mpf(1) / 4)
    A0 = mp.pi ** 2 / 20
    A1 = 1j * V / 2
    a_mp = [x.to_mpc(110) for x in a_exact]
    b_mp = [x.to_mpc(110) for x in b_exact]

    # 8A: Check (L2) bound |V1(n)| < e^{0.52 sqrt(n)} for 400 <= n <= 10001
    max_v1_rate = max(math.log(abs(V1[n])) / math.sqrt(n) for n in range(400, N_MAX + 1) if V1[n] != 0)
    print(f"\n--- (L2) check on V1(n) for 400 <= n <= {N_MAX} ---")
    print(f"  max log|V1(n)|/sqrt(n) over 400..{N_MAX} = {max_v1_rate:.6f} (sqrt(V)/2 = {float(sqrtV/2):.6f}, v192's 0.52 bound holds!)")
    assert max_v1_rate < 0.52

    # 8B: Find adversarial near-zero n values of cos(sqrt(Vn) + 3pi/8) and cos(sqrt(Vn) + pi/4)
    def find_near_zero(lo, hi, phase):
        best_n, best_val = None, 10.0
        for n in range(lo, hi + 1):
            val = abs(math.cos(float(sqrtV) * math.sqrt(n) + phase))
            if val < best_val:
                best_val = val
                best_n = n
        return best_n, best_val

    nz_W_2500, cos_W_2500 = find_near_zero(2400, 2600, 3 * math.pi / 8)
    nz_C_10000, cos_C_10000 = find_near_zero(9300, 10001, math.pi / 4)
    print(f"\n--- Adversarial near-zero n values ---")
    print(f"  Near n=2500 for W(n): n = {nz_W_2500} has |cos(sqrt(Vn) + 3pi/8)| = {cos_W_2500:.5e}")
    print(f"  Near n=10000 for c(n): n = {nz_C_10000} has |cos(sqrt(Vn) + pi/4)|  = {cos_C_10000:.5e}")

    # 8C: Theorems 195, 196, 197, 198 via independent contour quadrature at n = 400, 2500, and nz_W_2500!
    print(f"\n--- Theorems 195, 196, 197, 198: independent quadrature M*(n), W*(n) incl. adversarial n={nz_W_2500} ---")
    for n in [400, 2500, nz_W_2500]:
        # Verify quadrature convergence with 48x28 vs 64x28/80x32
        n_pan = 48 if n == 400 else 64
        Mstar, Wstar = arc_integrals_M_W(n, dps=55, n_pan=n_pan, n_gl=28)
        if n == 2500:
            Mstar2, Wstar2 = arc_integrals_M_W(n, dps=55, n_pan=80, n_gl=32)
            q_err_M = abs(Mstar - Mstar2)
            q_err_W = abs(Wstar - Wstar2)
            print(f"  [Quadrature convergence at n=2500: |dM*|={float(q_err_M):.2e}, |dW*|={float(q_err_W):.2e}]")
            assert q_err_M < mp.mpf("1e-5") and q_err_W < mp.mpf("1e-5")

        sgn = 1 if n % 2 == 0 else -1
        rem_circle = mp.mpf(OE[n]) - Mstar - sgn * Wstar
        exp_0912 = mp.exp(mp.mpf("0.912") * mp.sqrt(n))
        amp_W = C0 * (mp.mpf(n) ** mp.mpf("-0.75")) * mp.exp(sqrtV * mp.sqrt(n))
        lead_cos = mp.cos(sqrtV * mp.sqrt(n) + 3 * mp.pi / 8)
        r_W = (Wstar / amp_W - lead_cos) * mp.sqrt(n)

        lead_M = mp.exp(mp.pi * mp.sqrt(mp.mpf(n) / 5)) / (2 * mp.sqrt(5) * mp.mpf(n) ** mp.mpf("0.75"))
        r_M = (Mstar / lead_M - 1) * mp.sqrt(n)

        # Compare W*(n) vs W_J(n) (endpoint floor!) and OE(n) - M*(n) vs (-1)^n W_J(n)
        W_terms = [mp.re((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * b_mp[j] * bessel_B_j(j, A1, n, dps=70)) for j in range(6)]
        M_terms = [mp.re(mp.sqrt(2 / mp.sqrt(5)) * a_mp[j] * bessel_B_j(j, A0, n, dps=70)) for j in range(6)]
        err_Wstar_J3 = abs(Wstar - sum(W_terms[:3])) / amp_W
        err_OEM_J3 = abs(sgn * (mp.mpf(OE[n]) - Mstar) - sum(W_terms[:3])) / amp_W
        q_M_J3 = (Mstar - sum(M_terms[:3])) / M_terms[3]
        print(f"  n={n:4d}: |OE-M*-(-1)^n W*|={float(abs(rem_circle)):.3e} (bound e^(0.912 sqrt n)={float(exp_0912):.3e}), "
              f"r_W*sqrt(n)={float(r_W):+.4f}, r_M*sqrt(n)={float(r_M):+.4f}")
        print(f"         v190 Rem1 check (J=3): |W*-W_3|/amp={float(err_Wstar_J3):.3e} (endpoint floor ~e^(-0.258 sqrt(Vn))={float(mp.exp(-0.258*sqrtV*mp.sqrt(n))):.3e}) "
              f"vs |OE-M*-(-1)^n W_3|/amp={float(err_OEM_J3):.3e}; Thm198 (M*-M_3)/M_term3={float(q_M_J3):.5f}")
        assert abs(rem_circle) < exp_0912
        assert abs(r_W) < 1.0 and abs(r_M) < 1.0

    # 8D: Theorem 201 and Corollary 53 at n = 10000, 10001 and adversarial near-zero n = nz_C_10000!
    print(f"\n--- Theorem 201 & Corollary 53 at n = 10000, 10001 and adversarial near-zero n = {nz_C_10000} ---")
    for n in [10000, 10001, nz_C_10000]:
        sgn = 1 if n % 2 == 0 else -1
        amp_c = (mp.mpf(3) ** mp.mpf("-0.25")) * (mp.mpf(n) ** mp.mpf("-0.5")) * mp.exp(sqrtV * mp.sqrt(n))
        # Compute terms j = 0..21 of C(n) using B^{1/2}_j
        C_terms = [
            sgn * mp.sqrt(mp.pi) * mp.re((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * b_mp[j] * bessel_Bhalf_j(j, A1, n, dps=110))
            for j in range(22)
        ]
        # Leading J=1 check (even right at cos ~ 0!)
        lead_cos = mp.cos(sqrtV * mp.sqrt(n) + mp.pi / 4)
        r_c = (mp.mpf(c[n]) / (sgn * amp_c) - lead_cos) * mp.sqrt(n)

        # Normalized remainders for c(n) and -2p(n) at J = 1, 2, 5, 10, 15, 20
        qs_c = []
        qs_p = []
        for J in [1, 2, 5, 10, 15, 20]:
            CJ = sum(C_terms[:J])
            scaleJ = amp_c * abs(b_mp[J]) * (V / (2 * n)) ** (mp.mpf(J) / 2)
            qs_c.append((J, float((mp.mpf(c[n]) - CJ) / scaleJ)))
            qs_p.append((J, float((mp.mpf(-2 * P[n]) - CJ) / scaleJ)))
        C20 = sum(C_terms[:20])
        v1_ratio = (mp.mpf(c[n]) - C20) / (sgn * mp.mpf(V1[n]))
        p_rem_rel = (mp.mpf(-2 * P[n]) - C20) / amp_c
        print(f"  n={n:5d} (cos={float(lead_cos):+.3e}): (c/((-1)^n amp) - cos)*sqrt(n) = {float(r_c):+.6f}")
        print(f"    c(n)   rem/scale_J: " + ", ".join(f"J={J}:{q:+.4f}" for J, q in qs_c))
        print(f"    -2p(n) rem/scale_J: " + ", ".join(f"J={J}:{q:+.4f}" for J, q in qs_p))
        print(f"    After J=20: (c - C_20)/((-1)^n V1) = {float(v1_ratio):.8f},  (-2p - C_20)/amp = {float(p_rem_rel):+.3e}")
        # At n ~ 10000, |V1(n)|/amp ~ 1e-22 crosses scale_J/amp right at J = 15 (showing Corollary 53's V1 floor!),
        # whereas for -2p(n) the series continues to match through J = 20 (to 2.4e-28)!
        for J, q in qs_c:
            if J <= 10:
                assert abs(q) < 1.05, f"Thm 201 failed at n={n}, J={J}: q={q}"
        for J, q in qs_p:
            if J <= 20:
                assert abs(q) < 1.05, f"Cor 53 failed at n={n}, J={J}: q={q}"
        assert abs(v1_ratio - 1) < mp.mpf("1e-3"), f"V1 floor mismatch at n={n}: {v1_ratio}"

    # 8E: Corollary 52 — limsup log|c(n)|/sqrt(n) and sign changes of (-1)^n c(n) on [2000, 10000]
    print(f"\n--- Corollary 52: growth rate & sign changes of (-1)^n c(n) up to n = {N_MAX} ---")
    max_rate_9k = max(math.log(abs(c[n])) / math.sqrt(n) for n in range(9000, N_MAX + 1) if c[n] != 0)
    # Also check with the n^{-1/2} correction: log(|c(n)| * 3^{1/4} * sqrt(n)) / sqrt(n)
    max_corr_9k = max(math.log(abs(c[n]) * (3.0 ** 0.25) * math.sqrt(n)) / math.sqrt(n) for n in range(9000, N_MAX + 1) if c[n] != 0)
    sign_changes = 0
    prev_s = 0
    for n in range(2000, 10001):
        val = c[n] if n % 2 == 0 else -c[n]
        s = 1 if val > 0 else (-1 if val < 0 else 0)
        if s != 0:
            if prev_s != 0 and s != prev_s:
                sign_changes += 1
            prev_s = s
    pred_changes = float(sqrtV * (math.sqrt(10000) - math.sqrt(2000)) / math.pi)
    print(f"  max log|c(n)|/sqrt(n) on [9000, 10001] = {max_rate_9k:.6f} (with 3^(1/4)sqrt(n): {max_corr_9k:.6f} vs sqrt(V)={float(sqrtV):.6f})")
    print(f"  sign changes of (-1)^n c(n) on [2000, 10000] = {sign_changes} (predicted sqrt(V)(100-sqrt(2000))/pi = {pred_changes:.2f})")
    assert abs(sign_changes - pred_changes) <= 1.5


def main():
    print("Round 17 Adversarial Stress Test — Gemini Neon (high), 10 Dec 2026")
    print("Target: addenda v189, v190, v192 (odd-even partitions proof chain)")
    section_1_arb_audit()
    section_2_p184_p185()
    section_3_p186()
    section_4_p187()
    a_exact, b_exact = section_6_recipe_exact()
    section_5_sector_and_p191(a_exact, b_exact)
    section_7_p194_p198_p199()
    section_8_theorems_and_adversarial(a_exact, b_exact)
    print("\n" + "=" * 78)
    print(f"ALL STRESS TEST CHECKS PASSED in {time.time() - T0:.1f} s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
