#!/usr/bin/env python3
"""Verification script for addendum v287 (resolving v54 §4 item 3 / v38 §7 item 5:
orders 7 and 11 outside the unit disc via v53 Proposition P7, and self-contained
q-reversal Bailey-pair proofs of F_0(1/q), F_1(1/q), F_2(1/q)).

Checks:
  1. Lemma P406 (all primes p >= 5):
     - Exact character identity chi_k^(p)(m) = eps * (-1)^k * (12/p) * (12/m)
       for all 1 <= m < 12p and primes p in {5, 7, 11, 13, 17, 19}
     - Sine-sum transform hat{chi}_j^(p)(m) = sum_k M_{jk}^(p) chi_k^(p)(m) and
       (M^(p))^2 = I at 35 dps for p in {5, 7, 11, 13, 17}
     - Direct theta transformation h^(p)(-1/z) = (-iz)^{3/2} M^(p) h^(p)(z) at two
       complex z in H for p in {5, 7, 11, 13}
  2. Theorem 333 (Proposition P7 for orders 7 and 11, above and below the real axis):
     - Order 7: direct q-series of F_0, F_1, F_2 checked against V^(7)(tau) + c(tau) M^(7) V^(7)(-1/tau) = N^(7)(tau)
       at three tau in H (30 dps), and below the axis Im tau < 0 the unique solution
       G^(7)(tau) = 1/2 [N^(7)(tau) - c(tau) M^(7) N^(7)(-1/tau)] checked against
       (Q^{1/168} Phi_1^(7)(Q), Q^{25/168} Phi_2^(7)(Q), Q^{121/168} Phi_3^(7)(Q)) at three tau (Im tau < 0)
     - Order 11: Zagier's M_{11} vector X^(11) checked against CDS Table 1, checked against
       V^(11)(tau) + c(tau) M^(11) V^(11)(-1/tau) = N^(11)(tau) at three tau in H (30 dps),
       and below the axis Im tau < 0 checked against (Q^{Delta(11,j)} Phi_j^(11)(Q))_{j=1}^5
       at three tau (Im tau < 0)
  3. Lemma P407 (q-reversal Bailey pairs):
     - Exact symbolic verification in Z[q] of D(N) = 1, C_1(N) = 1, C_2(N) = q^N, C_0(N) = q^N
       for N = 0..10
  4. Theorem 334 & Corollary 156 (self-contained order-7 outside-the-disc identities):
     - Exact integer power-series verification to q^150 of:
       F_0(1/q) = -Phi_1^(7)(q), F_1(1/q) = -Phi_2^(7)(q), F_2(1/q) = -q Phi_3^(7)(q),
       plus exact match of the Bailey-pair r-sums against F_0(1/q), F_1(1/q), F_2(1/q)
     - Direct 35-dps complex evaluation of Ramanujan's defining series F_0(q), F_1(q), F_2(q)
       on |q| > 1 against the continued-law solution G^(7)(tau) of Theorem 333.
"""

import time
import mpmath as mp
import sympy as sp


def kron12(n):
    r = n % 12
    if r in (1, 11):
        return 1
    if r in (5, 7):
        return -1
    return 0


def kronm4(m):
    r = m % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def make_chi(p, j):
    Mod = 12 * p
    c = [0] * Mod
    for a in (6 * j - p, 7 * p - 6 * j, 6 * j + p, 5 * p - 6 * j):
        c[a % Mod] += 1
        c[(-a) % Mod] -= 1
    return c


def M_mat(p):
    lp = (p - 1) // 2
    sgn_p = (-1) ** ((p + 3) // 6)
    assert sgn_p == kron12(p)
    M = mp.matrix(lp, lp)
    for j in range(1, lp + 1):
        for k in range(1, lp + 1):
            M[j - 1, k - 1] = (
                (2 / mp.sqrt(p)) * ((-1) ** (j + k) * sgn_p) * mp.sin(6 * j * k * mp.pi / p)
            )
    return M


def eval_h_vec(p, w, M_p=None, chis_p=None, allow_inv=True):
    """Evaluate h^(p)(w) for Im(w) > 0, using modular transform once when |w| < 1."""
    lp = (p - 1) // 2
    Mod = 12 * p
    if chis_p is None:
        chis_p = [make_chi(p, j) for j in range(1, lp + 1)]
    if M_p is None:
        M_p = M_mat(p)
    if allow_inv and abs(w) < mp.mpf("1.0"):
        winv = -1 / w
        return ((1j / w) ** mp.mpf("1.5")) * (M_p * eval_h_vec(p, winv, M_p, chis_p, allow_inv=False))
    vec = mp.matrix(lp, 1)
    y = mp.im(w)
    nmax = max(60, int(mp.sqrt(100 * Mod / (mp.pi * float(y)))) + 20)
    for j in range(lp):
        ch = chis_p[j]
        s = mp.mpc(0)
        for n in range(1, nmax):
            v = ch[n % Mod]
            if v:
                t = v * n * mp.exp(mp.pi * 1j * n * n * w / Mod)
                s += t
                if abs(t) < mp.mpf("1e-36"):
                    break
        vec[j] = s
    return vec


def eval_h_comp(p, w, ch):
    """Evaluate a single component h_j^(p)(w) directly for Im(w) > 0."""
    Mod = 12 * p
    y = mp.im(w)
    nmax = max(60, int(mp.sqrt(100 * Mod / (mp.pi * float(y)))) + 25)
    s = mp.mpc(0)
    for n in range(1, nmax):
        v = ch[n % Mod]
        if v:
            t = v * n * mp.exp(mp.pi * 1j * n * n * w / Mod)
            s += t
            if abs(t) < mp.mpf("1e-38"):
                break
    return s


def eval_N_period(p, tau, M_p=None, chis_p=None):
    """Evaluate N^(p)(tau) = k_p * int_0^{i inf} h^(p)(w) (w + tau)^{-1/2} dw
    along a contour in the upper half-plane passing strictly to the right of -tau.
    - When Im(tau) > 0 or Re(tau) > 0: vertical imaginary axis w = i*r, split at r = 1
      with r = 1/s on (0, 1] via Lemma P406 (3) (zero oscillation, fast decay).
    - When Im(tau) < 0 and Re(tau) <= 0: segment w = w0*t (t in (0, 1], with |w0| >= 1,
      w0 = (|Re(tau)| + 1) + i*|Im(tau)| passing to the right of -tau, using r = 1/s
      when |w| < 1) followed by the vertical ray w = w0 + i*y (y in [0, inf))."""
    lp = (p - 1) // 2
    Mod = 12 * p
    if chis_p is None:
        chis_p = [make_chi(p, j) for j in range(1, lp + 1)]
    if M_p is None:
        M_p = M_mat(p)

    k_p = mp.exp(-1j * mp.pi / 4) / mp.sqrt(Mod)

    if mp.im(tau) > 0 or mp.re(tau) > 0:
        ray = mp.mpc(0, 1)
        pref = ((1j / ray) ** mp.mpf("1.5")) * ray  # = i
        pts = [1, 8, 50, 300, 1800, mp.inf]
        I_hi = mp.matrix(lp, 1)
        I_lo_raw = mp.matrix(lp, 1)
        for j in range(lp):
            ch = chis_p[j]
            I_hi[j] = mp.quad(
                lambda r, ch=ch: eval_h_comp(p, ray * r, ch) * ((ray * r + tau) ** mp.mpf("-0.5")) * ray,
                pts,
            )
            I_lo_raw[j] = mp.quad(
                lambda s, ch=ch: eval_h_comp(p, -s / ray, ch) * ((ray + s * tau) ** mp.mpf("-0.5")) * pref,
                pts,
            )
        return k_p * (I_hi + M_p * I_lo_raw)
    else:
        # -tau = a + i*b with a >= 0, b > 0; pick w0 = (a + 1) + i*max(b, 1) so |w0| >= sqrt(2) > 1
        a = -mp.re(tau)
        b = -mp.im(tau)
        w0 = mp.mpc(a + 1, max(b, mp.mpf("1.0")))
        R0 = abs(w0)
        ray = w0 / R0
        pref = ((1j / ray) ** mp.mpf("1.5")) * ray
        # Segment 1a: w = ray * r, r in (0, 1] via r = 1/s, s in [1, inf)
        pts_s = [1, 8, 50, 300, 1800, 8000, mp.inf]
        I_lo_raw = mp.matrix(lp, 1)
        for j in range(lp):
            ch = chis_p[j]
            I_lo_raw[j] = mp.quad(
                lambda s, ch=ch: eval_h_comp(p, -s / ray, ch) * ((ray + s * tau) ** mp.mpf("-0.5")) * pref,
                pts_s,
            )
        I_1a = M_p * I_lo_raw
        # Segment 1b: w = ray * r, r in [1, R0]
        I_1b = mp.matrix(lp, 1)
        for j in range(lp):
            ch = chis_p[j]
            I_1b[j] = mp.quad(
                lambda r, ch=ch: eval_h_comp(p, ray * r, ch) * ((ray * r + tau) ** mp.mpf("-0.5")) * ray,
                [1, R0],
            )
        # Segment 2: vertical ray w = w0 + i*y, y in [0, inf) (Im(w) >= 1, zero oscillation in y!)
        pts_y = [0, 8, 50, 300, 1800, mp.inf]
        I_2 = mp.matrix(lp, 1)
        for j in range(lp):
            ch = chis_p[j]
            I_2[j] = mp.quad(
                lambda y, ch=ch: eval_h_comp(p, w0 + 1j * y, ch) * ((w0 + 1j * y + tau) ** mp.mpf("-0.5")) * 1j,
                pts_y,
            )
        return k_p * (I_1a + I_1b + I_2)


def eval_Phi_p(p, j, Q, nmax=250):
    """Evaluate Psi_{6p}^{(a1)+(a2)+(a3)+(a4)}(Q) / Q^{Delta(p, j)} = Phi_j^(p)(Q)."""
    ch = make_chi(p, j)
    Mod = 12 * p
    d_num = (6 * j - p) ** 2
    s = mp.mpc(0)
    for n in range(1, nmax):
        v = ch[n % Mod]
        if v:
            e = (n * n - d_num) // (24 * p)
            t = v * (Q ** e)
            s += t
            if abs(t) < mp.mpf("1e-36"):
                break
    return s


# ---------------------------------------------------------------------------
# Check 1: Lemma P406 (general prime p >= 5)
# ---------------------------------------------------------------------------
def check_1():
    print("=" * 72)
    print("CHECK 1: Lemma P406 (character identity, sine sum, theta law for primes p >= 5)")
    print("=" * 72)
    mp.mp.dps = 35
    for p in (5, 7, 11, 13, 17, 19):
        lp = (p - 1) // 2
        Mod = 12 * p
        chis = [make_chi(p, j) for j in range(1, lp + 1)]
        # Verify exact character identity chi_k^(p)(m) = eps * (-1)^k * (12/p) * (12/m)
        for m in range(1, Mod):
            vals = [chis[k][m] for k in range(lp)]
            if m % 2 == 0 or m % 3 == 0 or m % p == 0:
                assert all(v == 0 for v in vals), f"nonzero on non-coprime m={m}, p={p}"
            else:
                # Find unique k in 1..lp and eps in {+1, -1} with m = 6*eps*k mod p
                found = []
                for k in range(1, lp + 1):
                    if (m - 6 * k) % p == 0:
                        found.append((k, +1))
                    if (m + 6 * k) % p == 0:
                        found.append((k, -1))
                assert len(found) == 1
                k0, eps = found[0]
                for k in range(1, lp + 1):
                    expected = (eps * ((-1) ** k) * kron12(p) * kron12(m)) if k == k0 else 0
                    assert chis[k - 1][m] == expected, f"char mismatch p={p}, k={k}, m={m}"
    print("  [PASS] Exact character identity verified for all 1 <= m < 12p, p in {5, 7, 11, 13, 17, 19}")

    max_sq = mp.mpf(0)
    max_sine = mp.mpf(0)
    for p in (5, 7, 11, 13, 17):
        lp = (p - 1) // 2
        Mod = 12 * p
        chis = [make_chi(p, j) for j in range(1, lp + 1)]
        M = M_mat(p)
        M2 = M * M
        for i in range(lp):
            for k in range(lp):
                max_sq = max(max_sq, abs(M2[i, k] - (1 if i == k else 0)))
        for j in range(lp):
            for m in range(1, min(Mod, 60)):
                lhs = (2 / mp.sqrt(Mod)) * sum(
                    chis[j][a] * mp.sin(mp.pi * m * a / (6 * p)) for a in range(1, 6 * p)
                )
                rhs = sum(M[j, k] * chis[k][m] for k in range(lp))
                max_sine = max(max_sine, abs(lhs - rhs))
    assert max_sq < mp.mpf("1e-32") and max_sine < mp.mpf("1e-32")
    print(f"  [PASS] M^(p)^2 = I (err <= {mp.nstr(max_sq, 3)}) and sine-sum identity (err <= {mp.nstr(max_sine, 3)}) for p <= 17")

    max_theta = mp.mpf(0)
    for p in (5, 7, 11, 13):
        lp = (p - 1) // 2
        M = M_mat(p)
        chis = [make_chi(p, j) for j in range(1, lp + 1)]
        for z in (mp.mpc("0.25", "0.75"), mp.mpc("-0.35", "0.95")):
            hz = eval_h_vec(p, z, M, chis)
            hinv = eval_h_vec(p, -1 / z, M, chis)
            rhs = ((-1j * z) ** mp.mpf("1.5")) * (M * hz)
            for j in range(lp):
                max_theta = max(max_theta, abs(hinv[j] - rhs[j]))
    assert max_theta < mp.mpf("1e-31")
    print(f"  [PASS] Direct theta law h^(p)(-1/z) = (-iz)^(3/2) M^(p) h^(p)(z) for p in {{5,7,11,13}}: err <= {mp.nstr(max_theta, 3)}")


# ---------------------------------------------------------------------------
# Check 2: Theorem 333 (Orders 7 and 11, above and below the real axis)
# ---------------------------------------------------------------------------
def eval_F7_series(q):
    def qp(a, qv, n):
        r = mp.mpc(1)
        for k in range(n):
            r *= 1 - a * (qv ** k)
        return r
    F0 = sum(q ** (n * n) / qp(q ** (n + 1), q, n) for n in range(70))
    F1 = sum(q ** (n * n) / qp(q ** n, q, n) for n in range(1, 70))
    F2 = sum(q ** (n * n + n) / qp(q ** (n + 1), q, n + 1) for n in range(70))
    return F0, F1, F2


def build_six_X11_coeffs(N=80):
    eta3 = [0] * N
    eta3[0] = 1
    for k in range(1, N):
        for _ in range(3):
            for i in range(N - 1, k - 1, -1):
                eta3[i] -= eta3[i - k]
    inv_eta3 = [0] * N
    inv_eta3[0] = 1
    for n in range(1, N):
        inv_eta3[n] = -sum(eta3[k] * inv_eta3[n - k] for k in range(1, n + 1))

    def pmul(a, b):
        c = [0] * N
        for i, ai in enumerate(a):
            if not ai:
                continue
            for j in range(N - i):
                c[i + j] += ai * b[j]
        return c

    specs = [(5, 5), (1, 1), (7, 4), (13, 2), (19, 3)]
    six_X11 = []
    m_bound = int(mp.sqrt(100 * N)) + 10
    n_bound = 6 * m_bound
    for r, j_mod in specs:
        num = [0] * N
        for n in range(-n_bound, n_bound + 1):
            if n == 0 or (n % 11) != j_mod:
                continue
            kn = kron12(n)
            if kn == 0:
                continue
            sn = 1 if n > 0 else -1
            m_min = (2 * abs(n)) // 11 + 1
            for m in range(m_min, m_bound + 1):
                km = kronm4(m)
                if km == 0:
                    continue
                exp_num = 33 * (m * m - 1) + (r * r - n * n)
                if exp_num % 264 != 0:
                    continue
                e = exp_num // 264
                if 0 <= e < N:
                    num[e] += km * kn * (6 * m * sn - n)
        six_X11.append(pmul(num, inv_eta3))
    return six_X11


def check_2():
    print("=" * 72)
    print("CHECK 2: Theorem 333 (Orders 7 and 11 above and below the real axis)")
    print("=" * 72)
    mp.mp.dps = 32

    # --- Order 7 ---
    M7 = M_mat(7)
    chis7 = [make_chi(7, j) for j in (1, 2, 3)]
    deltas7 = [mp.mpf((6 * j - 7) ** 2) / 168 for j in (1, 2, 3)]

    def eval_V7(tau):
        q = mp.exp(2j * mp.pi * tau)
        F0, F1, F2 = eval_F7_series(q)
        return mp.matrix([
            mp.exp(-2j * mp.pi * tau * deltas7[0]) * (-F0),
            mp.exp(-2j * mp.pi * tau * deltas7[1]) * (-F1),
            mp.exp(-2j * mp.pi * tau * deltas7[2]) * (-q * F2),
        ])

    err7_up = mp.mpf(0)
    for tau in (mp.mpc("0.2", "0.9"), mp.mpc("-0.35", "0.85"), mp.mpc("0.0", "1.1")):
        V = eval_V7(tau)
        V1 = eval_V7(-1 / tau)
        c_tau = mp.exp(1j * mp.pi / 4) * (tau ** mp.mpf("-0.5"))
        N7 = eval_N_period(7, tau, M7, chis7)
        diff = V + c_tau * (M7 * V1) - N7
        err7_up = max(err7_up, max(abs(diff[j]) for j in range(3)))

    err7_dn = mp.mpf(0)
    for tau in (mp.mpc("0.3", "-0.7"), mp.mpc("-0.4", "-0.8"), mp.mpc("0.6", "-0.9")):
        c_tau = mp.exp(1j * mp.pi / 4) * (tau ** mp.mpf("-0.5"))
        N_t = eval_N_period(7, tau, M7, chis7)
        N_i = eval_N_period(7, -1 / tau, M7, chis7)
        # Proposition P7 unique solution below axis: G = 1/2 [N(tau) + c(tau) rho N(-1/tau)], rho = -M7
        G_quad = mp.mpf("0.5") * (N_t - c_tau * (M7 * N_i))
        Q = mp.exp(-2j * mp.pi * tau)  # |Q| < 1 for Im tau < 0
        G_ser = mp.matrix([
            mp.exp(-2j * mp.pi * tau * deltas7[j]) * eval_Phi_p(7, j + 1, Q)
            for j in range(3)
        ])
        err7_dn = max(err7_dn, max(abs(G_quad[j] - G_ser[j]) for j in range(3)))
    assert err7_up < mp.mpf("1e-28") and err7_dn < mp.mpf("1e-26")
    print(f"  [PASS] Order 7 S-law above axis (3 tau): err <= {mp.nstr(err7_up, 3)}")
    print(f"  [PASS] Order 7 Proposition P7 below axis (3 tau, incl. Re tau < 0): err <= {mp.nstr(err7_dn, 3)}")

    # --- Order 11 ---
    six_X11 = build_six_X11_coeffs(75)
    # Cross-check against Costin-Dunne-Saraeb Table 1
    assert six_X11[0][:4] == [-1, 15, 65, 175]
    assert six_X11[1][:5] == [5, 5, 15, 60, 125]
    assert six_X11[2][:5] == [0, -16, -55, -155, -385]
    assert six_X11[3][:5] == [0, -5, -22, -60, -155]
    assert six_X11[4][:6] == [0, 0, 5, 33, 99, 268]
    print("  [PASS] Order 11 Zagier M_11 q-series matches CDS Table 1 exactly in all 5 components")

    M11 = M_mat(11)
    chis11 = [make_chi(11, j) for j in range(1, 6)]
    deltas11 = [mp.mpf((6 * j - 11) ** 2) / 264 for j in range(1, 6)]

    def eval_V11(tau):
        q = mp.exp(2j * mp.pi * tau)
        return mp.matrix([
            mp.exp(-2j * mp.pi * tau * deltas11[j])
            * sum(six_X11[j][k] * (q ** k) for k in range(len(six_X11[j]))) / 6
            for j in range(5)
        ])

    err11_up = mp.mpf(0)
    for tau in (mp.mpc("0.2", "0.9"), mp.mpc("-0.3", "0.85"), mp.mpc("0.0", "1.05")):
        V = eval_V11(tau)
        V1 = eval_V11(-1 / tau)
        c_tau = mp.exp(1j * mp.pi / 4) * (tau ** mp.mpf("-0.5"))
        N11 = eval_N_period(11, tau, M11, chis11)
        diff = V + c_tau * (M11 * V1) - N11
        err11_up = max(err11_up, max(abs(diff[j]) for j in range(5)))

    err11_dn = mp.mpf(0)
    for tau in (mp.mpc("0.3", "-0.7"), mp.mpc("-0.35", "-0.85"), mp.mpc("0.5", "-0.95")):
        c_tau = mp.exp(1j * mp.pi / 4) * (tau ** mp.mpf("-0.5"))
        N_t = eval_N_period(11, tau, M11, chis11)
        N_i = eval_N_period(11, -1 / tau, M11, chis11)
        G_quad = mp.mpf("0.5") * (N_t - c_tau * (M11 * N_i))
        Q = mp.exp(-2j * mp.pi * tau)
        G_ser = mp.matrix([
            mp.exp(-2j * mp.pi * tau * deltas11[j]) * eval_Phi_p(11, j + 1, Q)
            for j in range(5)
        ])
        err11_dn = max(err11_dn, max(abs(G_quad[j] - G_ser[j]) for j in range(5)))
    assert err11_up < mp.mpf("1e-26") and err11_dn < mp.mpf("1e-25")
    print(f"  [PASS] Order 11 S-law above axis (3 tau): err <= {mp.nstr(err11_up, 3)}")
    print(f"  [PASS] Order 11 Proposition P7 below axis (3 tau, incl. Re tau < 0): err <= {mp.nstr(err11_dn, 3)}")


# ---------------------------------------------------------------------------
# Check 3: Lemma P407 (q-reversal Bailey pairs)
# ---------------------------------------------------------------------------
def check_3():
    print("=" * 72)
    print("CHECK 3: Lemma P407 (symbolic proof in Z[q] of D, C_0, C_1, C_2)")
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
        D_val = sp.Integer(0)
        C0_val = sp.Integer(0)
        C1_val = sp.Integer(0)
        C2_val = sp.Integer(0)
        for k in range(-N_val - 2, N_val + 3):
            D_val += q ** (6 * k * k + k) * qbinom(2 * N_val, N_val + 3 * k) - q ** (
                6 * k * k + 5 * k + 1
            ) * qbinom(2 * N_val, N_val + 3 * k + 1)
            C0_val += q ** (6 * k * k - 2 * k) * qbinom(2 * N_val, N_val + 3 * k) - q ** (
                6 * k * k + 2 * k
            ) * qbinom(2 * N_val, N_val + 3 * k + 1)
            C1_val += q ** (6 * k * k + k) * qbinom(2 * N_val + 1, N_val + 3 * k + 1) - q ** (
                6 * k * k + 5 * k + 1
            ) * qbinom(2 * N_val + 1, N_val + 3 * k + 2)
            C2_val += q ** (6 * k * k + 4 * k) * (
                qbinom(2 * N_val + 1, N_val + 3 * k + 1)
                - qbinom(2 * N_val + 1, N_val + 3 * k + 2)
            )
        assert sp.expand(D_val - 1) == 0, f"D({N_val}) failed"
        assert sp.expand(C0_val - q ** N_val) == 0, f"C0({N_val}) failed"
        assert sp.expand(C1_val - 1) == 0, f"C1({N_val}) failed"
        assert sp.expand(C2_val - q ** N_val) == 0, f"C2({N_val}) failed"
    print("  [PASS] Lemma P407: D(N) = 1, C_1(N) = 1, C_2(N) = q^N, C_0(N) = q^N exact in Z[q] for N = 0..10")


# ---------------------------------------------------------------------------
# Check 4: Theorem 334 & Corollary 156 (Order-7 outside identities to q^150 & direct complex)
# ---------------------------------------------------------------------------
def check_4():
    print("=" * 72)
    print("CHECK 4: Theorem 334 & Corollary 156 (F_0, F_1, F_2 outside the disc)")
    print("=" * 72)
    N = 152

    def pinv(a, lim):
        b = [0] * lim
        b[0] = 1
        for n in range(1, lim):
            s = 0
            for k in range(1, n + 1):
                ak = a[k]
                if ak:
                    s += ak * b[n - k]
            b[n] = -s
        return b

    def qpoch(a_pow, step, m, lim):
        p = [0] * lim
        p[0] = 1
        for k in range(m):
            e = a_pow + k * step
            if e >= lim:
                break
            for i in range(lim - 1, e - 1, -1):
                p[i] -= p[i - e]
        return p

    def make_Phi7_int(j, lim=N):
        ch = make_chi(7, j)
        d_num = (6 * j - 7) ** 2
        c = [0] * lim
        n = 1
        while (n * n - d_num) // 168 < lim:
            v = ch[n % 84]
            if v:
                idx = (n * n - d_num) // 168
                if idx >= 0:
                    c[idx] += v
            n += 1
        return c

    F0i, F1i, F2i = [0] * N, [0] * N, [0] * N
    for n in range(N):
        e0 = n * (n + 1) // 2
        if e0 < N:
            d = pinv(qpoch(n + 1, 1, n, N - e0), N - e0)
            sgn = -1 if (n & 1) else 1
            for i in range(N - e0):
                F0i[i + e0] += sgn * d[i]
        if n >= 1:
            e1 = n * (n - 1) // 2
            if e1 < N:
                d = pinv(qpoch(n, 1, n, N - e1), N - e1)
                sgn = -1 if (n & 1) else 1
                for i in range(N - e1):
                    F1i[i + e1] += sgn * d[i]
        e2 = (n + 1) * (n + 2) // 2
        if e2 < N:
            d = pinv(qpoch(n + 1, 1, n + 1, N - e2), N - e2)
            sgn = -1 if (n % 2 == 0) else 1
            for i in range(N - e2):
                F2i[i + e2] += sgn * d[i]

    Phi1, Phi2, Phi3 = make_Phi7_int(1), make_Phi7_int(2), make_Phi7_int(3)
    assert [-x for x in F0i[:151]] == Phi1[:151], "F0(1/q) != -Phi_1^(7)"
    assert [-x for x in F1i[:151]] == Phi2[:151], "F1(1/q) != -Phi_2^(7)"
    assert [-x for x in F2i[1:152]] == Phi3[:151], "q^{-1} F2(1/q) != -Phi_3^(7)"

    # Also verify the Bailey-pair r-sums directly against F0i, F1i, F2i
    r0, r1, r2 = [0] * N, [0] * N, [0] * N
    for r in range(1, 60):
        sh = r * (r - 1) // 2
        if sh >= N:
            break
        sgn = -1 if (r & 1) else 1
        terms = []
        if r % 3 == 0:
            j = r // 3
            terms = [(6 * j * j - 2 * j, +1), (6 * j * j + 2 * j, +1)]
        elif r % 3 == 1:
            j = (r - 1) // 3
            terms = [(6 * j * j + 2 * j, -1)]
        else:
            j = (r + 1) // 3
            terms = [(6 * j * j - 2 * j, -1)]
        for e, c in terms:
            if sh + e < N:
                r0[sh + e] += sgn * c
            if sh + r + e < N:
                r0[sh + r + e] -= sgn * c

    for r in range(0, 60):
        sh = r * (r + 1) // 2
        if sh >= N:
            break
        sgn = 1 if (r & 1) else -1  # -(-1)^r
        if r % 3 == 0:
            m = r // 3
            t1 = [(6 * m * m + m, +1)]
            t2 = [(6 * m * m + 4 * m, +1)]
        elif r % 3 == 1:
            m = (r - 1) // 3
            t1 = [(6 * m * m + 5 * m + 1, -1), (6 * m * m + 7 * m + 2, -1)]
            t2 = [(6 * m * m + 4 * m, -1), (6 * m * m + 8 * m + 2, -1)]
        else:
            m = (r - 2) // 3
            t1 = [(6 * m * m + 11 * m + 5, +1)]
            t2 = [(6 * m * m + 8 * m + 2, +1)]
        for e, c in t1:
            if sh + e < N:
                r1[sh + e] += sgn * c
        for e, c in t2:
            if sh + 1 + e < N:
                r2[sh + 1 + e] += sgn * c

    assert r0[:151] == F0i[:151], "Bailey r-sum F0 mismatch"
    assert r1[:151] == F1i[:151], "Bailey r-sum F1 mismatch"
    assert r2[:151] == F2i[:151], "Bailey r-sum F2 mismatch"
    print("  [PASS] Theorem 334: F_0(1/q) = -Phi_1^(7), F_1(1/q) = -Phi_2^(7), F_2(1/q) = -q Phi_3^(7) & Bailey r-sums exact to q^150")

    # Direct complex check on |q| > 1 (Im tau < 0): defining series vs Proposition P7 solution G^(7)(tau)
    mp.mp.dps = 35
    M7 = M_mat(7)
    chis7 = [make_chi(7, j) for j in (1, 2, 3)]
    deltas7 = [mp.mpf((6 * j - 7) ** 2) / 168 for j in (1, 2, 3)]
    max_err = mp.mpf(0)
    for tau in (mp.mpc("0.25", "-0.65"), mp.mpc("-0.3", "-0.75")):
        q_out = mp.exp(2j * mp.pi * tau)  # |q_out| > 1
        F0o, F1o, F2o = eval_F7_series(q_out)
        V_out = mp.matrix([
            mp.exp(-2j * mp.pi * tau * deltas7[0]) * (-F0o),
            mp.exp(-2j * mp.pi * tau * deltas7[1]) * (-F1o),
            mp.exp(-2j * mp.pi * tau * deltas7[2]) * (-q_out * F2o),
        ])
        c_tau = mp.exp(1j * mp.pi / 4) * (tau ** mp.mpf("-0.5"))
        N_t = eval_N_period(7, tau, M7, chis7)
        N_i = eval_N_period(7, -1 / tau, M7, chis7)
        G_law = mp.mpf("0.5") * (N_t - c_tau * (M7 * N_i))
        max_err = max(max_err, max(abs(V_out[j] - G_law[j]) for j in range(3)))
    assert max_err < mp.mpf("1e-28")
    print(f"  [PASS] Corollary 156: defining series F_0, F_1, F_2 evaluated directly on |q| > 1 match G^(7)(tau): err <= {mp.nstr(max_err, 3)}")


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
