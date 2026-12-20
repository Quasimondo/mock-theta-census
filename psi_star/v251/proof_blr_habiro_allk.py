#!/usr/bin/env python3
"""
Verification script for Addendum v251:
  - Lemma P340: two-variable Habiro congruences for the entire BLR first-family
    lattice sequence u_{-kappa} (kappa >= 0), and exact equality pi_kappa(1; q)
    = pi_kappa(q) of v154 in Z[q].
  - Theorem 276: Habiro congruences 2 u_{-kappa} == G(-q^{-kappa}; q^{-1}) mod (q)_M
    and direct q-series radial limits (factor 1 on |x| < 1, exact factor 2 at x = 1)
    for every kappa >= 0 and every root of unity.
  - Lemma P341: master q-binomial Habiro congruence from v250 Lemma P338, yielding
    two-variable Cohen / Kontsevich-Zagier congruences with explicit closed-form
    quotients, plus an elementary uniform finite-product bound for |(zeta e^{-t})_n|
    giving factor-1 radial limits for sigma, sigma*, and U(-1; q).
  - Theorem 277: Habiro congruences mod (q^2; q^2)_M and factor-1 radial limits for
    the full BLR second-family lattice sequence V_{-kappa} (kappa >= 0).
  - Theorem 278: exact inner-sum divisibility by (q)_c and Habiro-ring congruences
    for all k >= 1 and 1 <= ell <= k of BOTH BLR families F_1, F_3 (mod (q)_M,
    factor 2 against radial limits) and F_2, F_4 (mod (q^2; q^2)_M, factor 1).

Run in a Python environment with sympy and mpmath installed.
"""

import time
import math
import cmath
import sympy as sp
import mpmath as mp


class QPolyCache:
    """Fast cached polynomial arithmetic in Z[q] via sympy.Poly(domain='ZZ')."""
    def __init__(self):
        self.q = sp.Symbol('q')
        self._one = sp.Poly(1, self.q, domain='ZZ')
        self._zero = sp.Poly(0, self.q, domain='ZZ')
        self._poch = {0: self._one}
        self._poch2 = {0: self._one}
        self._poch4 = {0: self._one}
        self._poch_neg = {0: self._one}
        self._qbin = {}
        self._H1 = {0: self._one, 1: sp.Poly(2, self.q, domain='ZZ')}
        self._hq = {0: self._one, 1: sp.Poly(1 + self.q, self.q, domain='ZZ')}
        self._pi = {0: self._zero, 1: sp.Poly(self.q, self.q, domain='ZZ')}

    def qpow(self, k):
        assert k >= 0
        return sp.Poly(self.q**k, self.q, domain='ZZ')

    def poch(self, n):
        if n not in self._poch:
            cur = self.poch(n - 1)
            self._poch[n] = cur * sp.Poly(1 - self.q**n, self.q, domain='ZZ')
        return self._poch[n]

    def poch2(self, n):
        if n not in self._poch2:
            cur = self.poch2(n - 1)
            self._poch2[n] = cur * sp.Poly(1 - self.q**(2 * n), self.q, domain='ZZ')
        return self._poch2[n]

    def poch4(self, n):
        if n not in self._poch4:
            cur = self.poch4(n - 1)
            self._poch4[n] = cur * sp.Poly(1 - self.q**(4 * n), self.q, domain='ZZ')
        return self._poch4[n]

    def poch_neg(self, n):
        # (-q; -q)_n = prod_{k=1}^n (1 - (-q)^k)
        if n not in self._poch_neg:
            cur = self.poch_neg(n - 1)
            sign = -1 if (n % 2 == 0) else 1
            self._poch_neg[n] = cur * sp.Poly(1 + sign * self.q**n, self.q, domain='ZZ')
        return self._poch_neg[n]

    def qbin(self, n, i):
        if i < 0 or i > n:
            return self._zero
        if i == 0 or i == n:
            return self._one
        key = (n, i)
        if key not in self._qbin:
            # q-Pascal: [n; i] = [n-1; i] + q^{n-i} [n-1; i-1]
            self._qbin[key] = self.qbin(n - 1, i) + self.qpow(n - i) * self.qbin(n - 1, i - 1)
        return self._qbin[key]

    def H1(self, n):
        if n not in self._H1:
            # H_{n} = 2 H_{n-1} - (1 - q^{n-1}) H_{n-2}
            self._H1[n] = (
                sp.Poly(2, self.q, domain='ZZ') * self.H1(n - 1)
                - sp.Poly(1 - self.q**(n - 1), self.q, domain='ZZ') * self.H1(n - 2)
            )
        return self._H1[n]

    def hq(self, n):
        # h_n of v154 = H_n(q; q); h_n = H_{n+1}(1) - H_n(1)
        if n not in self._hq:
            self._hq[n] = self.H1(n + 1) - self.H1(n)
        return self._hq[n]

    def pi(self, kappa):
        if kappa not in self._pi:
            k = kappa - 2
            self._pi[kappa] = (
                self.qpow(kappa) * self.pi(k)
                + self.qpow(1) * self.pi(k + 1)
                + self.qpow(kappa) * (self._one + self.hq(k))
            )
        return self._pi[kappa]

    def w_trunc(self, kappa, L):
        # w_kappa^(L) = q^kappa * sum_{l=0}^{L-1} (q)_l q^{l+1} H_{kappa+l}(1) - pi_kappa
        acc = self._zero
        for l in range(L):
            acc = acc + self.poch(l) * self.qpow(kappa + l + 1) * self.H1(kappa + l)
        return acc - self.pi(kappa)

    def V2_trunc(self, kappa, L):
        # 2 * V_{-kappa}^(L) in Z[q]:
        # 2 V_0^(L) = 2 sum_{n=0}^{L-1} q^{2n+2} (q^4; q^4)_n
        # 2 V_{-1}^(L) = -q * (1 - sum_{n=0}^{2L-1} q^{n+1} (-q; -q)_n)
        # 2 V_{-k-2}^(L) = (q^2 + q^{k+2}) (2 V_{-k}^(L)) - 2 q^{k+2}
        if kappa == 0:
            acc = self._zero
            for n in range(L):
                acc = acc + sp.Poly(2, self.q, domain='ZZ') * self.qpow(2 * n + 2) * self.poch4(n)
            return acc
        if kappa == 1:
            s = self._zero
            for n in range(2 * L):
                s = s + self.qpow(n + 1) * self.poch_neg(n)
            return -self.qpow(1) * (self._one - s)
        prev = self.V2_trunc(kappa - 2, L)
        return (self.qpow(2) + self.qpow(kappa)) * prev - sp.Poly(2, self.q, domain='ZZ') * self.qpow(kappa)


def check1_lemma_p340(C):
    print("=== Check 1: Lemma P340 (two-variable congruences for u_{-kappa} & pi_kappa(1; q) = pi_kappa) ===")
    q = C.q
    x = sp.Symbol('x')

    # Build pi_kappa(x; q) by 1-step recurrence: pi_{k+1}(x) = q pi_k(qx) + qx pi_k(x) + q^{k+1} x^k
    pi_x = [sp.Integer(0)]
    for k in range(12):
        nxt = sp.expand(q * pi_x[k].subs(x, q * x) + q * x * pi_x[k] + q**(k + 1) * x**k)
        pi_x.append(nxt)
    for k in range(13):
        p1 = sp.Poly(sp.expand(pi_x[k].subs(x, 1)), q, domain='ZZ')
        assert p1 == C.pi(k), f"pi_kappa(1; q) != pi_kappa(v154) at kappa={k}"

    # Two-variable congruence mod (q)_M for 0 <= kappa <= 6, 1 <= M <= 6
    for kappa in range(7):
        for M in range(1, 7):
            mod = C.poch(M)
            # v_kappa^(M)(x; q) = q^kappa sum_{l=0}^{M-1} (q)_l q^{l+1} H_{kappa+l}(x; q)
            # Compare coefficient of each x^i (0 <= i <= kappa + M - 1) mod (q)_M
            pi_poly_x = sp.Poly(pi_x[kappa], x) if kappa > 0 else sp.Poly(0, x)
            for i in range(kappa + M):
                # [x^i] v_kappa^(M)(x; q)
                lhs = C._zero
                for l in range(M):
                    if i <= kappa + l:
                        lhs = lhs + C.poch(l) * C.qpow(kappa + l + 1) * C.qbin(kappa + l, i)
                if i < kappa:
                    rhs_p = sp.Poly(sp.expand(pi_poly_x.nth(i)), q, domain='ZZ')
                    _, rem = sp.div(lhs - rhs_p, mod)
                else:
                    n = i - kappa
                    shift = n * (n + 1) + kappa * n
                    diff = C.qpow(shift) * lhs - C.poch(n)
                    _, rem = sp.div(diff, mod)
                assert rem.is_zero, f"Lemma P340 (1) failed at kappa={kappa}, M={M}, i={i}"

    # Exact finite recurrence boundary terms for v_kappa^(M)(1; q) and G_kappa^(M)(q)
    for kappa in range(6):
        for M in range(1, 8):
            vk = lambda kk: C.w_trunc(kk, M) + C.pi(kk)
            lhs_v = vk(kappa + 2) - C.qpow(1) * vk(kappa + 1) - C.qpow(kappa + 2) * vk(kappa)
            rhs_v = C.qpow(kappa + 2) * (
                C.hq(kappa)
                - C.poch(M) * C.hq(kappa + M - 1)
                - C.poch(M) * C.qpow(kappa + M) * C.H1(kappa + M - 1)
            )
            assert lhs_v == rhs_v, f"Finite v_kappa recurrence failed at kappa={kappa}, M={M}"

            # G_kappa^(M) exact boundary term (multiply by q^{M*(M+kappa+1)})
            sh = M * (M + kappa + 1)
            def Gk_sh(kk):
                acc = C._zero
                for n in range(M):
                    acc = acc + C.poch(n) * C.qpow(sh - n * (n + 1) - kk * n)
                return acc
            lhs_G = Gk_sh(kappa + 2) - C.qpow(1) * Gk_sh(kappa + 1) - C.qpow(kappa + 2) * Gk_sh(kappa)
            rhs_G = -C.qpow(sh + kappa + 2) + C.poch(M) * C.qpow(kappa + 2)
            assert lhs_G == rhs_G, f"Finite G_kappa recurrence failed at kappa={kappa}, M={M}"

    print("  PASS: Lemma P340 verified (2-var congruence 0 <= kappa <= 6, M <= 6; pi_kappa(1; q) = pi_kappa to kappa=12; exact finite boundary terms).")


def check2_theorem_276(C):
    print("=== Check 2: Theorem 276 (u_{-kappa} Habiro congruences & factor-1 / factor-2 radial limits) ===")
    # Univariate congruences for 0 <= kappa <= 8, 1 <= M <= 12
    for kappa in range(9):
        for M in range(1, 13):
            mod = C.poch(M)
            sh = M * (M + kappa + 1)
            lhs = C.qpow(sh) * C.w_trunc(kappa, M)
            rhs = C._zero
            for n in range(M):
                rhs = rhs + C.poch(n) * C.qpow(sh - n * (n + 1) - kappa * n)
            _, rem = sp.div(lhs - rhs, mod)
            assert rem.is_zero, f"Theorem 276 (1) failed at kappa={kappa}, M={M}"

    # Numerical radial limits for kappa = 0..4 at zeta = 1, -1, exp(2pi i/3):
    # Check both |x| < 1 (x = 0.5 -> factor 1) and x = 1 (2 u_{-kappa} -> 2 G_kappa -> factor 2!)
    mp.mp.dps = 35
    for m, k_rot in [(1, 0), (2, 1), (3, 1)]:
        zeta = mp.exp(2j * mp.pi * k_rot / m)
        zp = [mp.mpc(1)]
        for j in range(1, m + 1):
            zp.append(zp[-1] * (1 - zeta**j))
        # Exact G_kappa(zeta) for kappa = 0..4
        G_z = [sum(zp[n] * zeta**(-n * (n + 1) - kappa * n) for n in range(m)) for kappa in range(5)]

        # Evaluate w_0(Q) = -2 P_1(Q) and w_1(Q) = -2 Q P_3(Q) at t = 0.005 via double sums,
        # then generate w_kappa(Q) = 2 u_{-kappa}(Q) for kappa = 2, 3, 4 by exact recurrence!
        # Wait: ALSO verify w_kappa(Q) directly from v_kappa(1; Q) - pi_kappa(Q) at t = 0.02!
        t = mp.mpf('0.005')
        Q = zeta * mp.exp(-t)
        ab_lim = int(50 / float(t)) + 50
        Mlim = ab_lim + 2 * m + 60
        Qpow = [mp.mpc(1)] * (Mlim + 2)
        for s in range(1, Mlim + 2):
            Qpow[s] = Qpow[s - 1] * Q
        tail = [mp.mpc(1)] * (Mlim + 2)
        for s in range(Mlim, 0, -1):
            tail[s] = (1 - Qpow[s]) * tail[s + 1]

        # Compute v_0(x; Q) at x = 0.5 and x = 1.0, and w_1(Q) = Q * (G_3(1; Q) - 1)
        def eval_G1(x_val):
            acc = mp.mpc(0)
            for a in range(1, ab_lim + 1):
                xa = x_val**(a - 1)
                if abs(x_val) < 1 and abs(xa) < mp.mpf('1e-30'):
                    break
                bmax = ab_lim // a + 1
                Qa = Qpow[a]
                Qab = Qa
                s_row = mp.mpc(0)
                for b in range(1, bmax + 1):
                    idx = a + b
                    s_row += Qab * (tail[idx] if idx <= Mlim else mp.mpc(1))
                    Qab *= Qa
                acc += xa * s_row
            return acc

        def eval_G3_minus_1():
            acc = -tail[1]
            for a in range(1, ab_lim + 1):
                bmax = ab_lim // a + 1
                Qa = Qpow[a]
                Qab = Qa
                for b in range(1, bmax + 1):
                    idx = a + b + 1
                    acc += Qab * (tail[idx] if idx <= Mlim else mp.mpc(1))
                    Qab *= Qa
            return acc

        wQ = [eval_G1(mp.mpf(1)), Q * eval_G3_minus_1()]
        for kappa in range(3):
            wQ.append(Q**(kappa + 2) * (wQ[kappa] - 2) + Q * wQ[kappa + 1])

        max_rel = mp.mpf(0)
        for kappa in range(5):
            rel = abs(wQ[kappa] - 2 * G_z[kappa]) / max(mp.mpf(1), abs(2 * G_z[kappa]))
            max_rel = max(max_rel, rel)
        assert max_rel < mp.mpf('0.18'), f"Factor-2 radial limit failed at m={m}: rel={max_rel}"

        # Check |x| < 1 (x = 0.5) for kappa = 0, 1, 2 via v_{k+1}(x; Q) = Q v_k(Qx; Q) + Qx v_k(x; Q)
        # Need v_0(x), v_0(Qx), v_0(Q^2 x)
        x0 = mp.mpf('0.5')
        v0_0 = eval_G1(x0)
        v0_1 = eval_G1(Q * x0)
        v0_2 = eval_G1(Q * Q * x0)
        v1_0 = Q * v0_1 + Q * x0 * v0_0
        v1_1 = Q * v0_2 + Q * (Q * x0) * v0_1
        v2_0 = Q * v1_1 + Q * x0 * v1_0

        # Compare against v_kappa^(m)(x0; zeta)
        def v_term_x(kk, xv):
            hz = [mp.mpc(1), 1 + xv]
            for nn in range(1, kk + m):
                hz.append((1 + xv) * hz[nn] - xv * (1 - zeta**nn) * hz[nn - 1])
            return zeta**kk * sum(zp[l] * zeta**(l + 1) * hz[kk + l] for l in range(m))

        err_x = max(
            abs(v0_0 - v_term_x(0, x0)),
            abs(v1_0 - v_term_x(1, x0)),
            abs(v2_0 - v_term_x(2, x0)),
        )
        assert err_x < mp.mpf('0.08'), f"|x|<1 radial limit failed at m={m}: err={err_x}"
        print(f"  m={m} (t=0.005): max rel err of 2 u_{{-kappa}} vs 2 G_kappa (kappa=0..4) = {mp.nstr(max_rel, 3)}; "
              f"max err at x=0.5 (kappa=0..2, factor 1) = {mp.nstr(err_x, 3)}")

    print("  PASS: Theorem 276 verified (Habiro congruences kappa <= 8, M <= 12; radial limits factor 1 for |x|<1 and factor 2 at x=1).")


def check3_lemma_p341(C):
    print("=== Check 3: Lemma P341 (two-variable Cohen/KZ congruences, exact quotient, & finite-product bound) ===")
    q = C.q

    # 1. Two-variable Cohen/KZ congruence and exact closed-form Cohen quotient for 1 <= M <= 8
    for M in range(1, 9):
        mod = C.poch(M)
        # Check [x^i] of sum_{n=0}^{M-1} (q)_n q^{n+1} (-xq)_n == (q)_i q^{-i(i+1)/2} mod (q)_M
        for i in range(M):
            lhs = C._zero
            for n in range(i, M):
                lhs = lhs + C.poch(n) * C.qpow(n + 1 + i * (i + 1) // 2) * C.qbin(n, i)
            sh = i * (i + 1) // 2
            _, rem = sp.div(C.qpow(sh) * lhs - C.poch(i), mod)
            assert rem.is_zero, f"2-var Cohen failed at M={M}, i={i}"

        # Exact closed-form Cohen quotient:
        # sigma^(M)(q^-1) + sigma*^(M)(q) = (q)_M * (q^{-M(M+1)/2} + 2 sum_{i=0}^{M-1} q^{i(i+1)/2} R_1(i, M))
        sh = M * (M + 1)
        sig_inv_sh = C.qpow(sh)
        for n in range(M):
            sig_inv_sh = sig_inv_sh + C.poch(n) * C.qpow(sh - (n + 1) * (n + 2) // 2)
        sig_star_sh = C._zero
        for n in range(M):
            sig_star_sh = sig_star_sh - sp.Poly(2, q, domain='ZZ') * C.qpow(sh + n + 1) * C.poch2(n)
        # Build R_1(i, M) * q^{i(i+1)} = sum_{j=0}^i ((q)_i/(q)_j) q^{j^2} [M; j]
        rhs_q = C.qpow(sh - M * (M + 1) // 2)
        for i in range(M):
            for j in range(i + 1):
                # (q)_i / (q)_j = prod_{r=j+1}^i (1 - q^r)
                quo_p, rem_p = sp.div(C.poch(i), C.poch(j))
                assert rem_p.is_zero
                exp = sh + i * (i + 1) // 2 - i * (i + 1) + j * j
                rhs_q = rhs_q + sp.Poly(2, q, domain='ZZ') * quo_p * C.qpow(exp) * C.qbin(M, j)
        assert sig_inv_sh + sig_star_sh == mod * rhs_q, f"Exact Cohen quotient identity failed at M={M}"

    # Kontsevich-Zagier at x = -1 for 1 <= M <= 16
    for M in range(1, 17):
        mod = C.poch(M)
        sh = M * (M + 1) // 2
        lhs = C._zero
        rhs = C._zero
        for n in range(M):
            lhs = lhs + C.qpow(sh + n + 1) * C.poch(n) * C.poch(n)
            sgn = -1 if (n % 2 == 1) else 1
            rhs = rhs + sp.Poly(sgn, q, domain='ZZ') * C.poch(n) * C.qpow(sh - n * (n + 1) // 2)
        _, rem = sp.div(lhs - rhs, mod)
        assert rem.is_zero, f"KZ congruence failed at M={M}"

    # 2. Uniform finite-product bound |(zeta e^{-t})_n| <= 2^{m-1} exp(2m/c_m) prod_{s=1}^{floor(n/m)} (1 - e^{-m^2 s t})
    tested = 0
    max_ratio = 0.0
    for m in range(1, 7):
        c_m = 1.0 if m <= 4 else math.sin(2.0 * math.pi / m)
        pref = (2.0 ** (m - 1)) * math.exp(2.0 * m / c_m)
        ks = [k for k in range(1, m + 1) if math.gcd(k, m) == 1][:2]
        for k_rot in ks:
            zeta = cmath.exp(2j * math.pi * k_rot / m)
            for t in [0.05, 0.01]:
                if m * t > 1.0:
                    continue
                qv = zeta * math.exp(-t)
                p = 1.0 + 0j
                bprod = 1.0
                for n in range(1, min(600, int(15.0 / t))):
                    p *= (1.0 - qv**n)
                    if n % m == 0:
                        s = n // m
                        bprod *= (1.0 - math.exp(-m * m * s * t))
                    rhs = pref * bprod
                    ratio = abs(p) / rhs
                    assert ratio <= 1.0 + 1e-12, f"Finite-product bound violated at m={m}, t={t}, n={n}: ratio={ratio}"
                    if ratio > max_ratio:
                        max_ratio = ratio
                    tested += 1

    # 3. Direct radial-limit check (factor 1!) for sigma, sigma*, and U(-1; q) at m = 1, 2, 3, 4
    for m, k_rot in [(1, 0), (2, 1), (3, 1), (4, 1)]:
        zeta = cmath.exp(2j * math.pi * k_rot / m)
        t = 0.002
        qv = zeta * math.exp(-t)
        # Terminating values
        zp = [1.0 + 0j]
        zp2 = [1.0 + 0j]
        for j in range(1, m + 1):
            zp.append(zp[-1] * (1.0 - zeta**j))
            zp2.append(zp2[-1] * (1.0 - zeta**(2 * j)))
        sig_term = 1.0 + sum(((-1)**n) * (zeta**(n + 1)) * zp[n] for n in range(m))
        sig_star_term = -2.0 * sum((zeta**(n + 1)) * zp2[n] for n in range(m))
        U_term = sum((zeta**(n + 1)) * (zp[n]**2) for n in range(m))
        # Direct radial sums at q = zeta e^{-t}
        Nlim = int(25.0 / t)
        p1, p2 = 1.0 + 0j, 1.0 + 0j
        sig_rad, sig_star_rad, U_rad = 1.0 + 0j, 0j, 0j
        qn = qv
        for n in range(Nlim):
            sig_rad += ((-1)**n) * qn * p1
            sig_star_rad += -2.0 * qn * p2
            U_rad += qn * p1 * p1
            p1 *= (1.0 - qn)
            p2 *= (1.0 - qn * qn)
            qn *= qv
        assert abs(sig_rad - sig_term) < 0.25, f"sigma radial mismatch m={m}"
        assert abs(sig_star_rad - sig_star_term) < 0.25, f"sigma* radial mismatch m={m}"
        assert abs(U_rad - U_term) < 0.25, f"U(-1) radial mismatch m={m}"
    print(f"  PASS: Two-variable Cohen/KZ & exact Cohen quotient verified (M <= 8, KZ M <= 16);")
    print(f"        Finite-product bound verified at {tested} points (max ratio {max_ratio:.4e} <= 1); factor-1 limits of sigma, sigma*, U(-1) confirmed.")


def check4_theorem_277(C):
    print("=== Check 4: Theorem 277 (second-family lattice sequence V_{-kappa} mod (q^2; q^2)_M & factor-1 radial limits) ===")
    # Habiro congruences 2 V_{-kappa}^(M) == 2 F_{-kappa}^(M) mod (q^2; q^2)_M for 0 <= kappa <= 8, 1 <= M <= 8
    for kappa in range(9):
        for M in range(1, 9):
            mod = C.poch2(M)
            sh = M * (M + kappa + 2)
            lhs = C.qpow(sh) * C.V2_trunc(kappa, M)
            rhs = C._zero
            for n in range(M):
                rhs = rhs + sp.Poly(2, C.q, domain='ZZ') * C.poch2(n) * C.qpow(sh - n * (n + 1) - kappa * n)
            _, rem = sp.div(lhs - rhs, mod)
            assert rem.is_zero, f"Theorem 277 (1) failed at kappa={kappa}, M={M}"

    # Numerical factor-1 radial limits V_{-kappa}(zeta e^{-t}) -> F_{-kappa}(zeta) = V_{-kappa}^term(zeta)
    for m, k_rot in [(1, 0), (2, 1), (3, 1), (4, 1)]:
        zeta = cmath.exp(2j * math.pi * k_rot / m)
        zp2 = [1.0 + 0j]
        for j in range(1, m + 1):
            zp2.append(zp2[-1] * (1.0 - zeta**(2 * j)))
        F_z = [sum(zp2[n] * zeta**(-n * (n + 1) - kappa * n) for n in range(m)) for kappa in range(5)]

        errs = []
        for t in [0.01, 0.002]:
            Q = zeta * math.exp(-t)
            Nlim = int(25.0 / t)
            # V_0(Q) = sum_{n>=0} Q^{2n+2} (Q^4; Q^4)_n
            V0, p4, q2 = 0j, 1.0 + 0j, Q * Q
            qpow = q2
            for n in range(Nlim):
                V0 += qpow * p4
                p4 *= (1.0 - qpow * qpow)
                qpow *= q2
            # V_{-1}(Q) = -1/2 Q (1 - sum_{n>=0} Q^{n+1} (-Q; -Q)_n)
            s_neg, pneg, mq = 0j, 1.0 + 0j, -Q
            qp = Q
            mqp = mq
            for n in range(Nlim):
                s_neg += qp * pneg
                pneg *= (1.0 - mqp)
                qp *= Q
                mqp *= mq
            V1 = -0.5 * Q * (1.0 - s_neg)
            VQ = [V0, V1]
            for kk in range(3):
                VQ.append((Q * Q + Q**(kk + 2)) * VQ[kk] - Q**(kk + 2))
            errs.append(max(abs(VQ[kk] - F_z[kk]) for kk in range(5)))
        assert errs[1] < errs[0] and errs[1] < 0.35, f"V_{{-kappa}} radial limit failed at m={m}: {errs}"
        print(f"  m={m}: max |V_{{-kappa}}(zeta e^-t) - F_{{-kappa}}(zeta)| (kappa=0..4): t=0.01 -> {errs[0]:.3e}, t=0.002 -> {errs[1]:.3e}")
    print("  PASS: Theorem 277 verified (mod (q^2; q^2)_M for kappa <= 8, M <= 8; factor-1 radial limits confirmed).")


def gen_nondec_tuples(length, upper, low=0):
    if length == 0:
        yield ()
        return
    for v in range(low, upper + 1):
        for rest in gen_nondec_tuples(length - 1, upper, v):
            yield (v,) + rest


def check5_theorem_278_first_family(C):
    print("=== Check 5: Theorem 278 (1) (BLR first family F_1, F_3 for k = 2, 3 mod (q)_M) ===")
    cases = [(2, 5), (3, 4)]  # (k, Mmax)
    for k, Mmax in cases:
        for ell in range(1, k + 1):
            for M in range(1, Mmax + 1):
                mod = C.poch(M)
                # --- F_1 (b = 0) ---
                # Use common shift S to work purely in Z[q]
                S = (M + 2 * k * M) ** 2 + 20
                lhs1 = C._zero
                rhs1 = C._zero
                for tup in gen_nondec_tuples(k - 1, M - 1):
                    cs = []
                    s = 0
                    for idx, nr in enumerate(tup, start=1):
                        s += 2 * nr + (1 if idx < ell else 0)
                        cs.append(s)
                    m = tup[-1]
                    c = cs[-1]
                    assert c >= m
                    exp0 = -sum(nr * nr + nr for nr in tup) - sum((tup[i + 1] - tup[i]) * cs[i] for i in range(k - 2)) + m * c
                    pref = C._one
                    for i in range(k - 2):
                        pref = pref * C.qbin(tup[i + 1] - tup[i] + cs[i], cs[i])
                    # Inner j-sum with w_{c-j}^{(M+c)}, shifted by m*c to keep exponents >= 0
                    in_sh = m * c + 10
                    inner = C._zero
                    for j in range(c + 1):
                        sgn = -1 if (j % 2 == 1) else 1
                        e = in_sh + j * (j - 1) // 2 + (1 - m) * j
                        inner = inner + sp.Poly(sgn, C.q, domain='ZZ') * C.qbin(c, j) * C.qpow(e) * C.w_trunc(c - j, M + c)
                    quo, rem = sp.div(inner, C.poch(c))
                    assert rem.is_zero, f"(q)_{c} failed to divide F1 inner at k={k}, ell={ell}, M={M}, tup={tup}"
                    lhs1 = lhs1 + C.qpow(S + exp0 - in_sh) * pref * quo
                    for n in range(m, M):
                        e_rhs = S + exp0 - n * (n + 1) - n * c
                        rhs1 = rhs1 + C.poch(n) * C.qpow(e_rhs) * pref * C.qbin(n - m + c, c)
                _, rem1 = sp.div(lhs1 - rhs1, mod)
                assert rem1.is_zero, f"F1 congruence failed at k={k}, ell={ell}, M={M}"

                # --- F_3 (b = 1) ---
                lhs3 = C._zero
                rhs3 = C._zero
                for tup in gen_nondec_tuples(k - 1, M):
                    cs = []
                    s = 0
                    valid = True
                    for idx, nr in enumerate(tup, start=1):
                        s += 2 * nr + (1 if idx < ell else 0) - 1
                        if s < 0:
                            valid = False
                            break
                        cs.append(s)
                    if not valid:
                        continue
                    m = tup[-1]
                    c = cs[-1]
                    assert c >= m
                    exp0 = -sum(nr * nr for nr in tup) - sum((tup[i + 1] - tup[i]) * cs[i] for i in range(k - 2)) + m * c
                    pref = C._one
                    for i in range(k - 2):
                        pref = pref * C.qbin(tup[i + 1] - tup[i] + cs[i], cs[i])
                    in_sh = m * c + c + 10
                    inner = C._zero
                    for j in range(c + 1):
                        sgn = -1 if (j % 2 == 1) else 1
                        e = in_sh + j * (j - 1) // 2 + (1 - m) * j + j - c - 1
                        inner = inner + sp.Poly(sgn, C.q, domain='ZZ') * C.qbin(c, j) * C.qpow(e) * C.w_trunc(c + 1 - j, M + c)
                    quo, rem = sp.div(inner, C.poch(c))
                    assert rem.is_zero, f"(q)_{c} failed to divide F3 inner at k={k}, ell={ell}, M={M}, tup={tup}"
                    lhs3 = lhs3 - C.qpow(S + exp0 - in_sh) * pref * quo
                    for n in range(max(1, m), M + 1):
                        e_rhs = S + exp0 - n * n - n * c
                        rhs3 = rhs3 - C.poch(n - 1) * C.qpow(e_rhs) * pref * C.qbin(n - m + c, c)
                _, rem3 = sp.div(lhs3 - rhs3, mod)
                assert rem3.is_zero, f"F3 congruence failed at k={k}, ell={ell}, M={M}"
        print(f"  PASS: k={k} (all ell=1..{k}, 1 <= M <= {Mmax}): exact (q)_c divisibility and Habiro congruences for both F_1 and F_3.")


def check6_theorem_278_second_family(C):
    print("=== Check 6: Theorem 278 (2) (BLR second family F_2, F_4 for k = 2, 3 mod (q^2; q^2)_M) ===")
    cases = [(2, 4), (3, 3)]  # (k, Mmax)
    for k, Mmax in cases:
        for ell in range(1, k + 1):
            for M in range(1, Mmax + 1):
                mod = C.poch2(M)
                S = (M + 2 * k * M) ** 2 + 30
                # --- F_2 (b = 0) ---
                lhs2 = C._zero
                rhs2 = C._zero
                for tup in gen_nondec_tuples(k - 1, M - 1):
                    cs = []
                    s = 0
                    for idx, nr in enumerate(tup, start=1):
                        s += 2 * nr + (1 if idx < ell else 0)
                        cs.append(s)
                    m = tup[-1]
                    c = cs[-1]
                    exp0 = -sum(nr * nr + nr for nr in tup) - sum((tup[i + 1] - tup[i]) * cs[i] for i in range(k - 2)) + m * c
                    pref = C._one
                    for i in range(k - 2):
                        pref = pref * C.qbin(tup[i + 1] - tup[i] + cs[i], cs[i])
                    in_sh = m * c + 10
                    inner = C._zero
                    for j in range(c + 1):
                        sgn = -1 if (j % 2 == 1) else 1
                        e = in_sh + j * (j - 1) // 2 + (1 - m) * j
                        inner = inner + sp.Poly(sgn, C.q, domain='ZZ') * C.qbin(c, j) * C.qpow(e) * C.V2_trunc(c - j, M + c)
                    quo, rem = sp.div(inner, C.poch(c))
                    assert rem.is_zero, f"(q)_{c} failed to divide F2 inner at k={k}, ell={ell}, M={M}, tup={tup}"
                    lhs2 = lhs2 + C.qpow(S + exp0 - in_sh) * pref * quo
                    for n in range(m, M):
                        e_rhs = S + exp0 - n * (n + 1) - n * c
                        rhs2 = rhs2 + sp.Poly(2, C.q, domain='ZZ') * C.poch2(n) * C.qpow(e_rhs) * pref * C.qbin(n - m + c, c)
                _, rem2 = sp.div(lhs2 - rhs2, mod)
                assert rem2.is_zero, f"F2 congruence failed at k={k}, ell={ell}, M={M}"

                # --- F_4 (b = 1) ---
                lhs4 = C._zero
                rhs4 = C._zero
                for tup in gen_nondec_tuples(k - 1, M):
                    cs = []
                    s = 0
                    valid = True
                    for idx, nr in enumerate(tup, start=1):
                        s += 2 * nr + (1 if idx < ell else 0) - 1
                        if s < 0:
                            valid = False
                            break
                        cs.append(s)
                    if not valid:
                        continue
                    m = tup[-1]
                    c = cs[-1]
                    exp0 = -sum(nr * nr for nr in tup) - sum((tup[i + 1] - tup[i]) * cs[i] for i in range(k - 2)) + m * c
                    pref = C._one
                    for i in range(k - 2):
                        pref = pref * C.qbin(tup[i + 1] - tup[i] + cs[i], cs[i])
                    in_sh = m * c + c + 10
                    inner = C._zero
                    for j in range(c + 1):
                        sgn = -1 if (j % 2 == 1) else 1
                        e = in_sh + j * (j - 1) // 2 + (1 - m) * j + j - c - 1
                        inner = inner + sp.Poly(sgn, C.q, domain='ZZ') * C.qbin(c, j) * C.qpow(e) * C.V2_trunc(c + 1 - j, M + c)
                    quo, rem = sp.div(inner, C.poch(c))
                    assert rem.is_zero, f"(q)_{c} failed to divide F4 inner at k={k}, ell={ell}, M={M}, tup={tup}"
                    lhs4 = lhs4 - C.qpow(S + exp0 - in_sh) * pref * quo
                    for n in range(max(1, m), M + 1):
                        e_rhs = S + exp0 - n * n - n * c
                        rhs4 = rhs4 - sp.Poly(2, C.q, domain='ZZ') * C.poch2(n - 1) * C.qpow(e_rhs) * pref * C.qbin(n - m + c, c)
                _, rem4 = sp.div(lhs4 - rhs4, mod)
                assert rem4.is_zero, f"F4 congruence failed at k={k}, ell={ell}, M={M}"
        print(f"  PASS: k={k} (all ell=1..{k}, 1 <= M <= {Mmax}): exact (q)_c divisibility and mod (q^2; q^2)_M congruences for both F_2 and F_4.")


def main():
    t0 = time.time()
    C = QPolyCache()
    check1_lemma_p340(C)
    check2_theorem_276(C)
    check3_lemma_p341(C)
    check4_theorem_277(C)
    check5_theorem_278_first_family(C)
    check6_theorem_278_second_family(C)
    elapsed = time.time() - t0
    print(f"\nALL 6 CHECKS PASSED in {elapsed:.2f}s.")


if __name__ == '__main__':
    main()
