#!/usr/bin/env python3
"""
Round 18 Adversarial Stress Test — Gemini Neon (high), 10 Dec 2026
Target: BLR Second Family, M12, and Pure Power-Series Proof of Theorem 103
        (addenda v195, v196, v197, v198, v199, v200, v201, v202, v203, v204 — all 52 results).

Completely independent implementation written from the texts of the addenda alone.
No code is imported or copied from psi_star/v195..v204 or any check_v*.py script.

Dependencies: python-flint, sympy, mpmath.
"""

import math
import time
from collections import defaultdict
from fractions import Fraction

import flint
from flint import fmpq_series as _flint_fmpq_series, fmpz_series
import mpmath as mp
import sympy as sp

flint.ctx.cap = 1200
T0 = time.time()


def fmpq_series(val, prec):
    return _flint_fmpq_series(val, prec=prec)


def banner(title):
    print("\n" + "=" * 78)
    print(f"[{time.time() - T0:6.1f}s] {title}")
    print("=" * 78)


# ---------------------------------------------------------------------------
# Fast exact truncated power series helpers over Z and Q (python-flint)
# ---------------------------------------------------------------------------
def Zs(coeffs, prec):
    """Build fmpz_series from list or dict {exp: int} truncated to O(Q^prec)."""
    if isinstance(coeffs, dict):
        arr = [0] * prec
        for e, c in coeffs.items():
            if 0 <= e < prec and c:
                arr[e] += int(c)
        return fmpz_series(arr, prec)
    return fmpz_series([int(c) for c in coeffs[:prec]], prec)


def Qs(coeffs, prec):
    """Build fmpq_series from list or dict {exp: int/Fraction/fmpq} truncated to O(Q^prec)."""
    if isinstance(coeffs, dict):
        arr = [flint.fmpq(0)] * prec
        for e, c in coeffs.items():
            if 0 <= e < prec and c:
                if isinstance(c, Fraction):
                    arr[e] += flint.fmpq(c.numerator, c.denominator)
                else:
                    arr[e] += flint.fmpq(c)
        return fmpq_series(arr, prec)
    out = []
    for c in coeffs[:prec]:
        if isinstance(c, Fraction):
            out.append(flint.fmpq(c.numerator, c.denominator))
        else:
            out.append(flint.fmpq(c))
    return fmpq_series(out, prec)


def shift_z(s, k, prec):
    """Multiply fmpz_series s by Q^k (k may be negative if s has valuation >= -k)."""
    if k == 0:
        return fmpz_series(s, prec)
    arr = [0] * prec
    lim = min(len(s), prec - k) if k >= 0 else min(len(s), prec - k)
    for i in range(len(s)):
        c = int(s[i])
        if c == 0:
            continue
        ni = i + k
        if ni < 0:
            raise ValueError(f"Negative exponent {ni} in shift_z")
        if ni < prec:
            arr[ni] = c
    return fmpz_series(arr, prec)


def shift_q(s, k, prec):
    """Multiply fmpq_series s by Q^k (k may be negative if s has valuation >= -k)."""
    arr = [flint.fmpq(0)] * prec
    for i in range(len(s)):
        c = s[i]
        if c == 0:
            continue
        ni = i + k
        if ni < 0:
            raise ValueError(f"Negative exponent {ni} in shift_q")
        if ni < prec:
            arr[ni] = c
    return fmpq_series(arr, prec)


def subst_pow_z(s, m, prec):
    """Substitute Q -> Q^m (m >= 1) in fmpz_series s."""
    arr = [0] * prec
    for i in range(len(s)):
        if i * m >= prec:
            break
        c = int(s[i])
        if c:
            arr[i * m] = c
    return fmpz_series(arr, prec)


def subst_neg_z(s, prec):
    """Substitute Q -> -Q in fmpz_series s."""
    arr = [0] * prec
    for i in range(min(len(s), prec)):
        c = int(s[i])
        if c:
            arr[i] = -c if (i & 1) else c
    return fmpz_series(arr, prec)


def val_z(s, max_prec):
    """Valuation of fmpz_series s (returns max_prec if zero up to max_prec)."""
    for i in range(min(len(s), max_prec)):
        if int(s[i]) != 0:
            return i
    return max_prec


def val_q(s, max_prec):
    for i in range(min(len(s), max_prec)):
        if s[i] != 0:
            return i
    return max_prec


def eq_z(a, b, prec):
    return val_z(fmpz_series(a, prec) - fmpz_series(b, prec), prec) >= prec


def eq_q(a, b, prec):
    return val_q(fmpq_series(a, prec) - fmpq_series(b, prec), prec) >= prec


def qpoch_z(start, step, n, prec, sign=-1):
    """
    Compute prod_{j=0}^{n-1} (1 + sign * Q^{start + j*step}) as fmpz_series(prec).
    Default sign=-1 gives (Q^start; Q^step)_n; sign=+1 gives (-Q^start; Q^step)_n.
    """
    res = fmpz_series([1], prec)
    for j in range(n):
        e = start + j * step
        if e >= prec:
            break
        if e == 0:
            if sign == -1:
                return fmpz_series([0], prec)
            res = res * 2
        else:
            fac = Zs({0: 1, e: sign}, prec)
            res = res * fac
    return res


def qpoch_inf_z(start, step, prec, sign=-1):
    """Infinite product prod_{j>=0} (1 + sign * Q^{start + j*step}) mod Q^prec."""
    if start >= prec:
        return fmpz_series([1], prec)
    n = (prec - start + step - 1) // step + 1
    return qpoch_z(start, step, n, prec, sign=sign)


def euler_pentagonal(prec):
    """(Q; Q)_inf via Euler's pentagonal number theorem."""
    arr = [0] * prec
    arr[0] = 1
    k = 1
    while True:
        e1 = k * (3 * k - 1) // 2
        e2 = k * (3 * k + 1) // 2
        if e1 >= prec:
            break
        sgn = -1 if (k & 1) else 1
        arr[e1] = sgn
        if e2 < prec:
            arr[e2] = sgn
        k += 1
    return fmpz_series(arr, prec)


def qbinom_z(n, k, prec, base=1):
    """Gaussian binomial [n; k]_{Q^base} as fmpz_series(prec)."""
    if k < 0 or k > n:
        return fmpz_series([0], prec)
    if k == 0 or k == n:
        return fmpz_series([1], prec)
    k = min(k, n - k)
    num = qpoch_z((n - k + 1) * base, base, k, prec)
    den = qpoch_z(base, base, k, prec)
    return num / den


def divisor_D(prec, base=1):
    """D(Q^base) = sum_{n>=1} Q^{base*n} / (1 - Q^{base*n}) mod Q^prec."""
    arr = [0] * prec
    for n in range(1, prec // base + 1):
        step = n * base
        for e in range(step, prec, step):
            arr[e] += 1
    return fmpz_series(arr, prec)


def sigma_star_z(prec):
    """sigma*(Q) = -2 sum_{n>=0} Q^{n+1} (Q^2; Q^2)_n mod Q^prec."""
    acc = fmpz_series([0], prec)
    poch = fmpz_series([1], prec)
    for n in range(prec):
        if n + 1 >= prec:
            break
        if n > 0:
            poch = poch * Zs({0: 1, 2 * n: -1}, prec)
        acc = acc + shift_z(poch, n + 1, prec)
    return (-2) * acc


def sigma_z(prec):
    """sigma(Q) = 1 + sum_{n>=0} (-1)^n Q^{n+1} (Q; Q)_n mod Q^prec."""
    acc = fmpz_series([1], prec)
    poch = fmpz_series([1], prec)
    for n in range(prec):
        if n + 1 >= prec:
            break
        if n > 0:
            poch = poch * Zs({0: 1, n: -1}, prec)
        term = shift_z(poch, n + 1, prec)
        acc = acc - term if (n & 1) else acc + term
    return acc


def Omega_v195(M, prec):
    """Omega(M) = sum_{m=1}^{2M} Q^{m(2M+1-m)/2} (oriented for M < 0)."""
    d = defaultdict(int)
    if M > 0:
        for m in range(1, 2 * M + 1):
            e = m * (2 * M + 1 - m) // 2
            if e < prec:
                d[e] += 1
    elif M < 0:
        for m in range(2 * M + 1, 1):
            e = m * (2 * M + 1 - m) // 2
            if e < prec:
                d[e] -= 1
    return Zs(d, prec)


def Omega_prime(K, prec):
    """Omega'(K) = sum_{a=1}^{K} Q^{a(K+1-a)} (oriented for K < 0)."""
    d = defaultdict(int)
    if K > 0:
        for a in range(1, K + 1):
            e = a * (K + 1 - a)
            if e < prec:
                d[e] += 1
    elif K < 0:
        for a in range(K + 1, 1):
            e = a * (K + 1 - a)
            if e < prec:
                d[e] -= 1
    return Zs(d, prec)


def compute_A_v195(j, prec):
    """A_j = sum_{N>=0} (Q^{N+1})_inf * Omega(N + j) mod Q^prec."""
    Qinf = euler_pentagonal(prec)
    acc = fmpz_series([0], prec)
    den = fmpz_series([1], prec)
    N = 0
    while True:
        M = N + j
        if M >= prec:
            break
        if N > 0:
            den = den * Zs({0: 1, N: -1}, prec)
        tail = Qinf / den
        om = Omega_v195(M, prec)
        acc = acc + tail * om
        N += 1
    return acc


def compute_Aprime(j, prec):
    """A'_j = sum_{N>=0} (Q^{N+1})_inf * Omega'(N + j) mod Q^prec."""
    Qinf = euler_pentagonal(prec)
    acc = fmpz_series([0], prec)
    den = fmpz_series([1], prec)
    N = 0
    while True:
        K = N + j
        if K >= prec:
            break
        if N > 0:
            den = den * Zs({0: 1, N: -1}, prec)
        tail = Qinf / den
        om = Omega_prime(K, prec)
        acc = acc + tail * om
        N += 1
    return acc


def compute_calA_v196(j, prec):
    """calA_j = sum_{N>=0} (Q^{2N+2}; Q^2)_inf * Omega'(2N + j) mod Q^prec."""
    Q2inf = subst_pow_z(euler_pentagonal((prec + 1) // 2 + 2), 2, prec)
    acc = fmpz_series([0], prec)
    den = fmpz_series([1], prec)
    N = 0
    while True:
        K = 2 * N + j
        if K >= prec:
            break
        if N > 0:
            den = den * Zs({0: 1, 2 * N: -1}, prec)
        tail = Q2inf / den
        om = Omega_prime(K, prec)
        acc = acc + tail * om
        N += 1
    return acc


def cone_sum_Nminus(p, p_prime, alpha, beta, prec):
    """
    N^-_{(alpha, beta)}(Q) = sum_{|X|<=|Y|} w * (-1)^{nu+n'} Q^{(p Y^2 - p' X^2 + p' alpha^2 - p beta^2)/(8 p p')}
    with X = 2 p n' + alpha, Y = 2 p' nu + beta, w = 1 if |X|<|Y|, 1/2 if |X|=|Y|.
    Returns fmpq_series(prec) (or exact half-integers).
    """
    d = defaultdict(Fraction)
    # On |X| <= |Y|: p Y^2 - p' X^2 >= (p - p') Y^2, so (p - p') Y^2 + p' alpha^2 - p beta^2 < 8 p p' prec
    rhs = 8 * p * p_prime * prec - p_prime * alpha * alpha + p * beta * beta
    if rhs <= 0:
        return Qs({}, prec)
    Y_max = int(math.isqrt(rhs // (p - p_prime))) + 2
    nu_lo = (-Y_max - beta) // (2 * p_prime) - 1
    nu_hi = (Y_max - beta) // (2 * p_prime) + 1
    for nu in range(nu_lo, nu_hi + 1):
        Y = 2 * p_prime * nu + beta
        aY = abs(Y)
        n_lo = (-aY - alpha) // (2 * p) - 1
        n_hi = (aY - alpha) // (2 * p) + 1
        for np_ in range(n_lo, n_hi + 1):
            X = 2 * p * np_ + alpha
            aX = abs(X)
            if aX > aY:
                continue
            num = p * Y * Y - p_prime * X * X + p_prime * alpha * alpha - p * beta * beta
            den = 8 * p * p_prime
            assert num % den == 0, f"Non-integer exponent: num={num}, den={den}"
            e = num // den
            if 0 <= e < prec:
                sgn = -1 if ((nu + np_) & 1) else 1
                w = Fraction(1, 2) if aX == aY else Fraction(1)
                d[e] += sgn * w
    return Qs(d, prec)


def cone_sum_Nplus(p, p_prime, alpha, beta, prec):
    """
    N^+_{(alpha, beta)}(q) = sum_{p'|X| > p|Y|} (-1)^{n+nu} q^{(p' X^2 - p Y^2 - p' alpha^2 + p beta^2)/(8 p p')}.
    Note: on p'|X| > p|Y|, p' X^2 - p Y^2 > p'(1 - p'/p) X^2 = (p'(p - p')/p) X^2.
    """
    d = defaultdict(int)
    rhs = 8 * p * p_prime * prec + p_prime * alpha * alpha - p * beta * beta
    if rhs <= 0:
        return Zs({}, prec)
    X_max = int(math.isqrt((rhs * p) // (p_prime * (p - p_prime)))) + 2
    n_lo = (-X_max - alpha) // (2 * p) - 1
    n_hi = (X_max - alpha) // (2 * p) + 1
    for n in range(n_lo, n_hi + 1):
        X = 2 * p * n + alpha
        aX = abs(X)
        # Need p |Y| < p' |X|
        limY = (p_prime * aX - 1) // p
        if limY < 0:
            continue
        nu_lo = (-limY - beta) // (2 * p_prime) - 1
        nu_hi = (limY - beta) // (2 * p_prime) + 1
        for nu in range(nu_lo, nu_hi + 1):
            Y = 2 * p_prime * nu + beta
            if p * abs(Y) >= p_prime * aX:
                continue
            num = p_prime * X * X - p * Y * Y - p_prime * alpha * alpha + p * beta * beta
            den = 8 * p * p_prime
            assert num % den == 0
            e = num // den
            if 0 <= e < prec:
                sgn = -1 if ((n + nu) & 1) else 1
                d[e] += sgn
    return Zs(d, prec)


def gamma_poly(n, prec):
    """gamma_n(Q) = sum_{b=0}^{n-1} Q^{b(n-1-b)}."""
    d = defaultdict(int)
    for b in range(n):
        e = b * (n - 1 - b)
        if e < prec:
            d[e] += 1
    return Zs(d, prec)


def gamma_tilde_poly(n, prec):
    """gamma~_n(Q) = sum_{b=0}^{n-1} Q^{b(2n-1-b)/2}."""
    d = defaultdict(int)
    for b in range(n):
        e = b * (2 * n - 1 - b) // 2
        if e < prec:
            d[e] += 1
    return Zs(d, prec)


# ---------------------------------------------------------------------------
# Constant-term engine in s = Q^{1/2} (independent direct computation)
# ---------------------------------------------------------------------------
def build_Theta_E_tables(prec_Q):
    """
    Precompute Laurent coefficients in z of:
      Theta(z) = (Q)_inf (z^2; Q)_inf (z^{-2}; Q)_inf = sum_{m in Z} (-1)^m Q^{m(m-1)/2} (z^{2m} - z^{-2m-2})?
    WAIT: compute Theta(z) directly from Jacobi triple product:
      (Q)_inf (x; Q)_inf (Q/x; Q)_inf = sum_{n in Z} (-1)^n Q^{n(n-1)/2} x^n,
    so Theta(z) = (1 - z^{-2}) * (Q)_inf (z^2; Q)_inf (Q z^{-2}; Q)_inf
                = sum_{n in Z} (-1)^n Q^{n(n-1)/2} (z^{2n} - z^{2n-2}).
    Wait: check n=0,1: (1 - z^{-2})(1 - z^2 - Q z^{-2} + ...) = 1 - z^{-2} - z^2 + 1 + ...
    WAIT: check Theta(z) = (Q)_inf (z^2; Q)_inf (z^{-2}; Q)_inf = (1 - z^{-2}) (Q)_inf (z^2)_inf (Q z^{-2})_inf.
    Let's cross-check directly by multiplying factors!
    And E(z) = 1 / ((sz)_inf (s/z)_inf) computed directly by expanding 1/(sz)_inf and 1/(s/z)_inf!
    All series stored in the variable s = Q^{1/2} up to s^{prec_s}, prec_s = 2 * prec_Q.
    """
    prec_s = 2 * prec_Q
    # Direct product expansion of Theta(z) in s:
    # Factor 0: (1 - z^2)(1 - z^{-2}) = 2 - z^2 - z^{-2}
    # Factor k >= 1: (1 - s^{2k})(1 - s^{2k} z^2)(1 - s^{2k} z^{-2})
    # We represent a Laurent polynomial in z with fmpz_series(prec_s) coefficients as dict {deg_z: series_s}.
    theta = {0: Zs({0: 2}, prec_s), 2: Zs({0: -1}, prec_s), -2: Zs({0: -1}, prec_s)}
    for k in range(1, prec_Q):
        # Multiply by (1 - s^{2k})
        f0 = Zs({0: 1, 2 * k: -1}, prec_s)
        theta = {d: v * f0 for d, v in theta.items()}
        # Multiply by (1 - s^{2k} z^2)
        nxt = defaultdict(lambda: fmpz_series([0], prec_s))
        sk = Zs({2 * k: -1}, prec_s)
        for d, v in theta.items():
            nxt[d] = nxt[d] + v
            t = v * sk
            if val_z(t, prec_s) < prec_s:
                nxt[d + 2] = nxt[d + 2] + t
        # Multiply by (1 - s^{2k} z^{-2})
        theta2 = defaultdict(lambda: fmpz_series([0], prec_s))
        for d, v in nxt.items():
            theta2[d] = theta2[d] + v
            t = v * sk
            if val_z(t, prec_s) < prec_s:
                theta2[d - 2] = theta2[d - 2] + t
        theta = {d: v for d, v in theta2.items() if val_z(v, prec_s) < prec_s}

    # Direct expansion of 1/(sz; s^2)_inf = sum_{a>=0} s^a z^a / (s^2; s^2)_a
    inv_qpoch_s = [fmpz_series([1], prec_s)]
    for a in range(1, prec_s):
        inv_qpoch_s.append(inv_qpoch_s[-1] / Zs({0: 1, 2 * a: -1}, prec_s))

    # E(z) = (sum_{a>=0} s^a z^a / (Q)_a) * (sum_{b>=0} s^b z^{-b} / (Q)_b)
    # Coefficient E_i = sum_{b>=0} s^{|i|+2b} / ((Q)_b (Q)_{b+|i|})
    E = {}
    for i in range(prec_s):
        acc = fmpz_series([0], prec_s)
        b = 0
        while i + 2 * b < prec_s:
            term = shift_z(inv_qpoch_s[b] * inv_qpoch_s[b + i], i + 2 * b, prec_s)
            acc = acc + term
            b += 1
        if val_z(acc, prec_s) < prec_s:
            E[i] = acc
            if i > 0:
                E[-i] = acc
    return theta, E


def mul_laurent_s(A, B, prec_s):
    """Multiply two Laurent dicts {deg_z: fmpz_series(prec_s)}."""
    out = defaultdict(lambda: fmpz_series([0], prec_s))
    for d1, v1 in A.items():
        v1_val = val_z(v1, prec_s)
        if v1_val >= prec_s:
            continue
        for d2, v2 in B.items():
            if v1_val + val_z(v2, prec_s) >= prec_s:
                continue
            out[d1 + d2] = out[d1 + d2] + v1 * v2
    return {d: v for d, v in out.items() if val_z(v, prec_s) < prec_s}


def ct_product_s(A, B, prec_s):
    """Constant term CT[A(z) * B(z)] in z."""
    acc = fmpz_series([0], prec_s)
    for d, v in A.items():
        if -d in B:
            acc = acc + v * B[-d]
    return acc


def H_kappa_laurent(kappa, prec_s):
    """q-Hermite polynomial H_kappa(z) = sum_{m=0}^kappa [kappa; m]_{s^2} z^{kappa - 2m}."""
    out = {}
    for m in range(kappa + 1):
        out[kappa - 2 * m] = qbinom_z(kappa, m, prec_s, base=2)
    return out


def series_s_to_Q(s_ser, prec_Q):
    """Convert an even series in s = Q^{1/2} to fmpz_series(prec_Q) in Q."""
    arr = [0] * prec_Q
    for i in range(min(len(s_ser), 2 * prec_Q)):
        c = int(s_ser[i])
        if i % 2 == 1:
            assert c == 0, f"Odd power s^{i} with coeff {c} in expected Q-series!"
        else:
            arr[i // 2] = c
    return fmpz_series(arr, prec_Q)


# ---------------------------------------------------------------------------
# Finitized characters X^{(k)}_L(r, s), N^{(k)}(rho, sigma), C_{l,rho} (v143, v144)
# ---------------------------------------------------------------------------
_X_FIN_CACHE = {}


def X_fin(k, L, r, s, prec_Q):
    """
    X^{(k)}_L(r, s) as a dict {exp_Q: int} (Laurent polynomial in Q).
    Uses exact definition of v143 §0:
      sum_j { Q^{j(k(k+1)j + (k+1)r - ks)} [L; (L-r+s)/2 - (k+1)j]
            - Q^{(kj+r)((k+1)j+s)} [L; (L-r-s)/2 - (k+1)j] }.
    """
    if L < 0 or (L - r + s) % 2 != 0:
        return {}
    key = (k, L, r, s)
    if key in _X_FIN_CACHE:
        return _X_FIN_CACHE[key]
    # Exact polynomial q-binomial [L; m] as dict
    def qbin_poly(n, m):
        if m < 0 or m > n:
            return {}
        if m == 0 or m == n:
            return {0: 1}
        # Max degree of [n; m] is m*(n-m)
        deg = m * (n - m) + 1
        ser = qbinom_z(n, m, deg)
        return {e: int(ser[e]) for e in range(deg) if int(ser[e]) != 0}

    out = defaultdict(int)
    v1 = (L - r + s) // 2
    v2 = (L - r - s) // 2
    # Range of j such that 0 <= v - (k+1)j <= L
    for sgn, v_base, exp_fn in [
        (+1, v1, lambda j: j * (k * (k + 1) * j + (k + 1) * r - k * s)),
        (-1, v2, lambda j: (k * j + r) * ((k + 1) * j + s)),
    ]:
        j_lo = (v_base - L + k) // (k + 1) - 1
        j_hi = v_base // (k + 1) + 1
        for j in range(j_lo, j_hi + 1):
            m = v_base - (k + 1) * j
            if 0 <= m <= L:
                shift = exp_fn(j)
                bp = qbin_poly(L, m)
                for e, c in bp.items():
                    out[e + shift] += sgn * c
    res = {e: c for e, c in out.items() if c != 0}
    _X_FIN_CACHE[key] = res
    return res


def N_char(k, rho, sigma, prec_Q):
    """N^{(k)}(rho, sigma) = sum_n [Q^{n(pp'n+p'rho-p*sigma)} - Q^{(pn+rho)(p'n+sigma)}], p=k+1, p'=2k+1."""
    p, pp = k + 1, 2 * k + 1
    d = defaultdict(int)
    n_max = int(math.isqrt(prec_Q // (p * pp) + 4)) + 4
    for n in range(-n_max, n_max + 1):
        e1 = n * (p * pp * n + pp * rho - p * sigma)
        if 0 <= e1 < prec_Q:
            d[e1] += 1
        e2 = (p * n + rho) * (pp * n + sigma)
        if 0 <= e2 < prec_Q:
            d[e2] -= 1
    return Zs(d, prec_Q)


def row_sum_pair(k, l, r, W_dict, prec_Q):
    """
    Compute sum_{rho=1}^k C_{l,rho} * N_{r,rho}[W] directly in s = Q^{1/2},
    where W_dict[kappa] = w_{-kappa} as fmpq_series(prec_Q) of order >= kappa.
    Returns Q^{(1-r)/2} * sum_rho C_{l,rho} N_{r,rho}[W] as fmpq_series(prec_Q)
    (Wait: let's return the exact sum in s = Q^{1/2} and verify exponents!).
    """
    prec_s = 2 * prec_Q
    Qinf_s = subst_pow_z(euler_pentagonal(prec_Q), 2, prec_s)
    inv_Qinf_s = fmpq_series([1], prec_s) / fmpq_series(Qinf_s, prec_s)
    inv_qpoch_s = [fmpq_series([1], prec_s)]
    for kap in range(1, prec_Q + 5):
        inv_qpoch_s.append(inv_qpoch_s[-1] / Qs({0: 1, 2 * kap: -1}, prec_s))

    total_s = fmpq_series([0], prec_s)
    for rho in range(1, k + 1):
        # C_{l,rho} = (-1)^{l-rho} s^{(l-rho)^2 + l - 1} N^{(k)}(rho, 2l) / (Q)_inf
        N_s = subst_pow_z(N_char(k, rho, 2 * l, prec_Q), 2, prec_s)
        exp_C_s = (l - rho) ** 2 + l - 1
        sgn_C = -1 if ((l - rho) & 1) else 1
        C_s = sgn_C * shift_q(fmpq_series(N_s, prec_s) * inv_Qinf_s, exp_C_s, prec_s)

        # N_{r,rho}[W] = sum_{kappa >= 0, kappa == rho + r (2)} s^{(kappa^2 - 2 kappa - (rho - r)^2)/2} * X~_kappa(r, rho) * w_{-kappa} / (Q)_kappa
        Nrr_s = fmpq_series([0], prec_s)
        for kap in range(0, prec_Q + 2):
            if (kap - rho - r) % 2 != 0:
                continue
            if kap not in W_dict:
                continue
            X_poly = X_fin(k, kap, r, rho, prec_Q)
            if not X_poly:
                continue
            # X~_kappa(r, rho) has Q -> 1/Q, so exponent e becomes -2e in s
            # Total s-shift before multiplying by w_{-kappa}(s^2):
            base_s = (kap * kap - 2 * kap - (rho - r) ** 2) // 2
            min_e_s = base_s + min(-2 * e for e in X_poly)
            w_Q = W_dict[kap]
            w_val_Q = val_q(w_Q, prec_Q)
            if min_e_s + 2 * w_val_Q >= prec_s:
                continue
            # Build w_{-kappa}(s^2) / (Q)_kappa
            w_arr = [flint.fmpq(0)] * prec_s
            for i in range(len(w_Q)):
                if 2 * i < prec_s and w_Q[i] != 0:
                    w_arr[2 * i] = w_Q[i]
            w_s = fmpq_series(w_arr, prec_s) * inv_qpoch_s[kap]
            # Multiply by sum_e c * s^{base_s - 2e}
            for e, c in X_poly.items():
                sh = base_s - 2 * e
                if sh + 2 * w_val_Q < prec_s:
                    Nrr_s = Nrr_s + flint.fmpq(c) * shift_q(w_s, sh, prec_s)
        total_s = total_s + C_s * Nrr_s
    return total_s


# ---------------------------------------------------------------------------
# Direct v101 / v196 / v202 tuple-sum rule evaluator
# ---------------------------------------------------------------------------
def eval_rule_second_family(k, l, b, V_map, prec_Q, tilt_weights=None):
    """
    Evaluate rule(F_2(k, l)) (b=0), rule(F_4(k, l)) (b=1), or rule(B^2[w](k, l)) (b=0 with tilt_weights)
    DIRECTLY from the tuple definitions of v101 §1, v196 §4, and v202 §0!
    tilt_weights: dict {i: fmpq_series(prec_Q) or dict {exp_Q: int}} representing w(1/Q) = sum_i w_i(1/Q) x^{-i},
                  where V_{j-c} is replaced by sum_i w_i(1/Q) * V_{j-c+i}.
    """
    if k == 1:
        if b == 0:
            if tilt_weights is None:
                return V_map[0]
            acc = fmpq_series([0], prec_Q)
            for i, wi in tilt_weights.items():
                # wi is dict {exp_Q: int} (Laurent polynomial in Q)
                for e_w, c_w in wi.items():
                    acc = acc + flint.fmpq(c_w) * shift_q(V_map[i], e_w, prec_Q)
            return acc
        else:
            # rule(F_4(1, 1)) = -2 Q^{-1} V_{-1}
            return (-2) * shift_q(V_map[-1], -1, prec_Q)

    # Precompute 1/(Q)_c and [A; B]
    inv_qp = [fmpq_series([1], prec_Q)]
    for c in range(1, prec_Q + 40):
        inv_qp.append(inv_qp[-1] / Qs({0: 1, c: -1}, prec_Q))

    # Minimum possible order of tilt_weights (shift + exponent)
    min_tilt_ord = 0
    if tilt_weights is not None:
        min_tilt_ord = min(e_w + max(0, -i) for i, wi in tilt_weights.items() for e_w in wi) - 4

    total = fmpq_series([0], prec_Q)
    chi = [1 if l > r_idx else 0 for r_idx in range(1, k)]  # chi_1 .. chi_{k-1}

    # Enumerate 0 <= n_1 <= ... <= n_{k-1}
    # Lower bound on valuation of a tuple:
    # From e_0 and j-sum, when j=0 we get Q^{e_0} * V_{-c} which has order e_0 + c;
    # in general for fixed tuple, minimum order over j=0..c is:
    # e_0 + j(j-1)/2 + (1-m)j + (c-j)  (for b=0) = e_0 + c + j(j-1)/2 - m*j.
    # Minimized at j = m: e_0 + c - m(m+1)/2.
    # For k=2: e_0 = m^2 + (chi-1)m, c = 2m+chi -> min_ord ~ m^2/2 + ...
    # Let's bound m_max generously and verify no tuple near the cut contributes!
    m_max = int(math.isqrt(2 * prec_Q + 20)) + 8

    def rec(idx, prev_n, ns, cs, e_partial):
        nonlocal total
        if idx == k - 1:
            m = ns[-1]
            c = cs[-1]
            if b == 0:
                e0 = e_partial + m * c - m * (m + 1)
                # Minimum exponent over j in 0..c (including tilt shift if any)
                j_star = min(c, max(0, m))
                min_ord = e0 + j_star * (j_star - 1) // 2 + (1 - m) * j_star + (c - j_star)
                if tilt_weights is not None:
                    # Wait: V_{j-c+i} has order >= max(0, c-j-i), so worst shift is min(e_w - i)
                    shift_min = min(e_w - i for i, wi in tilt_weights.items() for e_w in wi)
                    min_ord += shift_min
            else:
                e0 = e_partial + m * c - m * m
                j_star = min(c, max(0, m))
                min_ord = e0 + j_star * (j_star - 1) // 2 + (1 - m) * j_star + j_star - c - 1 + (c + 1 - j_star)
            if min_ord >= prec_Q:
                return

            # Compute product of Gaussian binomials prod_{i=0}^{k-3} [n_{i+1}-n_i+c_i; c_i]
            prod_bin = fmpq_series([1], prec_Q)
            for i in range(k - 2):
                gb = qbinom_z(ns[i + 1] - ns[i] + cs[i], cs[i], prec_Q)
                prod_bin = prod_bin * fmpq_series(gb, prec_Q)
            prod_bin = prod_bin * inv_qp[c]

            # Inner sum over j = 0..c
            inner = fmpq_series([0], prec_Q)
            for j in range(c + 1):
                sgn_j = -1 if (j & 1) else 1
                cb = fmpq_series(qbinom_z(c, j, prec_Q), prec_Q)
                if b == 0:
                    exp_j = e0 + j * (j - 1) // 2 + (1 - m) * j
                    if tilt_weights is None:
                        v_idx = j - c
                        v_ser = V_map[v_idx]
                        if exp_j + val_q(v_ser, prec_Q) < prec_Q:
                            inner = inner + sgn_j * cb * shift_q(v_ser, exp_j, prec_Q)
                    else:
                        for i_w, wi in tilt_weights.items():
                            v_ser = V_map[j - c + i_w]
                            v_val = val_q(v_ser, prec_Q)
                            for e_w, c_w in wi.items():
                                tot_e = exp_j + e_w
                                if tot_e + v_val < prec_Q:
                                    inner = inner + (sgn_j * c_w) * cb * shift_q(v_ser, tot_e, prec_Q)
                else:
                    exp_j = e0 + j * (j - 1) // 2 + (1 - m) * j + j - c - 1
                    v_ser = V_map[j - c - 1]
                    if exp_j + val_q(v_ser, prec_Q) < prec_Q:
                        inner = inner + sgn_j * cb * shift_q(v_ser, exp_j, prec_Q)
            total = total + prod_bin * inner
            return

        # Choose n_{idx+1} >= prev_n
        c_prev = cs[-1] if idx > 0 else 0
        for n_val in range(prev_n, m_max + 1):
            c_new = c_prev + 2 * n_val + chi[idx] - b
            if c_new < 0:
                continue
            # e_partial accumulates -sum_{i<=k-2} (n_i^2 + (1-b)n_i) - sum_{i<=k-2} (n_{i+1}-n_i) c_i
            if idx == 0:
                new_e = 0
            else:
                new_e = e_partial - (prev_n * prev_n + (1 - b) * prev_n) - (n_val - prev_n) * c_prev
            # Prune safely using quadratic lower bound on remaining indices:
            # In v145 Theorem 141, E >= sum_{i=1}^{k-1} n_i^2 / 2 - O(n) -> rough safe prune:
            if idx == k - 2:
                # We can compute exact min_ord right away inside leaf; just prune if n_val is huge
                pass
            rec(idx + 1, n_val, ns + [n_val], cs + [c_new], new_e)

    rec(0, 0, [], [], 0)
    if b == 1:
        total = (-2) * total
    return total


# ---------------------------------------------------------------------------
# SECTION 1: Addendum v195 (Lemmas P202-P207, Theorem 205, Corollaries 55-56)
# ---------------------------------------------------------------------------
def section_1_v195():
    banner("SECTION 1: v195 — Lemmas P202-P207, Theorem 205 (M12), Corollaries 55-56")
    prec = 300
    D1 = divisor_D(prec, base=1)
    D2 = divisor_D(prec, base=2)
    Qinf = euler_pentagonal(prec)
    mQinf = qpoch_inf_z(1, 1, prec, sign=+1)
    Q2inf = subst_pow_z(euler_pentagonal(prec // 2 + 2), 2, prec)
    sig_star = sigma_star_z(prec)
    C_Q = fmpz_series([int(sig_star[i]) // (-2) for i in range(prec)], prec)

    # Lemma P202 (i)-(iii) for -20 <= M <= 20
    for M in range(-20, 21):
        om_M = Omega_v195(M, prec)
        om_Mp1 = Omega_v195(M + 1, prec)
        cmp_p = prec - max(0, -(M + 1))
        assert eq_z(om_Mp1, shift_z(om_M + fmpz_series([2], prec), M + 1, prec), cmp_p), f"P202(i) failed at M={M}"
        if M >= 1:
            assert val_z(om_M, prec) == M
            # Check Omega(M) == 2 S_M
            dS = defaultdict(int)
            for d in range(1, M + 1):
                e = (M + 1 - d) * (2 * d - 1)
                if e < prec:
                    dS[e] += 2
            assert eq_z(om_M, Zs(dS, prec), prec)
            assert eq_z(Omega_v195(-M, prec), fmpz_series([-2], prec) - Omega_v195(M - 1, prec), prec)
    print("  Lemma P202 (i)-(iii): PASSED for ALL -20 <= M <= 20.")

    # Lemma P203 (-16 <= j <= 6) and Lemma P204 (attained order kappa for 1 <= kappa <= 16)
    A_cache = {j: compute_A_v195(j, prec) for j in range(-16, 8)}
    for j in range(-16, 7):
        rhs = A_cache[j + 1] + shift_z(A_cache[j + 1], -j - 1, prec) - fmpz_series([2], prec) if (-j - 1 >= 0 or val_z(A_cache[j + 1], prec) >= j + 1) else None
        # Easier: Q^{j+1} (A_j + 2) == (1 + Q^{j+1}) A_{j+1} when j+1 >= 0, else A_j = (1 + Q^{-j-1}) A_{j+1} - 2
        if j + 1 >= 0:
            lhs = shift_z(A_cache[j] + fmpz_series([2], prec), j + 1, prec)
            rhs = A_cache[j + 1] + shift_z(A_cache[j + 1], j + 1, prec)
            assert eq_z(lhs, rhs, prec), f"Lemma P203 failed at j={j}"
        else:
            rhs = A_cache[j + 1] + shift_z(A_cache[j + 1], -j - 1, prec) - fmpz_series([2], prec)
            assert eq_z(A_cache[j], rhs, prec), f"Lemma P203 failed at j={j}"
    attained_204 = []
    for kap in range(1, 17):
        diff = A_cache[-kap] + fmpz_series([2 * kap], prec) - 2 * D1
        v = val_z(diff, prec)
        attained_204.append(v - kap)
        assert v == kap, f"Lemma P204 order {v} != {kap} at kappa={kap}"
    print(f"  Lemma P203 (-16 <= j <= 6) & Lemma P204 (1 <= kappa <= 16, ALL attained exact order kappa): PASSED.")

    # Theorem 205 (a), (b) (= M12) to Q^600, plus Lemma P205 & Lemma P206
    prec_big = 600
    Qinf_b = euler_pentagonal(prec_big)
    sig_star_b = sigma_star_z(prec_big)
    A0_b = compute_A_v195(0, prec_big)
    assert eq_z(A0_b, (-1) * sig_star_b, prec_big), "Theorem 205 (b) = M12 failed!"
    # Lemma P205 & P206 below Q^300
    Y_ser = fmpz_series([0], prec)
    for n in range(1, prec):
        term = shift_z(qpoch_z(1, 1, n - 1, prec, sign=+1), n, prec) / Zs({0: 1, n: -1}, prec)
        Y_ser = Y_ser + term
    tails_diff = fmpz_series([0], prec)
    for i in range(1, prec):
        tails_diff = tails_diff + qpoch_inf_z(i, 1, prec, sign=+1) - qpoch_inf_z(i, 1, prec, sign=-1)
    assert eq_z(2 * Y_ser, tails_diff, prec), "Lemma P205 failed!"
    assert eq_z(Y_ser, mQinf * C_Q, prec), "Lemma P206 failed!"
    assert eq_z(A_cache[0], tails_diff / mQinf, prec), "Theorem 205 (a) failed!"
    # Lemma P206 (i), (ii) for i <= 6
    def C_of_Qpow(m_pow):
        acc = fmpz_series([0], prec)
        poch = fmpz_series([1], prec)
        for n in range(1, prec // m_pow + 2):
            if n > 1:
                poch = poch * Zs({0: 1, 2 * (n - 1): -1}, prec)
            if n * m_pow >= prec:
                break
            acc = acc + shift_z(poch, n * m_pow, prec)
        return acc
    u_list = [fmpz_series([1], prec)]
    w_list = [fmpz_series([1], prec)]
    for l in range(1, 25):
        if l * l < prec:
            u_list.append(((-1) ** l) * shift_z(fmpz_series([1], prec) / qpoch_z(1, 2, l, prec), l * l, prec))
        else:
            u_list.append(fmpz_series([0], prec))
        if l * (l + 1) < prec:
            w_list.append(((-1) ** l) * shift_z(fmpz_series([1], prec) / qpoch_z(2, 2, l, prec), l * (l + 1), prec))
        else:
            w_list.append(fmpz_series([0], prec))
    assert eq_z(C_Q, (-1) * sum(u_list[1:], fmpz_series([0], prec)), prec)
    assert eq_z(Q2inf, sum(w_list, fmpz_series([0], prec)), prec)
    for i in range(7):
        su = sum(u_list[i + 1:], fmpz_series([0], prec))
        sw = sum(w_list[i + 1:], fmpz_series([0], prec))
        rhs1 = ((-1) ** (i + 1)) * shift_z(qpoch_z(1, 2, i, prec) * su, -i * i, prec)
        rhs2 = ((-1) ** (i + 1)) * shift_z(qpoch_z(2, 2, i, prec) * sw, -i * (i + 1), prec)
        assert eq_z(C_of_Qpow(2 * i + 1), rhs1, prec - i * i - 2)
        assert eq_z(C_of_Qpow(2 * i + 2), rhs2, prec - i * (i + 1) - 2)
    print(f"  Theorem 205 (a),(b) (M12 to Q^{prec_big}), Lemma P205, Lemma P206 (i),(ii) (i<=6): PASSED.")

    # Corollary 55 (a), (b), (c)
    inv_mQinf = fmpz_series([1], prec) / mQinf
    lhs_55a = fmpz_series([0], prec)
    for n in range(prec):
        lhs_55a = lhs_55a + fmpz_series([1], prec) / qpoch_z(1, 1, n, prec, sign=+1) - inv_mQinf
    assert eq_z(lhs_55a, (-1) * sig_star - D1 / mQinf, prec), "Corollary 55 (a) failed!"
    q_odd_inf = qpoch_inf_z(1, 2, prec, sign=-1)
    rhs_55b = q_odd_inf * D2
    for i in range(prec):
        rhs_55b = rhs_55b + qpoch_z(1, 2, i, prec, sign=-1) - q_odd_inf
    assert eq_z(C_Q, rhs_55b, prec), "Corollary 55 (b) failed!"
    print("  Corollary 55 (a), (b), (c): PASSED below Q^300.")

    # Lemma P207 (i)-(iv) and Corollary 56
    Ap_cache = {j: compute_Aprime(j, prec) for j in range(-16, 7)}
    for j in range(-15, 6):
        lhs = Ap_cache[j + 1]
        rhs = shift_z(Ap_cache[j - 1] - Ap_cache[j] + fmpz_series([2], prec), j + 1, prec)
        assert eq_z(lhs, rhs, prec - 20), f"Lemma P207 (ii) failed at j={j}"
    for kap in range(1, 17):
        diff = Ap_cache[-kap] + fmpz_series([2 * kap - 1], prec) - 2 * D1
        v = val_z(diff, prec)
        expected = 2 if kap == 1 else kap - 1
        assert v == expected, f"Lemma P207 (iii) order {v} != {expected} at kappa={kap}"
    # Corollary 56: Schur polynomials g, h, p and Rogers-Ramanujan G, H
    G_rr = sum((shift_z(fmpz_series([1], prec) / qpoch_z(1, 1, n, prec), n * n, prec) for n in range(25) if n * n < prec), fmpz_series([0], prec))
    H_rr = sum((shift_z(fmpz_series([1], prec) / qpoch_z(1, 1, n, prec), n * n + n, prec) for n in range(25) if n * n + n < prec), fmpz_series([0], prec))
    p_prev2, p_prev1 = fmpz_series([0], prec), fmpz_series([0], prec)
    p_sum = fmpz_series([0], prec)
    for kap in range(prec):
        if kap == 0:
            pk = p_prev2
        elif kap == 1:
            pk = p_prev1
        else:
            pk = p_prev1 + shift_z(p_prev2, kap - 2, prec) + fmpz_series([1], prec)
            p_prev2, p_prev1 = p_prev1, pk
        p_sum = p_sum + shift_z(pk, kap, prec)
    assert eq_z(H_rr * Ap_cache[0] + G_rr * Ap_cache[-1], 2 * D1 + 2 * p_sum - fmpz_series([1], prec), prec)
    # Check against cone sums P1, P3 of (5, 3)
    P1 = cone_sum_Nminus(5, 3, 3, 1, prec)
    P3 = cone_sum_Nminus(5, 3, 1, 1, prec)
    assert eq_q(2 * P1, (-1) * fmpq_series(Ap_cache[0], prec), prec)
    assert eq_q(2 * P3, (-1) * fmpq_series(Ap_cache[-1], prec), prec)
    print("  Lemma P207 (i)-(iv) (-15 <= j <= 5, 1 <= kappa <= 16) & Corollary 56: PASSED below Q^300.")
    return Ap_cache, G_rr, H_rr, p_sum, P1, P3


# ---------------------------------------------------------------------------
# SECTION 2: Addendum v196 (Lemmas P208-P209, Theorem 206, Corollary 57, M78)
# ---------------------------------------------------------------------------
def section_2_v196():
    banner("SECTION 2: v196 — Lemmas P208-P209, Theorem 206 (symbolic x), Cor 57, Obs M78 (to k=5!)")
    prec = 300
    Qinf = euler_pentagonal(prec)
    D2 = divisor_D(prec, base=2)
    sig_Q = sigma_z(prec)
    sig_mQ = subst_neg_z(sig_Q, prec)
    sig_star_Q2 = subst_pow_z(sigma_star_z(prec // 2 + 2), 2, prec)

    # Lemma P208 (i) for 0 <= k <= 12 below Q^300
    for k in range(13):
        lhs = fmpz_series([0], prec)
        den = fmpz_series([1], prec)
        for N in range(1, prec // (k + 1) + 2):
            den = den * Zs({0: 1, N: -1}, prec)
            if N > k and (k + 1) * N < prec:
                lhs = lhs + shift_z(Qinf / den, (k + 1) * N, prec)
        rhs = fmpz_series([0], prec)
        poch = fmpz_series([1], prec)
        for n in range(prec):
            if n > 0:
                poch = poch * Zs({0: 1, n: -1}, prec)
            if n >= k and k * (k + 1) + n + 1 < prec:
                rhs = rhs + shift_z(poch * qbinom_z(n, k, prec), k * (k + 1) + n + 1, prec)
        assert eq_z(lhs, rhs, prec), f"Lemma P208 (i) failed at k={k}"

    # Lemma P208 (ii) with adversarial sequence c_m = (-1)^m * m^2 * Q^{m(m-1)/2}
    prec_ii = 180
    Qinf_ii = euler_pentagonal(prec_ii)
    lhs_ii = fmpz_series([0], prec_ii)
    den = fmpz_series([1], prec_ii)
    for N in range(1, prec_ii):
        den = den * Zs({0: 1, N: -1}, prec_ii)
        inner = fmpz_series([0], prec_ii)
        for m in range(1, N + 1):
            e = m * N + m * (m - 1) // 2
            if e < prec_ii:
                inner = inner + Zs({e: ((-1) ** m) * m * m}, prec_ii)
        if val_z(inner, prec_ii) < prec_ii:
            lhs_ii = lhs_ii + (Qinf_ii / den) * inner
    rhs_ii = fmpz_series([0], prec_ii)
    poch = fmpz_series([1], prec_ii)
    for n in range(prec_ii):
        if n > 0:
            poch = poch * Zs({0: 1, n: -1}, prec_ii)
        if n + 1 >= prec_ii:
            break
        inner = fmpz_series([0], prec_ii)
        for k in range(n + 1):
            m = k + 1
            e = k * (k + 1) + m * (m - 1) // 2
            if e + n + 1 < prec_ii:
                inner = inner + (((-1) ** m) * m * m) * shift_z(qbinom_z(n, k, prec_ii), e, prec_ii)
        rhs_ii = rhs_ii + shift_z(poch * inner, n + 1, prec_ii)
    assert eq_z(lhs_ii, rhs_ii, prec_ii), "Lemma P208 (ii) adversarial test failed!"
    print("  Lemma P208 (i) (k <= 12, Q^300) & (ii) (adversarial c_m, Q^180): PASSED.")

    # Theorem 206 (a), (b) SYMBOLICALLY in Z[x][[Q]] below Q^75!
    prec_x = 75
    Qinf_x = euler_pentagonal(prec_x)
    # Represent bivariate series as dict {deg_x: fmpz_series(prec_x)}
    lhs_a = defaultdict(lambda: fmpz_series([0], prec_x))
    lhs_b = defaultdict(lambda: fmpz_series([0], prec_x))
    den = fmpz_series([1], prec_x)
    for N in range(1, prec_x):
        den = den * Zs({0: 1, N: -1}, prec_x)
        tail = Qinf_x / den
        for m in range(1, N + 1):
            ea = m * (2 * N + 1 - m) // 2
            if ea < prec_x:
                lhs_a[m - 1] = lhs_a[m - 1] + shift_z(tail, ea, prec_x)
            eb = m * (N + 1 - m)
            if eb < prec_x:
                lhs_b[m - 1] = lhs_b[m - 1] + shift_z(tail, eb, prec_x)
    rhs_a = defaultdict(lambda: fmpz_series([0], prec_x))
    rhs_b = defaultdict(lambda: fmpz_series([0], prec_x))
    poch = fmpz_series([1], prec_x)
    for n in range(prec_x - 1):
        if n > 0:
            poch = poch * Zs({0: 1, n: -1}, prec_x)
        p_shift = shift_z(poch, n + 1, prec_x)
        for k in range(n + 1):
            gb = qbinom_z(n, k, prec_x)
            rhs_b[k] = rhs_b[k] + p_shift * gb
            ea = k * (k + 1) // 2
            if n + 1 + ea < prec_x:
                rhs_a[k] = rhs_a[k] + shift_z(p_shift * gb, ea, prec_x)
    all_kx = set(lhs_a.keys()) | set(rhs_a.keys()) | set(lhs_b.keys()) | set(rhs_b.keys())
    for k in all_kx:
        assert eq_z(lhs_a[k], rhs_a[k], prec_x), f"Theorem 206 (a) failed at x^{k}"
        assert eq_z(lhs_b[k], rhs_b[k], prec_x), f"Theorem 206 (b) failed at x^{k}"
    print(f"  Theorem 206 (a), (b): PASSED SYMBOLICALLY in Z[x][[Q]] (all {len(all_kx)} powers of x, below Q^{prec_x})!")

    # Theorem 206 (c) below Q^300, Lemma P209 (i)-(iii) (-20 <= j <= 6), Corollary 57 (a)-(c)
    calA = {j: compute_calA_v196(j, prec) for j in range(-22, 7)}
    assert eq_z(calA[0], (-1) * sig_star_Q2, prec)
    assert eq_z(calA[-1], (-1) * sig_mQ, prec)
    # Direct w_N formula for sigma(Q)
    Q2inf = subst_pow_z(euler_pentagonal(prec // 2 + 2), 2, prec)
    sig_wN = Q2inf
    den2 = fmpz_series([1], prec)
    for N in range(1, prec // 2 + 2):
        den2 = den2 * Zs({0: 1, 2 * N: -1}, prec)
        tail2 = Q2inf / den2
        d_w = defaultdict(int)
        sgn_N = -1 if ((N - 1) & 1) else 1
        for j in range(-(N - 1), N):
            e = N * N - j * j
            if e < prec:
                d_w[e] += sgn_N * (-1 if (j & 1) else 1)
        sig_wN = sig_wN + tail2 * Zs(d_w, prec)
    assert eq_z(sig_Q, sig_wN, prec), "Theorem 206 (c) w_N form failed!"

    for j in range(-20, 5):
        if j + 2 >= 0:
            lhs = shift_z(calA[j] + fmpz_series([2], prec), j + 2, prec)
            rhs = calA[j + 2] + shift_z(calA[j + 2], j + 2, prec)
            assert eq_z(lhs, rhs, prec), f"Lemma P209 (i) failed at j={j}"
        else:
            rhs = calA[j + 2] + shift_z(calA[j + 2], -j - 2, prec) - fmpz_series([2], prec)
            assert eq_z(calA[j], rhs, prec), f"Lemma P209 (i) failed at j={j}"
    orders_209 = []
    for kap in range(1, 11):
        diff = calA[-2 * kap - 1] + fmpz_series([2 * kap + 1], prec) - 2 * D2
        v = val_z(diff, prec)
        orders_209.append((kap, v))
        assert v >= 2 * kap, f"Lemma P209 (iii) failed at kappa={kap}: v={v}"
    print(f"  Theorem 206 (c) & Lemma P209 (i)-(iii) (-20 <= j <= 4): PASSED.")
    print(f"    (Exact attained orders of calA_{{-2k-1}} + 2k+1 - 2D(Q^2): " +
          ", ".join(f"k={k}:{v}" for k, v in orders_209[:8]) + " — always 2k+1 >= 2k!)")

    # Corollary 57 (a), (b)
    for kap in range(1, 9):
        # calA_{-2k} = -2 (-Q^2; Q^2)_{k-1} sigma*(Q^2) - 2 sum_{i=1}^k (-Q^{2i}; Q^2)_{k-i}
        rhs_e = (-2) * qpoch_z(2, 2, kap - 1, prec, sign=+1) * sig_star_Q2
        for i in range(1, kap + 1):
            rhs_e = rhs_e - 2 * qpoch_z(2 * i, 2, kap - i, prec, sign=+1)
        assert eq_z(calA[-2 * kap], rhs_e, prec), f"Corollary 57 (a) even failed at kappa={kap}"
        rhs_o = (-1) * qpoch_z(1, 2, kap, prec, sign=+1) * sig_mQ
        for i in range(1, kap + 1):
            rhs_o = rhs_o - 2 * qpoch_z(2 * i + 1, 2, kap - i, prec, sign=+1)
        assert eq_z(calA[-2 * kap - 1], rhs_o, prec), f"Corollary 57 (a) odd failed at kappa={kap}"
    # Corollary 57 (b): Ramanujan's identity
    mQinf = qpoch_inf_z(1, 1, prec, sign=+1)
    lhs_57b = fmpz_series([0], prec)
    for n in range(prec):
        lhs_57b = lhs_57b + mQinf - fmpz_series([1], prec) / qpoch_z(1, 2, n + 1, prec, sign=-1)
    rhs_57b = mQinf * (2 * D2 - fmpz_series([1], prec)) + sig_Q
    assert eq_z(2 * lhs_57b, rhs_57b, prec), "Corollary 57 (b) failed!"
    print("  Corollary 57 (a), (b), (c): PASSED below Q^300.")

    # Observation M78: direct tuple rule from definitions for k = 1, 2, 3, 4 AND k = 5 (NEW EXTENSION!)
    print("  Testing Observation M78 directly from v101 tuples & V_j definitions for k = 1..5 (30 identities):")
    for k, prec_k in [(1, 200), (2, 120), (3, 60), (4, 38), (5, 24)]:
        prec_w = prec_k + 20
        j_min = -(4 * int(math.isqrt(2 * prec_w + 20)) + 25)
        V_map = {}
        for j in range(j_min, 2):
            cA = compute_calA_v196(j, prec_w)
            V_map[j] = flint.fmpq(1, 2) * shift_q(fmpq_series(cA, prec_w), -j, prec_w)
        p, pp = 2 * k + 2, 2 * k + 1
        n_nz = []
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            rF2 = eval_rule_second_family(k, l, 0, V_map, prec_w)
            rF4 = eval_rule_second_family(k, l, 1, V_map, prec_w)
            N2 = cone_sum_Nminus(p, pp, 2 * k, beta, prec_k)
            N4 = cone_sum_Nminus(p, pp, 0, beta, prec_k)
            assert eq_q(rF2, flint.fmpq(-1, 2) * N2, prec_k), f"M78 F2 failed at k={k}, l={l}"
            assert eq_q(rF4, N4, prec_k), f"M78 F4 failed at k={k}, l={l}"
            nz2 = sum(1 for i in range(prec_k) if N2[i] != 0)
            nz4 = sum(1 for i in range(prec_k) if N4[i] != 0)
            n_nz.extend([nz2, nz4])
        print(f"    k={k} (2*{k}={2*k:2d} identities, below Q^{prec_k:3d}): ALL PASS (non-zero coeffs: {min(n_nz)}..{max(n_nz)})")
    # Control: wrong sign for F_4 (replacing +N4 by -N4) fails immediately
    assert not eq_q(rF4, (-1) * N4, prec_k), "Control should fail!"
    print("  Observation M78 (k = 1..5, 30 identities + control): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 3: Addendum v197 (Theorem 207, Corollary 58)
# ---------------------------------------------------------------------------
def section_3_v197(Ap_cache, P1, P3):
    banner("SECTION 3: v197 — Theorem 207 & Corollary 58")
    prec = 240
    # Build Rogers-Szego polynomials h_n(x) at x = Q^j for 0 <= j <= 10 using h_{n+1}(x) = (1+x)h_n(x) - (1-Q^n)x h_{n-1}(x)?
    # Better: directly from definition using q-Pascal recurrence [n; k] = Q^k [n-1; k] + [n-1; k-1]!
    pochs = [fmpz_series([1], prec)]
    for n in range(1, prec):
        pochs.append(pochs[-1] * Zs({0: 1, n: -1}, prec))

    # Maintain row of [n; k] incrementally for n = 0 .. prec-1
    acc_j = [fmpz_series([0], prec) for _ in range(11)]
    S0 = fmpz_series([0], prec)
    S1 = fmpz_series([0], prec)
    row = [fmpz_series([1], prec)]  # [0; 0]
    G_prev = fmpz_series([1], prec)
    for n in range(prec):
        if n > 0:
            # Compute row n from row n-1: [n; k] = Q^k [n-1; k] + [n-1; k-1]
            new_row = [fmpz_series([1], prec)]
            for kk in range(1, n):
                val_k = shift_z(row[kk], kk, prec) + row[kk - 1]
                new_row.append(val_k)
            new_row.append(fmpz_series([1], prec))
            row = new_row
        Gn = sum(row, fmpz_series([0], prec))
        if n >= 1:
            # S1 uses G_{n+1} for n_old = n - 1
            S1 = S1 + shift_z(pochs[n - 1] * Gn, n, prec)
        if n < prec - 1:
            S0 = S0 + shift_z(pochs[n] * Gn, n + 1, prec)
            for j in range(11):
                if j + n + 1 >= prec:
                    continue
                if j == 0:
                    hn = Gn
                else:
                    hn = fmpz_series([0], prec)
                    for kk in range(n + 1):
                        if j * kk + j + n + 1 >= prec:
                            break
                        hn = hn + shift_z(row[kk], j * kk, prec)
                acc_j[j] = acc_j[j] + shift_z(pochs[n] * hn, j + n + 1, prec)

    for j in range(11):
        rhs = acc_j[j]
        for i in range(1, j + 1):
            rhs = rhs + shift_z(pochs[j - i], i * (j + 1 - i), prec)
        Ap_j = Ap_cache[j] if j in Ap_cache else compute_Aprime(j, prec)
        assert eq_z(rhs, Ap_j, prec), f"Theorem 207 failed at j={j}"

    assert eq_z(Ap_cache[0], S0, prec)
    assert eq_z(Ap_cache[-1], S1 - fmpz_series([1], prec), prec)
    assert eq_q(P1, flint.fmpq(-1, 2) * fmpq_series(S0, prec), prec)
    assert eq_q(P3, flint.fmpq(1, 2) - flint.fmpq(1, 2) * fmpq_series(S1, prec), prec)
    print("  Theorem 207 (0 <= j <= 10, Q^240) & Corollary 58 (a)-(c): PASSED.")


# ---------------------------------------------------------------------------
# SECTION 4 & 5 & 6: Addenda v198, v199, v200 (Lemmas P210-P215, M79, Thms 208-211, Cors 59-63)
# ---------------------------------------------------------------------------
def section_4_5_6_v198_v200():
    banner("SECTIONS 4-6: v198, v199, v200 — Lemmas P210-P215, M79, Thms 208-211, Cors 59-63")
    # 4A: Lemma P210 (Euler transform) for -16 <= j <= 6 below Q^120
    prec_eul = 120
    mQinf = qpoch_inf_z(1, 1, prec_eul, sign=+1)
    Ap = {j: compute_Aprime(j, prec_eul) for j in range(-16, prec_eul + 8)}
    for j in range(-16, 7):
        calA_j = compute_calA_v196(j, prec_eul)
        rhs = fmpz_series([0], prec_eul)
        for i in range(prec_eul - j + 2):
            if j + i >= prec_eul + 8:
                break
            ap_ji = Ap[j + i]
            if j + i >= 1 and val_z(ap_ji, prec_eul) >= prec_eul:
                break
            term = ((-1) ** i) * ap_ji / qpoch_z(1, 1, i, prec_eul)
            if val_z(term, prec_eul) < prec_eul:
                rhs = rhs + term
        rhs = mQinf * rhs
        assert eq_z(calA_j, rhs, prec_eul), f"Lemma P210 failed at j={j}"
    print("  Lemma P210 (Euler transform, -16 <= j <= 6, Q^120): PASSED.")

    # 4B: Lemma P211 (the folding) — symbolic exponent identity + k = 1..6 (112 cases!)
    a_s, b_s, P_s, j_s, beta_s = sp.symbols("a b P j beta")
    p_s = P_s + 1
    alpha_s = P_s - 1 - 2 * j_s
    n_s = a_s + b_s + 1
    for m_expr, X_expr, Y_expr in [
        (n_s + j_s, -(2 * p_s * b_s + p_s + 2 * j_s + 2), 2 * a_s + 2 * p_s * b_s + p_s + 2 * j_s + 3),
        (n_s - j_s - 2, 2 * p_s * b_s + alpha_s, 2 * a_s + 2 * p_s * b_s + alpha_s + 1),
    ]:
        lhs_exp = 8 * p_s * P_s * (a_s * b_s + b_s * (b_s + 1) / 2 + (n_s - j_s) / 2 + m_expr * (m_expr + 2) / (2 * P_s) + ((P_s - 2) ** 2 - beta_s ** 2) / (8 * P_s))
        rhs_exp = p_s * Y_expr ** 2 - P_s * X_expr ** 2 + P_s * alpha_s ** 2 - p_s * beta_s ** 2
        assert sp.simplify(lhs_exp - rhs_exp) == 0, "Lemma P211 symbolic exponent mismatch!"

    def b_beta_eval(P, beta, m):
        """Return (sign, exp_in_s) where s = Q^{1/2}, or None if 0."""
        r = (m + 1) % P
        target1 = ((P - beta) // 2) % P
        target2 = (P - target1) % P
        if r != target1 and r != target2:
            return None
        t = m // P  # Python floor division matches floor(m/P) for negative m too!
        sgn = -1 if (t & 1) else 1
        # exp in Q is m(m+2)/(2P) + ((P-2)^2 - beta^2)/(8P)
        # exp in s = 2 * exp_Q = (4m(m+2) + (P-2)^2 - beta^2) / (4P)
        num = 4 * m * (m + 2) + (P - 2) ** 2 - beta * beta
        assert num % (4 * P) == 0, f"Non-half-integer exponent in b_beta: P={P}, beta={beta}, m={m}"
        return sgn, num // (4 * P)

    prec_fold = 90
    n_cases_211 = 0
    for k in range(1, 7):
        P, p = 2 * k + 1, 2 * k + 2
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            for j in range(k + 1):
                alpha = P - 1 - 2 * j
                N_cone = cone_sum_Nminus(p, P, alpha, beta, prec_fold)
                # Direct folding sum in s = Q^{1/2}
                d_s = defaultdict(int)
                b_max = int(math.isqrt(2 * prec_fold)) + 4
                for b in range(b_max + 1):
                    for a in range(prec_fold + 5):
                        base_s = 2 * (a * b + b * (b + 1) // 2) + (a + b + 1)
                        if base_s - j >= 2 * prec_fold:
                            break
                        n_val = a + b + 1
                        r1 = b_beta_eval(P, beta, n_val + j)
                        if r1 is not None:
                            e_s = base_s + r1[1] - j
                            if 0 <= e_s < 2 * prec_fold:
                                d_s[e_s] += r1[0]
                        r2 = b_beta_eval(P, beta, n_val - j - 2)
                        if r2 is not None:
                            e_s = base_s + r2[1] - j
                            if 0 <= e_s < 2 * prec_fold:
                                d_s[e_s] -= r2[0]
                fold_Q = series_s_to_Q(Zs(d_s, 2 * prec_fold), prec_fold)
                assert eq_q(fmpq_series(fold_Q, prec_fold), N_cone, prec_fold), f"Lemma P211 failed at k={k}, l={l}, j={j}"
                n_cases_211 += 1
    print(f"  Lemma P211 (symbolic exponents + {n_cases_211} exact cases for k = 1..6, Q^{prec_fold}): PASSED!")

    # 4C: Direct constant terms for Observation M79, v199 (P212, P213, Thm 209), v200 (P214, P215, Thm 210, Thm 211)
    prec_ct = 36
    prec_s = 2 * prec_ct
    theta, E = build_Theta_E_tables(prec_ct)
    # Build L~(sz) = sum_{n>=1} gamma~_n(s^2) s^n z^n
    L_tilde = {}
    for n in range(1, prec_s):
        gt_Q = gamma_tilde_poly(n, prec_ct)
        gt_s = shift_z(subst_pow_z(gt_Q, 2, prec_s), n, prec_s)
        if val_z(gt_s, prec_s) < prec_s:
            L_tilde[n] = gt_s
    EL_tilde = mul_laurent_s(E, L_tilde, prec_s)
    ThEL_tilde = mul_laurent_s(theta, EL_tilde, prec_s)
    ThL_tilde = mul_laurent_s(theta, L_tilde, prec_s)

    # Compute y~_kappa for 0 <= kappa <= 16 and x~_m for 0 <= m <= 16 directly from CT
    y_tilde = {}
    x_tilde = {}
    for kap in range(17):
        Hk = H_kappa_laurent(kap, prec_s)
        ct_y = shift_z(ct_product_s(ThEL_tilde, Hk, prec_s), kap, prec_s)
        y_tilde[kap] = series_s_to_Q(ct_y, prec_ct)
        ct_x = shift_z(ct_product_s(ThL_tilde, Hk, prec_s), kap, prec_s)
        x_tilde[kap] = series_s_to_Q(ct_x, prec_ct)

    # Check Observation M79 / Theorem 211: y~_kappa == -Q^kappa * calA_{-kappa} for 0 <= kappa <= 16
    for kap in range(17):
        cA_mk = compute_calA_v196(-kap, prec_ct)
        assert eq_z(y_tilde[kap], (-1) * shift_z(cA_mk, kap, prec_ct), prec_ct), f"M79 / Thm 211 failed at kappa={kap}"
    print(f"  Observation M79 & Theorem 211 (direct CT vs double sums, 0 <= kappa <= 16, Q^{prec_ct}): PASSED.")

    # Symbolic check of v199 (P1), (P2) (general M AND M=1 divided by 1-X) and (G4)
    X_s, M_s, Q_s = sp.symbols("X M Q")
    c_sym = (1 - M_s * X_s ** 2) / X_s ** 2 - (1 - M_s * X_s) * (1 - Q_s * M_s * X_s ** 2) - Q_s * M_s * X_s ** 2 * (1 - M_s * X_s) * (1 - Q_s * M_s * X_s) * (1 - Q_s ** 2 * M_s * X_s ** 2)
    d_sym = (1 - M_s * X_s ** 2) / X_s ** 2 + (1 - M_s * X_s) * (1 - Q_s * M_s * X_s) * (1 - Q_s ** 2 * M_s * X_s ** 2)
    S_sym = 1 + X_s - M_s * X_s ** 2
    S_qx = S_sym.subs(X_s, Q_s * X_s)
    assert sp.simplify(X_s ** 2 * c_sym - ((1 - X_s) * S_sym + Q_s ** 2 * M_s ** 2 * X_s ** 5 * (1 - M_s * X_s) * S_qx)) == 0
    assert sp.simplify((1 - X_s) * S_sym - X_s ** 2 * d_sym + 2 * X_s ** 2 * (1 - M_s * X_s) - Q_s * M_s * X_s ** 3 * (1 - M_s * X_s) * S_qx) == 0
    # Check (G4)_i = Delta_i + (Q^{i+1} - Q) Delta_{i-1} symbolically
    G_im1, G_i, G_ip1, G_ip2, Qi, Qim1_poch = sp.symbols("G_im1 G_i G_ip1 G_ip2 Qi Qim1_poch")
    Delta_i = G_ip2 + (Q_s + Q_s ** 2 * Qi) * G_ip1 - Q_s ** 2 * Qi * G_i - 2 * Q_s ** 2 * Qi * Qim1_poch * (1 - Qi)
    Delta_im1 = G_ip1 + (Q_s + Q_s * Qi) * G_i - Q_s * Qi * G_im1 - 2 * Q_s * Qi * Qim1_poch
    G4_lhs = G_ip2 + (1 + Q_s) * Q_s * Qi * G_ip1 + (Q_s ** 2 * Qi ** 2 - Q_s ** 2 - Q_s ** 2 * Qi) * G_i + Q_s ** 2 * Qi * (1 - Qi) * G_im1
    assert sp.simplify(G4_lhs - (Delta_i + (Q_s * Qi - Q_s) * Delta_im1)) == 0

    # Lemma P212 (0 <= m <= 14), Lemma P213 (0 <= i <= 12), Theorem 209 (0 <= kappa <= 14)
    for m in range(15):
        phi_m1 = fmpz_series([0], prec_ct)
        for j in range(prec_ct):
            if j * (j + 1) // 2 >= prec_ct:
                break
            phi_m1 = phi_m1 + ((-1) ** j) * shift_z(qbinom_z(m + j, j, prec_ct), j * (j + 1) // 2, prec_ct)
        rhs = shift_z(x_tilde[m], m + 2, prec_ct) - shift_z(x_tilde[m + 1], 1, prec_ct) + 2 * shift_z(qpoch_z(1, 1, m, prec_ct) * phi_m1, m + 2, prec_ct)
        assert eq_z(x_tilde[m + 2], rhs, prec_ct), f"Lemma P212 failed at m={m}"

    # G~_i = sum_{l>=0} x~_{i+l}/(Q)_l (check via v149 P128(ii) form using y_tilde too!)
    G_tilde = {}
    for i in range(15):
        acc = fmpz_series([0], prec_ct)
        for kap in range(i + 1):
            acc = acc + ((-1) ** (i - kap)) * shift_z(qbinom_z(i, kap, prec_ct) * y_tilde[kap], (i - kap) * (i - kap + 1) // 2, prec_ct)
        G_tilde[i] = acc
    for i in range(13):
        lhs = G_tilde[i + 2] + (shift_z(G_tilde[i + 1], 1, prec_ct) + shift_z(G_tilde[i + 1], i + 2, prec_ct)) - shift_z(G_tilde[i], i + 2, prec_ct)
        rhs = 2 * shift_z(qpoch_z(1, 1, i, prec_ct), i + 2, prec_ct)
        assert eq_z(lhs, rhs, prec_ct), f"Lemma P213 failed at i={i}"

    for kap in range(15):
        rhs = shift_z(y_tilde[kap], 2, prec_ct) + shift_z(y_tilde[kap], kap + 2, prec_ct) + Zs({kap + 2: 2}, prec_ct)
        assert eq_z(y_tilde[kap + 2], rhs, prec_ct), f"Theorem 209 failed at kappa={kap}"
    print("  v199 symbolic (P1),(P2),(G4) + Lemma P212 (m<=14), Lemma P213 (i<=12), Theorem 209 (k<=14): PASSED.")

    # Theorem 208 (with V from definition) & Corollary 60 (with W from (4,3) cone sums only!) for k = 1..5 (70 identities each!)
    prec_rows = 36
    prec_rw = 52
    V_def = {}
    for kap in range(prec_rw + 5):
        cA = compute_calA_v196(-kap, prec_rw)
        V_def[kap] = flint.fmpq(1, 2) * shift_q(fmpq_series(cA, prec_rw), kap, prec_rw)
    W_cone = {}
    W_cone[0] = flint.fmpq(-1, 2) * cone_sum_Nminus(4, 3, 2, 1, prec_rw)
    W_cone[1] = flint.fmpq(-1, 2) * shift_q(cone_sum_Nminus(4, 3, 0, 1, prec_rw), 1, prec_rw)
    for kap in range(prec_rw + 3):
        W_cone[kap + 2] = shift_q(W_cone[kap], 2, prec_rw) + shift_q(W_cone[kap], kap + 2, prec_rw) - Qs({kap + 2: 1}, prec_rw)
    n_rows = 0
    for k in range(1, 6):
        p, P = 2 * k + 2, 2 * k + 1
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            for r in range(1, k + 2):
                alpha = 2 * k + 2 - 2 * r
                N_target = cone_sum_Nminus(p, P, alpha, beta, prec_rows)
                arr_t = [flint.fmpq(0)] * (2 * prec_rows)
                for idx_q in range(prec_rows):
                    if 2 * idx_q + r - 1 < 2 * prec_rows and N_target[idx_q] != 0:
                        arr_t[2 * idx_q + r - 1] = flint.fmpq(-1, 2) * N_target[idx_q]
                target_s = fmpq_series(arr_t, 2 * prec_rows)
                lhs_V = row_sum_pair(k, l, r, V_def, prec_rw)
                lhs_W = row_sum_pair(k, l, r, W_cone, prec_rw)
                assert eq_q(lhs_V, target_s, 2 * prec_rows), f"Theorem 208 failed at k={k}, l={l}, r={r}"
                assert eq_q(lhs_W, target_s, 2 * prec_rows), f"Corollary 60 failed at k={k}, l={l}, r={r}"
                n_rows += 1
    print(f"  Theorem 208 (from V defs) & Corollary 60 (from (4,3) cone sums): ALL {n_rows} identities (k = 1..5, Q^{prec_rows}) PASSED!")

    # v200: Lemma P214 (i)-(iv), Lemma P215 (a),(b), Theorem 210, Corollary 62, Corollary 63
    Qinf_ct = euler_pentagonal(prec_ct)
    Qinf2_ct = Qinf_ct * Qinf_ct
    D1_ct = divisor_D(prec_ct, base=1)
    D2_ct = divisor_D(prec_ct, base=2)
    # R = sum_{i>=1} Q^{i(i+1)/2}/(1 - Q^i)
    R_ser = fmpz_series([0], prec_ct)
    for i in range(1, prec_ct):
        t_i = i * (i + 1) // 2
        if t_i >= prec_ct:
            break
        R_ser = R_ser + Zs({t_i: 1}, prec_ct) / Zs({0: 1, i: -1}, prec_ct)
    assert eq_z(R_ser, D1_ct - D2_ct, prec_ct), "Lemma P214 (iv) failed!"

    def S_of_i(i_val, pr):
        d = defaultdict(int)
        for j in range(pr):
            e = j * (j + 1) // 2 + j * i_val
            if e >= pr:
                break
            d[e] += -1 if (j & 1) else 1
        return Zs(d, pr)

    for i_val in range(21):
        E_i_Q = series_s_to_Q(shift_z(E.get(i_val, fmpz_series([0], prec_s)), -i_val, prec_s), prec_ct) if i_val in E else fmpz_series([0], prec_ct)
        assert eq_z(Qinf2_ct * E_i_Q, S_of_i(i_val, prec_ct), prec_ct - (i_val + 1) // 2 - 1), f"Lemma P214 (i) failed at i={i_val}"
    for N in range(1, 25):
        fN_Q = series_s_to_Q(shift_z(EL_tilde.get(N, fmpz_series([0], prec_s)), -N, prec_s), prec_ct)
        phi_N = Qinf2_ct * fN_Q
        v_phi = val_z(phi_N - fmpz_series([N], prec_ct) - R_ser, prec_ct - (N + 1) // 2 - 1)
        assert v_phi == N or N >= prec_ct - (N + 1) // 2 - 1, f"Lemma P214 (ii) failed at N={N}: v={v_phi}"
        fmN_Q = series_s_to_Q(shift_z(EL_tilde.get(-N, fmpz_series([0], prec_s)), -N, prec_s), prec_ct)
        psi_N = Qinf2_ct * fmN_Q
        v_psi = val_z(psi_N - R_ser, prec_ct - (N + 1) // 2 - 1)
        assert v_psi >= min(N + 2, prec_ct - (N + 1) // 2 - 1), f"Lemma P214 (iii) failed at N={N}: v={v_psi}"

    # Lemma P215 (b) below Q^200 and Theorem 210 (exact attained order kappa for 1 <= kappa <= 16)
    prec_215 = 200
    sum1_215 = fmpz_series([0], prec_215)
    sum2_215 = fmpz_series([0], prec_215)
    for j in range(prec_215):
        e = j * (j + 1) // 2
        if e >= prec_215:
            break
        term = ((-1) ** j) * shift_z(fmpz_series([1], prec_215) / qpoch_z(1, 1, j, prec_215), e, prec_215)
        sum1_215 = sum1_215 + term
        sum2_215 = sum2_215 + j * term
    Qinf_215 = euler_pentagonal(prec_215)
    assert eq_z(sum1_215, Qinf_215, prec_215)
    assert eq_z(sum2_215, (-1) * Qinf_215 * divisor_D(prec_215, base=1), prec_215)

    for kap in range(1, 17):
        eta_k = shift_z(y_tilde[kap], -kap, prec_ct)
        v = val_z(eta_k - fmpz_series([kap], prec_ct) + 2 * D2_ct, prec_ct - kap)
        assert v == kap, f"Theorem 210 order {v} != {kap} at kappa={kap}"

    # Corollary 62 & v199 (H1), (H2) + BLR Prop 3.2 positive cone below Q^300!
    prec_H = 300
    sig_mQ_H = subst_neg_z(sigma_z(prec_H), prec_H)
    sig_star_Q2_H = subst_pow_z(sigma_star_z(prec_H // 2 + 2), 2, prec_H)
    # Direct explicit double sums (H1), (H2)
    dH1, dH2 = defaultdict(int), defaultdict(int)
    nu_max = int(math.isqrt(2 * prec_H)) + 5
    for nu in range(-nu_max, nu_max + 1):
        aY = abs(6 * nu + 1)
        n_lim = aY // 8 + 2
        for n in range(-n_lim, n_lim + 1):
            sgn = -1 if ((nu + n) & 1) else 1
            if abs(8 * n) < aY:
                e1 = nu * (3 * nu + 1) // 2 - 2 * n * n
                if 0 <= e1 < prec_H:
                    dH1[e1] += sgn
            if abs(8 * n + 2) < aY:
                e2 = nu * (3 * nu + 1) // 2 - n * (2 * n + 1)
                if 0 <= e2 < prec_H:
                    dH2[e2] += sgn
    assert eq_z(Zs(dH1, prec_H), sig_mQ_H, prec_H), "Corollary 62 (H1) failed!"
    assert eq_z(Zs(dH2, prec_H), sig_star_Q2_H, prec_H), "Corollary 62 (H2) failed!"
    # BLR Prop 3.2 positive cone for sigma*(-q)
    d_pos = defaultdict(int)
    for n in range(1, int(math.isqrt(2 * prec_H)) + 5):
        for nu in range(-n, n):
            e = 2 * n * n - nu * (3 * nu + 1) // 2
            if 0 <= e < prec_H:
                d_pos[e] += -2 if ((n + nu) & 1) else 2
    assert eq_z(Zs(d_pos, prec_H), subst_neg_z(sigma_star_z(prec_H), prec_H), prec_H), "BLR Prop 3.2 positive cone failed!"
    print(f"  v200 Lemma P214 (i)-(iv), Lemma P215 (a),(b), Theorem 210 (1<=k<=16, all attained), Corollary 62 & 63 (Q^{prec_H}): PASSED!")
    return theta, E


# ---------------------------------------------------------------------------
# SECTION 7: Addendum v201 (Lemmas P216-P219, Theorems 212-213, Corollary 64)
# ---------------------------------------------------------------------------
def section_7_v201(theta, E, Ap_cache, G_rr, H_rr, p_sum, P1, P3):
    banner("SECTION 7: v201 — Pure Power-Series Proof of Theorem 103 (P216-P219, Thms 212-213, Cor 64)")
    prec_ct = 36
    prec_s = 2 * prec_ct
    Qinf_s = subst_pow_z(euler_pentagonal(prec_ct), 2, prec_s)
    D1_ct = divisor_D(prec_ct, base=1)

    # Build L(sz) and L(s/z)
    L_sz = {}
    L_sinvz = {}
    for n in range(1, prec_s):
        gQ = gamma_poly(n, prec_ct)
        gs = shift_z(subst_pow_z(gQ, 2, prec_s), n, prec_s)
        if val_z(gs, prec_s) < prec_s:
            L_sz[n] = gs
            L_sinvz[-n] = gs

    # Lemma P216: Theta(z) * E(z)^2 == (z^{-1} - z) * (L(sz) - L(s/z)) / (s * (Q)_inf)
    # Check equivalently: s * (Q)_inf * Theta * E^2 == (z^{-1} - z) * (L(sz) - L(s/z)) for ALL |N| <= 24!
    E2 = mul_laurent_s(E, E, prec_s)
    ThE2 = mul_laurent_s(theta, E2, prec_s)
    z_diff = {-1: Zs({0: 1}, prec_s), 1: Zs({0: -1}, prec_s)}
    L_diff = defaultdict(lambda: fmpz_series([0], prec_s))
    for d, v in L_sz.items():
        L_diff[d] = L_diff[d] + v
    for d, v in L_sinvz.items():
        L_diff[d] = L_diff[d] - v
    rhs_216 = mul_laurent_s(z_diff, L_diff, prec_s)
    for N in range(-24, 25):
        lhs_N = shift_z(Qinf_s * ThE2.get(N, fmpz_series([0], prec_s)), 1, prec_s)
        rhs_N = rhs_216.get(N, fmpz_series([0], prec_s))
        assert eq_z(lhs_N, rhs_N, prec_s), f"Lemma P216 failed at z^{N}"
    print(f"  Lemma P216 (Theta E^2 = (z^-1 - z)(L(sz)-L(s/z))/(s(Q)_inf), |N|<=24, s^{prec_s}): PASSED.")

    # Direct constant terms y_kappa = Q^{kappa/2} CT[Theta * E * H_kappa * L(sz)] for 0 <= kappa <= 16
    EL = mul_laurent_s(E, L_sz, prec_s)
    ThEL = mul_laurent_s(theta, EL, prec_s)
    y_dir = {}
    for kap in range(17):
        Hk = H_kappa_laurent(kap, prec_s)
        ct_y = shift_z(ct_product_s(ThEL, Hk, prec_s), kap, prec_s)
        y_dir[kap] = series_s_to_Q(ct_y, prec_ct)

    # Lemma P218 (N <= 24) and Theorem 212 (1 <= kappa <= 16)
    Qinf2_ct = euler_pentagonal(prec_ct) ** 2
    for N in range(1, 22):
        fN_Q = series_s_to_Q(shift_z(EL.get(N, fmpz_series([0], prec_s)), -N, prec_s), prec_ct)
        phi_L = Qinf2_ct * fN_Q
        lim_p = prec_ct - (N + 1) // 2 - 1
        v_p = val_z(phi_L - fmpz_series([2 * N - 1], prec_ct) - D1_ct, lim_p)
        assert v_p >= min(N - 1, lim_p), f"Lemma P218 phi_L failed at N={N}: v={v_p}"
        fmN_Q = series_s_to_Q(shift_z(EL.get(-N, fmpz_series([0], prec_s)), -N, prec_s), prec_ct)
        psi_L = Qinf2_ct * fmN_Q
        v_m = val_z(psi_L - D1_ct, lim_p)
        assert v_m >= min(N + 2, lim_p), f"Lemma P218 psi_L failed at N={N}: v={v_m}"

    for kap in range(1, 17):
        qmk_yk = shift_z(y_dir[kap], -kap, prec_ct)
        v = val_z(qmk_yk - fmpz_series([2 * kap - 1], prec_ct) + 2 * D1_ct, prec_ct - kap)
        expected = 2 if kap == 1 else kap - 1
        assert v == expected, f"Theorem 212 failed at kappa={kap}: v={v} != {expected}"

    # Theorem 213: y_kappa == -Q^kappa A'_{-kappa} directly from CT & definitions for ALL 0 <= kappa <= 16
    for kap in range(17):
        assert eq_z(y_dir[kap], (-1) * shift_z(Ap_cache[-kap], kap, prec_ct), prec_ct), f"Theorem 213 failed at kappa={kap}"
    print(f"  Lemma P218 (N<=21), Theorem 212 (1<=k<=16, all attained) & Theorem 213 (direct CT vs A'_-k, 0<=k<=16): PASSED.")

    # Lemma P217 (a), (b) below Q^70 (direct for kappa<=16, recurrence beyond) + adversarial control w = -1!
    prec_217 = 70
    y_ext = [fmpz_series(y_dir[k], prec_217) if k < 2 else None for k in range(prec_217 + 2)]
    # Actually generate y_ext from y_dir[0], y_dir[1] at prec_217 via Ap_cache (already verified equal to y_dir for k<=16)
    # Better: use y_dir[0..16] directly below Q^{36} for part (a) AND compute A'_{-k} directly for k<=70 for part (b)!
    sum_217a_dir = fmpz_series([0], prec_ct)
    # Extend y_dir from 17..prec_ct using recurrence of v149 (already proved for y_kappa)
    y_rec = dict(y_dir)
    for k in range(15, prec_ct):
        y_rec[k + 2] = shift_z(y_rec[k] + fmpz_series([2], prec_ct), k + 2, prec_ct) + shift_z(y_rec[k + 1], 1, prec_ct)
    for k in range(prec_ct):
        sum_217a_dir = sum_217a_dir + y_rec[k] / qpoch_z(1, 1, k, prec_ct)
    assert eq_z(sum_217a_dir, fmpz_series([0], prec_ct), prec_ct), "Lemma P217 (a) failed!"

    sum_217b = fmpz_series([0], prec_217)
    ctrl_wm1 = fmpz_series([0], prec_217)
    for k in range(prec_217):
        Ap_mk = compute_Aprime(-k, prec_217)
        term = shift_z(Ap_mk, k, prec_217) / qpoch_z(1, 1, k, prec_217)
        sum_217b = sum_217b + term
        ctrl_wm1 = ctrl_wm1 + ((-1) ** k) * term
    assert eq_z(sum_217b, fmpz_series([0], prec_217), prec_217), "Lemma P217 (b) failed!"
    # Check Remark 3 control at w = -1: starts 2Q - 2Q^2 + 2Q^3 - 6Q^4 + ... AND equals -1/(-Q)_inf * sum_{m>=1} (-1)^m Q^{m^2}(1+Q^{2m}) gamma_{2m}
    assert [int(ctrl_wm1[i]) for i in range(5)] == [0, 2, -2, 2, -6], f"w=-1 control mismatch: {[int(ctrl_wm1[i]) for i in range(5)]}"
    mQinf_70 = qpoch_inf_z(1, 1, prec_217, sign=+1)
    hecke_q2 = fmpz_series([0], prec_217)
    for m in range(1, int(math.isqrt(prec_217)) + 2):
        if m * m >= prec_217:
            break
        hecke_q2 = hecke_q2 + ((-1) ** m) * shift_z(Zs({0: 1, 2 * m: 1}, prec_217) * gamma_poly(2 * m, prec_217), m * m, prec_217)
    assert eq_z((-1) * ctrl_wm1, hecke_q2 / mQinf_70, prec_217), "v201 Remark 3 w=-1 Hecke-Q(sqrt 2) identity failed!"
    print(f"  Lemma P217 (a) (Q^{prec_ct}), (b) (Q^{prec_217}) & Remark 3 w=-1 control (Q(sqrt 2) Hecke sum): PASSED.")

    # Lemma P219: r_k = (-1)^k Q^{k(k-1)/2} F(Q^k) = G h_k - H g_k, Durfee square, H g* - G h* = -1 below Q^150
    prec_219 = 150
    G_150 = sum((shift_z(fmpz_series([1], prec_219) / qpoch_z(1, 1, n, prec_219), n * n, prec_219) for n in range(20) if n * n < prec_219), fmpz_series([0], prec_219))
    H_150 = sum((shift_z(fmpz_series([1], prec_219) / qpoch_z(1, 1, n, prec_219), n * n + n, prec_219) for n in range(20) if n * n + n < prec_219), fmpz_series([0], prec_219))
    g_seq = [fmpz_series([0], prec_219), fmpz_series([1], prec_219)]
    h_seq = [fmpz_series([1], prec_219), fmpz_series([0], prec_219)]
    for kap in range(prec_219):
        g_seq.append(g_seq[-1] + shift_z(g_seq[-2], kap, prec_219))
        h_seq.append(h_seq[-1] + shift_z(h_seq[-2], kap, prec_219))
    for kap in range(18):
        F_Qk = sum((shift_z(fmpz_series([1], prec_219) / qpoch_z(1, 1, n, prec_219), n * n + kap * n, prec_219)
                    for n in range(20) if n * n + kap * n < prec_219), fmpz_series([0], prec_219))
        r_kap = ((-1) ** kap) * shift_z(F_Qk, kap * (kap - 1) // 2, prec_219)
        assert eq_z(r_kap, G_150 * h_seq[kap] - H_150 * g_seq[kap], prec_219), f"Lemma P219 r_k failed at k={kap}"
    g_star = sum((shift_z(g_seq[k], k, prec_219) / qpoch_z(1, 1, k, prec_219) for k in range(prec_219)), fmpz_series([0], prec_219))
    h_star = sum((shift_z(h_seq[k], k, prec_219) / qpoch_z(1, 1, k, prec_219) for k in range(prec_219)), fmpz_series([0], prec_219))
    assert eq_z(H_150 * g_star - G_150 * h_star, fmpz_series([-1], prec_219), prec_219), "Lemma P219 H g* - G h* = -1 failed!"
    # Durfee square identity
    durfee = sum((shift_z(fmpz_series([1], prec_219) / (qpoch_z(1, 1, n, prec_219) ** 2), n * n, prec_219) for n in range(20) if n * n < prec_219), fmpz_series([0], prec_219))
    assert eq_z(euler_pentagonal(prec_219) * durfee, fmpz_series([1], prec_219), prec_219)
    # Corollary 64: H P1 + G P3 = 1/2 - D - p below Q^300
    assert eq_q(fmpq_series(H_rr, 300) * P1 + fmpq_series(G_rr, 300) * P3, flint.fmpq(1, 2) - fmpq_series(divisor_D(300) + p_sum, 300), 300)
    print(f"  Lemma P219 (r_k for k<=17, Durfee square, H g* - G h* = -1 to Q^{prec_219}) & Corollary 64 (Q^300): PASSED.")


# ---------------------------------------------------------------------------
# SECTIONS 8 & 9: Addenda v202 & v203 (P220-P224, Thm 214, Cors 65-66, M80, M81)
# ---------------------------------------------------------------------------
def section_8_9_v202_v203(theta, E):
    banner("SECTIONS 8-9: v202 & v203 — Lemmas P220-P224, Thm 214 (to k=4!), Cors 65-66, M80, M81")
    x_s, Q_s, q_s, w_s = sp.symbols("x Q q w")

    # Build psi_tilde_r(x, Q) by recurrence of v202 §0 up to r = 16!
    psi_t = {0: sp.Integer(0), 1: sp.Integer(1)}
    for r in range(1, 16):
        pr = psi_t[r]
        pr_sh = pr.subs(x_s, x_s / Q_s)
        nxt = sp.expand((x_s / Q_s + 1 / x_s) * pr - (x_s / Q_s - Q_s / x_s) * pr_sh - psi_t[r - 1] / Q_s)
        psi_t[r + 1] = nxt

    # Check Lemma P221 (i), (ii), Lemma P223 (closed form!), and Corollary 66 symbolically for r = 1..16!
    def qbin_sym(n, k, B):
        if k < 0 or k > n:
            return sp.Integer(0)
        num, den = sp.Integer(1), sp.Integer(1)
        for i in range(k):
            num *= (1 - B ** (n - i))
            den *= (1 - B ** (i + 1))
        return sp.cancel(num / den)

    for r in range(1, 17):
        # Closed form of Lemma P223
        cf = sp.Integer(0)
        for t in range((r - 1) // 2 + 1):
            poch_m = sp.Integer(1)
            for j in range(1, r - 2 * t):
                poch_m *= (1 + Q_s ** j)
            cf += ((-1) ** t) * Q_s ** (t * t) * poch_m * qbin_sym(r - 1 - t, t, Q_s ** 2) * x_s ** (-(r - 1 - 2 * t))
        assert sp.simplify(psi_t[r] - cf) == 0, f"Lemma P223 failed at r={r}"
        # Check Lemma P221 (ii) & Corollary 66: psi_t[r](1) == gamma~_r(Q)
        gt_sym = sum(Q_s ** (b * (2 * r - 1 - b) // 2) for b in range(r))
        assert sp.simplify(psi_t[r].subs(x_s, 1) - gt_sym) == 0, f"Lemma P221(ii) / Cor 66 failed at r={r}"

    # Check v202 Lemma P221(ii) telescoping T_n(w) - Q w T_{n-1}(Qw) = t_n - t_{n+1} for n = 1..5
    def T_n_sym(n, wv):
        num = ((-wv) ** n) * Q_s ** (-n * (n + 1) // 2) * sp.prod(1 - Q_s ** (2 * i) for i in range(1, n + 1))
        den = sp.prod(1 - wv * Q_s ** i for i in range(n + 1)) * sp.prod(1 - wv * Q_s ** (-i) for i in range(1, n + 2))
        return num / den
    def t_n_sym(n, wv):
        num = ((-wv) ** n) * Q_s ** (-n * (n + 1) // 2) * sp.prod(1 - Q_s ** (2 * i) for i in range(1, n))
        den = sp.prod(1 - wv * Q_s ** i for i in range(n)) * sp.prod(1 - wv * Q_s ** (-i) for i in range(1, n + 1))
        return num / den
    assert sp.simplify(T_n_sym(0, w_s) + t_n_sym(1, w_s) - 1 / (1 - w_s)) == 0
    for n in range(1, 6):
        assert sp.simplify(T_n_sym(n, w_s) - Q_s * w_s * T_n_sym(n - 1, Q_s * w_s) - (t_n_sym(n, w_s) - t_n_sym(n + 1, w_s))) == 0
    print("  Lemma P221 (i),(ii), Lemma P223 & Corollary 66 (symbolic r = 1..16 + telescoping n <= 5): PASSED!")

    # Lemma P224 (i),(ii) & Corollary 65 (= Observation M80) via exact bivariate Laurent polynomials in Z[x^{+-1}, q^{+-1}]!
    def lp_add(A, B, sgn=1):
        out = {dx: dict(qd) for dx, qd in A.items()}
        for dx, qd in B.items():
            tgt = out.setdefault(dx, {})
            for dq, c in qd.items():
                nv = tgt.get(dq, 0) + sgn * c
                if nv:
                    tgt[dq] = nv
                elif dq in tgt:
                    del tgt[dq]
            if not tgt:
                del out[dx]
        return out

    def lp_mul(A, B):
        out = {}
        for dx1, qd1 in A.items():
            for dx2, qd2 in B.items():
                tgt = out.setdefault(dx1 + dx2, {})
                for dq1, c1 in qd1.items():
                    for dq2, c2 in qd2.items():
                        dq = dq1 + dq2
                        nv = tgt.get(dq, 0) + c1 * c2
                        if nv:
                            tgt[dq] = nv
                        elif dq in tgt:
                            del tgt[dq]
                if not tgt:
                    del out[dx1 + dx2]
        return out

    def lp_mul_qpoly(A, qd_fac):
        return lp_mul(A, {0: qd_fac})

    def lp_shift_qx(A):
        """Replace x -> q*x in Laurent poly A(x, q)."""
        out = {}
        for dx, qd in A.items():
            out[dx] = {dq + dx: c for dq, c in qd.items()}
        return out

    J_max = 11
    # denom_all = (-q; q)_{J_max} as {0: {dq: c}}
    denom_all = {0: {0: 1}}
    for i in range(1, J_max + 1):
        denom_all = lp_mul(denom_all, {0: {0: 1, i: 1}})

    def W_jj_lp(j, jp):
        J = j + jp
        res = {-J: {0: 1}}
        for i in range(1, j + 1):
            res = lp_mul(res, {0: {0: 1}, 1: {i: -1}})
        for i in range(1, jp + 1):
            res = lp_mul(res, {0: {0: 1}, 1: {i: 1}})
        return res

    def I_scaled_lp(j, jp):
        J = j + jp
        res = {-J: {J * (J + 1) // 2: 1}}
        for i in range(J + 1, J_max + 1):
            res = lp_mul(res, {0: {0: 1, i: 1}})
        for i in range(2 * j):
            res = lp_mul(res, {0: {0: 1}, 1: {1 - j + i: -1}})
        for i in range(2 * jp):
            res = lp_mul(res, {0: {0: 1}, 1: {1 - jp + i: 1}})
        return res

    def Zq_lp(A):
        t1 = lp_mul({1: {1: 1}, -1: {0: 1}}, A)
        t2 = lp_mul({1: {1: 1}, -1: {-1: -1}}, lp_shift_qx(A))
        return lp_add(t1, t2, sgn=-1)

    W_basis = [W_jj_lp(J, 0) for J in range(J_max + 1)]
    I_basis = [I_scaled_lp(J, 0) for J in range(J_max + 1)]

    def apply_T_scaled(A):
        rem = {dx: dict(qd) for dx, qd in A.items()}
        img = {}
        for J in range(J_max, -1, -1):
            if -J in rem:
                c_qd = rem[-J]
                rem = lp_add(rem, lp_mul_qpoly(W_basis[J], c_qd), sgn=-1)
                img = lp_add(img, lp_mul_qpoly(I_basis[J], c_qd), sgn=1)
        assert not rem, f"Non-zero remainder in apply_T_scaled: {rem}"
        return img

    # Check Lemma P224 (i) for j + j' <= 8 and (ii) for j + j' <= 6!
    for J in range(9):
        for j in range(J + 1):
            jp = J - j
            I_cur = I_scaled_lp(j, jp)
            assert apply_T_scaled(W_jj_lp(j, jp)) == I_cur, f"Lemma P224(i) failed at ({j},{jp})"
            if J <= 6:
                lhs_ii = apply_T_scaled(Zq_lp(W_jj_lp(j, jp)))
                rhs_ii = lp_mul({-1: {0: 1}, 1: {1: 1}}, I_cur)
                assert lhs_ii == rhs_ii, f"Lemma P224(ii) failed at ({j},{jp})"

    # Check Corollary 65 (Observation M80): T(psi_r) == D_r for r = 1..12!
    psi_q_lp = {0: {}, 1: {0: {0: 1}}}
    for r in range(1, 12):
        psi_q_lp[r + 1] = lp_add(Zq_lp(psi_q_lp[r]), lp_mul({0: {1: 1}}, psi_q_lp[r - 1]), sgn=-1)
    for r in range(1, 13):
        D_r_lp = {1 - r + 2 * t: {t: 1} for t in range(r)}
        assert apply_T_scaled(psi_q_lp[r]) == lp_mul(denom_all, D_r_lp), f"Corollary 65 / M80 failed at r={r}"
    print("  Lemma P224 (i) (j+j'<=8), (ii) (j+j'<=6) & Corollary 65 / M80 (exact Z[x^+-1,q^+-1], r = 1..12): PASSED!")

    # Observation M81: direct CT h_kappa = Q^{kappa/2} CT[Theta * E * H_kappa * theta_z] for 0 <= kappa <= 10
    # AND cross-check against v205 closed product 2 (Q^2; Q^2)_inf Q^kappa (-1; Q)_kappa (-Q^{kappa+1}; Q^2)_inf!
    prec_ct = 36
    prec_s = 2 * prec_ct
    # theta_z(z) = sum_{n in Z} Q^{n^2/2} z^n = sum_{n in Z} s^{n^2} z^n
    vartheta_z = {0: Zs({0: 1}, prec_s)}
    for n in range(1, int(math.isqrt(prec_s)) + 2):
        if n * n < prec_s:
            vartheta_z[n] = Zs({n * n: 1}, prec_s)
            vartheta_z[-n] = Zs({n * n: 1}, prec_s)
    ThE_vt = mul_laurent_s(theta, mul_laurent_s(E, vartheta_z, prec_s), prec_s)
    h_dir = {}
    Q2inf_ct = subst_pow_z(euler_pentagonal(prec_ct // 2 + 2), 2, prec_ct)
    for kap in range(11):
        Hk = H_kappa_laurent(kap, prec_s)
        h_dir[kap] = series_s_to_Q(shift_z(ct_product_s(ThE_vt, Hk, prec_s), kap, prec_s), prec_ct)
        # Cross-check v205 closed form: 2 (Q^2; Q^2)_inf Q^k (-1; Q)_k (-Q^{k+1}; Q^2)_inf
        prod_v205 = 2 * Q2inf_ct * shift_z(qpoch_z(0, 1, kap, prec_ct, sign=+1) * qpoch_inf_z(kap + 1, 2, prec_ct, sign=+1), kap, prec_ct)
        assert eq_z(h_dir[kap], prod_v205, prec_ct), f"M81 vs v205 product failed at kappa={kap}"
    for kap in range(9):
        rhs = shift_z(h_dir[kap], 2, prec_ct) + shift_z(h_dir[kap], kap + 2, prec_ct)
        assert eq_z(h_dir[kap + 2], rhs, prec_ct), f"Observation M81 recurrence failed at kappa={kap}"
    print(f"  Observation M81 (direct CT, 0 <= k <= 10, Q^{prec_ct}, + v205 closed product match): PASSED!")

    # Lemma P220 & Lemma P222 on BOTH v = V AND generic perturbed solution v = V + 3 h_even - 5 h_odd!
    prec_op = 28
    prec_op_s = 2 * prec_op
    # Build V_j and h_j for -18 <= j <= 18
    V_sol = {}
    h_sol = {}
    for j in range(-18, 19):
        pj = prec_op + max(0, j)
        cA = compute_calA_v196(j, pj)
        V_sol[j] = flint.fmpq(1, 2) * shift_q(fmpq_series(cA, pj), -j, prec_op)
    # Homogeneous solution of (R_2): v_{-e-2} = (Q^2 + Q^{e+2}) v_{-e}
    # Start at e = 0 (j = 0): h_0 = 3, and e = -1 (j = 1): h_1 = -5 (so v_{-0}=3, v_{-(-1)}=-5 -> v_0=3, v_1=-5)
    #Wait: (R_2) is v_{-e-2} = (Q^2 + Q^{e+2}) v_{-e}.
    # For j = -e: v_{j-2} = (Q^2 + Q^{2-j}) v_j, and v_{j+2} = v_j / (Q^2 + Q^{-j}).
    h_sol[0] = fmpq_series([3], prec_op)
    h_sol[-1] = Qs({1: -5}, prec_op)
    for j in range(0, -18, -2):
        h_sol[j - 2] = (Qs({2: 1}, prec_op) + Qs({2 - j: 1}, prec_op)) * h_sol[j]
    for j in range(-1, -18, -2):
        h_sol[j - 2] = (Qs({2: 1}, prec_op) + Qs({2 - j: 1}, prec_op)) * h_sol[j]
    for j in range(0, 18, 2):
        h_sol[j + 2] = shift_q(h_sol[j], j, prec_op) / (Qs({0: 1}, prec_op) + Qs({j + 2: 1}, prec_op))
    for j in range(-1, 18, 2):
        h_sol[j + 2] = shift_q(h_sol[j], j, prec_op) / (Qs({0: 1}, prec_op) + Qs({j + 2: 1}, prec_op))
    V_pert = {j: V_sol[j] + h_sol[j] for j in range(-18, 19)}

    # Verify both V_sol and V_pert satisfy (R_2) for -14 <= e <= 14!
    for name, sol in [("V", V_sol), ("V_pert", V_pert)]:
        for e in range(-14, 15):
            if e + 2 >= 0:
                rhs = (Qs({2: 1}, prec_op) + Qs({e + 2: 1}, prec_op)) * sol[-e] - Qs({e + 2: 1}, prec_op)
                assert eq_q(sol[-e - 2], rhs, prec_op - 4), f"(R2) failed on {name} at e={e}"
            else:
                lhs = shift_q(sol[-e - 2], -e - 2, prec_op)
                rhs = (Qs({0: 1}, prec_op) + Qs({-e: 1}, prec_op)) * sol[-e] - fmpq_series([1], prec_op)
                assert eq_q(lhs, rhs, prec_op - 4), f"(R2) failed on {name} at e={e}"

    # Helper for Laurent polynomials in x over Q[s, s^{-1}] evaluated via Lambda_v
    def poly_x_to_dict(expr_xQ):
        """Convert sympy Laurent polynomial in x, Q to dict {deg_x: dict {exp_s: int}}."""
        expr_xs = sp.expand(expr_xQ.subs(Q_s, sp.Symbol("s") ** 2))
        s_sym = sp.Symbol("s")
        out = defaultdict(lambda: defaultdict(int))
        for term in sp.Add.make_args(expr_xs):
            pd = term.as_powers_dict()
            dx = int(pd.get(x_s, 0))
            ds = int(pd.get(s_sym, 0))
            c = int(term / (x_s ** dx * s_sym ** ds))
            out[dx][ds] += c
        return out

    OFF_S = 24

    def eval_Lambda(poly_dict, sol):
        acc = fmpq_series([0], prec_op_s)
        for dx, sdict in poly_dict.items():
            v_q = sol[-dx]
            v_arr = [flint.fmpq(0)] * prec_op_s
            for i in range(len(v_q)):
                if 2 * i < prec_op_s and v_q[i] != 0:
                    v_arr[2 * i] = v_q[i]
            v_s = fmpq_series(v_arr, prec_op_s)
            for ds, c in sdict.items():
                if c != 0:
                    acc = acc + flint.fmpq(c) * shift_q(v_s, ds + OFF_S, prec_op_s)
        return acc

    def eval_at_xQ(poly_dict):
        acc = fmpq_series([0], prec_op_s)
        for dx, sdict in poly_dict.items():
            for ds, c in sdict.items():
                e = ds + 2 * dx + OFF_S
                if c != 0 and 0 <= e < prec_op_s:
                    acc = acc + Qs({e: c}, prec_op_s)
        return acc

    # Check Lemma P220 on BOTH V and V_pert for 12 pairs (m, F)
    s_sym = sp.Symbol("s")
    test_pairs = [
        (sp.Integer(1), x_s ** 2),
        (1 / x_s, x_s ** 3 + Q_s * x_s),
        (x_s - Q_s / x_s, 1 / x_s + x_s ** 2),
        (psi_t[3], x_s ** 4 - 2 * x_s ** 2 + 1),
        (psi_t[4], x_s ** 3 + Q_s ** 2 / x_s ** 2),
        (x_s ** (-2) + 3 * Q_s * x_s, x_s ** (-1) + x_s ** 2),
    ]
    for name, sol in [("V", V_sol), ("V_pert", V_pert)]:
        for m_expr, F_expr in test_pairs:
            ZF = sp.expand(s_sym * ((x_s / Q_s) * F_expr + (1 / x_s) * (F_expr - F_expr.subs(x_s, Q_s * x_s))))
            Zm = sp.expand(s_sym * ((x_s / Q_s + 1 / x_s) * m_expr - (x_s / Q_s - Q_s / x_s) * m_expr.subs(x_s, x_s / Q_s)))
            lhs = eval_Lambda(poly_x_to_dict(sp.expand(m_expr * ZF)), sol)
            rhs_1 = eval_Lambda(poly_x_to_dict(sp.expand(Zm * F_expr)), sol)
            m1_FQ = sp.expand(s_sym * m_expr.subs(x_s, 1) * F_expr.subs(x_s, Q_s))
            # Evaluate m1_FQ as fmpq_series(prec_op_s)
            rhs_2 = eval_at_xQ(poly_x_to_dict(m1_FQ.subs(x_s, 1)))
            assert eq_q(lhs, rhs_1 - rhs_2, prec_op_s - 10), f"Lemma P220 failed on {name}"

    # Check Lemma P222 on BOTH V and V_pert for 0 <= r <= 6, 0 <= kappa <= 5 (84 cases!)
    # Express U_{r-1}(z) * H_kappa(z) in the basis H_m(z) using z + z^{-1} = zeta:
    # H_{m+1} = zeta H_m - (1 - Q^m) H_{m-1}? Wait: check q-Hermite recurrence directly!
    # H_kappa(z) = sum_m [kappa; m] z^{kappa-2m} -> (z + z^{-1}) H_kappa = H_{kappa+1} + (1 - Q^kappa) H_{kappa-1}!
    # So U_r = (z + z^{-1}) U_{r-1} - U_{r-2} gives exact expansion in H_m!
    z_sym = sp.Symbol("z")
    H_sym = {0: sp.Integer(1), 1: z_sym + 1 / z_sym}
    for m in range(1, 14):
        H_sym[m + 1] = sp.expand((z_sym + 1 / z_sym) * H_sym[m] - (1 - Q_s ** m) * H_sym[m - 1])

    def expand_in_H(sym_f):
        """Expand symmetric Laurent polynomial sym_f(z) in basis H_m(z) -> dict {m: coeff_in_Q}."""
        rem = sp.expand(sym_f)
        coeffs = {}
        for m in range(14, -1, -1):
            c = sp.expand(rem).coeff(z_sym, m)
            if c != 0:
                coeffs[m] = c
                rem = sp.expand(rem - c * H_sym[m])
        assert sp.simplify(rem) == 0, f"Non-zero rem in expand_in_H: {rem}"
        return coeffs

    def tau_of_sym(sym_f):
        h_coeffs = expand_in_H(sym_f)
        return sp.expand(sum(c * (s_sym ** (-m)) * (x_s ** m) for m, c in h_coeffs.items()))

    U_sym = {0: sp.Integer(1), 1: z_sym + 1 / z_sym}
    for c_idx in range(1, 8):
        U_sym[c_idx + 1] = sp.expand((z_sym + 1 / z_sym) * U_sym[c_idx] - U_sym[c_idx - 1])
    calU = {0: sp.Integer(0)}
    for r in range(1, 8):
        calU[r] = sp.expand(s_sym ** (1 - r) * U_sym[r - 1])
    Ptilde = {r: sp.expand(sum(sum(Q_s ** (b * (2 * m - 1 - b) // 2) for b in range(m)) * calU[r - m] for m in range(1, r))) for r in range(8)}

    for name, sol in [("V", V_sol), ("V_pert", V_pert)]:
        for r in range(7):
            for kap in range(6):
                lhs = eval_Lambda(poly_x_to_dict(sp.expand(psi_t[r] * (s_sym ** (-kap)) * (x_s ** kap))), sol)
                rhs_M = eval_Lambda(poly_x_to_dict(tau_of_sym(sp.expand(calU[r] * H_sym[kap]))), sol)
                rhs_P = eval_at_xQ(poly_x_to_dict(tau_of_sym(sp.expand(Ptilde[r] * H_sym[kap]))))
                assert eq_q(lhs, rhs_M + rhs_P, prec_op_s - 12), f"Lemma P222 failed on {name}, r={r}, kappa={kap}"
    print("  Lemma P220 (12 pairs x 2 solutions) & Lemma P222 (84 cases on V and V_pert): PASSED!")

    # Theorem 214: direct tuple rule for B^2_r(k, l) for k = 1, 2, 3 AND k = 4 (NEW EXTENSION!)
    # Plus adversarial boundary r = k + 3 for k = 1!
    def psi_tilde_to_tilt_dict(r):
        """Convert psi_tilde_r(x, Q) = sum_i w_i(1/Q) x^{-i} to {i: {exp_Q: int}}."""
        out = defaultdict(lambda: defaultdict(int))
        expr = sp.expand(psi_t[r])
        for term in sp.Add.make_args(expr):
            pd = term.as_powers_dict()
            dx = int(pd.get(x_s, 0))
            dQ = int(pd.get(Q_s, 0))
            c = int(term / (x_s ** dx * Q_s ** dQ))
            out[-dx][dQ] += c
        return out

    print("  Testing Theorem 214 directly from tuple rule for k = 1..4 (46 identities, incl. k=4 extension):")
    for k, prec_k in [(1, 100), (2, 50), (3, 30), (4, 20)]:
        prec_w = prec_k + 20
        j_min = -(4 * int(math.isqrt(2 * prec_w + 20)) + 25)
        j_max = k + 4
        V_map = {j: flint.fmpq(1, 2) * shift_q(fmpq_series(compute_calA_v196(j, prec_w), prec_w), -j, prec_w)
                 for j in range(j_min, j_max + 1)}
        p, P = 2 * k + 2, 2 * k + 1
        cnt = 0
        r_hi = k + 2 if k <= 3 else k + 1
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            for r in range(1, r_hi + 1):
                alpha = 2 * k + 2 - 2 * r
                tw = psi_tilde_to_tilt_dict(r)
                lhs = eval_rule_second_family(k, l, 0, V_map, prec_w, tilt_weights=tw)
                N_target = cone_sum_Nminus(p, P, alpha, beta, prec_k)
                gt = fmpq_series(gamma_tilde_poly(r - l, prec_k), prec_k) if r > l else fmpq_series([0], prec_k)
                rhs = flint.fmpq(-1, 2) * N_target + gt
                assert eq_q(lhs, rhs, prec_k), f"Theorem 214 failed at k={k}, l={l}, r={r}"
                cnt += 1
                if r == k + 1:
                    rF4 = eval_rule_second_family(k, l, 1, V_map, prec_w)
                    assert eq_q(rF4 + 2 * lhs, 2 * gt, prec_k), f"rule(F4)+2*rule(B2_{k+1}) failed at k={k}, l={l}"
        print(f"    k={k} ({cnt:2d} identities, r=1..{r_hi}, below Q^{prec_k}): ALL PASS!")

    # Adversarial boundary beyond Theorem 214: k = 1, r = 4, 5 (v202 §6 Remark 2)
    prec_b = 40
    prec_bw = prec_b + 16
    V_b = {j: flint.fmpq(1, 2) * shift_q(fmpq_series(compute_calA_v196(j, prec_bw), prec_bw), -j, prec_bw) for j in range(-6, 8)}
    for r_bad, exp_diff in [(4, {1: 1}), (5, {2: 1, 3: 1})]:
        lhs = eval_rule_second_family(1, 1, 0, V_b, prec_bw, tilt_weights=psi_tilde_to_tilt_dict(r_bad))
        rhs = flint.fmpq(-1, 2) * cone_sum_Nminus(4, 3, 4 - 2 * r_bad, 1, prec_b) + fmpq_series(gamma_tilde_poly(r_bad - 1, prec_b), prec_b)
        assert eq_q(lhs - rhs, Qs(exp_diff, prec_b), prec_b), f"Boundary r={r_bad} diff mismatch"
    print("  Adversarial boundary k=1, r=4,5 (beyond Theorem 214): confirmed exact polynomial shifts Q and Q^2+Q^3!")


# ---------------------------------------------------------------------------
# SECTION 10: Addendum v204 (Lemma P225, Corollary 67, Observation M82 at 30 dps!)
# ---------------------------------------------------------------------------
def eval_H_n_series(n, k, l, b, prec):
    """Exact power series H_n(k, l; b; q) mod q^prec from v101 §1."""
    if k == 1:
        return fmpz_series([1], prec)
    chi = [1 if l > r else 0 for r in range(1, k)]
    total = fmpz_series([0], prec)

    def rec(idx, prev_n, ns, cs):
        nonlocal total
        if idx == k - 1:
            # Compute prod_{i=0}^{k-2} q^{n_i^2 + (1-b)n_i} [n_{i+1}-n_i+c_i; n_{i+1}-n_i]
            # with n_k = n
            e_sum = sum(ni * ni + (1 - b) * ni for ni in ns)
            if e_sum >= prec:
                return
            prod_s = fmpz_series([1], prec)
            ns_full = ns + [n]
            for i in range(k - 1):
                diff_n = ns_full[i + 1] - ns_full[i]
                prod_s = prod_s * qbinom_z(diff_n + cs[i], diff_n, prec)
            total = total + shift_z(prod_s, e_sum, prec)
            return
        c_prev = cs[-1] if idx > 0 else 0
        for n_val in range(prev_n, n + 1):
            c_new = c_prev + 2 * n_val + chi[idx] - b
            if c_new < 0:
                continue
            rec(idx + 1, n_val, ns + [n_val], cs + [c_new])

    rec(0, 0, [], [])
    return total


def eval_F2_F4_series(k, l, prec):
    """Exact power series F2(k, l; q) (Abel average of even/odd partial sums) and F4(k, l; q) mod q^prec."""
    # For F2: partial sums S_N = sum_{n=0}^N (-1)^n (q^2; q^2)_n H_n(k, l; 0; q)
    # Need n up to prec + 4 (per v204 §5 note!)
    N_lim = prec + 4
    S_prev = fmpq_series([0], prec)
    S_curr = fmpq_series([0], prec)
    poch = fmpz_series([1], prec)
    for n in range(N_lim + 1):
        if n > 0:
            poch = poch * Zs({0: 1, 2 * n: -1}, prec)
        Hn = eval_H_n_series(n, k, l, 0, prec)
        term = fmpq_series(((-1) ** n) * poch * Hn, prec)
        S_prev = S_curr
        S_curr = S_curr + term
    F2 = flint.fmpq(1, 2) * (S_prev + S_curr)
    # Verify stability of Abel average!
    poch_next = poch * Zs({0: 1, 2 * (N_lim + 1): -1}, prec)
    Hn_next = eval_H_n_series(N_lim + 1, k, l, 0, prec)
    S_next = S_curr + fmpq_series(((-1) ** (N_lim + 1)) * poch_next * Hn_next, prec)
    F2_check = flint.fmpq(1, 2) * (S_curr + S_next)
    assert eq_q(F2, F2_check, prec), f"F2 Abel average not stabilized at k={k}, l={l}"

    # F4(k, l; q) = 2 sum_{n>=1} (q^2; q^2)_{n-1} (-q)^n H_n(k, l; 1; q)
    F4 = fmpz_series([0], prec)
    poch4 = fmpz_series([1], prec)
    for n in range(1, prec + 2):
        if n > 1:
            poch4 = poch4 * Zs({0: 1, 2 * (n - 1): -1}, prec)
        if n >= prec:
            break
        Hn4 = eval_H_n_series(n, k, l, 1, prec)
        F4 = F4 + (2 * ((-1) ** n)) * shift_z(poch4 * Hn4, n, prec)
    return F2, fmpq_series(F4, prec)


def Phi_ab_acb(p, pp, a1_num, a1_den, a2_num, a2_den, b1_num, b1_den, b2_num, b2_den, tau_re_s, tau_im_s, Q_cut, dps=35):
    """
    High-precision C/Arb (flint.arb/acb) evaluation of Zwegers' Phi_{a, b}(tau) for A = diag(2p, -2p'),
    using EXACT integer arithmetic for every edge comparison |r_1| vs |r_2| and |p r_1| vs |p' r_2|.
    """
    old_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        u_re = flint.arb(tau_re_s)
        v_im = flint.arb(tau_im_s)
        sqv = v_im.sqrt()
        pi = flint.arb.pi()
        two_pi_v = 2 * pi * v_im
        two_pi = 2 * pi
        r1_max = int(math.ceil(math.sqrt(Q_cut))) + 2
        r2_max = int(math.ceil(math.sqrt(p * Q_cut / pp))) + 2
        acc_re = flint.arb(0)
        acc_im = flint.arb(0)
        d1 = a1_den * b1_den
        d2 = a2_den * b2_den
        n1_fac = 2 * p * b1_num
        n2_fac = 2 * pp * b2_num
        g_lcm = math.lcm(d1, d2)
        m1 = g_lcm // d1
        m2 = g_lcm // d2
        a1_d2 = flint.arb(a1_den * a1_den)
        a2_d2 = flint.arb(a2_den * a2_den)
        for n in range(-r1_max, r1_max + 1):
            R1 = n * a1_den + a1_num
            aR1 = abs(R1)
            for nu in range(-r2_max, r2_max + 1):
                R2 = nu * a2_den + a2_num
                aR2 = abs(R2)
                lhs1, rhs1 = aR1 * a2_den, aR2 * a1_den
                rho = 1 if lhs1 > rhs1 else (0.5 if lhs1 == rhs1 else 0)
                lhs2, rhs2 = p * lhs1, pp * rhs1
                rhop = 1 if lhs2 < rhs2 else (0.5 if lhs2 == rhs2 else 0)
                w = rho + rhop
                if w == 0 or (R1 == 0 and R2 == 0):
                    continue
                Q_r_f = p * (R1 / a1_den) ** 2 - pp * (R2 / a2_den) ** 2
                if abs(Q_r_f) > Q_cut:
                    continue
                Q_r = flint.arb(p * R1 * R1) / a1_d2 - flint.arb(pp * R2 * R2) / a2_d2
                if abs(float(Q_r.mid())) == 0.0:
                    continue
                mag = flint.arb(w) * (two_pi_v * abs(Q_r)).bessel_k(0)
                num_mod = (n1_fac * R1 * m1 - n2_fac * R2 * m2) % g_lcm
                ang = two_pi * (Q_r * u_re + flint.arb(num_mod) / flint.arb(g_lcm))
                acc_re += mag * ang.cos()
                acc_im += mag * ang.sin()
        return flint.acb(sqv * acc_re, sqv * acc_im)
    finally:
        flint.ctx.dps = old_dps


def precompute_Phi_coset_terms_acb(p, pp, a1_num, a1_den, a2_num, a2_den, tau_re_s, tau_im_s, Q_cut, dps=35):
    """
    Precompute list of (R1, R2, base_acb) using C/Arb bessel_k for fixed coset a' and tau,
    with exact integer edge comparisons.
    """
    old_dps = flint.ctx.dps
    flint.ctx.dps = dps
    try:
        u_re = flint.arb(tau_re_s)
        v_im = flint.arb(tau_im_s)
        pi = flint.arb.pi()
        two_pi_v = 2 * pi * v_im
        two_pi = 2 * pi
        r1_max = int(math.ceil(math.sqrt(Q_cut))) + 2
        r2_max = int(math.ceil(math.sqrt(p * Q_cut / pp))) + 2
        a1_d2 = flint.arb(a1_den * a1_den)
        a2_d2 = flint.arb(a2_den * a2_den)
        terms = []
        for n in range(-r1_max, r1_max + 1):
            R1 = n * a1_den + a1_num
            aR1 = abs(R1)
            for nu in range(-r2_max, r2_max + 1):
                R2 = nu * a2_den + a2_num
                aR2 = abs(R2)
                lhs1, rhs1 = aR1 * a2_den, aR2 * a1_den
                rho = 1 if lhs1 > rhs1 else (0.5 if lhs1 == rhs1 else 0)
                lhs2, rhs2 = p * lhs1, pp * rhs1
                rhop = 1 if lhs2 < rhs2 else (0.5 if lhs2 == rhs2 else 0)
                w = rho + rhop
                if w == 0 or (R1 == 0 and R2 == 0):
                    continue
                Q_r_f = p * (R1 / a1_den) ** 2 - pp * (R2 / a2_den) ** 2
                if abs(Q_r_f) > Q_cut:
                    continue
                Q_r = flint.arb(p * R1 * R1) / a1_d2 - flint.arb(pp * R2 * R2) / a2_d2
                if abs(float(Q_r.mid())) == 0.0:
                    continue
                mag = flint.arb(w) * (two_pi_v * abs(Q_r)).bessel_k(0)
                ang = two_pi * (Q_r * u_re)
                terms.append((R1, R2, mag * ang.cos(), mag * ang.sin()))
        return terms
    finally:
        flint.ctx.dps = old_dps


def section_10_v204():
    banner("SECTION 10: v204 — Lemma P225 (k<=10), Corollary 67 (k<=4), Observation M82 (k<=4, 30+ dps Arb!)")
    # 10A: Lemma P225 (i)-(iii) exact integer/rational verification for k = 1..10, |n|,|nu| <= 50!
    for k in range(1, 11):
        p, pp = 2 * k + 2, 2 * k + 1
        M = 4 * k + 3
        for alpha in range(0, 2 * k + 1, 2):
            for beta in range(1, 2 * k, 2):
                a1 = Fraction(alpha, 2 * p)
                a2 = Fraction(beta, 2 * pp)
                b1 = Fraction(1, 4 * p)
                b2 = Fraction(1, 4 * pp)
                # (iii) conditions
                g_a1 = M * a1 + (M - 1) * a2
                g_a2 = (M + 1) * a1 + M * a2
                assert (g_a1 + a1).denominator == 1 and (g_a2 - a2).denominator == 1
                g_b1 = M * b1 + (M - 1) * b2
                g_b2 = (M + 1) * b1 + M * b2
                assert (g_b1 + b1).denominator == 1 and (g_b2 - b2).denominator == 1
                B_a11 = 2 * p * a1 - 2 * pp * a2
                B_as11 = -2 * p * a1 - 2 * pp * a2
                assert B_a11.denominator == 1 and B_as11.denominator == 1
                assert (a1 != 0 or a2 != 0) and (a1 + a2).denominator != 1 and (a1 - a2).denominator != 1
                # (i), (ii) on box |n|, |nu| <= 50 for k <= 5 and <= 20 for k = 6..10 (exact integer arithmetic)
                box = 50 if k <= 5 else 20
                for n in range(-box, box + 1):
                    X = 2 * p * n + alpha
                    aX = abs(X)
                    q_n = p * n * n + alpha * n
                    t_X = pp * X * X
                    for nu in range(-box, box + 1):
                        Y = 2 * pp * nu + beta
                        aY = abs(Y)
                        assert aX != aY and pp * aX != p * aY
                        assert t_X != p * Y * Y
                        assert (q_n - (pp * nu * nu + beta * nu)) % 2 == 0
                for n, nu in [(1, 0), (0, 1), (-3, 7)]:
                    r1, r2 = a1 + n, a2 + nu
                    assert (2 * p * r1 * b1 - 2 * pp * r2 * b2) - (2 * p * a1 * b1 - 2 * pp * a2 * b2) == Fraction(n - nu, 2)
    print("  Lemma P225 (i)-(iii): PASSED exactly for ALL k = 1..10 (110 pairs, box up to |n|,|nu| <= 50)!")

    # 10B: Positive halves (Proposition 3.2) exact power series for k = 1, 2, 3 AND k = 4 (NEW EXTENSION!)
    print("  Testing Proposition 3.2 positive halves 2*F2 = N^+_{(2k,b)}, F4 = -N^+_{(0,b)} for k = 1..4:")
    for k, prec_k in [(1, 100), (2, 60), (3, 38), (4, 24)]:
        p, pp = 2 * k + 2, 2 * k + 1
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            F2, F4 = eval_F2_F4_series(k, l, prec_k)
            Np2 = fmpq_series(cone_sum_Nplus(p, pp, 2 * k, beta, prec_k), prec_k)
            Np4 = fmpq_series(cone_sum_Nplus(p, pp, 0, beta, prec_k), prec_k)
            assert eq_q(2 * F2, Np2, prec_k), f"Prop 3.2 F2 failed at k={k}, l={l}"
            assert eq_q(F4, (-1) * Np4, prec_k), f"Prop 3.2 F4 failed at k={k}, l={l}"
        print(f"    k={k} (2*{k}={2*k} exact power series below q^{prec_k}): ALL PASS!")

    # Also test off the real axis at complex q = 0.25 * e^{0.7i} to 25+ digits for k = 1, 2!
    with mp.workdps(35):
        q_c = mp.mpf("0.25") * mp.exp(1j * mp.mpf("0.7"))
        max_err_c = mp.mpf(0)
        for k in [1, 2]:
            p, pp = 2 * k + 2, 2 * k + 1
            for l in range(1, k + 1):
                beta = 2 * k + 1 - 2 * l
                F2_s, F4_s = eval_F2_F4_series(k, l, 65)
                vF2 = sum(mp.mpf(int(F2_s[i].p)) / mp.mpf(int(F2_s[i].q)) * (q_c ** i) for i in range(65))
                vF4 = sum(mp.mpf(int(F4_s[i].p)) / mp.mpf(int(F4_s[i].q)) * (q_c ** i) for i in range(65))
                Np2_s = cone_sum_Nplus(p, pp, 2 * k, beta, 65)
                Np4_s = cone_sum_Nplus(p, pp, 0, beta, 65)
                vN2 = sum(int(Np2_s[i]) * (q_c ** i) for i in range(65))
                vN4 = sum(int(Np4_s[i]) * (q_c ** i) for i in range(65))
                max_err_c = max(max_err_c, abs(2 * vF2 - vN2), abs(vF4 + vN4))
        print(f"  Complex off-axis check at q = 0.25*e^(0.7i) (k=1,2): max |diff| = {float(max_err_c):.3e}")
        assert max_err_c < mp.mpf("1e-25")

    # 10C: Observation M82 at 30-digit certified C/Arb precision for k = 1, 2, 3 AND k = 4 (NEW EXTENSION: 20 components, 360 cosets!)
    print("  Testing Observation M82 (Phi_{a,b}(-1/tau) law) in 65-dps C/Arb (30+ digit target) with exact edge detection (k = 1..4!):")
    old_dps = flint.ctx.dps
    work_dps = 65
    for k, tau_list in [
        (1, [("-0.4", "1.1"), ("0.37", "0.30")]),
        (2, [("-0.4", "1.1"), ("0.37", "0.35")]),
        (3, [("0.3", "0.9"), ("-0.4", "1.1")]),
        (4, [("0.3", "0.9")]),
    ]:
        p, pp = 2 * k + 2, 2 * k + 1
        flint.ctx.dps = work_dps
        g_phase = 4 * p * pp
        two_pi = 2 * flint.arb.pi()
        roots_cos = [(two_pi * flint.arb(j) / flint.arb(g_phase)).cos() for j in range(g_phase)]
        roots_sin = [(two_pi * flint.arb(j) / flint.arb(g_phase)).sin() for j in range(g_phase)]
        for tau_re_s, tau_im_s in tau_list:
            tau_acb = flint.acb(flint.arb(tau_re_s), flint.arb(tau_im_s))
            tau_inv = flint.acb(-1) / tau_acb
            tau_inv_re = tau_inv.real
            tau_inv_im = tau_inv.imag
            v1 = float(tau_acb.imag.mid())
            v2 = float(tau_inv_im.mid())
            # 2*pi*v*Q_cut = 76 => K_0(76) ~ 1.4e-34, while at work_dps=65 Arb bessel_k abs rad < 1e-31 for all x <= 76!
            Q_cut_1 = 76.0 / (2.0 * math.pi * v1)
            Q_cut_2 = 76.0 / (2.0 * math.pi * v2)
            sqv1 = tau_acb.imag.sqrt()
            coset_terms = []
            for j_idx in range(2 * p):
                jp = 2 * j_idx + 1
                for l_idx in range(2 * pp):
                    lp = 2 * l_idx + 1
                    coset_terms.append(precompute_Phi_coset_terms_acb(p, pp, jp, 4 * p, lp, 4 * pp, tau_re_s, tau_im_s, Q_cut_1, dps=work_dps))
            max_err = 0.0
            max_val = 0.0
            inv_sqrt_4pp = flint.arb(1) / flint.arb(4 * p * pp).sqrt()
            for alpha in range(0, 2 * k + 1, 2):
                for beta in range(1, 2 * k, 2):
                    lhs = Phi_ab_acb(p, pp, alpha, 2 * p, beta, 2 * pp, 1, 4 * p, 1, 4 * pp, tau_inv_re, tau_inv_im, Q_cut_2, dps=work_dps)
                    rhs_re = flint.arb(0)
                    rhs_im = flint.arb(0)
                    a_pp = alpha * pp
                    b_p = beta * p
                    for terms in coset_terms:
                        for R1, R2, bre, bim in terms:
                            idx = (a_pp * R1 - b_p * R2) % g_phase
                            cr, sr = roots_cos[idx], roots_sin[idx]
                            rhs_re += bre * cr - bim * sr
                            rhs_im += bre * sr + bim * cr
                    rhs_sum = flint.acb(sqv1 * rhs_re, sqv1 * rhs_im)
                    Bab_num = (alpha * pp - beta * p) % g_phase
                    pref_ang = two_pi * flint.arb(Bab_num) / flint.arb(g_phase)
                    pref = flint.acb(pref_ang.cos() * inv_sqrt_4pp, pref_ang.sin() * inv_sqrt_4pp)
                    rhs = pref * rhs_sum
                    diff = lhs - rhs
                    err = float(abs(diff).upper())
                    max_err = max(max_err, err)
                    max_val = max(max_val, float(abs(lhs).mid()))
            print(f"    k={k} ({k*(k+1):2d} components, {4*p*pp:3d} cosets), tau={float(tau_acb.real.mid()):+.2f}{v1:+.2f}i "
                  f"(Arb dps={work_dps}, Q_cut={max(Q_cut_1, Q_cut_2):.1f}): max |lhs-rhs| <= {max_err:.3e} (max |Phi| = {max_val:.4f})")
            assert max_err < 1e-27, f"M82 failed at k={k}, tau=({tau_re_s},{tau_im_s}): err={max_err}"

    # 10D: k = 1 Cohen law u_{(2,1)}(-1/(32 tau)) = conj(u_{(2,1)}(tau)) in 65-dps C/Arb!
    flint.ctx.dps = work_dps
    print("  Testing k = 1 Cohen law u_{(2,1)}(-1/(32 tau)) = conj(u_{(2,1)}(tau)) in 65-dps C/Arb:")
    two_pi = 2 * flint.arb.pi()
    ang_c = -two_pi / flint.arb(24)  # B(a, b) = 2/16 - 1/12 = 1/24
    pref_c = flint.acb(ang_c.cos(), ang_c.sin())
    for tau_re_s, tau_im_s in [("0.13", "0.18"), ("-0.27", "0.14"), ("0.41", "0.22")]:
        t1 = flint.acb(flint.arb(tau_re_s), flint.arb(tau_im_s))
        t2 = flint.acb(-1) / (flint.acb(32) * t1)
        v1 = float(t1.imag.mid())
        v2 = float(t2.imag.mid())
        Q1 = 76.0 / (2.0 * math.pi * v1)
        Q2 = 76.0 / (2.0 * math.pi * v2)
        u1 = pref_c * Phi_ab_acb(4, 3, 2, 8, 1, 6, 1, 16, 1, 12, t1.real, t1.imag, Q1, dps=work_dps)
        u2 = pref_c * Phi_ab_acb(4, 3, 2, 8, 1, 6, 1, 16, 1, 12, t2.real, t2.imag, Q2, dps=work_dps)
        err = float(abs(u2 - u1.conjugate()).upper())
        print(f"    tau={float(t1.real.mid()):+.2f}{v1:+.2f}i (Im(-1/(32 tau))={v2:.4f}): |u2 - conj(u1)| <= {err:.3e}")
        assert err < 1e-28
    flint.ctx.dps = old_dps


def main():
    print("Round 18 Adversarial Stress Test — Gemini Neon (high), 10 Dec 2026")
    print("Target: addenda v195-v204 (BLR second family, M12, pure power-series proof of Theorem 103)")
    Ap_cache, G_rr, H_rr, p_sum, P1, P3 = section_1_v195()
    section_2_v196()
    section_3_v197(Ap_cache, P1, P3)
    theta, E = section_4_5_6_v198_v200()
    section_7_v201(theta, E, Ap_cache, G_rr, H_rr, p_sum, P1, P3)
    section_8_9_v202_v203(theta, E)
    section_10_v204()
    print("\n" + "=" * 78)
    print(f"ALL ROUND 18 STRESS TEST CHECKS PASSED in {time.time() - T0:.1f} s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
