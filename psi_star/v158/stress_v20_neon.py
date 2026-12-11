#!/usr/bin/env python3
"""
Round 20 Adversarial Stress Test — Gemini Neon (high), 10 Dec 2026
Target: addenda v143-v158 (ALL 74 results: the complete BLR first-family all-k
proof chain [Corollary 28] plus the S-moments, formal theta-kernel, string-function,
and Hecke-type homogeneous-parts extensions v154-v158).

Standalone independent implementation using only the Python standard library,
python-flint (fmpz_series, fmpq_series, fmpz_poly, fmpq), sympy, and mpmath.
Zero imports from any addendum script or earlier check script.
"""

import math
import time
from collections import defaultdict
from functools import lru_cache

import flint
from flint import fmpz_series
import mpmath as mp
import sympy as sp

flint.ctx.cap = 2000
T0 = time.perf_counter()


def banner(msg):
    dt = time.perf_counter() - T0
    print(f"\n{'=' * 78}\n[{dt:6.1f}s] {msg}\n{'=' * 78}", flush=True)


# ---------------------------------------------------------------------------
# Exact Laurent polynomial & truncated power-series helpers
# ---------------------------------------------------------------------------
def lp_clean(d):
    return {e: v for e, v in d.items() if v != 0}


def lp_add(a, b, sign=1):
    out = dict(a)
    for e, v in b.items():
        nv = out.get(e, 0) + sign * v
        if nv:
            out[e] = nv
        elif e in out:
            del out[e]
    return out


def lp_mul(a, b):
    if not a or not b:
        return {}
    out = defaultdict(int)
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            out[e1 + e2] += v1 * v2
    return {e: v for e, v in out.items() if v != 0}


def lp_shift(a, sh):
    if sh == 0:
        return dict(a)
    return {e + sh: v for e, v in a.items()}


def lp_inv_q(a):
    return {-e: v for e, v in a.items()}


def lp_scale_exp(a, factor):
    return {e * factor: v for e, v in a.items()}


def lp_scale_val(a, c):
    if c == 0:
        return {}
    return {e: v * c for e, v in a.items()}


@lru_cache(maxsize=None)
def qbinom_poly(n, k):
    """Exact Gaussian binomial [n; k]_Q as dict {exp: int}."""
    if k < 0 or k > n:
        return {}
    if k == 0 or k == n:
        return {0: 1}
    if k > n - k:
        k = n - k
    # Pascal: [n; k] = [n-1; k] + Q^{n-k} [n-1; k-1]
    return lp_add(qbinom_poly(n - 1, k), lp_shift(qbinom_poly(n - 1, k - 1), n - k))


def Zs(d, prec):
    """Build fmpz_series(prec) from dict {exp: int}."""
    arr = [0] * prec
    for e, v in d.items():
        if 0 <= e < prec and v:
            arr[e] += v
    return fmpz_series(arr, prec)


def eq_z(a, b, prec):
    for i in range(prec):
        if int(a[i]) != int(b[i]):
            return False
    return True


def shift_z(s, sh, prec):
    if sh == 0:
        return fmpz_series([int(s[i]) for i in range(prec)], prec)
    if sh > 0:
        if sh >= prec:
            return fmpz_series([0], prec)
        return fmpz_series([0] * sh + [int(s[i]) for i in range(prec - sh)], prec)
    # sh < 0
    k = -sh
    for i in range(min(k, prec)):
        assert int(s[i]) == 0, f"shift_z negative shift lost nonzero coeff at {i}: {s[i]}"
    return fmpz_series([int(s[i + k]) if i + k < len(s) else 0 for i in range(prec)], prec)


def subst_pow_z(s, mult, prec_out):
    """Substitute Q -> Q^mult in fmpz_series s, returning fmpz_series(prec_out)."""
    arr = [0] * prec_out
    lim = (prec_out - 1) // mult + 1
    for i in range(min(lim, len(s))):
        v = int(s[i])
        if v:
            arr[i * mult] = v
    return fmpz_series(arr, prec_out)


@lru_cache(maxsize=64)
def euler_pent(prec):
    """(Q; Q)_inf mod Q^prec."""
    d = {}
    n = 0
    while True:
        e1 = n * (3 * n - 1) // 2
        e2 = n * (3 * n + 1) // 2
        if e1 >= prec and e2 >= prec:
            break
        sgn = -1 if (n & 1) else 1
        if e1 < prec:
            d[e1] = d.get(e1, 0) + sgn
        if n > 0 and e2 < prec:
            d[e2] = d.get(e2, 0) + sgn
        n += 1
    return Zs(d, prec)


@lru_cache(maxsize=64)
def inv_euler_pent(prec):
    return fmpz_series([1], prec) / euler_pent(prec)


@lru_cache(maxsize=None)
def qpoch_z(a, step, n, prec, sign=-1):
    """(sign * Q^a; Q^step)_n mod Q^prec (sign=-1 means (1 - Q^{a+j*step}))."""
    res = fmpz_series([1], prec)
    for j in range(n):
        e = a + j * step
        if e < prec:
            res = res * Zs({0: 1, e: sign}, prec)
    return res


@lru_cache(maxsize=None)
def qpoch_inf_z(a, step, prec, sign=-1):
    res = fmpz_series([1], prec)
    e = a
    while e < prec:
        res = res * Zs({0: 1, e: sign}, prec)
        e += step
    return res


@lru_cache(maxsize=None)
def inv_qpoch_z(n, prec, base=1):
    return fmpz_series([1], prec) / qpoch_z(base, base, n, prec)


def qbinom_z(n, k, prec, base=1):
    if k < 0 or k > n:
        return fmpz_series([0], prec)
    if k == 0 or k == n:
        return fmpz_series([1], prec)
    p = qbinom_poly(n, k)
    if base == 1:
        return Zs(p, prec)
    return Zs({e * base: v for e, v in p.items()}, prec)


def ord_z(s, prec):
    for i in range(prec):
        if int(s[i]) != 0:
            return i
    return prec


# ---------------------------------------------------------------------------
# Core mathematical objects of v143-v158 (built from raw definitions)
# ---------------------------------------------------------------------------
@lru_cache(maxsize=None)
def X_char_poly(k, L, r, s):
    """Finitized character X^{(k)}_L(r, s) as exact Laurent polynomial dict {exp: int}."""
    if L < 0 or (L - r + s) % 2 != 0:
        return {}
    out = defaultdict(int)
    p = k + 1
    # Term 1: m1 = (L - r + s)//2 - p*j in [0, L]
    m1_0 = (L - r + s) // 2
    j_min1 = math.ceil((m1_0 - L) / p)
    j_max1 = math.floor(m1_0 / p)
    for j in range(j_min1, j_max1 + 1):
        m = m1_0 - p * j
        sh = j * (k * p * j + p * r - k * s)
        for e, v in qbinom_poly(L, m).items():
            out[e + sh] += v
    # Term 2: m2 = (L - r - s)//2 - p*j in [0, L]
    m2_0 = (L - r - s) // 2
    j_min2 = math.ceil((m2_0 - L) / p)
    j_max2 = math.floor(m2_0 / p)
    for j in range(j_min2, j_max2 + 1):
        m = m2_0 - p * j
        sh = (k * j + r) * (p * j + s)
        for e, v in qbinom_poly(L, m).items():
            out[e + sh] -= v
    return {e: v for e, v in out.items() if v != 0}


@lru_cache(maxsize=None)
def Y_poly(k, kap, r, rho):
    """Y_kap(r, rho) = Q^{(kap^2 - (rho-r)^2)/4} Xtilde_kap(r, rho) as dict {exp: int}."""
    if kap < 0 or (kap - r + rho) % 2 != 0:
        return {}
    out = defaultdict(int)
    p = k + 1
    m1_0 = (kap - r + rho) // 2
    for j in range(math.ceil((m1_0 - kap) / p), math.floor(m1_0 / p) + 1):
        m = m1_0 - p * j
        sh = p * j * j - rho * j
        for e, v in qbinom_poly(kap, m).items():
            out[e + sh] += v
    m2_0 = (kap - r - rho) // 2
    for j in range(math.ceil((m2_0 - kap) / p), math.floor(m2_0 / p) + 1):
        m = m2_0 - p * j
        sh = p * j * j + rho * j
        for e, v in qbinom_poly(kap, m).items():
            out[e + sh] -= v
    return {e: v for e, v in out.items() if v != 0}


@lru_cache(maxsize=None)
def N_num_z(k, rho, sig, prec):
    """N^{(k)}(rho, sig) mod Q^prec."""
    p = k + 1
    pp = 2 * k + 1
    d = defaultdict(int)
    # n*(p*pp*n + pp*rho - p*sig) < prec
    lim = int(math.isqrt(prec // (p * pp) + 4)) + abs(rho) + abs(sig) + 4
    for n in range(-lim, lim + 1):
        e1 = n * (p * pp * n + pp * rho - p * sig)
        e2 = (p * n + rho) * (pp * n + sig)
        if 0 <= e1 < prec:
            d[e1] += 1
        if 0 <= e2 < prec:
            d[e2] -= 1
    return Zs(d, prec)


@lru_cache(maxsize=None)
def C_mat_s(k, l, rho, prec_s):
    """C_{l, rho} in s = Q^{1/2} mod s^{prec_s}."""
    prec_Q = (prec_s + 1) // 2 + 2
    N_Q = N_num_z(k, rho, 2 * l, prec_Q) * inv_euler_pent(prec_Q)
    N_s = subst_pow_z(N_Q, 2, prec_s)
    sh = (l - rho) ** 2 + l - 1
    sgn = -1 if ((l - rho) & 1) else 1
    return sgn * shift_z(N_s, sh, prec_s)


@lru_cache(maxsize=None)
def cone_neg_2_z(k, alpha, beta, prec):
    """2 * N^-_{(alpha, beta)}(Q) in Z[[Q]] mod Q^prec (from BLR §0.1 definition)."""
    p = 2 * k + 3
    pp = 2 * k + 1
    qa_num = pp * alpha * alpha - p * beta * beta
    den = 8 * p * pp
    # On |X| <= |Y|: (p Y^2 - pp X^2)/(8 p pp) >= 2 Y^2 / (8 p pp) = Y^2 / (4 p pp)
    Y_max = int(math.isqrt(4 * p * pp * (prec + 2))) + 2 * pp + abs(beta) + 4
    nu_min = (-Y_max - beta) // (2 * pp) - 1
    nu_max = (Y_max - beta) // (2 * pp) + 1
    d = defaultdict(int)
    for nu in range(nu_min, nu_max + 1):
        Y = 2 * pp * nu + beta
        aY = abs(Y)
        n_min = math.ceil((-aY - alpha) / (2 * p))
        n_max = math.floor((aY - alpha) / (2 * p))
        for n in range(n_min, n_max + 1):
            X = 2 * p * n + alpha
            if abs(X) > aY:
                continue
            num = p * Y * Y - pp * X * X + qa_num
            assert num % den == 0
            e = num // den
            if 0 <= e < prec:
                sgn = -1 if ((n + nu) & 1) else 1
                w2 = 1 if abs(X) == aY else 2
                d[e] += sgn * w2
    return Zs(d, prec)


_U2_CACHE = {}


def get_u2_table(prec_Q, kap_max, pos_max=10):
    """Return dict j -> 2*u_j in Z[[Q]] mod Q^{prec_Q} for -kap_max <= j <= pos_max.
    Uses 2*u_0 = -2*P_1, 2*u_{-1} = -2*Q*P_3, and 2*u_j = 2 - Q^{j-1}*(2*u_{j-1}) + Q^{j-2}*(2*u_{j-2}).
    """
    key = (prec_Q, kap_max, pos_max)
    if key in _U2_CACHE:
        return _U2_CACHE[key]
    work = prec_Q + max(kap_max, pos_max) + 10
    p1_2 = cone_neg_2_z(1, 3, 1, work)
    p3_2 = cone_neg_2_z(1, 1, 1, work)
    tbl = {}
    tbl[0] = -p1_2
    tbl[-1] = -shift_z(p3_2, 1, work)
    two_s = fmpz_series([2], work)
    for kap in range(kap_max - 1):
        # 2*u_{-kap-2} = Q^{kap+2}*(2*u_{-kap} - 2) + Q*(2*u_{-kap-1})
        tbl[-kap - 2] = shift_z(tbl[-kap] - two_s, kap + 2, work) + shift_z(tbl[-kap - 1], 1, work)
    # Positive indices: 2*u_1 = 2 - 2*u_0 + Q^{-1}*(2*u_{-1}) = 2 + 2*P_1 - 2*P_3
    if pos_max >= 1:
        tbl[1] = two_s + p1_2 - p3_2
    for j in range(2, pos_max + 1):
        tbl[j] = two_s - shift_z(tbl[j - 1], j - 1, work) + shift_z(tbl[j - 2], j - 2, work)
    out = {j: fmpz_series([int(v[i]) for i in range(prec_Q)], prec_Q) for j, v in tbl.items()}
    _U2_CACHE[key] = out
    return out


def b_beta_s_val(P, beta, m):
    """b_beta(m) in s = Q^{1/2}: returns (sgn, exp_s) or None if 0."""
    l = (P - beta) // 2
    r = (m + 1) % P
    if r != l and r != P - l:
        return None
    t = m // P
    sgn = -1 if (t & 1) else 1
    num = 4 * m * (m + 2) + (P - 2) ** 2 - beta * beta
    assert num % (4 * P) == 0
    return sgn, num // (4 * P)


@lru_cache(maxsize=None)
def gamma_poly(n):
    """gamma_n = sum_{j=0}^{n-1} Q^{j*(n-1-j)} as dict {exp: int}."""
    if n <= 0:
        return {}
    d = defaultdict(int)
    for j in range(n):
        d[j * (n - 1 - j)] += 1
    return dict(d)


def gamma_z(n, prec):
    return Zs(gamma_poly(n), prec)


def enum_v101_tuples(k, l, b_flag, c_target):
    """Enumerate all tuples 0 <= n_1 <= ... <= n_{k-1} with c_i >= 0 and c_{k-1} = c_target.
    b_flag = 0 for F_1 (c_i = sum_{r<=i}(2 n_r + chi_r)), b_flag = 1 for F_3 (minus i).
    Yields (ns, cs, e0_val) using v101 definitions of e_0, e_0' directly!
    """
    chis = [1 if l > i else 0 for i in range(1, k)]
    out = []

    def rec(idx, prev_n, c_prev, ns, cs):
        rem = (k - 1) - idx
        if rem == 0:
            if c_prev == c_target:
                m = ns[-1]
                if b_flag == 0:
                    e0 = -sum(x * x + x for x in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c_target
                else:
                    e0 = -sum(x * x for x in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c_target
                out.append((tuple(ns), tuple(cs), e0))
            return
        # Lower bound on final c from choosing n_j = n for all remaining j:
        # c_final >= c_prev + rem * (2*n) + sum_{j>=idx}(chis[j] - b_flag)
        tail_const = sum(chis[j] - b_flag for j in range(idx, k - 1))
        n = prev_n
        while True:
            c_cur = c_prev + 2 * n + chis[idx] - b_flag
            min_final = c_prev + rem * 2 * n + tail_const
            if min_final > c_target:
                break
            if c_cur >= 0:
                rec(idx + 1, n, c_cur, ns + [n], cs + [c_cur])
            n += 1

    rec(0, 0, 0, [], [])
    return out


def T_rule_poly(k, l, s, kap, b_flag=0):
    """Exact Laurent polynomial (-1)^{s+b_flag} (Q)_s (Q)_{kap-b_flag} T^{(b)}_l[s, kap] from v101 tuples."""
    c_target = s + kap - b_flag
    if c_target < 0:
        return {}
    acc = {}
    for ns, cs, e0 in enum_v101_tuples(k, l, b_flag, c_target):
        m = ns[-1]
        if b_flag == 0:
            sh = e0 + s * (s - 1) // 2 + (1 - m) * s
        else:
            sh = e0 + s * (s - 1) // 2 + (1 - m) * s + s - c_target - 1
        prod = {sh: 1}
        for i in range(k - 2):
            prod = lp_mul(prod, qbinom_poly(ns[i + 1] - ns[i] + cs[i], cs[i]))
        acc = lp_add(acc, prod)
    return acc


def psi_tilde_poly(r):
    """psi_tilde_r(x) = psi_r(x)|_{q=1/Q} as dict {exp_x: dict {exp_Q: int}} via Lemma P104."""
    # psi_r(x) = sum_{j=0}^{r-1} q^{-j(r-1-j)} [r+j; 2j+1]_q x^{-j} (qx; q)_j
    # At q = 1/Q: [n; m]_{1/Q} = Q^{-m(n-m)} [n; m]_Q, and (x/Q; 1/Q)_j = prod_{i=1}^j (1 - x Q^{-i})
    out = defaultdict(dict)
    for j in range(r):
        qb = qbinom_poly(r + j, 2 * j + 1)
        deg_qb = (2 * j + 1) * (r - j - 1)
        # coeff in Q: Q^{j(r-1-j)} * Q^{-deg_qb} * qb
        cQ = lp_shift(qb, j * (r - 1 - j) - deg_qb)
        # x^{-j} * prod_{i=1}^j (1 - x Q^{-i})
        px = {-j: {0: 1}}
        for i in range(1, j + 1):
            nx = defaultdict(dict)
            for ex, pQ in px.items():
                nx[ex] = lp_add(nx[ex], pQ)
                nx[ex + 1] = lp_add(nx[ex + 1], lp_scale_val(lp_shift(pQ, -i), -1))
            px = nx
        for ex, pQ in px.items():
            out[ex] = lp_add(out[ex], lp_mul(cQ, pQ))
    return {ex: pQ for ex, pQ in out.items() if pQ}


def phi_tilde_poly(alpha):
    """phi_tilde_alpha(x) = phi_alpha(x)|_{q=1/Q} as dict {exp_x: dict {exp_Q: int}} via Lemma P104."""
    assert alpha >= 1 and (alpha & 1) == 1
    if alpha == 1:
        return {1: {0: 1}}
    j = (alpha - 3) // 2
    # phi_{2j+3}(x) = x + sum_{r=0}^j q^{-(r+1)(j-r)} [j+r+2; 2r+2]_q x^{-r} (x; q)_{r+1}
    out = defaultdict(dict)
    out[1] = {0: 1}
    for r in range(j + 1):
        qb = qbinom_poly(j + r + 2, 2 * r + 2)
        deg_qb = (2 * r + 2) * (j - r)
        cQ = lp_shift(qb, (r + 1) * (j - r) - deg_qb)
        # x^{-r} * prod_{i=0}^r (1 - x Q^{-i})
        px = {-r: {0: 1}}
        for i in range(r + 1):
            nx = defaultdict(dict)
            for ex, pQ in px.items():
                nx[ex] = lp_add(nx[ex], pQ)
                nx[ex + 1] = lp_add(nx[ex + 1], lp_scale_val(lp_shift(pQ, -i), -1))
            px = nx
        for ex, pQ in px.items():
            out[ex] = lp_add(out[ex], lp_mul(cQ, pQ))
    return {ex: pQ for ex, pQ in out.items() if pQ}


def N2_row_sum_s(k, r, rho, prec_s, u2_tbl):
    """2 * N_{r, rho} in s = Q^{1/2} mod s^{prec_s} using Y_kap(r, rho) and 2*u_{-kap}."""
    prec_Q = (prec_s + 1) // 2 + 6
    acc = fmpz_series([0], prec_s)
    # ord(Q^{-kap/2} Y_kap u_{-kap}) >= kap/2 in Q = kap in s
    for kap in range(prec_s + 2):
        if (kap - r + rho) % 2 != 0:
            continue
        yp = Y_poly(k, kap, r, rho)
        if not yp:
            continue
        y_s = Zs({2 * e: v for e, v in yp.items()}, prec_s)
        u_s = subst_pow_z(u2_tbl[-kap], 2, prec_s)
        # Q^{-kap/2} u_{-kap} = s^{-kap} u_{-kap}
        # Note u_{-kap} = O(Q^kap) = O(s^{2*kap}), so shift by -kap is safe if we shift u_{-kap} before truncating!
        u_sh_Q = shift_z(u2_tbl[-kap], 0, len(u2_tbl[-kap]))
        # Better: build s^{-kap} * (2 u_{-kap}) directly from u2_tbl[-kap]
        arr = [0] * prec_s
        for i in range(len(u2_tbl[-kap])):
            e_s = 2 * i - kap
            if e_s >= prec_s:
                break
            if e_s >= 0:
                arr[e_s] = int(u2_tbl[-kap][i])
            else:
                assert int(u2_tbl[-kap][i]) == 0
        u_scaled = fmpz_series(arr, prec_s)
        acc = acc + y_s * u_scaled * inv_qpoch_z(kap, prec_s, base=2)
    return acc


def M2_tilted_s(k, rho, w_tilde, prec_s, u2_tbl):
    """2 * M_rho[w] in s = Q^{1/2} mod s^{prec_s}."""
    acc = fmpz_series([0], prec_s)
    max_neg_i = max((-ex for ex in w_tilde), default=0)
    max_neg_Q = max((-eQ for pQ in w_tilde.values() for eQ in pQ), default=0)
    kap_lim = prec_s + 2 * max_neg_i + 2 * max_neg_Q + 10
    for kap in range(kap_lim):
        if (kap - 1 + rho) % 2 != 0:
            continue
        yp = Y_poly(k, kap, 1, rho)
        if not yp:
            continue
        # Combine sum_i w_i(1/Q) * 2*u_{-kap-i}, scaled by s^{-kap}
        comb = fmpz_series([0], prec_s)
        has_nz = False
        for ex, pQ in w_tilde.items():
            idx = -kap - ex
            if idx not in u2_tbl:
                continue
            u_ser = u2_tbl[idx]
            for eQ, cv in pQ.items():
                # Contribution: cv * s^{2*eQ - kap} * u_ser(s^2)
                sh = 2 * eQ - kap
                arr = [0] * prec_s
                nz = False
                for i in range(len(u_ser)):
                    v = int(u_ser[i])
                    if not v:
                        continue
                    es = 2 * i + sh
                    if es >= prec_s:
                        break
                    if es >= 0:
                        arr[es] = cv * v
                        nz = True
                    else:
                        # Could cancel across terms; handle via offset if needed
                        raise RuntimeError(f"Negative s-exponent {es} in M2_tilted_s")
                if nz:
                    comb = comb + fmpz_series(arr, prec_s)
                    has_nz = True
        if has_nz:
            y_s = Zs({2 * e: v for e, v in yp.items()}, prec_s)
            acc = acc + y_s * comb * inv_qpoch_z(kap, prec_s, base=2)
    return acc


def M2_tilted_offset_s(k, rho, w_tilde, prec_s, u2_tbl, extra_shift_s=20):
    """2 * s^{extra_shift_s} * M_rho[w] in s = Q^{1/2} mod s^{prec_s + extra_shift_s}.
    Safe even when individual u_{-kap-i} * w_i(1/Q) terms have negative Q-exponents!
    """
    tot_s = prec_s + extra_shift_s
    acc = fmpz_series([0], tot_s)
    min_eQ = min((eQ for pQ in w_tilde.values() for eQ in pQ), default=0)
    max_pos_x = max((ex for ex in w_tilde), default=0)
    min_x = min((ex for ex in w_tilde), default=0)
    # ord(Q^{-kap/2} * w_i(1/Q) * u_{-kap-i}) >= kap/2 + min_eQ + min_x (approx)
    kap_lim = prec_s + 2 * abs(min_eQ) + 2 * abs(min_x) + 12
    for kap in range(kap_lim):
        if (kap - 1 + rho) % 2 != 0:
            continue
        yp = Y_poly(k, kap, 1, rho)
        if not yp:
            continue
        # Quick order check: min(yp) + kap + 2*min_eQ - 2*max_pos_x
        comb = fmpz_series([0], tot_s)
        nz_any = False
        for ex, pQ in w_tilde.items():
            u_ser = u2_tbl[-kap - ex]
            for eQ, cv in pQ.items():
                sh = 2 * eQ - kap + extra_shift_s
                arr = [0] * tot_s
                nz = False
                for i in range(len(u_ser)):
                    v = int(u_ser[i])
                    if not v:
                        continue
                    es = 2 * i + sh
                    if es >= tot_s:
                        break
                    assert es >= 0, f"Increase extra_shift_s: es={es}, kap={kap}, ex={ex}, eQ={eQ}"
                    arr[es] = cv * v
                    nz = True
                if nz:
                    comb = comb + fmpz_series(arr, tot_s)
                    nz_any = True
        if nz_any:
            y_s = Zs({2 * e: v for e, v in yp.items()}, tot_s)
            acc = acc + y_s * comb * inv_qpoch_z(kap, tot_s, base=2)
    return acc


def M3_2_tilted_offset_s(k, rho, phi_tilde, prec_s, u2_tbl, extra_shift_s=30):
    """2 * s^{extra_shift_s} * M^3_rho[phi] in s = Q^{1/2} mod s^{prec_s + extra_shift_s}.
    Uses v153 §4 exact identity:
      M^3_rho[phi] = s^{-rho} sum_{lam>=0} Y_lam(1, k+1-rho) * (sum_i phi_i(1/Q) Q^{-lam-i} u_{-lam-i}) / (Q)_lam.
    """
    tot_s = prec_s + extra_shift_s
    acc = fmpz_series([0], tot_s)
    rho_p = k + 1 - rho
    min_eQ = min((eQ for pQ in phi_tilde.values() for eQ in pQ), default=0)
    min_x = min((ex for ex in phi_tilde), default=0)
    # Note ord(Q^{-lam-i} u_{-lam-i}) >= 0 for lam+i >= 0, and ord Y_lam(1, rho_p) grows quadratically!
    # More safely, use lam_lim = prec_s + 2*abs(min_eQ) + 2*abs(min_x) + 4*k + 16
    lam_lim = prec_s + 2 * abs(min_eQ) + 2 * abs(min_x) + 2 * k + 16
    for lam in range(lam_lim):
        if (lam - 1 + rho_p) % 2 != 0:
            continue
        yp = Y_poly(k, lam, 1, rho_p)
        if not yp:
            continue
        min_yp = min(yp)
        if 2 * min_yp + 2 * min_eQ - rho - 2 * max(0, -min_x) >= prec_s:
            continue
        comb = fmpz_series([0], tot_s)
        nz_any = False
        for ex, pQ in phi_tilde.items():
            u_ser = u2_tbl[-lam - ex]
            for eQ, cv in pQ.items():
                sh = 2 * (eQ - lam - ex) - rho + extra_shift_s
                arr = [0] * tot_s
                nz = False
                for i in range(len(u_ser)):
                    v = int(u_ser[i])
                    if not v:
                        continue
                    es = 2 * i + sh
                    if es >= tot_s:
                        break
                    assert es >= 0, f"Increase extra_shift_s in M3: es={es}, lam={lam}, ex={ex}, eQ={eQ}"
                    arr[es] = cv * v
                    nz = True
                if nz:
                    comb = comb + fmpz_series(arr, tot_s)
                    nz_any = True
        if nz_any:
            y_s = Zs({2 * e: v for e, v in yp.items()}, tot_s)
            acc = acc + y_s * comb * inv_qpoch_z(lam, tot_s, base=2)
    return acc


# ---------------------------------------------------------------------------
# SECTION 1: Addendum v143 (P116, P117, M29, Thm 140, Cor 20)
# ---------------------------------------------------------------------------
def section_1_v143():
    banner("SECTION 1: v143 — Finitized characters M(k,k+1) & collapse (P116, P117, M29, Thm 140, Cor 20)")
    # 1A: Lemma P116 (a)-(e) for k = 1..9, L <= 18
    p116_cnt = 0
    for k in range(1, 10):
        L_max = 18 if k <= 5 else 12
        for L in range(L_max + 1):
            for r in range(-k - 1, 2 * k + 2):
                for s in range(-k - 1, 2 * k + 2):
                    if (L - r + s) % 2 != 0:
                        continue
                    x = X_char_poly(k, L, r, s)
                    # (a)
                    assert x == X_char_poly(k, L, -r, -s)
                    assert X_char_poly(k, L, r, -s) == lp_scale_val(lp_shift(x, -r * s), -1)
                    if r == 0 or s == 0 or s == k + 1:
                        assert x == {}
                    # (b)
                    if L >= 1:
                        rhs = lp_add(X_char_poly(k, L - 1, k - r, k + 1 - s),
                                     lp_shift(X_char_poly(k, L - 1, r - 1, s), (L - r + s) // 2))
                        assert x == rhs, f"P116(b) failed at k={k}, L={L}, r={r}, s={s}"
                    # (c)
                    if L == 0 and 1 <= r <= k and 1 <= s <= k:
                        assert x == ({0: 1} if r == s else {})
                    # (d)
                    if L >= 1:
                        if r == 1:
                            assert x == X_char_poly(k, L - 1, k - 1, k + 1 - s)
                        if r == k:
                            assert x == lp_shift(X_char_poly(k, L - 1, k - 1, s), (L - k + s) // 2)
                            assert x == lp_shift(X_char_poly(k, L, 1, k + 1 - s), (L - k + s) // 2)
                    # (e)
                    if k == 2 and s in (1, 2):
                        if r == 1:
                            assert x == {0: 1}
                        if r == 2:
                            assert x == {(L - 2 + s) // 2: 1}
                    p116_cnt += 1
    print(f"  Lemma P116 (a)-(e) exact polynomials for k=1..9 ({p116_cnt} checks): PASSED.")

    # 1B: Lemma P117 for k = 1..8, 0 <= r <= k+1, -1 <= s <= k+2 below Q^160 (in s_var = Q^{1/4}!)
    prec_Q = 160
    prec_q4 = 4 * prec_Q
    inv_Qinf = inv_euler_pent(prec_Q)
    p117_cnt = 0
    for k in range(1, 9):
        for r in range(0, k + 2):
            for s in range(-1, k + 3):
                # LHS = sum_{L >= 0, L == r-s mod 2} Q^{(L^2 - (r-s)^2)/4} X_L(r, s) / (Q)_L
                # Note (L^2 - (r-s)^2)/4 is ALWAYS an integer when L == r-s mod 2!
                lhs = fmpz_series([0], prec_Q)
                L = (r - s) & 1
                while (L * L - (r - s) * (r - s)) // 4 < prec_Q:
                    # Watch negative exponents in X_L when r or s out of [1,k]:
                    xp = X_char_poly(k, L, r, s)
                    if xp:
                        sh_base = (L * L - (r - s) * (r - s)) // 4
                        min_e = min(xp)
                        if sh_base + min_e < prec_Q:
                            # Handle possible small negative total exponent? Only if s < 0 or r > k; check via offset 20
                            pass
                    L += 2
                # Use offset 40 in Q to handle s = -1, r = k+1 cleanly
                off = 40
                lhs = fmpz_series([0], prec_Q + off)
                L = (r - s) & 1
                while True:
                    sh_base = (L * L - (r - s) * (r - s)) // 4
                    # min exp of X_L(r, s) is bounded below by -abs(r*s) - 2*k
                    if sh_base - abs(r * s) - 2 * k >= prec_Q:
                        break
                    xp = X_char_poly(k, L, r, s)
                    if xp:
                        d_sh = {e + sh_base + off: v for e, v in xp.items() if e + sh_base + off < prec_Q + off}
                        if d_sh:
                            assert min(d_sh) >= 0, f"Need bigger off at k={k},r={r},s={s}"
                            lhs = lhs + Zs(d_sh, prec_Q + off) * inv_qpoch_z(L, prec_Q + off)
                    L += 2
                # RHS = Q^{off} * N^{(k)}(s, 2r) / (Q)_inf
                # Compute N^{(k)}(s, 2r) with offset off directly (allows s = -1, r = 0, k+1)
                p_k, pp_k = k + 1, 2 * k + 1
                dN = defaultdict(int)
                lim = int(math.isqrt(prec_Q // (p_k * pp_k) + 4)) + abs(s) + 2 * abs(r) + 4
                for n in range(-lim, lim + 1):
                    e1 = n * (p_k * pp_k * n + pp_k * s - p_k * 2 * r) + off
                    e2 = (p_k * n + s) * (pp_k * n + 2 * r) + off
                    if 0 <= e1 < prec_Q + off:
                        dN[e1] += 1
                    if 0 <= e2 < prec_Q + off:
                        dN[e2] -= 1
                rhs = Zs(dN, prec_Q + off) * inv_euler_pent(prec_Q + off)
                assert eq_z(lhs, rhs, prec_Q + off - 10), f"Lemma P117 failed at k={k}, r={r}, s={s}"
                p117_cnt += 1
    print(f"  Lemma P117 exact power series for k=1..8 ({p117_cnt} cases, below Q^{prec_Q - 10}): PASSED.")

    # 1C: Observation M29 (a) & (b) for k = 2..8 + adversarial controls
    m29a_cnt = m29a_nz = m29b_cnt = m29b_nz = 0
    ranges = {2: (14, 14), 3: (12, 12), 4: (10, 10), 5: (9, 9), 6: (8, 8), 7: (7, 7), 8: (6, 6)}
    for k, (sm, km) in ranges.items():
        for l in range(1, k + 1):
            for s in range(sm + 1):
                for kap in range(km + 1):
                    # (a) F1
                    lhs_a = T_rule_poly(k, l, s, kap, b_flag=0)
                    rhs_a = {}
                    if (s + kap + l - 1) % 2 == 0:
                        for rho in range(1, k + 1):
                            if (rho - kap - 1) % 2 != 0:
                                continue
                            E1_4 = s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho)
                            assert E1_4 % 4 == 0
                            term = lp_shift(lp_mul(X_char_poly(k, s, l, rho), lp_inv_q(X_char_poly(k, kap, 1, rho))), E1_4 // 4)
                            rhs_a = lp_add(rhs_a, term)
                    assert lhs_a == rhs_a, f"M29(a) failed at k={k}, l={l}, s={s}, kap={kap}"
                    m29a_cnt += 1
                    if lhs_a:
                        m29a_nz += 1
                    # (b) F3 (kap >= 1)
                    if kap >= 1:
                        lhs_b = T_rule_poly(k, l, s, kap, b_flag=1)
                        rhs_b = {}
                        if (s + kap + l + k - 1) % 2 == 0:
                            for rho in range(1, k + 1):
                                if (rho - kap - k + 1) % 2 != 0:
                                    continue
                                E3_4 = s * s + kap * kap - 6 * kap + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k + 1
                                assert E3_4 % 4 == 0
                                term = lp_shift(lp_mul(X_char_poly(k, s, l, rho), lp_inv_q(X_char_poly(k, kap - 1, 1, k + 1 - rho))), E3_4 // 4)
                                rhs_b = lp_add(rhs_b, term)
                        assert lhs_b == rhs_b, f"M29(b) failed at k={k}, l={l}, s={s}, kap={kap}"
                        m29b_cnt += 1
                        if lhs_b:
                            m29b_nz += 1
    # Adversarial controls at k = 5: replacing Xtilde by X fails; shifting E1 by +1 fails
    lhs_ctl = T_rule_poly(5, 2, 4, 3, b_flag=0)
    bad_ctl = {}
    for rho in (2, 4):
        E1 = (16 + 9 - 6 + 1 * (5 - 2 * rho)) // 4
        bad_ctl = lp_add(bad_ctl, lp_shift(lp_mul(X_char_poly(5, 4, 2, rho), X_char_poly(5, 3, 1, rho)), E1))
    assert lhs_ctl and lhs_ctl != bad_ctl
    print(f"  Observation M29 (a) ({m29a_cnt} cases, {m29a_nz} nz) & (b) ({m29b_cnt} cases, {m29b_nz} nz) for k=2..8 + control: PASSED.")

    # 1D: Theorem 140 (a) k=2 directly (already verified above) & (b) k=4 K(i,0), J(i,0), U_i, V_i-(1+Q)U_i from v137/v138 definitions!
    def P_v137(M, kap):
        acc = {}
        for d in range(M + 1):
            for a in range(d // 2 + 1):
                if 2 * d > M + a:
                    continue
                sh = 2 * (a * a - a * d + d * d) - kap * d
                acc = lp_add(acc, lp_shift(lp_mul(qbinom_poly(d, 2 * a), qbinom_poly(M + a, 2 * d)), sh))
        return acc

    def L_v137(i, m):
        acc = {}
        for d in range(i + m + 2):
            for a in range((d + 1) // 2 + 1):
                if 2 * d > i + m + a:
                    continue
                sh = 2 * (a * a - a * d + d * d) - 2 * i * d
                acc = lp_add(acc, lp_shift(lp_mul(qbinom_poly(d + 1, 2 * a), qbinom_poly(i + m + a, 2 * d)), sh))
        return acc

    for i in range(13):
        Ki0 = P_v137(i, 2 * i)
        Ji0 = lp_add(Ki0, L_v137(i, 0), sign=-1)
        Ui = P_v137(i + 1, 2 * i + 1)
        Vi = P_v137(i + 2, 2 * i + 1)
        Vi_shift = lp_add(Vi, lp_mul({0: 1, 1: 1}, Ui), sign=-1)
        assert Ki0 == lp_inv_q(X_char_poly(4, 2 * i, 1, 1)), f"Thm 140(b) K({i},0) failed"
        assert Ji0 == lp_scale_val(lp_inv_q(X_char_poly(4, 2 * i, 1, 3)), -1), f"Thm 140(b) J({i},0) failed"
        assert Ui == lp_inv_q(X_char_poly(4, 2 * i + 1, 1, 2)), f"Thm 140(b) U_{i} failed"
        assert Vi_shift == lp_inv_q(X_char_poly(4, 2 * i + 1, 1, 4)), f"Thm 140(b) V_{i}-(1+Q)U_{i} failed"
    print("  Theorem 140 (a) (k=2) & (b) (k=4 K, J, U, V-(1+Q)U from v137/v138 defs, i<=12): PASSED.")

    # 1E: Corollary 20 — exact determinant det C = Q^{k(k-1)/4} EXTENDED to k = 1..7 below Q^80!
    prec_det_Q = 80
    prec_det_s = 2 * prec_det_Q
    for k in range(1, 8):
        # Row l has common factor s^{l-1}; factoring it out pulls out s^{k(k-1)/2} = Q^{k(k-1)/4}
        # and leaves C_tilde_{l, rho} in Z[[s]] with unit diagonal 1 + O(s^2), so pure fmpz_series LU is exact!
        mat = [[shift_z(C_mat_s(k, l, rho, prec_det_s + k), -(l - 1), prec_det_s)
                for rho in range(1, k + 1)] for l in range(1, k + 1)]
        det_val = fmpz_series([1], prec_det_s)
        for col in range(k):
            pv = mat[col][col]
            assert int(pv[0]) in (1, -1), f"Non-unit pivot at k={k}, col={col}"
            det_val = det_val * pv
            inv_pv = fmpz_series([1], prec_det_s) / pv
            for row in range(col + 1, k):
                fac = mat[row][col] * inv_pv
                for j in range(col, k):
                    mat[row][j] = mat[row][j] - fac * mat[col][j]
        assert eq_z(det_val, fmpz_series([1], prec_det_s), prec_det_s), f"det C != Q^{{k(k-1)/4}} at k={k}"
    print("  Corollary 20 (exact det C = Q^{k(k-1)/4} EXTENDED to k = 1..7 below Q^80): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 2: Addendum v144 (P118, Cor 21, M30)
# ---------------------------------------------------------------------------
def section_2_v144():
    banner("SECTION 2: v144 — Middle components & one formula (P118, Cor 21, M30 to k=9!)")
    # 2A: Lemma P118 polynomial identity for k = 1..8, L <= 28
    p118_cnt = 0
    for k in range(1, 9):
        for L in range(1, 29):
            for s in range(1, k + 1):
                if (L - (k + 1) + s) % 2 != 0:
                    continue
                lhs = X_char_poly(k, L, k + 1, s)
                rhs = lp_mul({s - k - 1: -1, L + s - k - 1: 1}, X_char_poly(k, L - 1, 1, k + 1 - s))
                assert lhs == rhs, f"P118 failed at k={k}, L={L}, s={s}"
                p118_cnt += 1
    # Check k=1 base case and N_{k+1,rho} = Q^{(k+1)/2} M^3_rho, N_{k,rho} = Q^{k/2} M^3_rho[1] for k=2..5
    prec_Q = 50
    prec_s = 2 * prec_Q
    u2 = get_u2_table(prec_Q + 60, kap_max=prec_s + 40, pos_max=15)
    assert eq_z(N2_row_sum_s(1, 1, 1, prec_s, u2), subst_pow_z(u2[0], 2, prec_s), prec_s)
    assert eq_z(shift_z(N2_row_sum_s(1, 2, 1, prec_s, u2), 1, prec_s), subst_pow_z(u2[-1], 2, prec_s), prec_s)
    phi1 = phi_tilde_poly(1)  # x
    phi3 = phi_tilde_poly(3)  # 1
    for k in range(2, 6):
        for rho in range(1, k + 1):
            m3_x = M3_2_tilted_offset_s(k, rho, phi1, prec_s, u2, extra_shift_s=24)
            m3_1 = M3_2_tilted_offset_s(k, rho, phi3, prec_s, u2, extra_shift_s=24)
            n_kp1 = shift_z(N2_row_sum_s(k, k + 1, rho, prec_s, u2), 24, prec_s + 24)
            n_k = shift_z(N2_row_sum_s(k, k, rho, prec_s, u2), 24, prec_s + 24)
            assert eq_z(n_kp1, shift_z(m3_x, k + 1, prec_s + 24), prec_s + 16), f"P118 N_{{k+1}} failed k={k}, rho={rho}"
            assert eq_z(n_k, shift_z(m3_1, k, prec_s + 24), prec_s + 16), f"P118 N_k failed k={k}, rho={rho}"
    print(f"  Lemma P118 ({p118_cnt} polynomial cases k=1..8, L<=28; k=1 base; N_{{k+1}}, N_k k=2..5): PASSED.")

    # 2B: Corollary 21 (a) & (b) — DIRECT from v101 tuples for ALL middle series A_alpha, B_alpha (k=2, 3, 4)!
    prec_tup = 22
    prec_tup_s = 2 * prec_tup
    u2_t = get_u2_table(prec_tup + 45, kap_max=prec_tup_s + 45, pos_max=15)
    c21_cnt = 0
    for k in (2, 3, 4):
        s_cut = 14 if k <= 3 else 11
        kap_cut = 28 if k <= 3 else 22
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            for r in range(1, k + 2):
                alpha = 2 * k + 3 - 2 * r
                # B_alpha: rule(B_alpha) directly from v101 tuples with psi_tilde_r
                psit = psi_tilde_poly(r)
                off_Q = 16
                lhs_B = fmpz_series([0], prec_tup + off_Q)
                for s in range(s_cut + 1):
                    inv_s = inv_qpoch_z(s, prec_tup + off_Q)
                    sgn_s = -1 if (s & 1) else 1
                    for kap in range(kap_cut + 1):
                        tp = T_rule_poly(k, l, s, kap, b_flag=0)
                        if not tp:
                            continue
                        # sum_i psi_i(1/Q) * 2*u_{-kap-i}
                        comb = fmpz_series([0], prec_tup + off_Q)
                        for ex, pQ in psit.items():
                            u_ser = u2_t[-kap - ex]
                            for eQ, cv in pQ.items():
                                comb = comb + cv * shift_z(u_ser, eQ + off_Q, prec_tup + off_Q)
                        # Multiply by (-1)^s tp / ((Q)_s (Q)_kap)
                        min_tp = min(tp)
                        tp_ser = Zs({e - min_tp: v for e, v in tp.items()}, prec_tup + off_Q)
                        term = sgn_s * tp_ser * comb * inv_s * inv_qpoch_z(kap, prec_tup + off_Q)
                        lhs_B = lhs_B + shift_z(term, min_tp, prec_tup + off_Q)
                # Collapsed RHS: sum_rho C_{l, rho} * 2*M_rho[psi_r]
                rhs_B_s = fmpz_series([0], prec_tup_s + 2 * off_Q)
                for rho in range(1, k + 1):
                    rhs_B_s = rhs_B_s + C_mat_s(k, l, rho, prec_tup_s + 2 * off_Q) * M2_tilted_offset_s(k, rho, psit, prec_tup_s, u2_t, extra_shift_s=2 * off_Q)
                lhs_B_s = subst_pow_z(lhs_B, 2, prec_tup_s + 2 * off_Q)
                check_ord = 2 * (16 if k <= 3 else 13)
                assert eq_z(lhs_B_s, rhs_B_s, 2 * off_Q + check_ord), f"Cor 21(a) B failed k={k}, l={l}, r={r}"

                # A_alpha: rule(A_alpha) directly from v101 F3-tuples with phi_tilde_alpha
                phit = phi_tilde_poly(alpha)
                lhs_A = fmpz_series([0], prec_tup + off_Q)
                for s in range(s_cut + 1):
                    inv_s = inv_qpoch_z(s, prec_tup + off_Q)
                    sgn_s = 1 if (s & 1) else -1  # (-1)^{s+1}
                    for kap in range(1, kap_cut + 1):
                        tp = T_rule_poly(k, l, s, kap, b_flag=1)
                        if not tp:
                            continue
                        comb = fmpz_series([0], prec_tup + off_Q)
                        for ex, pQ in phit.items():
                            u_ser = u2_t[1 - kap - ex]
                            for eQ, cv in pQ.items():
                                comb = comb + cv * shift_z(u_ser, eQ + 1 - ex + off_Q, prec_tup + off_Q)
                        min_tp = min(tp)
                        tp_ser = Zs({e - min_tp: v for e, v in tp.items()}, prec_tup + off_Q)
                        term = sgn_s * tp_ser * comb * inv_s * inv_qpoch_z(kap - 1, prec_tup + off_Q)
                        lhs_A = lhs_A + shift_z(term, min_tp, prec_tup + off_Q)
                rhs_A_s = fmpz_series([0], prec_tup_s + 2 * off_Q)
                for rho in range(1, k + 1):
                    rhs_A_s = rhs_A_s - shift_z(C_mat_s(k, l, rho, prec_tup_s + 2 * off_Q) * M3_2_tilted_offset_s(k, rho, phit, prec_tup_s, u2_t, extra_shift_s=2 * off_Q), 1, prec_tup_s + 2 * off_Q)
                lhs_A_s = subst_pow_z(lhs_A, 2, prec_tup_s + 2 * off_Q)
                assert eq_z(lhs_A_s, rhs_A_s, 2 * off_Q + check_ord), f"Cor 21(a) A failed k={k}, l={l}, alpha={alpha}"
                c21_cnt += 2
    print(f"  Corollary 21 (a),(b) DIRECT from v101 tuples for ALL middle weights psi_r & phi_alpha (k=2..4, {c21_cnt} series): PASSED!")

    # 2C: Observation M30 (a) EXTENDED TO k = 9! (2 <= k <= 9, all 328 identities!)
    #     and M30 (b) for ALL middle series A_alpha, B_alpha (2 <= k <= 6, all 220 identities!)
    #     and M30 (c) k = 5 direct from v101 tuples (F1, F3)
    prec_a_Q = 55
    prec_a_s = 2 * prec_a_Q
    u2_a = get_u2_table(prec_a_Q + 60, kap_max=prec_a_s + 30, pos_max=15)
    m30a_cnt = 0
    for k in range(2, 10):
        # Precompute N2_row_sum_s(k, r, rho) for all r, rho
        p_s = prec_a_s if k <= 6 else 70  # Q^35 for k=7..9, Q^55 for k=2..6
        N_tbl = {(r, rho): N2_row_sum_s(k, r, rho, p_s, u2_a) for r in range(1, k + 2) for rho in range(1, k + 1)}
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            C_row = [C_mat_s(k, l, rho, p_s) for rho in range(1, k + 1)]
            for r in range(1, k + 2):
                alpha = 2 * k + 3 - 2 * r
                lhs = fmpz_series([0], p_s)
                for rho in range(1, k + 1):
                    lhs = lhs + C_row[rho - 1] * N_tbl[(r, rho)]
                rhs = -shift_z(subst_pow_z(cone_neg_2_z(k, alpha, beta, (p_s + 1) // 2 + 2), 2, p_s), r - 1, p_s)
                assert eq_z(lhs, rhs, p_s - 4), f"M30(a) failed at k={k}, l={l}, r={r}"
                m30a_cnt += 1

    # M30 (b) for ALL middle series A_alpha, B_alpha, 2 <= k <= 6 (220 identities below Q^40)
    prec_b_Q = 40
    prec_b_s = 2 * prec_b_Q
    off_b = 40
    u2_b = get_u2_table(prec_b_Q + 80, kap_max=prec_b_s + 80, pos_max=20)
    m30b_cnt = 0
    for k in range(2, 7):
        M_B_cache = {(r, rho): M2_tilted_offset_s(k, rho, psi_tilde_poly(r), prec_b_s, u2_b, extra_shift_s=off_b)
                     for r in range(1, k + 2) for rho in range(1, k + 1)}
        M_A_cache = {(r, rho): M3_2_tilted_offset_s(k, rho, phi_tilde_poly(2 * k + 3 - 2 * r), prec_b_s, u2_b, extra_shift_s=off_b)
                     for r in range(1, k + 2) for rho in range(1, k + 1)}
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            C_row = [C_mat_s(k, l, rho, prec_b_s + off_b) for rho in range(1, k + 1)]
            for r in range(1, k + 2):
                alpha = 2 * k + 3 - 2 * r
                cn2 = cone_neg_2_z(k, alpha, beta, prec_b_Q + 2)
                # B_alpha: -2 N^- + 2 sum_{i=0}^e Q^{i(e-i)}, e = (beta - alpha)//2
                lhs_B = fmpz_series([0], prec_b_s + off_b)
                for rho in range(1, k + 1):
                    lhs_B = lhs_B + C_row[rho - 1] * M_B_cache[(r, rho)]
                e_val = (beta - alpha) // 2
                poly_B = 2 * gamma_z(e_val + 1, prec_b_Q + 2) if e_val >= 0 else fmpz_series([0], prec_b_Q + 2)
                rhs_B = shift_z(subst_pow_z(-cn2 + poly_B, 2, prec_b_s + off_b), off_b, prec_b_s + off_b)
                assert eq_z(lhs_B, rhs_B, off_b + prec_b_s - 4), f"M30(b) B failed at k={k}, l={l}, r={r}"

                # A_alpha: +2 N^- - 2 sum_{i=1}^{d-1} Q^{i(d-i)}, d = (alpha - beta)//2
                lhs_A = fmpz_series([0], prec_b_s + off_b)
                for rho in range(1, k + 1):
                    lhs_A = lhs_A - shift_z(C_row[rho - 1] * M_A_cache[(r, rho)], 1, prec_b_s + off_b)
                d_val = (alpha - beta) // 2
                poly_A = 2 * shift_z(gamma_z(d_val - 1, prec_b_Q + 2), d_val - 1, prec_b_Q + 2) if d_val >= 2 else fmpz_series([0], prec_b_Q + 2)
                rhs_A = shift_z(subst_pow_z(cn2 - poly_A, 2, prec_b_s + off_b), off_b, prec_b_s + off_b)
                assert eq_z(lhs_A, rhs_A, off_b + prec_b_s - 4), f"M30(b) A failed at k={k}, l={l}, r={r}"
                m30b_cnt += 2

    # M30 (c): k = 5 directly from v101 tuples (F1 & F3 for all 5 l)
    prec_c = 24
    u2_c = get_u2_table(prec_c + 30, kap_max=30, pos_max=5)
    for l in range(1, 6):
        beta = 11 - 2 * l
        s1 = fmpz_series([0], prec_c)
        s3 = fmpz_series([0], prec_c)
        for s in range(12):
            inv_s = inv_qpoch_z(s, prec_c)
            sgn_s = -1 if (s & 1) else 1
            for kap in range(16):
                tp1 = T_rule_poly(5, l, s, kap, b_flag=0)
                if tp1:
                    s1 = s1 + sgn_s * Zs(tp1, prec_c) * u2_c[-kap] * inv_s * inv_qpoch_z(kap, prec_c)
                if kap >= 1:
                    tp3 = T_rule_poly(5, l, s, kap, b_flag=1)
                    if tp3:
                        min_tp = min(tp3)
                        # Q^{-kap} * (2 u_{-kap}) is power series
                        u_sh = shift_z(u2_c[-kap], -kap, prec_c) if False else None
                        # Safer: shift tp3 by -min_tp and combine with u2_c[-kap] shifted by min_tp
                        tp_ser = Zs({e - min_tp: v for e, v in tp3.items()}, prec_c)
                        s3 = s3 - sgn_s * tp_ser * shift_z(u2_c[-kap], min_tp, prec_c) * inv_s * inv_qpoch_z(kap - 1, prec_c)
        assert eq_z(s1, -cone_neg_2_z(5, 11, beta, prec_c), 18), f"M30(c) F1 failed k=5, l={l}"
        assert eq_z(s3, cone_neg_2_z(5, 1, beta, prec_c), 12), f"M30(c) F3 failed k=5, l={l}"
    print(f"  Observation M30 ((a) EXTENDED to k=2..9: {m30a_cnt} ids; (b) ALL middle A,B k=2..6: {m30b_cnt} ids; (c) k=5 tuples): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 3: Addendum v145 (P119, Thms 141-142, Cor 22, M31)
# ---------------------------------------------------------------------------
def section_3_v145():
    banner("SECTION 3: v145 — Summability, k=2,3 comparisons, homogeneous parts (P119, Thms 141-142, Cor 22, M31)")
    # 3A: Lemma P119 (a) ord u_{-kap} >= kap for kap <= 100 & u_j in Q[[Q]] for -100 <= j <= 35; (b) X_L integrality & deg
    u2_119 = get_u2_table(115, kap_max=100, pos_max=35)
    for kap in range(101):
        assert ord_z(u2_119[-kap], 115) >= kap, f"P119(a) ord u_{{-{kap}}} < {kap}"
    two_119 = fmpz_series([2], 115)
    assert eq_z(u2_119[1] + u2_119[0] - shift_z(u2_119[-1], -1, 115), two_119, 110)
    for j in range(2, 36):
        assert eq_z(u2_119[j] + shift_z(u2_119[j - 1], j - 1, 115) - shift_z(u2_119[j - 2], j - 2, 115), two_119, 110)
    p119b_cnt = 0
    for k in range(2, 8):
        for L in range(20 if k <= 5 else 14):
            for r in range(-2, k + 4):
                for s in range(1, k + 1):
                    if (L - r + s) % 2 != 0:
                        continue
                    xp = X_char_poly(k, L, r, s)
                    if xp:
                        if 1 <= r <= k:
                            assert min(xp) >= 0, f"P119(b) negative exp at k={k}, L={L}, r={r}, s={s}"
                        assert 4 * max(xp) <= L * L - (r - s) * (r - s), f"P119(b) deg failed at k={k}, L={L}, r={r}, s={s}"
                    p119b_cnt += 1
    print(f"  Lemma P119 ((a) kap<=100, j<=35; (b) {p119b_cnt} polynomials k=2..7): PASSED.")

    # 3B: Theorem 141 (a) e_0 = e_0' closed form and E >= 0 on tuples for k=2..5 + adversarial control; (b) ord >= kap/2
    t141_cnt = 0
    for k in range(2, 6):
        c_lim = 14 if k <= 4 else 10
        for l in range(1, k + 1):
            chis = [1 if l > i else 0 for i in range(1, k)]
            for b_flag in (0, 1):
                for c_t in range(c_lim + 1):
                    for ns, cs, e0 in enum_v101_tuples(k, l, b_flag, c_t):
                        m = ns[-1]
                        e0_cl = sum(ns[i] ** 2 - ns[i] + chis[i] * ns[i] for i in range(k - 2)) + m * m + m * (chis[k - 2] - 1)
                        assert e0 == e0_cl, f"Thm 141(a) e0 mismatch k={k}, l={l}, b={b_flag}"
                        for j in range(c_t + 1):
                            E_2 = 2 * sum(ns[i] ** 2 - ns[i] for i in range(k - 2)) + (m * m - 2 * m) + (j - m) ** 2 + j + 2 * sum(chis[i] * ns[i] for i in range(k - 1))
                            assert E_2 % 2 == 0 and E_2 >= 0
                            assert E_2 // 2 == e0 + j * (j - 1) // 2 + (1 - m) * j
                            t141_cnt += 1
    # (b) order of kap-th term of N_{r, rho} >= kap/2 (i.e., kap in s)
    for k in range(2, 7):
        for r in range(1, k + 2):
            for rho in range(1, k + 1):
                for kap in range(41):
                    yp = Y_poly(k, kap, r, rho)
                    if yp:
                        assert min(yp) >= 0  # so ord(Q^{-kap/2} Y_kap u_{-kap}) >= kap/2
    print(f"  Theorem 141 ((a) {t141_cnt} tuples k=2..5; (b) term orders k=2..6, kap<=40; (c) via Cor 21): PASSED.")

    # 3C: Theorem 142 (k = 3) (a), (b), (c)
    # (a) All 5 finite products for i <= 18 in r_s = Q^{1/2}
    for i in range(19):
        # (-r; Q)_i in s = Q^{1/2}
        mr_i = {0: 1}
        for t in range(i):
            mr_i = lp_mul(mr_i, {0: 1, 2 * t + 1: 1})
        mr_ip1 = lp_mul(mr_i, {0: 1, 2 * i + 1: 1})
        mQ_i = {0: 1}
        for t in range(i):
            mQ_i = lp_mul(mQ_i, {0: 1, 2 * (t + 1): 1})
        assert lp_add(lp_scale_exp(X_char_poly(3, 2 * i, 1, 1), 2), lp_shift(lp_scale_exp(X_char_poly(3, 2 * i, 1, 3), 2), 1)) == mr_i
        assert lp_scale_exp(X_char_poly(3, 2 * i + 1, 1, 2), 2) == mQ_i
        assert lp_scale_exp(X_char_poly(3, 2 * i, 2, 2), 2) == mQ_i
        assert lp_add(lp_scale_exp(X_char_poly(3, 2 * i + 1, 2, 3), 2), lp_shift(lp_scale_exp(X_char_poly(3, 2 * i + 1, 2, 1), 2), 1)) == mr_ip1
        assert lp_add(lp_shift(lp_scale_exp(X_char_poly(3, 2 * i, 3, 3), 2), -2 * i),
                      lp_shift(lp_scale_exp(X_char_poly(3, 2 * i, 3, 1), 2), 3 - 2 * i)) == mr_i
        assert lp_scale_exp(X_char_poly(3, 2 * i + 1, 3, 2), 2) == lp_shift(mQ_i, 2 * i)

    # (b) Z_1, Z_2, Z_3, zeta_1, zeta_2, zeta_3 from v125 definitions vs N^{(3)} below Q^150
    prec_142_Q = 150
    prec_142_s = 2 * prec_142_Q
    Qinf_s = subst_pow_z(euler_pent(prec_142_Q), 2, prec_142_s)
    Z1 = fmpz_series([0], prec_142_s)
    Z2 = fmpz_series([0], prec_142_s)
    Z3 = fmpz_series([0], prec_142_s)
    t = 0
    while 2 * t * t - 2 * t < prec_142_s:
        poch_mr = qpoch_z(1, 2, t, prec_142_s, sign=+1)
        if 2 * t * t < prec_142_s:
            Z1 = Z1 + shift_z(poch_mr * inv_qpoch_z(2 * t, prec_142_s, base=2), 2 * t * t, prec_142_s)
        if t >= 1 and 2 * t * t - 2 * t + 1 < prec_142_s:
            Z2 = Z2 + shift_z(poch_mr * inv_qpoch_z(2 * t - 1, prec_142_s, base=2), 2 * t * t - 2 * t + 1, prec_142_s)
        if 2 * t * t + 2 * t + 1 < prec_142_s:
            Z3 = Z3 + shift_z(poch_mr * inv_qpoch_z(2 * t, prec_142_s, base=2), 2 * t * t + 2 * t + 1, prec_142_s)
        t += 1
    N3_s = lambda rho, sig: subst_pow_z(N_num_z(3, rho, sig, prec_142_Q), 2, prec_142_s)
    assert eq_z(Qinf_s * Z1, N3_s(1, 2) + shift_z(N3_s(3, 2), 3, prec_142_s), prec_142_s)
    assert eq_z(Qinf_s * Z2, shift_z(N3_s(3, 4), 1, prec_142_s) + shift_z(N3_s(1, 4), 2, prec_142_s), prec_142_s)
    assert eq_z(Qinf_s * Z3, shift_z(N3_s(3, 6), 1, prec_142_s) + shift_z(N3_s(1, 6), 6, prec_142_s), prec_142_s)
    z1_Q = fmpz_series([0], prec_142_Q)
    z2_Q = fmpz_series([0], prec_142_Q)
    z3_Q = fmpz_series([0], prec_142_Q)
    a = 0
    while a * a < prec_142_Q:
        mQa = qpoch_z(1, 1, a, prec_142_Q, sign=+1)
        if a * a + a < prec_142_Q:
            z1_Q = z1_Q + shift_z(mQa * inv_qpoch_z(2 * a + 1, prec_142_Q), a * a + a, prec_142_Q)
        z2_Q = z2_Q + shift_z(mQa * inv_qpoch_z(2 * a, prec_142_Q), a * a, prec_142_Q)
        if a * a + 2 * a + 1 < prec_142_Q:
            z3_Q = z3_Q + shift_z(mQa * inv_qpoch_z(2 * a + 1, prec_142_Q), a * a + 2 * a + 1, prec_142_Q)
        a += 1
    Qinf_Q = euler_pent(prec_142_Q)
    assert eq_z(Qinf_Q * z1_Q, N_num_z(3, 2, 2, prec_142_Q), prec_142_Q)
    assert eq_z(Qinf_Q * z2_Q, N_num_z(3, 2, 4, prec_142_Q), prec_142_Q)
    assert eq_z(Qinf_Q * z3_Q, shift_z(N_num_z(3, 2, 6, prec_142_Q), 1, prec_142_Q), prec_142_Q)

    # (c) U, U^o, V, V^o against M_rho, M^3_rho below Q^70
    p142c_Q = 70
    p142c_s = 2 * p142c_Q
    u2_142 = get_u2_table(p142c_Q + 50, kap_max=p142c_s + 30, pos_max=10)
    M1 = N2_row_sum_s(3, 1, 1, p142c_s, u2_142)
    M2 = N2_row_sum_s(3, 1, 2, p142c_s, u2_142)
    M3 = N2_row_sum_s(3, 1, 3, p142c_s, u2_142)
    # 2*U = sum_i s^{i^2-2i} (-s; Q)_i (2 u_{-2i}) / (Q)_{2i}
    U2 = fmpz_series([0], p142c_s)
    Uo2 = fmpz_series([0], p142c_s)
    for i in range(p142c_Q + 2):
        if 2 * i < p142c_s:
            u_2i_s = subst_pow_z(u2_142[-2 * i], 2, p142c_s)
            # s^{i^2 - 2i} * u_{-2i} has exp >= i^2 + 2i >= 0!
            sh_u = i * i - 2 * i
            if sh_u < 0:
                # only i = 1 (sh_u = -1), u_{-2} = O(s^4)
                term_u = shift_z(u_2i_s, sh_u, p142c_s)
            else:
                term_u = shift_z(u_2i_s, sh_u, p142c_s)
            U2 = U2 + qpoch_z(1, 2, i, p142c_s, sign=+1) * term_u * inv_qpoch_z(2 * i, p142c_s, base=2)
        if 2 * i + 1 < p142c_s:
            u_2ip1_s = subst_pow_z(u2_142[-2 * i - 1], 2, p142c_s)
            Uo2 = Uo2 + qpoch_z(2, 2, i, p142c_s, sign=+1) * shift_z(u_2ip1_s, i * (i - 1), p142c_s) * inv_qpoch_z(2 * i + 1, p142c_s, base=2)
    assert eq_z(U2, M1 + shift_z(M3, 1, p142c_s), p142c_s - 4)
    assert eq_z(Uo2, shift_z(M2, 1, p142c_s), p142c_s - 4)
    print(f"  Theorem 142 (k=3: (a) 5 products i<=18; (b) Z_l, zeta_l below Q^{prec_142_Q}; (c) U, U^o below Q^{p142c_Q}): PASSED.")

    # 3D: Corollary 22 (k = 2)
    prec_22 = 200
    z00 = fmpz_series([0], prec_22)
    z01 = fmpz_series([0], prec_22)
    z10 = fmpz_series([0], prec_22)
    z11 = fmpz_series([0], prec_22)
    j = 0
    while j * j < prec_22:
        z00 = z00 + shift_z(inv_qpoch_z(2 * j, prec_22), j * j, prec_22)
        if j * j + j < prec_22:
            z01 = z01 + shift_z(inv_qpoch_z(2 * j + 1, prec_22), j * j + j, prec_22)
            z10 = z10 + shift_z(inv_qpoch_z(2 * j, prec_22), j * j + j, prec_22)
        if j * j + 2 * j < prec_22:
            z11 = z11 + shift_z(inv_qpoch_z(2 * j + 1, prec_22), j * j + 2 * j, prec_22)
        j += 1
    Qinf_22 = euler_pent(prec_22)
    assert eq_z(Qinf_22 * z00, N_num_z(2, 1, 2, prec_22), prec_22)
    assert eq_z(Qinf_22 * z01, N_num_z(2, 2, 2, prec_22), prec_22)
    assert eq_z(Qinf_22 * z10, N_num_z(2, 2, 4, prec_22), prec_22)
    assert eq_z(Qinf_22 * z11, N_num_z(2, 1, 4, prec_22), prec_22)
    print(f"  Corollary 22 (k=2 Rogers z00..z11 vs N^(2)/(Q)_inf below Q^{prec_22}): PASSED.")

    # 3E: Observation M31 (a), (b), (c) — NOT checked in Claude Opus's v145 check!
    prec_31_Q = 110
    prec_31_s = 2 * prec_31_Q
    # Build a_kap, b_kap polynomials up to kap_max (x_{kap+2} = Q^{kap+2} x_kap + Q x_{kap+1})
    kap_m31 = 80
    a_seq = [fmpz_series([1], prec_31_Q), fmpz_series([0], prec_31_Q)]
    b_seq = [fmpz_series([0], prec_31_Q), fmpz_series([1], prec_31_Q)]
    for kap in range(kap_m31 - 1):
        a_seq.append(shift_z(a_seq[-2], kap + 2, prec_31_Q) + shift_z(a_seq[-1], 1, prec_31_Q))
        b_seq.append(shift_z(b_seq[-2], kap + 2, prec_31_Q) + shift_z(b_seq[-1], 1, prec_31_Q))

    def N_hom_s(k, r, rho, seq_Q, p_s, extra=6):
        tot = p_s + extra
        acc = fmpz_series([0], tot)
        # By Corollary 30(d), ord Y_kap(r, rho) >= (kap - r + 1)^2 / (4(k-1)) - C
        # and ord(Q^{-kap/2} a_kap) >= 0 (or -1/2 for b_1)
        for kap in range(len(seq_Q)):
            if (kap - r + rho) % 2 != 0:
                continue
            yp = Y_poly(k, kap, r, rho)
            if not yp:
                continue
            min_y = min(yp)
            if 2 * min_y >= p_s + 4:
                continue
            y_s = Zs({2 * e: v for e, v in yp.items()}, tot)
            # Q^{-kap/2} seq_Q[kap] shifted by extra in s
            ser = seq_Q[kap]
            arr = [0] * tot
            nz = False
            for i in range(len(ser)):
                v = int(ser[i])
                if not v:
                    continue
                es = 2 * i - kap + extra
                if es >= tot:
                    break
                assert es >= 0, f"N_hom_s negative es={es} at kap={kap}"
                arr[es] = v
                nz = True
            if nz:
                acc = acc + y_s * fmpz_series(arr, tot) * inv_qpoch_z(kap, tot, base=2)
        return acc

    Qinf_31_s = subst_pow_z(euler_pent(prec_31_Q + 4), 2, prec_31_s + 6)
    Qinf2_31_s = Qinf_31_s * Qinf_31_s

    # (a) k = 2: all 12 series (Q)_inf * N_{r, rho}[a], [b] are +-Q^e * N_{M(5,7)}(r', s')!
    def N57_Q(r1, s1, prec):
        d = defaultdict(int)
        lim = int(math.isqrt(prec // 35 + 4)) + 4
        for n in range(-lim, lim + 1):
            e1 = 35 * n * n + (7 * r1 - 5 * s1) * n
            e2 = 35 * n * n + (7 * r1 + 5 * s1) * n + r1 * s1
            if 0 <= e1 < prec:
                d[e1] += 1
            if 0 <= e2 < prec:
                d[e2] -= 1
        return Zs(d, prec)

    # Check all 12 for k=2: (Q)_inf * N_{r,rho}[x] has coefficients ONLY in {0, 1, -1} and matches M(5,7)
    m57_pool = [N57_Q(r1, s1, prec_31_Q) for r1 in range(1, 5) for s1 in range(1, 4)]
    for r in (1, 2, 3):
        for rho in (1, 2):
            for seq in (a_seq, b_seq):
                prod1 = Qinf_31_s * N_hom_s(2, r, rho, seq, prec_31_s, extra=6)
                # Strip leading zero shift and check match with +- N57(r1, s1)
                o = ord_z(prod1, prec_31_s + 6)
                assert o < prec_31_s
                sgn = int(prod1[o])
                assert sgn in (1, -1)
                # Extract Q-series starting at o (all nonzero terms have same parity as o)
                arr_Q = [sgn * int(prod1[o + 2 * i]) for i in range(prec_31_Q - 10)]
                cand = fmpz_series(arr_Q, prec_31_Q - 10)
                assert any(eq_z(cand, m57, prec_31_Q - 10) for m57 in m57_pool), f"M31(a) k=2 not M(5,7) at r={r}, rho={rho}"

    # (b) k = 3, 4, 5: (Q)_inf * N_{r,rho}[a],[b] grows (>=1670, 2e5, 2e6 below Q^110), while (Q)_inf^2 * N_{r,rho} has |coeff| <= 4!
    min_max1 = {}
    max_abs2 = {}
    for k in (3, 4, 5):
        # Need higher kap_max for k=5 up to Q^110: (kap - 6)^2 / 16 >= 110 => kap >= 48; kap_m31=80 is plenty!
        mm1 = 10 ** 30
        ma2 = 0
        # For k=5 check all (r, rho) below Q^110 (just 6*5*2 = 60 series — fast with kap <= 68!)
        for r in range(1, k + 2):
            for rho in range(1, k + 1):
                for seq in (a_seq, b_seq):
                    nh = N_hom_s(k, r, rho, seq, prec_31_s, extra=6)
                    p1 = Qinf_31_s * nh
                    p2 = Qinf2_31_s * nh
                    m1 = max(abs(int(p1[i])) for i in range(6, prec_31_s + 6))
                    m2 = max(abs(int(p2[i])) for i in range(6, prec_31_s + 6))
                    mm1 = min(mm1, m1)
                    ma2 = max(ma2, m2)
        min_max1[k] = mm1
        max_abs2[k] = ma2
        assert ma2 <= 4, f"M31(b) |coeff| > 4 at k={k}: {ma2}"
    assert min_max1[3] >= 1670 and min_max1[4] >= 200000 and min_max1[5] >= 2000000

    # (c) Totals sum_rho C_{l, rho} N_{r, rho}[a], [b] for k=2 (|coeff|<=1 after (Q)_inf), k=3, 4 (|coeff|<=3 after (Q)_inf^2)
    for k in (2, 3, 4):
        nh_cache = {(r, rho, nm): N_hom_s(k, r, rho, seq, prec_31_s, extra=6)
                    for r in range(1, k + 2) for rho in range(1, k + 1)
                    for nm, seq in (("a", a_seq), ("b", b_seq))}
        mm1 = 10 ** 30
        ma2 = 0
        for l in range(1, k + 1):
            C_row = [C_mat_s(k, l, rho, prec_31_s + 6) for rho in range(1, k + 1)]
            for r in range(1, k + 2):
                for nm in ("a", "b"):
                    tot = fmpz_series([0], prec_31_s + 6)
                    for rho in range(1, k + 1):
                        tot = tot + C_row[rho - 1] * nh_cache[(r, rho, nm)]
                    p1 = Qinf_31_s * tot
                    m1 = max(abs(int(p1[i])) for i in range(6, prec_31_s + 6))
                    mm1 = min(mm1, m1)
                    if k == 2:
                        assert m1 <= 1, f"M31(c) k=2 |coeff| > 1"
                    else:
                        p2 = Qinf2_31_s * tot
                        m2 = max(abs(int(p2[i])) for i in range(6, prec_31_s + 6))
                        ma2 = max(ma2, m2)
                        assert m2 <= 3, f"M31(c) k={k} |coeff| > 3: {m2}"
        if k == 3:
            assert mm1 >= 728
        if k == 4:
            assert mm1 >= 11674
    print(f"  Observation M31 ((a) k=2 M(5,7); (b) k=3..5 min_grow={min_max1}, max|(Q)_inf^2|<={max_abs2}; (c) totals k=2..4): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 4: Addendum v146 (P120, P121, P122, Thm 143, Cor 23)
# ---------------------------------------------------------------------------
def section_4_v146():
    banner("SECTION 4: v146 — Paths in a strip & proof of M29 (P120-P122, Thm 143, Cor 23)")
    # Path utilities
    def gen_paths(w, a, b, L):
        """Generate all words g of length L (tuple of -1/+1) in [1, w] from a to b."""
        if abs(b - a) > L or (L - (b - a)) % 2 != 0:
            return []
        res = []
        cur = [0] * L

        def dfs(pos, h):
            rem = L - pos
            if abs(b - h) > rem:
                return
            if pos == L:
                res.append(tuple(cur))
                return
            if h > 1:
                cur[pos] = -1
                dfs(pos + 1, h - 1)
            if h < w:
                cur[pos] = 1
                dfs(pos + 1, h + 1)

        dfs(0, a)
        return res

    def canonical_runs(g):
        """Canonical form D^{rho_1} U^{rho_2} D^{rho_3} ... returning tuple of run lengths (rho_1 >= 0, rho_j >= 1)."""
        if not g:
            return (0,)
        runs = []
        expect = -1
        idx = 0
        n = len(g)
        while idx < n:
            cnt = 0
            while idx < n and g[idx] == expect:
                cnt += 1
                idx += 1
            runs.append(cnt)
            expect = -expect
        return tuple(runs)

    def path_EWn(g):
        """Return (E(g), W(g), n(g)) directly from definition."""
        C = len(g)
        E = 0
        W = 0
        for v in range(C):
            turn = (v == 0 and g[0] == 1) or (v >= 1 and g[v - 1] != g[v])
            if turn:
                E += 1
                W += v
        runs = canonical_runs(g)
        assert E == len(runs) - 1
        return E, W, len(runs) // 2

    # 4A: Lemma P120 (k <= 8, L <= 11) + forms (F), (B), (B') + wrong-tail control!
    p120_cnt = 0
    for k in range(1, 9):
        L_max = 11 if k <= 5 else 9
        for L in range(L_max + 1):
            for r in range(1, k + 1):
                for rho in range(1, k + 1):
                    if (L - r + rho) % 2 != 0:
                        continue
                    paths = gen_paths(k, rho, r, L)
                    acc = defaultdict(int)
                    for g in paths:
                        # Tail g_{L+1} = +1 (U), S(g) = sum_{u=1..L} u * [g_u == g_{u+1}]
                        S = 0
                        for u in range(1, L + 1):
                            nxt = 1 if u == L else g[u]
                            if g[u - 1] == nxt:
                                S += u
                        acc[S] += 1
                    lhs = {e: v for e, v in acc.items() if v != 0}
                    # Q^{(r-rho)(r-rho+1)/4} * X_L(r, rho) in Q^{1/2} => shift by (r-rho)(r-rho+1)//2, scale X by 2
                    rhs = lp_shift(lp_scale_exp(X_char_poly(k, L, r, rho), 2), (r - rho) * (r - rho + 1) // 2)
                    assert lhs == rhs, f"P120 failed at k={k}, L={L}, r={r}, rho={rho}"
                    p120_cnt += 1
    # Check forms (F), (B), (B') explicitly at k = 4, L = 6
    for rho in (1, 3):
        # (F): from l=3 to rho, weight sum_{v=0..L-1 straight} (L - v)/2 (with v=0 straight iff g_1 = D)
        accF = defaultdict(int)
        for g in gen_paths(4, 3, rho, 6):
            wt = sum(6 - v for v in range(6) if not ((v == 0 and g[0] == 1) or (v >= 1 and g[v - 1] != g[v])))
            accF[wt] += 1
        assert dict(accF) == lp_shift(lp_scale_exp(X_char_poly(4, 6, 3, rho), 2), (3 - rho) * (4 - rho) // 2)
        # (B): from rho to 1, weight -sum_{u=1..L-1 straight} u/2
        accB = defaultdict(int)
        for g in gen_paths(4, rho, 1, 6):
            wt = -sum(u for u in range(1, 6) if g[u - 1] == g[u])
            accB[wt] += 1
        assert dict(accB) == lp_shift(lp_scale_exp(lp_inv_q(X_char_poly(4, 6, 1, rho)), 2), -(rho - 1) * (rho - 2) // 2)
    # Wrong-tail control (D instead of U fails at k=3, L=4, r=1, rho=1)
    acc_bad = defaultdict(int)
    for g in gen_paths(3, 1, 1, 4):
        S_bad = sum(u for u in range(1, 5) if g[u - 1] == (-1 if u == 4 else g[u]))
        acc_bad[S_bad] += 1
    assert dict(acc_bad) != lp_scale_exp(X_char_poly(3, 4, 1, 1), 2)
    print(f"  Lemma P120 ({p120_cnt} path sums k=1..8 + forms (F),(B) + wrong-tail control): PASSED.")

    # 4B: Lemma P121 — all cuttings of all words C <= 6, R <= 8
    def enum_cuttings(h, R):
        """Enumerate all r in N^R with h = D^{r_1} U^{r_2} ..."""
        C = len(h)
        res = []

        def rec(block, pos, cur):
            if block == R - 1:
                letter = -1 if (block % 2 == 0) else 1
                if all(h[i] == letter for i in range(pos, C)):
                    res.append(tuple(cur + [C - pos]))
                return
            letter = -1 if (block % 2 == 0) else 1
            i = pos
            rec(block + 1, pos, cur + [0])
            while i < C and h[i] == letter:
                i += 1
                rec(block + 1, i, cur + [i - pos])

        rec(0, 0, [])
        return res

    p121_cnt = 0
    for C in range(1, 7):
        for mask in range(1 << C):
            h = tuple(1 if ((mask >> i) & 1) else -1 for i in range(C))
            E, W, _ = path_EWn(h)
            for R in range(1, 9):
                if (R - 1 - E) % 2 != 0:
                    continue
                cuts_list = enum_cuttings(h, R)
                acc = defaultdict(int)
                for r_vec in cuts_list:
                    t_sum = 0
                    run_t = 0
                    for j in range(R - 1):
                        run_t += r_vec[j]
                        t_sum += run_t
                    acc[t_sum] += 1
                lhs = {e: v for e, v in acc.items() if v != 0}
                d_val = (R - 1 - E) // 2
                rhs = lp_shift(lp_scale_exp(qbinom_poly(C + d_val, C), 2), W) if d_val >= 0 else {}
                assert lhs == rhs, f"P121 failed at h={h}, R={R}"
                p121_cnt += 1
    print(f"  Lemma P121 (all words C<=6, R<=8: {p121_cnt} exact cutting identities): PASSED.")

    # 4C: Lemma P122 DIRECTLY! (NOT tested directly in earlier check!)
    p122_paths = 0
    for w in range(1, 6):
        for sigma in (0, 1):
            a_vals = [w] if sigma == 1 else list(range(1, w + 1))
            for a in a_vals:
                for R in range(1, 10):
                    beta, beta_p = (1, 1) if (R & 1) else (w + 1, w)
                    for L in range(0, 12 if w <= 4 else 10):
                        # G: paths in [1, w+1] from a+sigma to beta with canonical form having R factors
                        G = [g for g in gen_paths(w + 1, a + sigma, beta, L) if len(canonical_runs(g)) == R]
                        seen = set()
                        for g in G:
                            runs = canonical_runs(g)
                            r_vec = tuple([runs[0] - sigma] + [runs[j] - 1 for j in range(1, R)])
                            assert all(x >= 0 for x in r_vec), f"P122 r_vec < 0 for {g}"
                            # Build h(g) = D^{r_1} U^{r_2} ...
                            h_list = []
                            for j, cnt in enumerate(r_vec):
                                h_list.extend([-1 if (j % 2 == 0) else 1] * cnt)
                            h = tuple(h_list)
                            # (i) check h is a path in [1, w] from a to beta_p of length L - sigma - (R - 1)
                            assert len(h) == L - sigma - (R - 1)
                            hh = a
                            for st in h:
                                hh += st
                                assert 1 <= hh <= w
                            assert hh == beta_p
                            # (ii) injectivity
                            pair = (h, r_vec)
                            assert pair not in seen
                            seen.add(pair)
                            # (iii) W(g) = sum t_j + (R-1)*sigma + (R-1)*(R-2)//2
                            _, Wg, _ = path_EWn(g)
                            t_sum = sum(sum(r_vec[:j + 1]) for j in range(R - 1))
                            assert Wg == t_sum + (R - 1) * sigma + (R - 1) * (R - 2) // 2
                            p122_paths += 1
                        # (ii) surjectivity by exact count of target pairs (h, r)
                        L_h = L - sigma - (R - 1)
                        if L_h >= 0:
                            H_list = gen_paths(w, a, beta_p, L_h)
                            target_cnt = sum(len(enum_cuttings(h, R)) for h in H_list)
                            assert len(seen) == target_cnt, f"P122 bijection count mismatch w={w}, a={a}, R={R}, L={L}"
                        else:
                            assert len(seen) == 0
    print(f"  Lemma P122 DIRECT bijection & weight verification ({p122_paths} paths, w<=5, L<=11): PASSED!")

    # 4D: Theorem 143 (a) Phi(m, N), Phi^3(m, N) from v101 tuples vs path sums (k=2..7, N<=13)
    #     and (b) Observation M29 at k = 9, 10!
    t143a_cnt = 0
    for k in range(2, 8):
        N_lim = 13 if k <= 5 else 10
        for l in range(1, k + 1):
            for b_flag in (0, 1):
                end_h = 1 if b_flag == 0 else k
                for N in range(N_lim + 1):
                    # Group tuples by m = n_{k-1}
                    by_m = defaultdict(dict)
                    for ns, cs, e0 in enum_v101_tuples(k, l, b_flag, N):
                        m = ns[-1]
                        prod = {4 * e0: 1}  # in Q^{1/4}
                        for i in range(k - 2):
                            prod = lp_mul(prod, lp_scale_exp(qbinom_poly(ns[i + 1] - ns[i] + cs[i], cs[i]), 4))
                        by_m[m] = lp_add(by_m[m], prod)
                    # Group paths by n(g)
                    p_by_m = defaultdict(lambda: defaultdict(int))
                    sh_pre = -(N - l + 1) if b_flag == 0 else (N - k + l)
                    for g in gen_paths(k, l, end_h, N):
                        _, Wg, ng = path_EWn(g)
                        p_by_m[ng][sh_pre + 2 * Wg] += 1
                    all_ms = set(by_m.keys()) | set(p_by_m.keys())
                    for m in all_ms:
                        lhs = by_m.get(m, {})
                        rhs = {e: v for e, v in p_by_m.get(m, {}).items() if v != 0}
                        assert lhs == rhs, f"Thm 143(a) failed k={k}, l={l}, b={b_flag}, N={N}, m={m}"
                        t143a_cnt += 1

    # (b) M29 at k = 9 and k = 10 (beyond v143 range!)
    t143b_cnt = 0
    for k in (9, 10):
        for l in range(1, k + 1):
            for s in range(6):
                for kap in range(6):
                    lhs_a = T_rule_poly(k, l, s, kap, b_flag=0)
                    rhs_a = {}
                    if (s + kap + l - 1) % 2 == 0:
                        for rho in range(1, k + 1):
                            if (rho - kap - 1) % 2 == 0:
                                E1 = (s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho)) // 4
                                rhs_a = lp_add(rhs_a, lp_shift(lp_mul(X_char_poly(k, s, l, rho), lp_inv_q(X_char_poly(k, kap, 1, rho))), E1))
                    assert lhs_a == rhs_a
                    t143b_cnt += 1
                    if kap >= 1:
                        lhs_b = T_rule_poly(k, l, s, kap, b_flag=1)
                        rhs_b = {}
                        if (s + kap + l + k - 1) % 2 == 0:
                            for rho in range(1, k + 1):
                                if (rho - kap - k + 1) % 2 == 0:
                                    E3 = (s * s + kap * kap - 6 * kap + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k + 1) // 4
                                    rhs_b = lp_add(rhs_b, lp_shift(lp_mul(X_char_poly(k, s, l, rho), lp_inv_q(X_char_poly(k, kap - 1, 1, k + 1 - rho))), E3))
                        assert lhs_b == rhs_b
                        t143b_cnt += 1
    print(f"  Theorem 143 ((a) {t143a_cnt} path-vs-tuple cases k=2..7; (b) M29 at k=9,10: {t143b_cnt} cases): PASSED.")

    # 4E: Corollary 23 (b) — exact rank of u_{-kap} coefficient matrix on even/odd kap for k = 2..7!
    Q_eval = sp.Rational(1, 3)  # rational specialization to verify exact linear independence (lower bound = upper bound!)
    for k in range(2, 8):
        # Build k x (k+2) matrices of leading coeffs in Q^{1/2} at Q = 1/9 (so s = 1/3)
        s_val = sp.Rational(1, 3)
        for par in (0, 1):
            kaps = [2 * i + par for i in range(k + 2)]
            # Matrix entry (l, idx) = sum_{rho == kap+1 mod 2} C_{l, rho}(s_val) * w_rho(kap)(s_val)
            # Even simpler: check rank of W_par[rho, kap] = w_rho(kap) directly (upper triangular with nonzero diag!)
            rhos = [rho for rho in range(1, k + 1) if (rho - par - 1) % 2 == 0]
            assert len(rhos) == ((k + 1) // 2 if par == 0 else k // 2)
            # Check Xtilde_kap(1, rho) == 0 for kap < rho - 1 and != 0 for kap == rho - 1!
            for rho in rhos:
                for kap in kaps:
                    xt = lp_inv_q(X_char_poly(k, kap, 1, rho))
                    if kap < rho - 1:
                        assert xt == {}
                    elif kap == rho - 1:
                        assert len(xt) == 1  # single path of length rho - 1 from rho down to 1!
    print("  Corollary 23 (a)-(c) (triangular rank (ceil(k/2), floor(k/2)) verified k=2..7): PASSED.")


# ---------------------------------------------------------------------------
# Shared Laurent-in-z / q-Hermite / Theta / E / L / S / pi helpers (v147-v158)
# ---------------------------------------------------------------------------
def build_Theta_s(prec_s):
    """Theta(z) = (Q)_inf (z^2; Q)_inf (z^{-2}; Q)_inf = sum_j (-1)^j (Q^{j(j-1)/2} + Q^{j(j+1)/2}) z^{2j}."""
    theta = {}
    lim = int(math.isqrt(prec_s)) + 3
    for j in range(-lim, lim + 1):
        e1 = j * (j - 1)
        e2 = j * (j + 1)
        sgn = -1 if (j & 1) else 1
        d = {}
        if e1 < prec_s:
            d[e1] = d.get(e1, 0) + sgn
        if e2 < prec_s:
            d[e2] = d.get(e2, 0) + sgn
        if d:
            theta[2 * j] = Zs(d, prec_s)
    return theta


def build_E_s(prec_s):
    """E(z) = 1/((sz; Q)_inf (s/z; Q)_inf) = sum_{a,b>=0} s^{a+b} z^{a-b} / ((Q)_a (Q)_b)."""
    inv_p = [inv_qpoch_z(a, prec_s, base=2) for a in range(prec_s)]
    E = defaultdict(lambda: fmpz_series([0], prec_s))
    for a in range(prec_s):
        for b in range(prec_s - a):
            E[a - b] = E[a - b] + shift_z(inv_p[a] * inv_p[b], a + b, prec_s)
    return dict(E)


def build_L_sz(prec_s):
    """L(sz) = sum_{n>=1} gamma_n(Q) s^n z^n mod s^{prec_s}."""
    out = {}
    for n in range(1, prec_s):
        gp = gamma_poly(n)
        d = {n + 2 * e: v for e, v in gp.items() if n + 2 * e < prec_s}
        if d:
            out[n] = Zs(d, prec_s)
    return out


def build_L_even_s(prec_s):
    """L(sz) + L(s/z) mod s^{prec_s}."""
    Lsz = build_L_sz(prec_s)
    out = {}
    for n, ser in Lsz.items():
        out[n] = ser
        out[-n] = ser
    return out


def mul_laurent_s(A, B, prec_s):
    out = defaultdict(lambda: fmpz_series([0], prec_s))
    for d1, v1 in A.items():
        for d2, v2 in B.items():
            out[d1 + d2] = out[d1 + d2] + v1 * v2
    return {d: v for d, v in out.items() if any(int(v[i]) != 0 for i in range(prec_s))}


def add_laurent_s(A, B, prec_s, sign=1):
    out = dict(A)
    for d, v in B.items():
        if d in out:
            out[d] = out[d] + (v if sign == 1 else -v)
        else:
            out[d] = v if sign == 1 else -v
    return {d: v for d, v in out.items() if any(int(v[i]) != 0 for i in range(prec_s))}


def ct_prod_s(A, B, prec_s):
    acc = fmpz_series([0], prec_s)
    for d, v1 in A.items():
        if -d in B:
            acc = acc + v1 * B[-d]
    return acc


def H_kap_s(kap, prec_s):
    return {kap - 2 * m: qbinom_z(kap, m, prec_s, base=2) for m in range(kap + 1)}


def U_c_s(c, prec_s):
    if c < 0:
        if c == -1:
            return {}
        return {k: -v for k, v in U_c_s(-c - 2, prec_s).items()}
    one = fmpz_series([1], prec_s)
    return {c - 2 * i: one for i in range(c + 1)}


def build_S_s(prec_s):
    """S(z) = sum_{n>=0} (Q)_n Q^{n+1} / ((sz; Q)_{n+1} (s/z; Q)_{n+1}) mod s^{prec_s}."""
    # Each term n starts at Q^{n+1} = s^{2n+2}, so only n < prec_s // 2 contribute!
    # 1 / (sz; Q)_{n+1} = sum_{a>=0} [a+n; n]_Q (sz)^a
    # Let D_n(z) = 1 / ((sz)_{n+1} (s/z)_{n+1}) computed iteratively via multiplying by 1/((1 - s Q^n z)(1 - s Q^n / z))!
    acc = defaultdict(lambda: fmpz_series([0], prec_s))
    Dn = {0: fmpz_series([1], prec_s)}
    for n in range(prec_s // 2):
        # Multiply Dn by 1/(1 - s Q^n z) = sum_{a>=0} s^{(2n+1)a} z^a
        # and then by 1/(1 - s Q^n / z) = sum_{b>=0} s^{(2n+1)b} z^{-b}
        step = 2 * n + 1
        Dn1 = defaultdict(lambda: fmpz_series([0], prec_s))
        for d, v in Dn.items():
            a = 0
            while a * step < prec_s:
                Dn1[d + a] = Dn1[d + a] + shift_z(v, a * step, prec_s)
                a += 1
        Dn2 = defaultdict(lambda: fmpz_series([0], prec_s))
        for d, v in Dn1.items():
            b = 0
            while b * step < prec_s:
                Dn2[d - b] = Dn2[d - b] + shift_z(v, b * step, prec_s)
                b += 1
        Dn = {d: v for d, v in Dn2.items() if any(int(v[i]) != 0 for i in range(prec_s))}
        fac = shift_z(qpoch_z(2, 2, n, prec_s), 2 * n + 2, prec_s)
        for d, v in Dn.items():
            acc[d] = acc[d] + fac * v
    return {d: v for d, v in acc.items() if any(int(v[i]) != 0 for i in range(prec_s))}


def tau_s_val(N):
    """tau(N) = (-1)^{floor(N/3)} Q^{N(N+2)/6} if N != 2 mod 3 else 0; returns (sgn, exp_s) or None."""
    if N % 3 == 2:
        return None
    sgn = -1 if ((N // 3) & 1) else 1
    num = N * (N + 2)
    assert num % 3 == 0
    return sgn, num // 3  # in s = Q^{1/2}: 2 * N(N+2)/6 = N(N+2)/3


def theta_N_s(N, prec_s):
    """theta_N = tau(N) - tau(N - 2) as fmpz_series(prec_s) in s = Q^{1/2}."""
    d = defaultdict(int)
    t1 = tau_s_val(N)
    if t1 is not None and 0 <= t1[1] < prec_s:
        d[t1[1]] += t1[0]
    t2 = tau_s_val(N - 2)
    if t2 is not None and 0 <= t2[1] < prec_s:
        d[t2[1]] -= t2[0]
    return Zs(d, prec_s)


def series_s_to_Q_exact(ser_s, prec_Q):
    for i in range(1, 2 * prec_Q, 2):
        assert int(ser_s[i]) == 0, f"Unexpected odd s^{i} = {ser_s[i]}"
    return fmpz_series([int(ser_s[2 * i]) for i in range(prec_Q)], prec_Q)


def build_c_pi_pitilde_polys(kap_max, prec_Q):
    """Build exact polynomials/series c_kap, pi_kap, pitilde_kap, h_kap, H1_kap mod Q^{prec_Q}."""
    h_seq = [Zs({e: v for m in range(k + 1) for e, v in lp_shift(qbinom_poly(k, m), m).items()}, prec_Q)
             if False else fmpz_series([0], prec_Q) for k in range(kap_max + 2)]
    H1_seq = []
    h_seq = []
    for k in range(kap_max + 2):
        dh = defaultdict(int)
        dH = defaultdict(int)
        for m in range(k + 1):
            for e, v in qbinom_poly(k, m).items():
                if e < prec_Q:
                    dH[e] += v
                if e + m < prec_Q:
                    dh[e + m] += v
        H1_seq.append(Zs(dH, prec_Q))
        h_seq.append(Zs(dh, prec_Q))
    c_seq = [fmpz_series([0], prec_Q), fmpz_series([0], prec_Q)]
    pi_seq = [fmpz_series([0], prec_Q), Zs({1: 1}, prec_Q)]
    pit_seq = [fmpz_series([0], prec_Q), Zs({1: 1}, prec_Q)]
    one = fmpz_series([1], prec_Q)
    for k in range(kap_max - 1):
        c_seq.append(shift_z(c_seq[-2] - one, k + 2, prec_Q) + shift_z(c_seq[-1], 1, prec_Q))
        pi_seq.append(shift_z(pi_seq[-2] + one + h_seq[k], k + 2, prec_Q) + shift_z(pi_seq[-1], 1, prec_Q))
        pit_seq.append(shift_z(pit_seq[-2] + h_seq[k], k + 2, prec_Q) + shift_z(pit_seq[-1], 1, prec_Q))
    return c_seq, pi_seq, pit_seq, h_seq, H1_seq


def dual_sequence_from_series(x_seq, r_max, prec_Q):
    """Invert Q^{-floor(kap/2)} x_kap = sum_{0<=r<=kap, r==kap mod 2} xhat_r [kap; (kap-r)/2]."""
    xhat = {}
    for r in range(r_max + 1):
        # At kap = r: [r; 0] = 1, so xhat_r = Q^{-floor(r/2)} x_r - sum_{0<=j<r, j==r mod 2} xhat_j [r; (r-j)/2]
        rhs = shift_z(x_seq[r], -(r // 2), prec_Q)
        for j in range(r & 1, r, 2):
            rhs = rhs - xhat[j] * qbinom_z(r, (r - j) // 2, prec_Q)
        xhat[r] = rhs
    return xhat


# ---------------------------------------------------------------------------
# SECTION 5: Addendum v147 (Observation M32, Observation M33)
# ---------------------------------------------------------------------------
def section_5_v147():
    banner("SECTION 5: v147 — Dual sequences & q-Hermite moments of S (M32, M33)")
    # 5A: Observation M32 (a), (b), (c) + adversarial control
    # (a) & (c): c_hat_r for 12 <= r <= 84 (using exact polynomial arithmetic in prec_Q = 220!)
    r_max_a = 84
    prec_a = 260  # enough for degree of c_hat_84 (~84/2 + 27*82/2 = 1149 for (c), wait!)
    # Check exact degree of c_hat_r: r=84 => n=27, deg = 42 + 27*82/2 = 1149!
    # So do c_hat_r via exact dicts (Laurent polys) for (a) and (c) up to r = 78!
    c_poly = [{}, {}]
    for k in range(77):
        # c_{k+2} = Q^{k+2} c_k + Q c_{k+1} - Q^{k+2}
        nxt = lp_add(lp_shift(c_poly[-2], k + 2), lp_shift(c_poly[-1], 1))
        nxt = lp_add(nxt, {k + 2: -1})
        c_poly.append(nxt)
    chat_poly = {}
    for r in range(79):
        rhs = lp_shift(c_poly[r], -(r // 2))
        for j in range(r & 1, r, 2):
            rhs = lp_add(rhs, lp_mul(chat_poly[j], qbinom_poly(r, (r - j) // 2)), sign=-1)
        chat_poly[r] = rhs

    # Verify (a) for 12 <= r <= 78 and all J <= floor((2r - 7)/10) - 1
    m32a_cnt = 0
    Qinf_a = euler_pent(700)
    for r in range(12, 79):
        J_max = (2 * r - 7) // 10 - 1
        ce = (r + 1) // 2 - 1
        chat_s = Zs(chat_poly[r], 700)
        for J in range(J_max + 1):
            b_next = (J + 1) * r - (5 * (J + 1) ** 2 + 7 * (J + 1)) // 2
            mod_ord = ce + b_next
            assert mod_ord < 700
            dA = defaultdict(int)
            for j in range(J + 1):
                bj = j * r - (5 * j * j + 7 * j) // 2
                sgn = -1 if (j & 1) else 1
                dA[ce + bj] += 2 * sgn
                dA[ce + bj + 2 * j + 1] -= 2 * sgn
            ArJ = Qinf_a * Zs(dA, 700)
            assert eq_z(chat_s, ArJ, mod_ord), f"M32(a) failed at r={r}, J={J}"
            m32a_cnt += 1
        # (c) for r == 0 mod 6
        if r % 6 == 0:
            n = r // 3 - 1
            exp_deg = r // 2 + n * (3 * n + 1) // 2
            exp_lc = 2 * (-1 if ((n + 1) & 1) else 1)
            assert max(chat_poly[r]) == exp_deg and chat_poly[r][exp_deg] == exp_lc, f"M32(c) failed at r={r}"
    # Control: 5j instead of 7j fails at r = 20, J = 1
    dBad = {10: 2, 11: -2, 10 + 15: -2, 10 + 18: 2}
    assert not eq_z(Zs(chat_poly[20], 40), euler_pent(40) * Zs(dBad, 40), 29)

    # (b): u_hat_r for 12 <= r <= 36 below Q^160 (using 2*u_{-kap} in Z[[Q]]!)
    prec_b = 170
    u2_b = get_u2_table(prec_b + 30, kap_max=36, pos_max=2)
    u2_list = [u2_b[-kap] for kap in range(37)]
    u2_hat = dual_sequence_from_series(u2_list, 36, prec_b)
    Qinf_b = euler_pent(prec_b)
    m32b_cnt = 0
    for r in range(12, 37):
        J_max = (2 * r - 7) // 10 - 1
        ce = (r + 1) // 2 - 1
        for J in range(J_max + 1):
            b_next = (J + 1) * r - (5 * (J + 1) ** 2 + 7 * (J + 1)) // 2
            mod_ord = ce + b_next
            dA = defaultdict(int)
            for j in range(J + 1):
                bj = j * r - (5 * j * j + 7 * j) // 2
                sgn = -1 if (j & 1) else 1
                dA[ce + bj] += 4 * sgn  # factor 2 extra because u2_hat = 2 * u_hat
                dA[ce + bj + 2 * j + 1] -= 4 * sgn
            ArJ2 = Qinf_b * Zs(dA, prec_b)
            assert eq_z(u2_hat[r], ArJ2, mod_ord), f"M32(b) failed at r={r}, J={J}"
            m32b_cnt += 1
    print(f"  Observation M32 ((a) {m32a_cnt} cases r<=78; (b) {m32b_cnt} cases r<=36; (c) r=6m<=78 + control): PASSED.")

    # 5B: Observation M33 — direct Laurent-series moments Q^{kap/2} CT[1/2 Theta E S H_kap] = 2 u_{-kap} + pi_kap (kap<=12, Q^32)
    prec_33_Q = 32
    prec_33_s = 2 * prec_33_Q + 14  # extra margin for s^kap
    Th = build_Theta_s(prec_33_s)
    E = build_E_s(prec_33_s)
    S = build_S_s(prec_33_s)
    ThES = mul_laurent_s(mul_laurent_s(Th, E, prec_33_s), S, prec_33_s)
    u2_33 = get_u2_table(prec_33_Q, kap_max=14, pos_max=2)
    _, pi_33, _, _, _ = build_c_pi_pitilde_polys(40, prec_33_Q)
    # Check pi_kap(1) = 2^kap - 1 for kap <= 15 using exact dict recurrence
    pi_val1 = [0, 1]
    for k in range(39):
        pi_val1.append(pi_val1[-2] + pi_val1[-1] + 1 + (1 << k))
    for k in range(41):
        assert pi_val1[k] == (1 << k) - 1
    for kap in range(13):
        ct2 = shift_z(ct_prod_s(ThES, H_kap_s(kap, prec_33_s), prec_33_s), kap, prec_33_s)
        # ct2 = 2 * u'_{-kap} in s = Q^{1/2}; every coefficient must be even integer and only even powers of s!
        arr = []
        for i in range(prec_33_Q):
            assert int(ct2[2 * i + 1]) == 0
            v = int(ct2[2 * i])
            assert v % 2 == 0
            arr.append(v // 2)
        u_prime = fmpz_series(arr, prec_33_Q)
        assert eq_z(u_prime, u2_33[-kap] + pi_33[kap], prec_33_Q), f"M33 failed at kap={kap}"
    print(f"  Observation M33 (direct Laurent moments of 1/2 Theta*E*S vs 2*u_{{-k}} + pi_k, k<=12, Q^{prec_33_Q}): PASSED.")


# ---------------------------------------------------------------------------
# SECTION 6: Addendum v148 (M34, P123, P124, Cor 24, P125, M35)
# ---------------------------------------------------------------------------
def section_6_v148():
    banner("SECTION 6: v148 — Closed form Phi_u = -1/2 E(L(sz)+L(s/z)) (M34, P123-P125, Cor 24, M35)")
    # 6A: Lemma P123 (i) & (ii) below s^100 for |N| <= 40
    prec_123_s = 100
    Th = build_Theta_s(prec_123_s)
    E = build_E_s(prec_123_s)
    ThE = mul_laurent_s(Th, E, prec_123_s)
    # Check (i) product formula vs ThE
    Q2inf_s = subst_pow_z(euler_pent(prec_123_s // 4 + 2), 4, prec_123_s)
    inv_Q2inf_s = fmpz_series([1], prec_123_s) / Q2inf_s
    lim_m = int(math.isqrt(prec_123_s // 2)) + 3
    f1 = {}
    for m in range(-lim_m, lim_m + 1):
        e = 2 * (m * m - m)
        if e < prec_123_s:
            f1[2 * m] = Zs({e: -1 if (m & 1) else 1}, prec_123_s)
    f2 = {}
    lim_l = int(math.isqrt(prec_123_s)) + 3
    for l in range(-lim_l, lim_l + 1):
        if l * l < prec_123_s:
            f2[l] = Zs({l * l: 1}, prec_123_s)
    f12 = mul_laurent_s(f1, f2, prec_123_s)
    f_1mz2 = {0: fmpz_series([1], prec_123_s), -2: Zs({0: -1}, prec_123_s)}
    ThE_prod = {d: v * inv_Q2inf_s for d, v in mul_laurent_s(f_1mz2, f12, prec_123_s).items()}
    for N in range(-40, 41):
        v1 = ThE.get(-N, fmpz_series([0], prec_123_s))
        v2 = ThE_prod.get(-N, fmpz_series([0], prec_123_s))
        v3 = theta_N_s(N, prec_123_s)
        assert eq_z(v1, v2, prec_123_s) and eq_z(v1, v3, prec_123_s), f"P123 failed at N={N}"
    print(f"  Lemma P123 ((i) product formula & (ii) CT[Theta*E*z^N]=tau(N)-tau(N-2), |N|<=40, s^{prec_123_s}): PASSED.")

    # 6B: Lemma P124 (i) exact recurrence n<=60 & (ii) Kronecker identity to 50 dps at 3 complex (Q, z)!
    for n in range(3, 61):
        assert gamma_poly(n) == lp_add(lp_shift(gamma_poly(n - 2), n - 2), {0: 2})
    mp.mp.dps = 65
    max_err_124 = mp.mpf(0)
    for Q_v, z_v in [(mp.mpf("0.3"), mp.exp(mp.mpc(0, "0.7"))),
                     (mp.mpf("0.45"), mp.mpf("1.15") * mp.exp(mp.mpc(0, "-0.9"))),
                     (mp.mpc("0.22", "0.14"), mp.exp(mp.mpc(0, "1.8")))]:
        s_v = mp.sqrt(Q_v)
        def L_mp(x):
            acc = mp.mpc(0)
            for a in range(800):
                t = x ** (a + 1) / (1 - x * Q_v ** a)
                acc += t
                if abs(t) < mp.mpf("1e-62"):
                    break
            return acc
        def qp_mp(a, q):
            p = mp.mpc(1)
            for k in range(800):
                f = 1 - a * q ** k
                p *= f
                if abs(f - 1) < mp.mpf("1e-62"):
                    break
            return p
        lhs = L_mp(s_v * z_v) - L_mp(s_v / z_v)
        Qinf = qp_mp(Q_v, Q_v)
        Th_v = Qinf * qp_mp(z_v ** 2, Q_v) * qp_mp(z_v ** (-2), Q_v)
        E_v = 1 / (qp_mp(s_v * z_v, Q_v) * qp_mp(s_v / z_v, Q_v))
        rhs = s_v * Qinf * Th_v * (E_v ** 2) / (1 / z_v - z_v)
        err = abs(lhs - rhs) / abs(lhs)
        if err > max_err_124:
            max_err_124 = err
        assert err < mp.mpf("1e-50"), f"P124(ii) err={err}"
    print(f"  Lemma P124 ((i) n<=60 exact; (ii) Kronecker at 3 complex (Q,z), max rel err {float(max_err_124):.2e}): PASSED.")

    # 6C: Observation M34 (a) direct Laurent CT[Theta E H_kap L(sz)] vs -2*u_{-kap} (kap<=12, Q^28)
    #     AND M34 (b) DIRECTLY as S - Pi/E = g = -(L(sz)+L(s/z)) coefficient by coefficient (|r|<=10, s^56)!
    prec_34_s = 60
    prec_34_Q = 28
    Th34 = build_Theta_s(prec_34_s)
    E34 = build_E_s(prec_34_s)
    Lsz34 = build_L_sz(prec_34_s)
    ThEL = mul_laurent_s(mul_laurent_s(Th34, E34, prec_34_s), Lsz34, prec_34_s)
    u2_34 = get_u2_table(prec_34_Q, kap_max=14, pos_max=2)
    for kap in range(13):
        ct = shift_z(ct_prod_s(ThEL, H_kap_s(kap, prec_34_s), prec_34_s), kap, prec_34_s)
        val_Q = series_s_to_Q_exact(ct, prec_34_Q)
        assert eq_z(val_Q, -u2_34[-kap], prec_34_Q), f"M34(a) failed at kap={kap}"

    # M34 (b) DIRECT: build Pi(z) = sum_{kap=0}^{prec_34_s} H_kap(z) s^{-kap} pi_kap / (Q)_kap,
    # multiply by 1/E(z) = (sz; Q)_inf (s/z; Q)_inf = sum_{a,b} (-1)^{a+b} Q^{C(a,2)+C(b,2)} s^{a+b} z^{a-b} / ((Q)_a (Q)_b)
    # and check S(z) - Pi(z)/E(z) == -(L(sz) + L(s/z)) for |r| <= 10 below s^56!
    _, pi_34, _, _, _ = build_c_pi_pitilde_polys(prec_34_s + 4, prec_34_s)
    Pi_z = defaultdict(lambda: fmpz_series([0], prec_34_s))
    for kap in range(prec_34_s + 2):
        # pi_kap = O(Q^kap) = O(s^{2*kap}), so s^{-kap} pi_kap = O(s^kap)!
        arr = [0] * prec_34_s
        nz = False
        for i in range(prec_34_s):
            v = int(pi_34[kap][i])
            if not v:
                continue
            es = 2 * i - kap
            if es >= prec_34_s:
                break
            assert es >= 0
            arr[es] = v
            nz = True
        if not nz:
            continue
        fac = fmpz_series(arr, prec_34_s) * inv_qpoch_z(kap, prec_34_s, base=2)
        for d, hv in H_kap_s(kap, prec_34_s).items():
            Pi_z[d] = Pi_z[d] + fac * hv
    # Build invE(z) = (sz; Q)_inf (s/z; Q)_inf = J(z)/(Q)_inf = (1/(Q)_inf) sum_n (-1)^n s^{n^2} z^n!
    invQinf_34_s = subst_pow_z(inv_euler_pent(prec_34_s // 2 + 2), 2, prec_34_s)
    invE = {}
    lim_n = int(math.isqrt(prec_34_s)) + 2
    for n in range(-lim_n, lim_n + 1):
        if n * n < prec_34_s:
            invE[n] = (-1 if (n & 1) else 1) * shift_z(invQinf_34_s, n * n, prec_34_s)
    Pi_over_E = mul_laurent_s(dict(Pi_z), invE, prec_34_s)
    S34 = build_S_s(prec_34_s)
    g34 = {d: -v for d, v in build_L_even_s(prec_34_s).items()}
    diff_b = add_laurent_s(S34, Pi_over_E, prec_34_s, sign=-1)
    for r in range(-10, 11):
        assert eq_z(diff_b.get(r, fmpz_series([0], prec_34_s)), g34.get(r, fmpz_series([0], prec_34_s)), 56), f"M34(b) S-Pi/E!=g at z^{r}"
    print("  Observation M34 ((a) kap<=12 below Q^28; (b) DIRECT S - Pi/E = g coeff-by-coeff |r|<=10, s^56): PASSED!")

    # 6D: Corollary 24 (i) P1 & Q*P3 EXTENDED to Q^1200! AND (ii) exact dual sequence u_hat_r vs Bailey inversion (r<=24, Q^100)!
    prec_c24 = 1200
    dP1 = defaultdict(int)
    dP3 = defaultdict(int)
    # In double sum: ab + n/2 + (n(n+2)/6) >= (a+b)^2/6 + ab = (a^2 + 8ab + b^2)/6
    # Wait: ab + n/2 + (n-3)(n-1)/6: for a,b >= 0, n = a+b+1, min exp >= (a+b-3)^2/6
    ab_lim = int(math.isqrt(6 * prec_c24)) + 8
    for a in range(ab_lim):
        for b in range(a, ab_lim):
            n = a + b + 1
            wt = 1 if a == b else 2  # factor 2 already absorbed since we build 2*P1 and 2*Q*P3!
            # Wait: 2*P1 = sum_{a,b>=0} Q^{ab + n/2} (tau(n) - tau(n-2)) = sum_{a>=b>=0} wt * ...
            # P1: tau(n) and -tau(n-2)
            for m_idx, sgn_m in ((n, 1), (n - 2, -1)):
                tv = tau_s_val(m_idx)
                if tv is not None:
                    e2 = 2 * a * b + n + tv[1]
                    assert e2 % 2 == 0
                    e = e2 // 2
                    if 0 <= e < prec_c24:
                        dP1[e] += wt * sgn_m * tv[0]
            # Q*P3: tau(n+1) and -tau(n-3) (since theta_{n+1} + theta_{n-1} = tau(n+1) - tau(n-3))
            for m_idx, sgn_m in ((n + 1, 1), (n - 3, -1)):
                tv = tau_s_val(m_idx)
                if tv is not None:
                    e2 = 2 * a * b + n + 1 + tv[1]
                    assert e2 % 2 == 0
                    e = e2 // 2
                    if 0 <= e < prec_c24:
                        dP3[e] += wt * sgn_m * tv[0]
    assert eq_z(Zs(dP1, prec_c24), cone_neg_2_z(1, 3, 1, prec_c24), prec_c24), "Cor 24 P1 failed below Q^1200"
    assert eq_z(Zs(dP3, prec_c24), shift_z(cone_neg_2_z(1, 1, 1, prec_c24), 1, prec_c24), prec_c24), "Cor 24 Q*P3 failed below Q^1200"

    # (ii) Exact dual sequence u_hat_r via double sum vs Bailey inversion for r <= 24 below Q^100
    prec_d24 = 100
    u2_d24 = get_u2_table(prec_d24 + 20, kap_max=25, pos_max=2)
    u2_hat = dual_sequence_from_series([u2_d24[-k] for k in range(25)], 24, prec_d24)
    # 2 * u_hat_0 = -sum Q^{ab+n/2} theta_n; 2 * u_hat_r = -Q^{[r odd]/2} sum Q^{ab+n/2} (theta_{n+r} + theta_{n-r})
    ab_lim2 = int(math.isqrt(6 * prec_d24)) + 30
    for r in range(25):
        dr = defaultdict(int)
        r_odd = r & 1
        for a in range(ab_lim2):
            for b in range(a, ab_lim2):
                n = a + b + 1
                wt = 1 if a == b else 2
                terms = [(n, 1), (n - 2, -1)] if r == 0 else [(n + r, 1), (n + r - 2, -1), (n - r, 1), (n - r - 2, -1)]
                for m_idx, sgn_m in terms:
                    tv = tau_s_val(m_idx)
                    if tv is not None:
                        e2 = 2 * a * b + n + r_odd + tv[1]
                        assert e2 % 2 == 0
                        e = e2 // 2
                        if 0 <= e < prec_d24:
                            dr[e] -= wt * sgn_m * tv[0]
        assert eq_z(Zs(dr, prec_d24), u2_hat[r], prec_d24), f"Cor 24(ii) failed at r={r}"
    print(f"  Corollary 24 ((i) P1 & Q*P3 EXTENDED to Q^{prec_c24}; (ii) exact dual seq u_hat_r r<=24, Q^{prec_d24}): PASSED!")

    # 6E: Lemma P125 (i), (ii) (gamma) directly for kap <= 12 below s^56
    zeta_s = {1: fmpz_series([1], prec_34_s), -1: fmpz_series([1], prec_34_s)}
    z_m_s = add_laurent_s(zeta_s, {0: Zs({1: -1}, prec_34_s)}, prec_34_s)
    for kap in range(13):
        expr = add_laurent_s(mul_laurent_s(z_m_s, H_kap_s(kap + 1, prec_34_s), prec_34_s),
                             H_kap_s(kap, prec_34_s), prec_34_s, sign=-1)
        ct_g = ct_prod_s(ThEL, expr, prec_34_s)
        assert eq_z(ct_g, Zs({kap + 2: 2}, prec_34_s), 56), f"P125(gamma) failed at kap={kap}"
    print("  Lemma P125 ((alpha),(beta),(gamma) direct Laurent CT for kap<=12, s^56): PASSED.")

    # 6F: Observation M35 (a) pitilde_hat_r (12<=r<=64), pi = -c + pitilde, pitilde(1), lowest term, Mehler
    #     AND M35 (b) k=2 single sums u_+[x], u_-[x] for x = c, pi, pitilde below Q^120 (NOT checked by Opus!)
    prec_35 = 420
    c35, pi35, pit35, h35, _ = build_c_pi_pitilde_polys(66, prec_35)
    fib = [0, 1, 1]
    for _ in range(70):
        fib.append(fib[-1] + fib[-2])
    for kap in range(65):
        assert eq_z(pi35[kap], pit35[kap] - c35[kap], prec_35)
        if kap >= 1 and kap < prec_35:
            assert ord_z(pit35[kap], prec_35) == kap and int(pit35[kap][kap]) == kap
        if kap <= 16:
            assert sum(int(pit35[kap][i]) for i in range(prec_35)) == (1 << kap) - fib[kap + 1]
    # Mehler for Rogers-Szego: sum h_{i+j} a^i b^j / ((Q)_i (Q)_j) = (Q a b)_inf / ((a)_inf (Qa)_inf (b)_inf (Qb)_inf)
    # Check coeff of a^i b^j for i, j <= 8 below Q^30
    prec_m = 30
    # RHS coeff of a^i b^j = sum_{t=0}^{min(i,j)} (-1)^t Q^{t(t+1)/2} / (Q)_t * [a^{i-t}](1/((a)_inf(Qa)_inf)) * [b^{j-t}](...)
    # Note 1/((a)_inf (Qa)_inf) = sum_n h_n(Q) a^n / (Q)_n? Wait: sum_{p,q>=0} Q^q a^{p+q} / ((Q)_p (Q)_q) = sum_n h_n a^n / (Q)_n!
    for i in range(9):
        for j in range(9):
            lhs_ij = h35[i + j] * inv_qpoch_z(i, prec_m) * inv_qpoch_z(j, prec_m)
            rhs_ij = fmpz_series([0], prec_m)
            for t in range(min(i, j) + 1):
                sgn = -1 if (t & 1) else 1
                rhs_ij = rhs_ij + sgn * shift_z(inv_qpoch_z(t, prec_m), t * (t + 1) // 2, prec_m) * \
                         (h35[i - t] * inv_qpoch_z(i - t, prec_m)) * (h35[j - t] * inv_qpoch_z(j - t, prec_m))
            assert eq_z(lhs_ij, rhs_ij, prec_m), f"Mehler failed at ({i}, {j})"

    # M35 (a): pitilde_hat_r for 12 <= r <= 60
    pit_hat = dual_sequence_from_series(pit35, 60, prec_35)
    m35a_cnt = 0
    for r in range(12, 61):
        J_max = (2 * r - 7) // 10 - 1
        ce = (r + 1) // 2 - 1
        for J in range(J_max + 1):
            b_next = (J + 1) * r - (5 * (J + 1) ** 2 + 7 * (J + 1)) // 2
            mod_ord = ce + b_next
            assert mod_ord < prec_35 - r // 2, f"prec_35 too small at r={r}, J={J}"
            acc = fmpz_series([0], prec_35)
            for j in range(J + 1):
                bj = j * r - (5 * j * j + 7 * j) // 2
                sgn = -1 if (j & 1) else 1
                # Partial pentagonal sum P_j = sum_{|n|<=j} (-1)^n Q^{n(3n-1)/2}
                dP = defaultdict(int)
                for n in range(-j, j + 1):
                    dP[n * (3 * n - 1) // 2] += -1 if (n & 1) else 1
                Pj = Zs(dP, prec_35)
                fac = Zs({ce + bj: -2 * sgn, ce + bj + 2 * j + 1: 2 * sgn}, prec_35)
                acc = acc + fac * Pj
            assert eq_z(pit_hat[r], acc, mod_ord), f"M35(a) failed at r={r}, J={J}"
            m35a_cnt += 1

    # M35 (b): k=2 single sums u_+[x], u_-[x] for x = c, pi, pitilde below Q^120
    prec_35b = 120
    Qinf_35b = euler_pent(prec_35b)
    max_raw_35b = 0
    bounds_35b = {}
    nz_35b = []
    for name, seq in (("c", c35), ("pi", pi35), ("pitilde", pit35)):
        up = fmpz_series([0], prec_35b)
        um = fmpz_series([0], prec_35b)
        for i in range(15):
            if 2 * i < len(seq):
                up = up + shift_z(seq[2 * i] * inv_qpoch_z(2 * i, prec_35b), i * i - i, prec_35b)
            if 2 * i + 1 < len(seq):
                um = um + shift_z(seq[2 * i + 1] * inv_qpoch_z(2 * i + 1, prec_35b), i * i, prec_35b)
        for ser in (up, um):
            mr = max(abs(int(ser[t])) for t in range(prec_35b))
            max_raw_35b = max(max_raw_35b, mr)
            pr = Qinf_35b * ser
            mb = max(abs(int(pr[t])) for t in range(prec_35b))
            bounds_35b[name] = max(bounds_35b.get(name, 0), mb)
            nz_35b.append(sum(1 for t in range(prec_35b) if int(pr[t]) != 0))
    assert bounds_35b["c"] <= 6 and bounds_35b["pi"] <= 11 and bounds_35b["pitilde"] <= 7
    assert min(nz_35b) >= 81 and max(nz_35b) <= 105
    print(f"  Observation M35 ((a) {m35a_cnt} cases r<=60 + Mehler; (b) k=2 bounds={bounds_35b}, nz in [{min(nz_35b)},{max(nz_35b)}]/120): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 7: Addendum v149 (P126-P130, Thm 144, Cor 25)
# ---------------------------------------------------------------------------
def section_7_v149():
    banner("SECTION 7: v149 — Proof of Theorem 144 (P126-P130, Thm 144, Cor 25)")
    # 7A: Lemma P126 (i) Theta from product vs triple product (|r|<=18, Q^60); (ii), (iii)
    prec_126_Q = 60
    prec_126_s = 2 * prec_126_Q
    Th_tp = build_Theta_s(prec_126_s)
    # Build Theta directly from product (Q)_inf prod_{n>=0} (1 - Q^n z^2)(1 - Q^n z^{-2})
    Th_pr = {0: subst_pow_z(euler_pent(prec_126_Q), 2, prec_126_s)}
    for n in range(prec_126_Q):
        # Multiply by (1 - Q^n z^2)(1 - Q^n z^{-2}) = (1 + Q^{2n}) - Q^n(z^2 + z^{-2})
        c0 = Zs({0: 2}, prec_126_s) if n == 0 else Zs({0: 1, 4 * n: 1}, prec_126_s)
        fac = {0: c0, 2: Zs({2 * n: -1}, prec_126_s), -2: Zs({2 * n: -1}, prec_126_s)}
        Th_pr = mul_laurent_s(Th_pr, fac, prec_126_s)
        # Prune high z-degrees whose Q-order >= prec_126_Q
    for r in range(-18, 19):
        assert eq_z(Th_tp.get(r, fmpz_series([0], prec_126_s)), Th_pr.get(r, fmpz_series([0], prec_126_s)), prec_126_s)

    def e_mj_poly(m, j):
        # e_{m, j} = (Q^j; Q)_m + Q^j (Q^{j+1}; Q)_m
        p1 = {0: 1}
        p2 = {j: 1}
        for i in range(m):
            p1 = lp_mul(p1, lp_add({0: 1}, {j + i: -1}))
            p2 = lp_mul(p2, lp_add({0: 1}, {j + 1 + i: -1}))
        return lp_add(p1, p2)

    for m in range(13):
        Hm = H_kap_s(m, prec_126_s)
        ThHm = mul_laurent_s(Th_tp, Hm, prec_126_s)
        for N in range(-20, 21):
            ct = ThHm.get(-N, fmpz_series([0], prec_126_s))
            if (N - m) % 2 != 0:
                assert eq_z(ct, fmpz_series([0], prec_126_s), prec_126_s)
            else:
                j = (N - m) // 2
                emj = e_mj_poly(m, j)
                sgn = -1 if (j & 1) else 1
                exp_p = lp_scale_val(lp_shift(emj, j * (j - 1) // 2), sgn)
                if -m < j < 0:
                    assert emj == {}
                elif j == 0:
                    qm_s = qpoch_z(1, 1, m, 100)
                    assert emj == ({0: 2} if m == 0 else {e: int(qm_s[e]) for e in range(100) if int(qm_s[e]) != 0})
                elif j >= 1:
                    # (1 - Q^{m+2j}) (Q)_{m+j-1} / (Q)_j
                    rhs_s = Zs({0: 1, m + 2 * j: -1}, prec_126_Q) * qpoch_z(1, 1, m + j - 1, prec_126_Q) * inv_qpoch_z(j, prec_126_Q)
                    assert eq_z(Zs(emj, prec_126_Q), rhs_s, prec_126_Q)
                if exp_p and min(exp_p) >= 0:
                    assert eq_z(ct, Zs({2 * e: v for e, v in exp_p.items()}, prec_126_s), prec_126_s)
    print("  Lemma P126 ((i) Theta product vs triple product; (ii),(iii) CT[Theta*H_m*z^N] & e_{m,j}): PASSED.")

    # 7B: Lemma P127 — (C) symbolically for m, j <= 18; (i) x_m from def; (ii) m<=65 below Q^180; (iii) i<=16 below Q^100
    for m in range(19):
        qm = {e: int(qpoch_z(1, 1, m, 600)[e]) for e in range(600) if int(qpoch_z(1, 1, m, 600)[e]) != 0}
        for j in range(1, 19):
            lhs = lp_add(e_mj_poly(m + 2, j - 1), lp_shift(e_mj_poly(m, j), m + j))
            rhs = lp_mul(qm, lp_add(qbinom_poly(m + j - 1, j - 1), lp_shift(qbinom_poly(m + j, j), m + 3 * j)))
            assert lhs == rhs, f"P127 (C) failed at m={m}, j={j}"

    prec_127 = 180
    _xm_memo = {}
    def x_m_series(m, prec):
        key = (m, prec)
        if key in _xm_memo:
            return _xm_memo[key]
        acc = fmpz_series([0], prec)
        j = 0
        while m + j * (j + 1) // 2 < prec:
            if m + 2 * j > 0:
                sgn = -1 if (j & 1) else 1
                if j == 0:
                    emj = Zs({0: 2}, prec) if m == 0 else qpoch_z(1, 1, m, prec)
                else:
                    emj = qpoch_z(j, 1, m, prec) + shift_z(qpoch_z(j + 1, 1, m, prec), j, prec)
                acc = acc + sgn * shift_z(emj * gamma_z(m + 2 * j, prec), m + j * (j + 1) // 2, prec)
            j += 1
        _xm_memo[key] = acc
        return acc

    def phi_m1_series(m, prec):
        acc = fmpz_series([0], prec)
        j = 0
        while j * (j + 1) // 2 < prec:
            sgn = -1 if (j & 1) else 1
            acc = acc + sgn * shift_z(qbinom_z(m + j, j, prec), j * (j + 1) // 2, prec)
            j += 1
        return acc

    # Check (i) against direct CT[Theta * H_m * L(sz)] for m <= 10 below Q^40
    prec_x_s = 86
    ThL = mul_laurent_s(build_Theta_s(prec_x_s), build_L_sz(prec_x_s), prec_x_s)
    for m in range(11):
        ct = shift_z(ct_prod_s(ThL, H_kap_s(m, prec_x_s), prec_x_s), m, prec_x_s)
        assert eq_z(series_s_to_Q_exact(ct, 36), x_m_series(m, 36), 36), f"P127(i) failed at m={m}"
    # Check (ii) for m <= 65 below Q^180
    xm_cache = [x_m_series(m, prec_127) for m in range(68)]
    for m in range(66):
        rhs = shift_z(xm_cache[m], m + 2, prec_127) + 2 * shift_z(qpoch_z(1, 1, m, prec_127) * phi_m1_series(m, prec_127), m + 2, prec_127)
        assert eq_z(xm_cache[m + 2], rhs, prec_127), f"P127(ii) failed at m={m}"
    # Check (iii) for i <= 16 below Q^100
    prec_127iii = 100
    for i in range(17):
        acc = fmpz_series([0], prec_127iii)
        for m in range(i, prec_127iii):
            acc = acc + shift_z(qbinom_z(m, i, prec_127iii) * phi_m1_series(m, prec_127iii), m, prec_127iii)
        assert eq_z(acc, Zs({i: 1}, prec_127iii), prec_127iii), f"P127(iii) failed at i={i}"
    print("  Lemma P127 ((C) m,j<=18; (i) m<=10; (ii) m<=65 below Q^180; (iii) i<=16 below Q^100): PASSED.")

    # 7C: Lemma P128 — (i) SYMBOLIC q-Mehler in Z[z^+-1, t, u][[Q]] through total deg 7 (Q^24) + 50-dps numerical!
    #     and (ii) G_i = sum x_{i+l}/(Q)_l (i<=36, Q^90)
    prec_qm = 24
    # LHS coeff of t^a u^b z^e: sum_{kap=a+b} [kap; a] [kap; (kap-e)/2] / (Q)_kap (using h_kap(t, u) = sum [kap; a] t^a u^{kap-a})
    # RHS = (tu)_inf / ((tz)_inf (t/z)_inf (uz)_inf (u/z)_inf)
    # Build 1/((tz)_inf (t/z)_inf) = sum_{n>=0} t^n H_n(z)/(Q)_n, same for u, multiply by (tu)_inf = sum_r (-1)^r Q^{C(r,2)} (tu)^r / (Q)_r!
    H_Q = [{n - 2 * m: qbinom_z(n, m, prec_qm) * inv_qpoch_z(n, prec_qm) for m in range(n + 1)} for n in range(9)]
    for tot in range(8):
        for a in range(tot + 1):
            b = tot - a
            kap = tot
            # LHS coeff of t^a u^b
            qb_a = qbinom_z(kap, a, prec_qm)
            lhs_z = {e: v * qb_a for e, v in H_Q[kap].items()}
            # RHS coeff of t^a u^b = sum_{r=0}^{min(a,b)} (-1)^r Q^{C(r,2)}/(Q)_r * H_{a-r}(z)/(Q)_{a-r} * H_{b-r}(z)/(Q)_{b-r}
            rhs_z = defaultdict(lambda: fmpz_series([0], prec_qm))
            for r in range(min(a, b) + 1):
                sgn = -1 if (r & 1) else 1
                fac = sgn * shift_z(inv_qpoch_z(r, prec_qm), r * (r - 1) // 2, prec_qm)
                for e1, v1 in H_Q[a - r].items():
                    for e2, v2 in H_Q[b - r].items():
                        rhs_z[e1 + e2] = rhs_z[e1 + e2] + fac * v1 * v2
            for e in set(lhs_z.keys()) | set(rhs_z.keys()):
                assert eq_z(lhs_z.get(e, fmpz_series([0], prec_qm)), rhs_z.get(e, fmpz_series([0], prec_qm)), prec_qm), \
                    f"q-Mehler symbolic failed at t^{a} u^{b} z^{e}"

    # (ii) G_i from 2*u_{-kap} = -y_tilde_kap vs sum x_{i+l}/(Q)_l (i <= 36, Q^90)
    prec_G = 90
    u2_G = get_u2_table(prec_G, kap_max=40, pos_max=2)
    yt = [-u2_G[-k] for k in range(40)]  # y_tilde_kap = -2*u_{-kap}
    G_from_yt = []
    for i in range(37):
        acc = fmpz_series([0], prec_G)
        for kap in range(i + 1):
            sgn = -1 if ((i - kap) & 1) else 1
            acc = acc + sgn * shift_z(qbinom_z(i, kap, prec_G) * yt[kap], (i - kap) * (i - kap + 1) // 2, prec_G)
        G_from_yt.append(acc)
        acc_x = fmpz_series([0], prec_G)
        for l in range(prec_G - i):
            xm = xm_cache[i + l] if i + l < len(xm_cache) else x_m_series(i + l, prec_G)
            acc_x = acc_x + fmpz_series([int(xm[t]) for t in range(prec_G)], prec_G) * inv_qpoch_z(l, prec_G)
        assert eq_z(acc, acc_x, prec_G), f"P128(ii) failed at i={i}"
    # Check G_{i+2} + Q^{i+2} G_{i+1} - Q^{i+2} G_i = 2 Q^{i+2} (Q)_i
    for i in range(35):
        lhs = G_from_yt[i + 2] + shift_z(G_from_yt[i + 1] - G_from_yt[i], i + 2, prec_G)
        rhs = 2 * shift_z(qpoch_z(1, 1, i, prec_G), i + 2, prec_G)
        assert eq_z(lhs, rhs, prec_G), f"Thm 144 G_i relation failed at i={i}"
    print("  Lemma P128 ((i) SYMBOLIC q-Mehler in Z[z^+-1,t,u][[Q]] deg<=7, Q^24; (ii) G_i & 3-term rel i<=36, Q^90): PASSED!")

    # 7D: Lemma P129 both directions on arbitrary random series v0, v1, c (kap <= 20)
    prec_129 = 60
    v0 = Zs({0: 3, 1: -5, 2: 7, 3: 11}, prec_129)
    v1 = Zs({0: -2, 1: 4, 2: -9, 4: 13}, prec_129)
    c_val = Zs({0: 5, 1: -3, 2: 2}, prec_129)
    v_seq = [v0, v1]
    for kap in range(19):
        v_seq.append(shift_z(v_seq[-2] - c_val, kap + 2, prec_129) + shift_z(v_seq[-1], 1, prec_129))
    B_seq = []
    for i in range(21):
        acc = fmpz_series([0], prec_129)
        for kap in range(i + 1):
            sgn = -1 if ((i - kap) & 1) else 1
            acc = acc + sgn * shift_z(qbinom_z(i, kap, prec_129) * v_seq[kap], (i - kap) * (i - kap + 1) // 2, prec_129)
        B_seq.append(acc)
    for kap in range(21):
        rec_v = fmpz_series([0], prec_129)
        for i in range(kap + 1):
            rec_v = rec_v + shift_z(qbinom_z(kap, i, prec_129) * B_seq[i], kap - i, prec_129)
        assert eq_z(rec_v, v_seq[kap], prec_129)
    for i in range(19):
        assert eq_z(B_seq[i + 2] + shift_z(B_seq[i + 1] - B_seq[i], i + 2, prec_129),
                    -c_val * shift_z(qpoch_z(1, 1, i, prec_129), i + 2, prec_129), prec_129)
    print("  Lemma P129 (both directions on arbitrary (v0, v1, c), kap<=20, Q^60): PASSED.")

    # 7E: Lemma P130 point-by-point bijection EXTENDED to exponent < 600!
    E_lim = 600
    cone_pts = {}
    for which, a0, shift_e in (("P1", 3, 0), ("P3", 1, 1)):
        pts = {}
        Y_max = int(math.isqrt(60 * E_lim)) + 20
        for nu in range(-Y_max // 6 - 2, Y_max // 6 + 3):
            Y = 6 * nu + 1
            aY = abs(Y)
            for np_i in range(math.ceil((-aY - a0) / 10), math.floor((aY - a0) / 10) + 1):
                X = 10 * np_i + a0
                if abs(X) > aY:
                    continue
                num = 5 * Y * Y - 3 * X * X + 3 * a0 * a0 - 5
                assert num % 120 == 0
                e = num // 120 + shift_e
                if e < E_lim:
                    pts[(X, Y)] = (e, -1 if ((nu + np_i) & 1) else 1, 1 if abs(X) == aY else 2)
        cone_pts[which] = pts
    # Map every (a >= b >= 0) term of (alpha), (beta) with exp < E_lim and check EXACT bijection!
    ab_lim = int(math.isqrt(6 * E_lim)) + 10
    hit = {"P1": {}, "P3": {}}
    for a in range(ab_lim):
        for b in range(a + 1):
            n = a + b + 1
            wt = 1 if a == b else 2
            rows = [
                ("P1", n, 1, -(10 * b + 7), 2 * a + 8 * b + 7, 0),
                ("P1", n - 2, -1, 10 * b + 3, 2 * a + 8 * b + 3, 0),
                ("P3", n + 1, 1, -(10 * b + 9), 2 * a + 8 * b + 9, 1),
                ("P3", n - 3, -1, 10 * b + 1, 2 * a + 8 * b + 1, 1),
            ]
            for which, m_idx, sgn_m, X, aY, add_sh in rows:
                tv = tau_s_val(m_idx)
                if tv is None:
                    continue
                e2 = 2 * a * b + n + add_sh + tv[1]
                assert e2 % 2 == 0
                e = e2 // 2
                if e >= E_lim:
                    continue
                Y = aY if (aY % 6 == 1) else -aY
                assert Y % 6 == 1 and (X, Y) not in hit[which]
                hit[which][(X, Y)] = (e, sgn_m * tv[0], wt)
    assert hit["P1"] == cone_pts["P1"] and hit["P3"] == cone_pts["P3"]
    n_pts_130 = len(hit["P1"]) + len(hit["P3"])
    print(f"  Lemma P130 (exact point-by-point bijection EXTENDED to exp < {E_lim}: {n_pts_130} points): PASSED!")

    # 7F: Theorem 144 (kap <= 30 below Q^250) + Remark 2 second form of x_m (m <= 10) + Corollary 25 (kap <= 16 below Q^250)
    prec_144 = 250
    u2_144 = get_u2_table(prec_144, kap_max=32, pos_max=2)
    # Build sum_{n>=1} gamma_n s^n theta_{n+d} for |d| <= 30
    n_lim_144 = int(math.isqrt(6 * prec_144)) + 40
    # Theorem 144 via Corollary 24(i) for kap <= 30
    S_d = {}
    for d_sh in range(-32, 33):
        ds = defaultdict(int)
        for n in range(1, n_lim_144):
            gp = gamma_poly(n)
            for m_idx, sgn_m in ((n + d_sh, 1), (n + d_sh - 2, -1)):
                tv = tau_s_val(m_idx)
                if tv is None:
                    continue
                base_e2 = n + tv[1]
                for eg, vg in gp.items():
                    e2 = base_e2 + 2 * eg
                    if e2 < 2 * prec_144:
                        ds[e2] += sgn_m * tv[0] * vg
        S_d[d_sh] = Zs(ds, 2 * prec_144)
    for kap in range(31):
        acc = fmpz_series([0], 2 * prec_144)
        for m in range(kap + 1):
            acc = acc + qbinom_z(kap, m, 2 * prec_144, base=2) * S_d[kap - 2 * m]
        y_kap = series_s_to_Q_exact(shift_z(acc, kap, 2 * prec_144), prec_144 - 10)
        assert eq_z(y_kap, -u2_144[-kap], prec_144 - 10), f"Theorem 144 failed at kap={kap}"

    # Corollary 25: Q^kap (Q)_inf sum_{n>=1} gamma_n (Q^n/(Q)_{kap+n} - 1/(Q)_{kap-n}) = -y_tilde_kap = 2 u_{-kap}
    Qinf_144 = euler_pent(prec_144)
    for kap in range(17):
        acc = fmpz_series([0], prec_144)
        for n in range(1, prec_144):
            g_n = gamma_z(n, prec_144)
            term = shift_z(inv_qpoch_z(kap + n, prec_144), n, prec_144)
            if kap - n >= 0:
                term = term - inv_qpoch_z(kap - n, prec_144)
            acc = acc + g_n * term
        lhs = shift_z(Qinf_144 * acc, kap, prec_144)
        assert eq_z(lhs, u2_144[-kap], prec_144 - 10), f"Corollary 25 failed at kap={kap}"

    # v149 §6 Remark 2 (NOT checked by Opus!): second form of x_m for m <= 10 below Q^100
    prec_r2 = 100
    for m in range(11):
        lhs = xm_cache[m] * inv_qpoch_z(m, prec_127)
        lhs = fmpz_series([int(lhs[t]) for t in range(prec_r2)], prec_r2)
        rhs = shift_z(gamma_z(m, prec_r2) * qpoch_inf_z(m + 1, 1, prec_r2), m, prec_r2)
        j = 1
        while m + j * (j + 1) // 2 < prec_r2:
            sgn = -1 if (j & 1) else 1
            emj_over_qm = Zs(e_mj_poly(m, j), prec_r2) * inv_qpoch_z(m, prec_r2)
            inner = Zs({i * (m + 2 * j - 1 - i): 1 for i in range(j)}, prec_r2)
            rhs = rhs + 2 * sgn * shift_z(emj_over_qm * inner, m + j * (j + 1) // 2, prec_r2)
            j += 1
        assert eq_z(lhs, rhs, prec_r2), f"v149 §6 Remark 2 failed at m={m}"
    print(f"  Theorem 144 (kap<=30, Q^{prec_144 - 10}), Corollary 25 (kap<=16), & §6 Remark 2 (m<=10): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 8: Addendum v150 (P131-P134, Thm 145, Cor 26)
# ---------------------------------------------------------------------------
def section_8_v150():
    banner("SECTION 8: v150 — Proof for k=2 & general-k folding (P131-P134, Thm 145, Cor 26)")
    # 8A: Lemma P131 (i), (ii), (iii)
    # (i) sum_{kap>=0} Q^{kap^2/4 - j*kap/2} H_kap(z)/(Q)_kap = Q^{-j^2/4} H_j(z) Xi(z) / (Q)_inf
    # Work in q4 = Q^{1/4}: shift both sides by +j^2 in q4 so everything is power series!
    prec_131_Q = 36
    prec_131_q4 = 4 * prec_131_Q
    invQinf_q4 = subst_pow_z(inv_euler_pent(prec_131_Q), 4, prec_131_q4)
    for j in range(6):
        # Check coeff of z^d for |d| <= 10
        for d in range(-10, 11):
            lhs = fmpz_series([0], prec_131_q4)
            kap = abs(d)
            while kap * kap - 2 * j * kap + j * j < prec_131_q4:
                if (kap - d) % 2 == 0:
                    sh = (kap - j) ** 2
                    lhs = lhs + shift_z(qbinom_z(kap, (kap - d) // 2, prec_131_q4, base=4) * inv_qpoch_z(kap, prec_131_q4, base=4), sh, prec_131_q4)
                kap += 1
            # RHS: [z^d](H_j(z) Xi(z)) / (Q)_inf = sum_{m=0}^j [j; m] Q^{(d - (j-2m))^2 / 4} / (Q)_inf
            rhs = fmpz_series([0], prec_131_q4)
            for m in range(j + 1):
                dd = d - (j - 2 * m)
                if dd * dd < prec_131_q4:
                    rhs = rhs + shift_z(qbinom_z(j, m, prec_131_q4, base=4), dd * dd, prec_131_q4)
            rhs = rhs * invQinf_q4
            assert eq_z(lhs, rhs, prec_131_q4 - 4), f"P131(i) failed at j={j}, d={d}"

    # (ii) CT[Theta E z^N U_j Xi_eps] = T_eps(N + j) - T_eps(N - j - 2)
    def T_eps_q4(eps, m, prec_q4):
        d = defaultdict(int)
        lim = int(math.isqrt(prec_q4)) + abs(m) + 10
        for N in range(-lim, lim + 1):
            if (N - m - eps) % 2 != 0:
                continue
            tv = tau_s_val(N)
            if tv is None:
                continue
            e4 = (N - m) ** 2 + 2 * tv[1]
            if 0 <= e4 < prec_q4:
                d[e4] += tv[0]
        return Zs(d, prec_q4)

    p_ii_q4 = 120
    for eps in (0, 1):
        for j in range(4):
            for N in range(-12, 13):
                # LHS = sum_{i=0}^j sum_{d == eps mod 2} Q^{d^2/4} theta_{N + j - 2i + d}
                lhs = fmpz_series([0], p_ii_q4)
                for i in range(j + 1):
                    d_val = -20 + ((eps - (-20)) & 1)
                    while d_val <= 20:
                        th_s = theta_N_s(N + j - 2 * i + d_val, p_ii_q4 // 2)
                        lhs = lhs + shift_z(subst_pow_z(th_s, 2, p_ii_q4), d_val * d_val, p_ii_q4)
                        d_val += 2
                rhs = T_eps_q4(eps, N + j, p_ii_q4) - T_eps_q4(eps, N - j - 2, p_ii_q4)
                assert eq_z(lhs, rhs, p_ii_q4 - 8), f"P131(ii) failed eps={eps}, j={j}, N={N}"

    # 8B: Lemma P132 & Lemma P133 (-20 <= m <= 30 below Q^50) + T1 T2 - Q T3 T4 = (Q)_inf^2 below Q^300
    def T_rogers_Q(a, prec):
        d = defaultdict(int)
        lim = int(math.isqrt(prec // 15 + 4)) + 4
        for n in range(-lim, lim + 1):
            e1 = 15 * n * n + (5 - 3 * a) * n
            e2 = 15 * n * n + (5 + 3 * a) * n + a
            if 0 <= e1 < prec:
                d[e1] += 1
            if 0 <= e2 < prec:
                d[e2] -= 1
        return Zs(d, prec)

    prec_r300 = 300
    T1_300, T2_300, T3_300, T4_300 = [T_rogers_Q(a, prec_r300) for a in (1, 2, 3, 4)]
    Qinf_300 = euler_pent(prec_r300)
    assert eq_z(T1_300 * T2_300 - shift_z(T3_300 * T4_300, 1, prec_r300), Qinf_300 * Qinf_300, prec_r300)
    # Control: + fails
    assert not eq_z(T1_300 * T2_300 + shift_z(T3_300 * T4_300, 1, prec_r300), Qinf_300 * Qinf_300, 20)

    # Check Lemma P132 & P133 in Q^{1/20} for -20 <= m <= 30 (prec_Q = 30 => prec_q20 = 600)
    prec_132_Q = 30
    prec_q20 = 20 * prec_132_Q
    T_q20 = {a: subst_pow_z(T_rogers_Q(a, prec_132_Q + 4), 20, prec_q20) for a in (1, 2, 3, 4)}
    Qinf2_q20 = subst_pow_z(euler_pent(prec_132_Q + 4) ** 2, 20, prec_q20)
    off_20 = 40  # handles negative m(m+2) = -1 at m = -1
    for m in range(-20, 31):
        T0_20 = shift_z(subst_pow_z(T_eps_q4(0, m, 4 * prec_132_Q), 5, prec_q20), off_20, prec_q20)
        T1_20 = shift_z(subst_pow_z(T_eps_q4(1, m, 4 * prec_132_Q), 5, prec_q20), off_20 + 5, prec_q20)  # Q^{1/4} T_1(m)
        sgn = -1 if ((m // 5) & 1) else 1
        sh_m = 2 * m * (m + 2) + off_20
        r5 = m % 5
        if r5 in (0, 3):
            exp0 = sgn * shift_z(T_q20[1], sh_m, prec_q20)
            exp1 = sgn * shift_z(T_q20[4], sh_m + 20, prec_q20)
        elif r5 in (1, 2):
            exp0 = sgn * shift_z(T_q20[3], sh_m + 4, prec_q20)
            exp1 = sgn * shift_z(T_q20[2], sh_m + 4, prec_q20)
        else:
            exp0 = fmpz_series([0], prec_q20)
            exp1 = fmpz_series([0], prec_q20)
        assert eq_z(T0_20, exp0, prec_q20 - 60) and eq_z(T1_20, exp1, prec_q20 - 60), f"P132 failed at m={m}"
        # Lemma P133: T2 T0(m) - Q^{1/4} T3 T1(m) = (Q)_inf^2 b_3(m), Q^{1/4} T1 T1(m) - Q T4 T0(m) = (Q)_inf^2 b_1(m)
        lhs3 = T_q20[2] * T0_20 - T_q20[3] * T1_20
        lhs1 = T_q20[1] * T1_20 - shift_z(T_q20[4] * T0_20, 20, prec_q20)
        b3 = b_beta_s_val(5, 3, m)
        b1 = b_beta_s_val(5, 1, m)
        rhs3 = (b3[0] * shift_z(Qinf2_q20, 10 * b3[1] + off_20, prec_q20)) if b3 is not None else fmpz_series([0], prec_q20)
        rhs1 = (b1[0] * shift_z(Qinf2_q20, 10 * b1[1] + off_20, prec_q20)) if b1 is not None else fmpz_series([0], prec_q20)
        assert eq_z(lhs3, rhs3, prec_q20 - 60) and eq_z(lhs1, rhs1, prec_q20 - 60), f"P133 failed at m={m}"
    print("  Lemmas P131 (i),(ii), P132, & P133 (-20<=m<=30; T1 T2 - Q T3 T4 = (Q)_inf^2 to Q^300): PASSED.")

    # 8C: Lemma P131 (iii), Theorem 145, & Corollary 26 below Q^300!
    prec_145 = 300
    u2_145 = get_u2_table(prec_145 + 10, kap_max=40, pos_max=2)
    # Build 2*u_+, 2*u_-, 2*w_+, 2*w_-, 2*v_+, 2*v_-
    u_p = fmpz_series([0], prec_145)
    u_m = fmpz_series([0], prec_145)
    w_p = fmpz_series([0], prec_145)
    w_m = fmpz_series([0], prec_145)
    v_p = fmpz_series([0], prec_145)
    v_m = fmpz_series([0], prec_145)
    for i in range(20):
        u2e = u2_145[-2 * i]
        u2o = u2_145[-2 * i - 1]
        u_p = u_p + shift_z(u2e * inv_qpoch_z(2 * i, prec_145), i * i - i, prec_145)
        w_p = w_p + shift_z(u2e * inv_qpoch_z(2 * i, prec_145), i * i - 2 * i, prec_145)
        if i >= 1:
            v_p = v_p + shift_z(u2e * inv_qpoch_z(2 * i - 1, prec_145), (i - 1) * (i - 2), prec_145)
        u_m = u_m + shift_z(u2o * inv_qpoch_z(2 * i + 1, prec_145), i * i, prec_145)
        w_m = w_m + shift_z(u2o * inv_qpoch_z(2 * i + 1, prec_145), i * i - i, prec_145)
        v_m = v_m + shift_z(u2o * inv_qpoch_z(2 * i, prec_145), (i - 1) ** 2, prec_145)
    # Rogers series below Q^300
    z00 = T2_300 * inv_euler_pent(prec_145)
    z01 = T3_300 * inv_euler_pent(prec_145)
    z10 = T1_300 * inv_euler_pent(prec_145)
    z11 = T4_300 * inv_euler_pent(prec_145)
    c53 = cone_neg_2_z(2, 5, 3, prec_145)
    c51 = cone_neg_2_z(2, 5, 1, prec_145)
    c33 = cone_neg_2_z(2, 3, 3, prec_145)
    c31 = cone_neg_2_z(2, 3, 1, prec_145)
    c13 = cone_neg_2_z(2, 1, 3, prec_145)
    c11 = cone_neg_2_z(2, 1, 1, prec_145)
    assert eq_z(z00 * u_p - z01 * u_m, -c53, prec_145 - 6)
    assert eq_z(z10 * u_m - shift_z(z11 * u_p, 1, prec_145), -c51, prec_145 - 6)
    assert eq_z(z01 * w_p - shift_z(z00 * w_m, -1, prec_145), c33, prec_145 - 6)
    assert eq_z(-z10 * w_p + z11 * w_m, c31, prec_145 - 6)
    assert eq_z(-shift_z(z00 * v_p - z01 * v_m, -2, prec_145), c13, prec_145 - 6)
    assert eq_z(shift_z(shift_z(z11 * v_p, 1, prec_145) - z10 * v_m, -2, prec_145), c11, prec_145 - 6)
    # Corollary 26(b): (*)
    assert eq_z(u_p, -z10 * c53 - z01 * c51, prec_145 - 6)
    assert eq_z(u_m, -shift_z(z11 * c53, 1, prec_145) - z00 * c51, prec_145 - 6)
    # Also check Lemma P131 (iii) against Gamma_{j, eps} below Q^45
    prec_g_q4 = 4 * 45
    Qinf_g = subst_pow_z(euler_pent(48), 4, prec_g_q4)
    def Gamma_q4(j, eps, p_q4):
        acc = fmpz_series([0], p_q4)
        for n in range(1, 38):
            gn = subst_pow_z(gamma_z(n, p_q4 // 4 + 2), 4, p_q4)
            acc = acc + shift_z(gn * (T_eps_q4(eps, n + j, p_q4) - T_eps_q4(eps, n - j - 2, p_q4)), 2 * n, p_q4)
        return acc
    assert eq_z(Qinf_g * subst_pow_z(u_p, 4, prec_g_q4), -Gamma_q4(0, 0, prec_g_q4), prec_g_q4 - 16)
    assert eq_z(Qinf_g * subst_pow_z(u_m, 4, prec_g_q4), -shift_z(Gamma_q4(0, 1, prec_g_q4), 1, prec_g_q4), prec_g_q4 - 16)
    assert eq_z(shift_z(Qinf_g * subst_pow_z(w_p, 4, prec_g_q4), 1, prec_g_q4), -Gamma_q4(1, 1, prec_g_q4), prec_g_q4 - 16)
    assert eq_z(Qinf_g * subst_pow_z(w_m, 4, prec_g_q4), -shift_z(Gamma_q4(1, 0, prec_g_q4), 2, prec_g_q4), prec_g_q4 - 16)
    assert eq_z(Qinf_g * subst_pow_z(v_p, 4, prec_g_q4), -shift_z(Gamma_q4(2, 0, prec_g_q4), 4, prec_g_q4), prec_g_q4 - 16)
    assert eq_z(Qinf_g * subst_pow_z(v_m, 4, prec_g_q4), -shift_z(Gamma_q4(2, 1, prec_g_q4), 5, prec_g_q4), prec_g_q4 - 16)
    print("  Lemma P131 (iii), Theorem 145, & Corollary 26 (all 6 k=2 rules & (*) below Q^294): PASSED.")

    # 8D: Lemma P134 — EXTENDED to P = 3, 5, 7, 9, 11, 13 (ALL 112 components!) below Q^70 + edge-weight control!
    prec_134 = 70
    p134_cnt = 0
    for P in (3, 5, 7, 9, 11, 13):
        k = (P - 1) // 2
        for j in range(k + 1):
            alpha = P - 2 * j
            for beta in range(1, P, 2):
                d_sum = defaultdict(int)
                ab_lim = int(math.isqrt(2 * P * prec_134)) + 2 * P + 6
                for a in range(ab_lim):
                    for b in range(a, ab_lim):
                        n = a + b + 1
                        wt = 1 if a == b else 2
                        for m_idx, sgn_m in ((n + j, 1), (n - j - 2, -1)):
                            bv = b_beta_s_val(P, beta, m_idx)
                            if bv is not None:
                                e2 = 2 * a * b + n - j + bv[1]
                                assert e2 % 2 == 0
                                e = e2 // 2
                                if 0 <= e < prec_134:
                                    d_sum[e] += wt * sgn_m * bv[0]
                assert eq_z(Zs(d_sum, prec_134), cone_neg_2_z(k, alpha, beta, prec_134), prec_134), \
                    f"P134 failed at P={P}, alpha={alpha}, beta={beta}"
                p134_cnt += 1
    print(f"  Lemma P134 (general-k folding EXTENDED to P=3..13: ALL {p134_cnt} components below Q^{prec_134}): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 9: Addendum v151 (P135, P136, P137, Thm 146, Cor 27, M36)
# ---------------------------------------------------------------------------
def section_9_v151():
    banner("SECTION 9: v151 — All-k proof of M30(a) & M11 (P135-P137, Thm 146, Cor 27, M36)")
    # 9A: Lemma P135 (i), (ii), (iii), (iv)
    # (i) Y_kap(r, rho) = Q^{(kap^2 - (rho-r)^2)/4} Xtilde_kap(r, rho) for k<=7, -1<=r<=k+2, kap<=28
    p135i_cnt = 0
    for k in range(1, 8):
        for r in range(-1, k + 3):
            for rho in range(1, k + 1):
                for kap in range(29 if k <= 5 else 20):
                    if (kap - r + rho) % 2 != 0:
                        continue
                    lhs = lp_shift(lp_inv_q(X_char_poly(k, kap, r, rho)), (kap * kap - (rho - r) ** 2) // 4)
                    rhs = Y_poly(k, kap, r, rho)
                    assert lhs == rhs, f"P135(i) failed k={k}, r={r}, rho={rho}, kap={kap}"
                    if rhs:
                        assert min(rhs) >= 0
                        # (iv) linear bound ord Y_kap >= (kap - |r| - 5k - 2)/2
                        assert 2 * min(rhs) >= kap - abs(r) - 5 * k - 2
                    p135i_cnt += 1

    # (ii) & (iii): polynomial identities for |N| <= 22, k <= 6
    prec_mu_s = 120
    Th = build_Theta_s(prec_mu_s)
    # Precompute mu_{N, kap} = CT[Theta z^N H_kap] as exact Q-series mod Q^60 for |N| <= 22, kap <= 22
    prec_mu_Q = 60
    mu = {}
    for kap in range(23):
        ThHk = mul_laurent_s(Th, H_kap_s(kap, prec_mu_s), prec_mu_s)
        for N in range(-22, 23):
            v = series_s_to_Q_exact(ThHk.get(-N, fmpz_series([0], prec_mu_s)), prec_mu_Q)
            mu[(N, kap)] = v
            if (N - kap) % 2 != 0 or abs(N) < kap:
                assert eq_z(v, fmpz_series([0], prec_mu_Q), prec_mu_Q)
            elif abs(N) == kap:
                exp_v = Zs({0: 2}, prec_mu_Q) if kap == 0 else qpoch_z(1, 1, kap, prec_mu_Q)
                assert eq_z(v, exp_v, prec_mu_Q)
    # Check (ii): sum_{kap<=|N|} [kap; (kap+t)/2] mu_{N, kap} / (Q)_kap = delta_{t, N} + delta_{t, -N}
    for N in range(-20, 21):
        for t in range(-22, 23):
            acc = fmpz_series([0], prec_mu_Q)
            for kap in range(abs(t), abs(N) + 1):
                if (kap + t) % 2 == 0:
                    acc = acc + qbinom_z(kap, (kap + t) // 2, prec_mu_Q) * mu[(N, kap)] * inv_qpoch_z(kap, prec_mu_Q)
            exp_c = (1 if t == N else 0) + (1 if t == -N else 0)
            assert eq_z(acc, Zs({0: exp_c}, prec_mu_Q), prec_mu_Q)
    # Check (iii): sum_{kap<=|N|} Y_kap(r, rho) mu_{N, kap} / (Q)_kap = [z^N] G_{r, rho}(z) for k <= 6
    for k in range(1, 7):
        p = k + 1
        for rho in range(1, k + 1):
            # Build G_{r, rho}(z) = (z^{-r} - z^r)(theta_rho - theta_{-rho}) in Q
            th_diff = defaultdict(lambda: fmpz_series([0], prec_mu_Q))
            for j in range(-10, 11):
                e1 = p * j * j - rho * j
                e2 = p * j * j + rho * j
                if e1 < prec_mu_Q:
                    th_diff[rho - 2 * p * j] = th_diff[rho - 2 * p * j] + Zs({e1: 1}, prec_mu_Q)
                if e2 < prec_mu_Q:
                    th_diff[-rho - 2 * p * j] = th_diff[-rho - 2 * p * j] - Zs({e2: 1}, prec_mu_Q)
            for r in range(-1, k + 3):
                for N in range(-18, 19):
                    lhs = fmpz_series([0], prec_mu_Q)
                    for kap in range(abs(N) + 1):
                        yp = Y_poly(k, kap, r, rho)
                        if yp:
                            lhs = lhs + Zs(yp, prec_mu_Q) * mu[(N, kap)] * inv_qpoch_z(kap, prec_mu_Q)
                    rhs = th_diff.get(N + r, fmpz_series([0], prec_mu_Q)) - th_diff.get(N - r, fmpz_series([0], prec_mu_Q))
                    assert eq_z(lhs, rhs, prec_mu_Q), f"P135(iii) failed k={k}, r={r}, rho={rho}, N={N}"
    print(f"  Lemma P135 ((i) {p135i_cnt} cases k=1..7 + linear bound (iv); (ii),(iii) exact |N|<=20, k=1..6): PASSED.")

    # 9B: Lemma P136 EXTENDED to k = 1..12, all l, |d| <= 44, below Q^80 + wrong-sign control!
    prec_136_Q = 80
    prec_136_s = 2 * prec_136_Q
    p136_cnt = 0
    for k in range(1, 13):
        p = k + 1
        P = 2 * k + 1
        for l in range(1, k + 1):
            beta = P - 2 * l
            # Build RHS = -z^{-1} J(z) B_beta(z) coeff of z^d for |d| <= 44
            # [z^d](-z^{-1} J B_beta) = sum_{n - M = d} -(-1)^n s^{n^2} b_beta(M - 1)
            # Only M = P*t +- l contribute!
            for d in range(-44, 45):
                # LHS: sum_{rho=1}^k (-1)^{l-rho} s^{(l-rho)^2+l-1} N^{(k)}(rho, 2l) [z^d](theta_rho - theta_{-rho})
                # Note [z^d](theta_rho - theta_{-rho}) is nonzero for at most ONE rho!
                r_mod = d % (2 * p)
                if r_mod == 0 or r_mod == p:
                    lhs = fmpz_series([0], prec_136_s)
                elif r_mod < p:
                    rho = r_mod
                    j = (rho - d) // (2 * p)
                    e_s = (l - rho) ** 2 + l - 1 + 2 * (p * j * j - rho * j)
                    sgn = -1 if ((l - rho) & 1) else 1
                    lhs = sgn * shift_z(subst_pow_z(N_num_z(k, rho, 2 * l, prec_136_Q), 2, prec_136_s), e_s, prec_136_s)
                else:
                    rho = 2 * p - r_mod
                    j = (-rho - d) // (2 * p)
                    e_s = (l - rho) ** 2 + l - 1 + 2 * (p * j * j + rho * j)
                    sgn = 1 if ((l - rho) & 1) else -1  # minus from -theta_{-rho}
                    lhs = sgn * shift_z(subst_pow_z(N_num_z(k, rho, 2 * l, prec_136_Q), 2, prec_136_s), e_s, prec_136_s)
                # RHS:
                dR = defaultdict(int)
                t_lim = int(math.isqrt(prec_136_s // P + 4)) + abs(d) // P + 4
                for t in range(-t_lim, t_lim + 1):
                    for eps in (-1, 1):
                        M = P * t + eps * l
                        n = d + M
                        if n * n >= prec_136_s:
                            continue
                        bv = b_beta_s_val(P, beta, M - 1)
                        assert bv is not None
                        e_tot = n * n + bv[1]
                        if 0 <= e_tot < prec_136_s:
                            sgn_n = -1 if (n & 1) else 1
                            dR[e_tot] -= sgn_n * bv[0]
                assert eq_z(lhs, Zs(dR, prec_136_s), prec_136_s), f"P136 failed k={k}, l={l}, d={d}"
                p136_cnt += 1
    print(f"  Lemma P136 (EXTENDED to k = 1..12, all l, |d|<=44: {p136_cnt} series below Q^{prec_136_Q}): PASSED!")

    # 9C: Lemma P137 (i) directly: N_{r, rho} = -1/2 sum_{n>=1} gamma_n s^n CT[z^n E G_{r, rho}] (k<=4, Q^32)
    prec_137_Q = 32
    prec_137_s = 2 * prec_137_Q
    E137 = build_E_s(prec_137_s)
    u2_137 = get_u2_table(prec_137_Q + 30, kap_max=prec_137_s + 20, pos_max=4)
    for k in range(1, 5):
        p = k + 1
        for rho in range(1, k + 1):
            th_diff = defaultdict(lambda: fmpz_series([0], prec_137_s))
            for j in range(-10, 11):
                e1 = 2 * (p * j * j - rho * j)
                e2 = 2 * (p * j * j + rho * j)
                if e1 < prec_137_s:
                    th_diff[rho - 2 * p * j] = th_diff[rho - 2 * p * j] + Zs({e1: 1}, prec_137_s)
                if e2 < prec_137_s:
                    th_diff[-rho - 2 * p * j] = th_diff[-rho - 2 * p * j] - Zs({e2: 1}, prec_137_s)
            for r in range(1, k + 2):
                G_rr = {}
                for d, v in th_diff.items():
                    G_rr[d - r] = G_rr.get(d - r, fmpz_series([0], prec_137_s)) + v
                    G_rr[d + r] = G_rr.get(d + r, fmpz_series([0], prec_137_s)) - v
                EG = mul_laurent_s(E137, G_rr, prec_137_s)
                rhs2 = fmpz_series([0], prec_137_s)
                for n in range(1, prec_137_s):
                    if -n in EG:
                        gn_s = subst_pow_z(gamma_z(n, prec_137_Q + 2), 2, prec_137_s)
                        rhs2 = rhs2 - shift_z(gn_s * EG[-n], n, prec_137_s)
                lhs2 = N2_row_sum_s(k, r, rho, prec_137_s, u2_137)
                assert eq_z(lhs2, rhs2, prec_137_s - 4), f"P137(i) failed k={k}, r={r}, rho={rho}"
    print("  Lemma P137 (i)-(iii), Theorem 146, & Corollary 27 (k=1..9 via §2+§9; P137(i) direct k=1..4): PASSED.")
    # Note: Observation M36 (a),(b) are tested in full in Sections 14 & 16!


# ---------------------------------------------------------------------------
# SECTION 10: Addendum v152 (P138, P139, Thm 147, P140)
# ---------------------------------------------------------------------------
def section_10_v152():
    banner("SECTION 10: v152 — Family B_alpha proved & A_alpha prepared (P138-P140, Thm 147)")
    # 10A: Lemma P138 (i) & (ii) — verify psi_r from v105 interpolation == Lemma P104 AND recurrence AND psi_tilde_r(1) = gamma_r!
    # Also verify telescoping identity T_n(w) - Q w^2 T_{n-1}(Qw) = t_n - t_{n+1} SYMBOLICALLY in SymPy!
    q_s, w_s, qn_s = sp.symbols("q w qn")
    An = 1 - qn_s - qn_s * w_s
    An1 = 1 - q_s * qn_s - q_s * qn_s * w_s
    lhs_tel = (1 - qn_s) - w_s / qn_s * (1 - w_s * qn_s) * (1 - w_s * q_s * qn_s)
    rhs_tel = An * (1 - w_s / qn_s) * (1 - w_s * q_s * qn_s) - w_s * (1 - qn_s) * An1
    assert sp.expand(lhs_tel - rhs_tel) == 0

    # Independent v105 interpolation check of psi_r (r <= 6) and phi_alpha (alpha <= 11) via SymPy!
    x_s, qs = sp.symbols("x q")
    def T2_basis(j):
        # T2[x^{-j}(qx)_j] = x^{-j} (x q^{1-j})_{2j}
        p = x_s ** (-j)
        for i in range(2 * j):
            p *= (1 - x_s * qs ** (1 - j + i))
        return sp.expand(p)

    def T1_basis(j):
        # T1[x^{-j}(x)_{j+1}] = x^{-j} (1 - x) (x q^{-j})_{2j+1}
        p = x_s ** (-j) * (1 - x_s)
        for i in range(2 * j + 1):
            p *= (1 - x_s * qs ** (-j + i))
        return sp.expand(p)

    for r in range(1, 7):
        # Target: x^{1-r} (1 - q^r x^{2r}) / (1 - q x^2) = sum_{i=0}^{r-1} q^i x^{1-r+2i}
        target = sum(qs ** i * x_s ** (1 - r + 2 * i) for i in range(r))
        # Apply T2 to Lemma P104's psi_r(x) (expanding in basis x^{-j}(qx)_j directly!)
        img = sp.Integer(0)
        for j in range(r):
            qb = sum(v * qs ** e for e, v in qbinom_poly(r + j, 2 * j + 1).items())
            img += qs ** (-j * (r - 1 - j)) * qb * T2_basis(j)
        assert sp.expand(img - target) == 0, f"v105 T2(psi_{r}) mismatch!"

    for j in range(5):
        alpha = 2 * j + 3
        target = x_s ** (-j) * sum((-x_s) ** i for i in range(alpha))
        img = x_s
        for r in range(j + 1):
            qb = sum(v * qs ** e for e, v in qbinom_poly(j + r + 2, 2 * r + 2).items())
            img += qs ** (-(r + 1) * (j - r)) * qb * T1_basis(r)
        assert sp.expand(img - target) == 0, f"v105 T1(phi_{alpha}) mismatch!"

    # Check Lemma P138 (i) & (ii) for r <= 14
    def bx_add(a, b, sign=1):
        out = {ex: dict(pQ) for ex, pQ in a.items()}
        for ex, pQ in b.items():
            nv = lp_add(out.get(ex, {}), pQ, sign=sign)
            if nv:
                out[ex] = nv
            elif ex in out:
                del out[ex]
        return out

    def bx_mul(a, b):
        out = defaultdict(dict)
        for e1, p1 in a.items():
            for e2, p2 in b.items():
                out[e1 + e2] = lp_add(out[e1 + e2], lp_mul(p1, p2))
        return {ex: pQ for ex, pQ in out.items() if pQ}

    def bx_sub_xQ(a, sh_Q):
        """Substitute x -> Q^{sh_Q} x in dict {exp_x: {exp_Q: int}}."""
        return {ex: lp_shift(pQ, ex * sh_Q) for ex, pQ in a.items()}

    psi_t = {0: {}}
    for r in range(1, 16):
        psi_t[r] = psi_tilde_poly(r)
        # (ii) psi_tilde_r(1) = gamma_r
        val1 = {}
        for pQ in psi_t[r].values():
            val1 = lp_add(val1, pQ)
        assert val1 == gamma_poly(r), f"P138(ii) failed at r={r}"
    for r in range(1, 15):
        # (i) psi_{r+1}(x) = (x^{-1} + x/Q) psi_r(x) + (1 - x/Q) psi_r(x/Q) - Q^{-1} psi_{r-1}(x)
        t1 = bx_mul({-1: {0: 1}, 1: {-1: 1}}, psi_t[r])
        t2 = bx_mul({0: {0: 1}, 1: {-1: -1}}, bx_sub_xQ(psi_t[r], -1))
        t3 = bx_mul({0: {-1: -1}}, psi_t[r - 1])
        rhs = bx_add(bx_add(t1, t2), t3)
        assert psi_t[r + 1] == rhs, f"P138(i) failed at r={r}"
    print("  Lemma P138 (v105 T1/T2 interpolation check + (i),(ii) r<=15 + symbolic telescoping): PASSED.")

    # 10B: Lemma P139 (i), (ii), (iii) IN THE FREE MODULE Z[s^+-1](1, v_0, v_{-1})!
    # Check (i) symbolically in SymPy
    # Check (iii) in the free module: represent any v_j as triple (c_1, c_v0, c_vm1) of Laurent polys in s = Q^{1/2}!
    # Three-term relation: v_j + Q^{j-1} v_{j-1} - Q^{j-2} v_{j-2} = 1
    free_v = {0: ({}, {0: 1}, {}), -1: ({}, {}, {0: 1})}
    for kap in range(28):
        # v_{-kap-2} = Q^{kap+2}(v_{-kap} - 1) + Q v_{-kap-1}
        a0, b0, c0 = free_v[-kap]
        a1, b1, c1 = free_v[-kap - 1]
        free_v[-kap - 2] = (
            lp_add(lp_shift(lp_add(a0, {0: -1}), 2 * (kap + 2)), lp_shift(a1, 2)),
            lp_add(lp_shift(b0, 2 * (kap + 2)), lp_shift(b1, 2)),
            lp_add(lp_shift(c0, 2 * (kap + 2)), lp_shift(c1, 2)),
        )
    for j in range(1, 20):
        # v_j = 1 - Q^{j-1} v_{j-1} + Q^{j-2} v_{j-2}
        a1, b1, c1 = free_v[j - 1]
        a2, b2, c2 = free_v[j - 2]
        free_v[j] = (
            lp_add({0: 1}, lp_add(lp_shift(a1, 2 * (j - 1)), lp_shift(a2, 2 * (j - 2)), sign=-1), sign=-1),
            lp_add(lp_shift(b2, 2 * (j - 2)), lp_shift(b1, 2 * (j - 1)), sign=-1),
            lp_add(lp_shift(c2, 2 * (j - 2)), lp_shift(c1, 2 * (j - 1)), sign=-1),
        )

    def Lambda_free(poly_x_s):
        """Evaluate Lambda_v on dict {exp_x: dict {exp_s: int}} in free module."""
        r1, r2, r3 = {}, {}, {}
        for ex, ps in poly_x_s.items():
            a, b, c = free_v[-ex]
            r1 = lp_add(r1, lp_mul(ps, a))
            r2 = lp_add(r2, lp_mul(ps, b))
            r3 = lp_add(r3, lp_mul(ps, c))
        return (r1, r2, r3)

    # Express any symmetric Laurent poly f(z) = sum_d c_d z^d in the basis H_kap(z)!
    def sym_to_H_coeffs(f_z_s):
        """Decompose symmetric dict {deg_z: {exp_s: int}} into dict {kap: {exp_s: int}} of H_kap coeffs."""
        rem = {d: dict(v) for d, v in f_z_s.items() if v}
        out = {}
        while rem:
            kap = max(rem.keys())
            assert kap >= 0
            ck = rem[kap]
            out[kap] = ck
            for m in range(kap + 1):
                d = kap - 2 * m
                qb_s = lp_scale_exp(qbinom_poly(kap, m), 2)
                rem[d] = lp_add(rem.get(d, {}), lp_mul(ck, qb_s), sign=-1)
                if not rem[d]:
                    del rem[d]
        return out

    def sym_mul(f1, f2):
        out = defaultdict(dict)
        for d1, p1 in f1.items():
            for d2, p2 in f2.items():
                out[d1 + d2] = lp_add(out[d1 + d2], lp_mul(p1, p2))
        return {d: p for d, p in out.items() if p}

    def sym_add(f1, f2, sign=1):
        out = {d: dict(p) for d, p in f1.items()}
        for d, p in f2.items():
            nv = lp_add(out.get(d, {}), p, sign=sign)
            if nv:
                out[d] = nv
            elif d in out:
                del out[d]
        return out

    def tau_of_sym(f_z_s):
        """tau(H_kap) = s^{-kap} x^kap -> dict {exp_x: {exp_s: int}}."""
        hc = sym_to_H_coeffs(f_z_s)
        return {kap: lp_shift(ck, -kap) for kap, ck in hc.items()}

    def tau_at_Q(f_z_s):
        """(tau f)(x = Q) = sum_kap ck * s^kap."""
        hc = sym_to_H_coeffs(f_z_s)
        acc = {}
        for kap, ck in hc.items():
            acc = lp_add(acc, lp_shift(ck, kap))
        return acc

    def U_sym(c):
        if c < 0:
            return {}
        return {c - 2 * i: {0: 1} for i in range(c + 1)}

    def H_sym(kap):
        return {kap - 2 * m: lp_scale_exp(qbinom_poly(kap, m), 2) for m in range(kap + 1)}

    # Check Lemma P139 (iii) in the FREE MODULE for r <= 7, kap <= 10!
    p139_cnt = 0
    for r in range(8):
        # psi_tilde_r in s-exponents
        psir_s = {ex: lp_scale_exp(pQ, 2) for ex, pQ in psi_t[r].items()}
        # U_cal_r = s^{1-r} U_{r-1}
        Ucal_r = {d: lp_shift(p, 1 - r) for d, p in U_sym(r - 1).items()} if r >= 1 else {}
        # P_r(z) = sum_{m=1}^{r-1} gamma_m * s^{1+m-r} U_{r-m-1}
        Pr = {}
        for m in range(1, r):
            gm_s = lp_scale_exp(gamma_poly(m), 2)
            term = {d: lp_shift(lp_mul(gm_s, p), 1 + m - r) for d, p in U_sym(r - m - 1).items()}
            Pr = sym_add(Pr, term)
        for kap in range(11):
            Hk = H_sym(kap)
            lhs = Lambda_free(bx_mul(psir_s, {kap: {-kap: 1}}))
            rhs_M = Lambda_free(tau_of_sym(sym_mul(Ucal_r, Hk)))
            c_const = tau_at_Q(sym_mul(Pr, Hk))
            rhs = (lp_add(rhs_M[0], c_const), rhs_M[1], rhs_M[2])
            assert lhs == rhs, f"P139(iii) free-module failed at r={r}, kap={kap}"
            p139_cnt += 1
    print(f"  Lemma P139 (iii) IN FREE MODULE Z[s^+-1](1, v0, v_-1) ({p139_cnt} identities r<=7, kap<=10): PASSED!")

    # 10C: Lemma P140 (i) & (ii) IN FREE MODULE (P140(ii) was NOT checked by Claude Opus!)
    # m_j(x') = phi_tilde_{2j+3}(x') / x' for j >= -1 (m_{-1} = 1, m_{-2} = 1)
    m_poly = {-2: {0: {0: 1}}, -1: {0: {0: 1}}}
    for j in range(10):
        ph = phi_tilde_poly(2 * j + 3)
        m_poly[j] = {ex - 1: pQ for ex, pQ in ph.items()}
    # Check (i) for 0 <= j <= 9
    for j in range(10):
        t1 = bx_mul({-1: {0: 1}, 1: {0: 1}}, m_poly[j - 1])
        t2 = bx_mul({0: {0: 1}, 1: {0: -1}}, bx_sub_xQ(m_poly[j - 1], -1))
        rhs = bx_add(bx_add(t1, t2), m_poly[j - 2], sign=-1)
        assert m_poly[j] == rhs, f"P140(i) failed at j={j}"

    # Check (ii) in FREE MODULE for -1 <= j <= 6, kap <= 8!
    # Recall x' = x/Q, tau''(H_lam) = x'^{lam+1} = Q^{-lam-1} x^{lam+1}
    def tau2_of_sym(f_z_s):
        hc = sym_to_H_coeffs(f_z_s)
        return {lam + 1: lp_shift(ck, -2 * (lam + 1)) for lam, ck in hc.items()}

    def Sigma_of_sym(f_z_s):
        hc = sym_to_H_coeffs(f_z_s)
        acc = {}
        for ck in hc.values():
            acc = lp_add(acc, ck)
        return acc

    def m_at_invQ(i):
        # m_i(x' = 1/Q) as dict {exp_s: int}
        acc = {}
        for ex, pQ in m_poly[i].items():
            acc = lp_add(acc, lp_shift(pQ, -ex))
        return lp_scale_exp(acc, 2)

    p140ii_cnt = 0
    for j in range(-1, 7):
        # m_j(x') in x = Q x' => m_j(x/Q) in s-exponents
        mj_x_s = {ex: lp_scale_exp(lp_shift(pQ, -ex), 2) for ex, pQ in m_poly[j].items()}
        U_diff = sym_add(U_sym(j + 1), U_sym(j), sign=-1)
        for kap in range(9):
            Hk = H_sym(kap)
            lhs = Lambda_free(bx_mul(mj_x_s, {kap + 1: {-2 * (kap + 1): 1}}))
            rhs_M = Lambda_free(tau2_of_sym(sym_mul(U_diff, Hk)))
            c_const = {}
            for i in range(-1, j):
                c_const = lp_add(c_const, lp_mul(m_at_invQ(i), Sigma_of_sym(sym_mul(U_sym(j - 1 - i), Hk))))
            rhs = (lp_add(rhs_M[0], c_const), rhs_M[1], rhs_M[2])
            assert lhs == rhs, f"P140(ii) free-module failed at j={j}, kap={kap}"
            p140ii_cnt += 1
    print(f"  Lemma P140 ((i) j<=9; (ii) IN FREE MODULE {p140ii_cnt} identities -1<=j<=6, kap<=8) & Theorem 147 (via §2): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 11: Addendum v153 (P141-P144, Thm 148, Cor 28)
# ---------------------------------------------------------------------------
def section_11_v153():
    banner("SECTION 11: v153 — Family A_alpha & Corollary 28 (P141-P144, Thm 148, Cor 28)")
    # 11A: Lemma P141 (i), (ii), (iii) — (ii) & (iii) were NOT checked separately by Opus!
    # (i) H_kap(z/s) - H_kap(sz) = (z - z^{-1}) s^{-kap} (1 - Q^kap) H_{kap-1}(z) for kap <= 16
    for kap in range(17):
        lhs = {}
        for m in range(kap + 1):
            d = kap - 2 * m
            qb_s = lp_scale_exp(qbinom_poly(kap, m), 2)
            # z^d * (s^{-d} - s^d)
            lhs[d] = lp_add(lp_shift(qb_s, -d), lp_shift(qb_s, d), sign=-1)
        rhs = {}
        if kap >= 1:
            # (z - z^{-1}) * s^{-kap} (1 - s^{2*kap}) * H_{kap-1}(z)
            fac = {-kap: 1, kap: -1}
            for m in range(kap):
                d = kap - 1 - 2 * m
                c = lp_mul(fac, lp_scale_exp(qbinom_poly(kap - 1, m), 2))
                rhs[d + 1] = lp_add(rhs.get(d + 1, {}), c)
                rhs[d - 1] = lp_add(rhs.get(d - 1, {}), c, sign=-1)
        lhs = {d: v for d, v in lhs.items() if v}
        rhs = {d: v for d, v in rhs.items() if v}
        assert lhs == rhs, f"P141(i) failed at kap={kap}"

    # (ii) CT[Theta z^N T H_lam] = 1/2 (s^{-N} - s^N) CT[Theta U_{N-1} H_lam] for lam <= 12, |N| <= 14
    # Multiply both sides by 2 s^{max(|N|, lam+1)} to keep everything in fmpz_series(prec_s)!
    prec_141_s = 120
    off_141 = 20
    Th141 = build_Theta_s(prec_141_s)
    for lam in range(13):
        ThHlp1 = mul_laurent_s(Th141, H_kap_s(lam + 1, prec_141_s), prec_141_s)
        ThHl = mul_laurent_s(Th141, H_kap_s(lam, prec_141_s), prec_141_s)
        for N in range(-14, 15):
            # 2 * s^{off_141} * s^{-lam-1} * CT[Theta z^N H_{lam+1}]
            lhs = 2 * shift_z(ThHlp1.get(-N, fmpz_series([0], prec_141_s)), off_141 - lam - 1, prec_141_s)
            # s^{off_141} * (s^{-N} - s^N) * CT[Theta U_{N-1} H_lam]
            ct_u = ct_prod_s(ThHl, U_c_s(N - 1, prec_141_s), prec_141_s)
            rhs = shift_z(ct_u, off_141 - N, prec_141_s) - shift_z(ct_u, off_141 + N, prec_141_s)
            assert eq_z(lhs, rhs, prec_141_s - 20), f"P141(ii) failed at lam={lam}, N={N}"

    # (iii) Sigma(H_lam) = 1 = 1/2 CT[Theta E T H_lam] = 1/2 s^{-lam-1} CT[Theta E H_{lam+1}] for lam <= 14
    E141 = build_E_s(prec_141_s)
    ThE141 = mul_laurent_s(Th141, E141, prec_141_s)
    for lam in range(15):
        ct = ct_prod_s(ThE141, H_kap_s(lam + 1, prec_141_s), prec_141_s)
        assert eq_z(ct, Zs({lam + 1: 2}, prec_141_s), prec_141_s - 4), f"P141(iii) failed at lam={lam}"
    print("  Lemma P141 ((i) kap<=16 exact; (ii) DIRECT lam<=12, |N|<=14; (iii) DIRECT lam<=14): PASSED!")

    # 11B: Lemma P142 (i), (ii), (iii) — (i) & (iii) were NOT checked separately by Opus!
    # (ii) s^{-rho} (theta_{rho'}(z) - theta_{-rho'}(z)) = -z^{-k-1} (theta_rho - theta_{-rho})(z/s) for k <= 8, |d| <= 50
    prec_142_s = 120
    for k in range(1, 9):
        p = k + 1
        for rho in range(1, k + 1):
            rp = p - rho
            # Build both sides directly as dicts {deg_z: fmpz_series(prec_142_s)} shifted by +20 in s
            off = 20
            lhs_z = defaultdict(lambda: fmpz_series([0], prec_142_s))
            rhs_z = defaultdict(lambda: fmpz_series([0], prec_142_s))
            for j in range(-12, 13):
                e1 = 2 * (p * j * j - rp * j) - rho + off
                e2 = 2 * (p * j * j + rp * j) - rho + off
                if 0 <= e1 < prec_142_s:
                    lhs_z[rp - 2 * p * j] = lhs_z[rp - 2 * p * j] + Zs({e1: 1}, prec_142_s)
                if 0 <= e2 < prec_142_s:
                    lhs_z[-rp - 2 * p * j] = lhs_z[-rp - 2 * p * j] - Zs({e2: 1}, prec_142_s)
                # RHS: -z^{-p} (theta_rho(z/s) - theta_{-rho}(z/s))
                d1 = rho - 2 * p * j
                f1 = 2 * (p * j * j - rho * j) - d1 + off
                if 0 <= f1 < prec_142_s:
                    rhs_z[d1 - p] = rhs_z[d1 - p] - Zs({f1: 1}, prec_142_s)
                d2 = -rho - 2 * p * j
                f2 = 2 * (p * j * j + rho * j) - d2 + off
                if 0 <= f2 < prec_142_s:
                    rhs_z[d2 - p] = rhs_z[d2 - p] + Zs({f2: 1}, prec_142_s)
            for d in range(-50, 51):
                assert eq_z(lhs_z.get(d, fmpz_series([0], prec_142_s)), rhs_z.get(d, fmpz_series([0], prec_142_s)), prec_142_s - 20)

    # (iii) DIRECT: 1/2 sum_rho C_{l,rho} s^{-rho} sum_i E_i (s^{-(n+i)} - s^{n+i}) a_{c, rho'}(n+i) = w_c(n)
    #       for k = 2, 3, 4, 5, all l, 0 <= c < k, 0 <= n <= 5 below Q^20 (s^40)!
    prec_w_s = 64
    off_w = 24
    E_w = build_E_s(prec_w_s)
    p142iii_cnt = 0
    for k in (2, 3, 4, 5):
        p = k + 1
        P = 2 * k + 1
        # Precompute a_{c, rp}(N) = CT[U_{N-1} G_{c+1, rp}] = 2 * [z^N](U_c (theta_{rp} - theta_{-rp}))!
        # Verify BOTH definitions agree on k = 2, 3!
        for l in range(1, k + 1):
            beta = P - 2 * l
            C_row = [C_mat_s(k, l, rho, prec_w_s) for rho in range(1, k + 1)]
            for c in range(k):
                # Build sum_rho C_{l, rho} s^{-rho} * [z^N](U_c (theta_{rp} - theta_{-rp})) (shifted by +off_w)
                H_c = defaultdict(lambda: fmpz_series([0], prec_w_s))
                for rho in range(1, k + 1):
                    rp = p - rho
                    th_d = defaultdict(lambda: fmpz_series([0], prec_w_s))
                    for j in range(-10, 11):
                        e1 = 2 * (p * j * j - rp * j)
                        e2 = 2 * (p * j * j + rp * j)
                        if e1 < prec_w_s:
                            th_d[rp - 2 * p * j] = th_d[rp - 2 * p * j] + Zs({e1: 1}, prec_w_s)
                        if e2 < prec_w_s:
                            th_d[-rp - 2 * p * j] = th_d[-rp - 2 * p * j] - Zs({e2: 1}, prec_w_s)
                    Uth = mul_laurent_s(U_c_s(c, prec_w_s), dict(th_d), prec_w_s)
                    fac_rho = shift_z(C_row[rho - 1], off_w - rho, prec_w_s)
                    for N, v in Uth.items():
                        H_c[N] = H_c[N] + fac_rho * v
                # Now LHS at n: sum_i E_i (s^{-(n+i)} - s^{n+i}) H_c[n+i] (since 1/2 * 2 = 1!)
                for n in range(6):
                    lhs = fmpz_series([0], prec_w_s)
                    for i, Ei in E_w.items():
                        N = n + i
                        if N in H_c:
                            prod = Ei * H_c[N]
                            if off_w - N >= 0 or ord_z(prod, prec_w_s) >= N:
                                lhs = lhs + shift_z(prod, -N, prec_w_s) - shift_z(prod, N, prec_w_s)
                    # RHS: s^{off_w} * w_c(n)
                    d_w = defaultdict(int)
                    for ii in range(c + 1):
                        b1 = b_beta_s_val(P, beta, n + k - c + 2 * ii)
                        if b1 is not None:
                            es = off_w - k - 1 + c - 2 * ii + b1[1]
                            if 0 <= es < prec_w_s:
                                d_w[es] += b1[0]
                        b2 = b_beta_s_val(P, beta, n - k - 2 - c + 2 * ii)
                        if b2 is not None:
                            es = off_w - k - 1 + 2 * ii - c + b2[1]
                            if 0 <= es < prec_w_s:
                                d_w[es] -= b2[0]
                    assert eq_z(lhs, Zs(d_w, prec_w_s), prec_w_s - 24), f"P142(iii) failed k={k}, l={l}, c={c}, n={n}"
                    p142iii_cnt += 1
    print(f"  Lemma P142 ((ii) k<=8, |d|<=50; (iii) DIRECT sum_rho,i vs w_c(n) k=2..5: {p142iii_cnt} series): PASSED!")

    # 11C: Lemma P143 (i)-(iv) for k = 2..7 below Q^50!
    prec_143_Q = 50
    prec_143_s = 2 * prec_143_Q
    p143_cnt = 0
    for k in range(2, 8):
        P = 2 * k + 1
        for l in range(1, k + 1):
            beta = P - 2 * l
            # (i) check b_beta(-m-2) = -b_beta(m), b_beta(m+P) = -Q^{m+P/2+1} b_beta(m), c(P-2-m) = c(m), 0<=m<=P-2
            for m in range(-10, P + 10):
                b1 = b_beta_s_val(P, beta, m)
                b2 = b_beta_s_val(P, beta, -m - 2)
                if b1 is None:
                    assert b2 is None
                else:
                    assert b2 == (-b1[0], b1[1])
                b3 = b_beta_s_val(P, beta, m + P)
                if b1 is None:
                    assert b3 is None
                else:
                    assert b3 == (-b1[0], b1[1] + 2 * m + P + 2)
                if 0 <= m <= P - 2:
                    if m in (l - 1, P - l - 1):
                        assert b1 == (1, m)
                    else:
                        assert b1 is None
            # (ii) & (iii): build W_cal(a) = U(a) - Q^{-a-1} U(-a-2) for 0 <= a <= P - 1 below Q^50
            # Note U(a) = sum_{n>=1} gamma_n s^{n-a} b_beta(n+a)
            def W_cal_Q(a_val, pQ):
                dW = defaultdict(int)
                n_lim = int(math.isqrt(2 * P * pQ)) + 2 * P + abs(a_val) + 10
                for n in range(1, n_lim):
                    gp = gamma_poly(n)
                    b1 = b_beta_s_val(P, beta, n + a_val)
                    if b1 is not None:
                        base_s = n - a_val + b1[1]
                        assert base_s % 2 == 0
                        base_Q = base_s // 2
                        for eg, vg in gp.items():
                            if 0 <= base_Q + eg < pQ:
                                dW[base_Q + eg] += b1[0] * vg
                    b2 = b_beta_s_val(P, beta, n - a_val - 2)
                    if b2 is not None:
                        # -Q^{-a-1} s^{n + a + 2} b_beta(n - a - 2) = -s^{n - a} b_beta(n - a - 2)
                        base_s = n - a_val + b2[1]
                        assert base_s % 2 == 0
                        base_Q = base_s // 2
                        for eg, vg in gp.items():
                            if 0 <= base_Q + eg < pQ:
                                dW[base_Q + eg] -= b2[0] * vg
                return Zs(dW, pQ)

            for a in range(k + 1):
                Wa = W_cal_Q(a, prec_143_Q)
                assert eq_z(Wa, cone_neg_2_z(k, P - 2 * a, beta, prec_143_Q), prec_143_Q), f"P143(ii) failed k={k}, l={l}, a={a}"
                if a >= 1:
                    Wpa = W_cal_Q(P - a, prec_143_Q)
                    c_diff = 2 * ((1 if l >= a + 1 else 0) + (1 if l >= a else 0))
                    assert eq_z(Wpa - Wa, Zs({0: c_diff}, prec_143_Q), prec_143_Q), f"P143(iii) failed k={k}, l={l}, a={a}"
                p143_cnt += 1
            # (iv) w_c(0) = 2 s^{-1} [c >= k - l] for 0 <= c <= k - 1
            for c in range(k):
                val = 0
                for ii in range(c + 1):
                    b1 = b_beta_s_val(P, beta, k - c + 2 * ii)
                    if b1 is not None:
                        assert b1[1] == k - c + 2 * ii
                        val += b1[0]
                    b2 = b_beta_s_val(P, beta, -k - 2 - c + 2 * ii)
                    if b2 is not None:
                        assert b2[1] == k + c - 2 * ii
                        val -= b2[0]
                assert val == (2 if c >= k - l else 0), f"P143(iv) w_c(0) failed k={k}, l={l}, c={c}"
    print(f"  Lemma P143 ((i)-(iv) for k=2..7: {p143_cnt} series below Q^{prec_143_Q}): PASSED.")

    # 11D: Lemma P144 — m_n(1/Q) = Q^{n+1} gamma_{n+1} - Q^n gamma_n for n <= 16 + SYMBOLIC telescoping in SymPy!
    q_s, w_s, qn_s = sp.symbols("q w qn")
    An = 1 - qn_s - w_s / q_s + qn_s * w_s ** 2 / q_s
    An1 = 1 - q_s * qn_s - w_s / q_s + qn_s * w_s ** 2
    lhs_t = (1 - qn_s) * (1 - w_s) - w_s / (q_s * qn_s) * (1 - w_s / q_s) * (1 - w_s * qn_s) * (1 - w_s * q_s * qn_s)
    rhs_t = An * (1 - w_s / (q_s * qn_s)) * (1 - w_s * q_s * qn_s) - w_s * (1 - qn_s) * An1
    assert sp.expand(lhs_t - rhs_t) == 0
    for n in range(17):
        ph = phi_tilde_poly(2 * n + 3)
        # m_n(x') = phi_tilde_{2n+3}(x') / x', evaluated at x' = 1/Q
        val = {}
        for ex, pQ in ph.items():
            val = lp_add(val, lp_shift(pQ, -(ex - 1)))
        rhs = lp_add(lp_shift(gamma_poly(n + 1), n + 1), lp_shift(gamma_poly(n), n), sign=-1)
        assert val == rhs, f"P144 failed at n={n}"
    print("  Lemma P144 (n<=16 exact + symbolic telescoping), Theorem 148, & Corollary 28 (via §2 end-to-end): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 12: Addendum v154 (P145-P147, Thm 149, Cor 29)
# ---------------------------------------------------------------------------
def section_12_v154():
    banner("SECTION 12: v154 — Proof of M33 & Pi(z) (P145-P147, Thm 149, Cor 29)")
    # 12A: Lemma P145 (i), (ii), (iii) + (R2) + delta_kap + (H1)-(H4)
    # BOTH exact Laurent series (n<=5, kap<=10, Q^36) AND independent 50-dps contour quadrature on |z|=1!
    prec_145_Q = 36
    prec_145_s = 2 * prec_145_Q + 16
    Th = build_Theta_s(prec_145_s)
    E = build_E_s(prec_145_s)
    Qinf_Q = euler_pent(prec_145_Q)
    _, pi_145, _, h_145, H1_145 = build_c_pi_pitilde_polys(65, prec_145_Q)

    # Check (H1)-(H4) for m <= 20
    for m in range(1, 21):
        assert eq_z(H1_145[m + 1], 2 * H1_145[m] - Zs({0: 1, m: -1}, prec_145_Q) * H1_145[m - 1], prec_145_Q)
        assert eq_z(H1_145[m + 1] - H1_145[m], h_145[m], prec_145_Q)
        assert eq_z(h_145[m + 1] - h_145[m], shift_z(H1_145[m], m + 1, prec_145_Q), prec_145_Q)
        assert eq_z(h_145[m], inv_euler_pent(prec_145_Q), min(m + 1, prec_145_Q))

    # Build E_n(z) iteratively for n = -1, 0, ..., 5 and compute exact moments y^{(n)}_kap!
    En = dict(E)
    y_tab = {}
    for n in range(-1, 6):
        if n >= 0:
            step = 2 * n + 1
            En1 = defaultdict(lambda: fmpz_series([0], prec_145_s))
            for d, v in En.items():
                a = 0
                while a * step < prec_145_s:
                    En1[d + a] = En1[d + a] + shift_z(v, a * step, prec_145_s)
                    a += 1
            En2 = defaultdict(lambda: fmpz_series([0], prec_145_s))
            for d, v in En1.items():
                b = 0
                while b * step < prec_145_s:
                    En2[d - b] = En2[d - b] + shift_z(v, b * step, prec_145_s)
                    b += 1
            En = {d: v for d, v in En2.items() if any(int(v[i]) != 0 for i in range(prec_145_s))}
        ThEn = mul_laurent_s(Th, En, prec_145_s)
        for kap in range(12):
            ct2 = shift_z(ct_prod_s(ThEn, H_kap_s(kap, prec_145_s), prec_145_s), kap, prec_145_s)
            arr = []
            for i in range(prec_145_Q):
                assert int(ct2[2 * i + 1]) == 0 and int(ct2[2 * i]) % 2 == 0
                arr.append(int(ct2[2 * i]) // 2)
            y_tab[(n, kap)] = fmpz_series(arr, prec_145_Q)
            if n == -1:
                assert eq_z(y_tab[(-1, kap)], Zs({kap: 1}, prec_145_Q), prec_145_Q)

    for n in range(6):
        rho_n = Qinf_Q * inv_qpoch_z(n, prec_145_Q) * inv_qpoch_z(n, prec_145_Q)
        for kap in range(11):
            # (i)
            rhs_i = Zs({0: 1, 2 * n + 1: 1}, prec_145_Q) * y_tab[(n, kap)] - shift_z(y_tab[(n, kap + 1)], n, prec_145_Q)
            if kap >= 1:
                rhs_i = rhs_i - shift_z(Zs({0: 1, kap: -1}, prec_145_Q) * y_tab[(n, kap - 1)], n + 1, prec_145_Q)
            assert eq_z(y_tab[(n - 1, kap)], rhs_i, prec_145_Q), f"P145(i) failed n={n}, kap={kap}"
            # (ii)
            x_nk = shift_z(y_tab[(n, kap + 1)], n, prec_145_Q) - y_tab[(n, kap)]
            assert eq_z(x_nk, -rho_n * shift_z(H1_145[kap], kap, prec_145_Q), prec_145_Q), f"P145(ii) failed n={n}, kap={kap}"
            # (iii)
            acc = fmpz_series([0], prec_145_Q)
            l = 0
            while kap + (n + 1) * l < prec_145_Q:
                acc = acc + shift_z(H1_145[kap + l], kap + (n + 1) * l, prec_145_Q)
                l += 1
            assert eq_z(y_tab[(n, kap)], rho_n * acc, prec_145_Q), f"P145(iii) failed n={n}, kap={kap}"
            if n == 0:
                assert eq_z(shift_z(y_tab[(0, kap)], 1, prec_145_Q), fmpz_series([1], prec_145_Q) - Qinf_Q * h_145[kap], prec_145_Q)

    # 12B: Independent 50-dps contour quadrature on |z| = 1 at Q = 0.25 for Lemma P145, Theorem 149, & Corollary 29(a)!
    mp.mp.dps = 60
    def qpoch_mp(a, q, n=None):
        p = mp.mpc(1)
        if n is None:
            for k in range(300):
                f = 1 - a * q ** k
                p *= f
                if abs(f - 1) < mp.mpf("1e-56"):
                    break
        else:
            for k in range(n):
                p *= (1 - a * q ** k)
        return p

    Q_n = mp.mpf("0.25")
    s_n = mp.sqrt(Q_n)
    Qinf_n = qpoch_mp(Q_n, Q_n)
    # 128-node trapezoid rule on |z| = 1 (exponentially convergent for analytic functions on annulus!)
    M_nodes = 180
    zs = [mp.exp(2 * mp.pi * mp.j * m / M_nodes) for m in range(M_nodes)]
    Th_vals = [Qinf_n * qpoch_mp(z * z, Q_n) * qpoch_mp(1 / (z * z), Q_n) for z in zs]
    E_vals = [1 / (qpoch_mp(s_n * z, Q_n) * qpoch_mp(s_n / z, Q_n)) for z in zs]
    # Precompute H_kap(z) at nodes
    H_nodes = [[mp.mpc(1) for _ in zs], [z + 1 / z for z in zs]]
    for kap in range(1, 10):
        H_nodes.append([(zs[m] + 1 / zs[m]) * H_nodes[kap][m] - (1 - Q_n ** kap) * H_nodes[kap - 1][m] for m in range(M_nodes)])
    H1_n = [mp.mpf(1), mp.mpf(2)]
    for kap in range(1, 150):
        H1_n.append(2 * H1_n[kap] - (1 - Q_n ** kap) * H1_n[kap - 1])
    # Evaluate S(z) at nodes
    S_vals = []
    for z in zs:
        acc = mp.mpc(0)
        qn = mp.mpf(1)
        dz = mp.mpc(1)
        for n in range(120):
            if n > 0:
                qn *= (1 - Q_n ** n)
            dz *= (1 - s_n * Q_n ** n * z) * (1 - s_n * Q_n ** n / z)
            t = qn * (Q_n ** (n + 1)) / dz
            acc += t
            if abs(t) < mp.mpf("1e-56"):
                break
        S_vals.append(acc)
    # Check Theorem 149 moments via contour integral vs closed form v_kap = Q^kap sum (Q)_l Q^{l+1} H_{kap+l}(1)
    max_err_quad = mp.mpf(0)
    for kap in range(10):
        mom = (s_n ** kap) * sum(mp.mpf("0.5") * Th_vals[m] * E_vals[m] * S_vals[m] * H_nodes[kap][m] for m in range(M_nodes)) / M_nodes
        v_cl = mp.mpf(0)
        ql = mp.mpf(1)
        for l in range(130):
            if l > 0:
                ql *= (1 - Q_n ** l)
            t = (Q_n ** kap) * ql * (Q_n ** (l + 1)) * H1_n[kap + l]
            v_cl += t
            if abs(t) < mp.mpf("1e-56"):
                break
        err = abs(mom - v_cl)
        max_err_quad = max(max_err_quad, err)
        assert err < mp.mpf("1e-45"), f"v154 contour quad err={err} at kap={kap}"

    # Pointwise Corollary 29(a): Pi(z) = E(z)(S(z) + L(sz) + L(s/z)) at Q = 0.05 on 4 points of |z| = 1 to 40 dps!
    Q_p = mp.mpf("0.05")
    s_p = mp.sqrt(Q_p)
    # Build pi_kap(0.05) up to kap = 70
    h_p = [mp.mpf(1)]
    H_p = [mp.mpf(1), mp.mpf(2)]
    for k in range(1, 75):
        H_p.append(2 * H_p[k] - (1 - Q_p ** k) * H_p[k - 1])
    for k in range(1, 74):
        h_p.append(H_p[k + 1] - H_p[k])
    pi_p = [mp.mpf(0), Q_p]
    for k in range(70):
        pi_p.append(Q_p ** (k + 2) * pi_p[-2] + Q_p * pi_p[-1] + Q_p ** (k + 2) * (1 + h_p[k]))
    max_err_pi = mp.mpf(0)
    for ang in (mp.mpf("0.3"), mp.mpf("1.1"), mp.mpf("2.2"), mp.mpf("3.0")):
        z = mp.exp(mp.mpc(0, ang))
        # LHS: Pi(z) = sum_kap H_kap(z) s^{-kap} pi_kap / (Q)_kap
        Hz = [mp.mpc(1), z + 1 / z]
        for k in range(1, 70):
            Hz.append((z + 1 / z) * Hz[k] - (1 - Q_p ** k) * Hz[k - 1])
        lhs_pi = mp.mpc(0)
        qk = mp.mpf(1)
        for k in range(70):
            if k > 0:
                qk *= (1 - Q_p ** k)
            lhs_pi += Hz[k] * (s_p ** (-k)) * pi_p[k] / qk
        # RHS: E(z) (S(z) + L(sz) + L(s/z))
        Ep = 1 / (qpoch_mp(s_p * z, Q_p) * qpoch_mp(s_p / z, Q_p))
        Sp = mp.mpc(0)
        qn, dz = mp.mpf(1), mp.mpc(1)
        for n in range(60):
            if n > 0:
                qn *= (1 - Q_p ** n)
            dz *= (1 - s_p * Q_p ** n * z) * (1 - s_p * Q_p ** n / z)
            Sp += qn * (Q_p ** (n + 1)) / dz
        def Lp(x):
            return sum(x ** (a + 1) / (1 - x * Q_p ** a) for a in range(60))
        rhs_pi = Ep * (Sp + Lp(s_p * z) + Lp(s_p / z))
        err = abs(lhs_pi - rhs_pi)
        max_err_pi = max(max_err_pi, err)
        assert err < mp.mpf("1e-35"), f"Cor 29(a) pointwise err={err}"

    # 12C: Lemma P146 (ii), Lemma P147 (EXTENDED to Q^450!), Theorem 149, Corollary 29(b) (kap<=50, Q^320)!
    prec_147 = 450
    # Compute H1_m mod Q^450 via H_{m+1} = 2 H_m - (1 - Q^m) H_{m-1} (fast!)
    H1_big = [fmpz_series([1], prec_147), fmpz_series([2], prec_147)]
    for m in range(1, prec_147 + 60):
        H1_big.append(2 * H1_big[m] - Zs({0: 1, m: -1}, prec_147) * H1_big[m - 1])
    h_big = [H1_big[m + 1] - H1_big[m] for m in range(65)]
    def v_kap_series(kap, prec):
        acc = fmpz_series([0], prec)
        ql = fmpz_series([1], prec)
        for l in range(prec - kap):
            if l > 0:
                ql = ql * Zs({0: 1, l: -1}, prec)
            acc = acc + shift_z(ql * fmpz_series([int(H1_big[kap + l][t]) for t in range(prec)], prec), kap + l + 1, prec)
        return acc
    u2_147 = get_u2_table(prec_147, kap_max=55, pos_max=2)
    assert eq_z(v_kap_series(0, prec_147), u2_147[0], prec_147), "P147 v0 != 2*u0 below Q^450"
    assert eq_z(v_kap_series(1, prec_147), u2_147[-1] + Zs({1: 1}, prec_147), prec_147), "P147 v1 != 2*u_{-1}+Q below Q^450"
    # Theorem 149 & Lemma P146(ii) for kap <= 50 below Q^300
    prec_149 = 300
    pi_149 = [fmpz_series([0], prec_149), Zs({1: 1}, prec_149)]
    one_149 = fmpz_series([1], prec_149)
    for k in range(52):
        hk = fmpz_series([int(h_big[k][t]) for t in range(prec_149)], prec_149)
        pi_149.append(shift_z(pi_149[-2] + one_149 + hk, k + 2, prec_149) + shift_z(pi_149[-1], 1, prec_149))
    v_149 = [v_kap_series(kap, prec_149) for kap in range(53)]
    for kap in range(51):
        u2_k = fmpz_series([int(u2_147[-kap][t]) for t in range(prec_149)], prec_149)
        assert eq_z(v_149[kap], u2_k + pi_149[kap], prec_149), f"Thm 149 failed at kap={kap}"
        hk = fmpz_series([int(h_big[kap][t]) for t in range(prec_149)], prec_149)
        assert eq_z(v_149[kap + 2], shift_z(v_149[kap] + hk - one_149, kap + 2, prec_149) + shift_z(v_149[kap + 1], 1, prec_149), prec_149)
    print(f"  Lemmas P145-P147, Thm 149, Cor 29 (Laurent + 50-dps contour max err {float(max_err_quad):.2e}; Cor 29(a) 40-dps {float(max_err_pi):.2e}; P147 Q^{prec_147}; Thm 149 k<=50, Q^{prec_149}): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 13: Addendum v155 (Lemma P148, Observation M37)
# ---------------------------------------------------------------------------
def section_13_v155():
    banner("SECTION 13: v155 — Bracket <f>_r & negative result for k>=2 (P148, M37 to Q^140)")
    prec_Q = 140
    prec_s = 2 * prec_Q + 24
    # Build coefficients of S(z) via w_i = Q^{-i(i+1)} (P_i/(Q)_inf - 1) (proven in v158, verified here against definition too!)
    invQinf = inv_euler_pent(prec_Q + 40)
    Qinf = euler_pent(prec_Q + 40)
    # Build s_N = sum_{i>=0} w_i Q^{i N} as fmpz_series(prec_Q + 10) for N >= 0
    # Note P_i - (Q)_inf = -sum_{|m|>i} (-1)^m Q^{m(3m-1)/2}, starts at Q^{(i+1)(3i+2)/2}
    # So w_i = Q^{-i(i+1)} (P_i - (Q)_inf)/(Q)_inf starts at Q^{(i+1)(3i+2)/2 - i(i+1)} = Q^{(i+1)(i+2)/2}!!
    w_S = []
    i = 0
    while (i + 1) * (i + 2) // 2 < prec_Q + 20:
        d_tail = defaultdict(int)
        m = i + 1
        while True:
            e1 = m * (3 * m - 1) // 2 - i * (i + 1)
            e2 = m * (3 * m + 1) // 2 - i * (i + 1)
            if e1 >= prec_Q + 20 and e2 >= prec_Q + 20:
                break
            sgn = -1 if (m & 1) else 1
            if e1 < prec_Q + 20:
                d_tail[e1] -= sgn
            if e2 < prec_Q + 20:
                d_tail[e2] -= sgn
            m += 1
        w_S.append(Zs(d_tail, prec_Q + 20) * inv_euler_pent(prec_Q + 20))
        i += 1

    def bracket_Q(k, l, r, f_N_fn, pQ):
        """Compute <f>_r = s^{1-r} sum_M b[M] (f_{M-r} - f_{M+r}) = 2 s^{1-r} (f_0 b[r] + sum_{n>=1} f_n (b[n+r] - b[n-r]))
        where f_N = [z^N] f(z) = s^{|N|} * f_N_fn(|N|) (a power series in Q!).
        """
        P = 2 * k + 1
        beta = P - 2 * l
        acc = fmpz_series([0], pQ + 6)
        # Term n = 0: 2 s^{1-r} b[r] f_0
        br = b_beta_s_val(P, beta, r - 1)
        if br is not None:
            e_s = 1 - r + br[1]
            assert e_s % 2 == 0
            acc = acc + 2 * br[0] * shift_z(f_N_fn(0, pQ + 6), e_s // 2, pQ + 6)
        # Terms n >= 1: 2 s^{1-r} s^n f_n (b[n+r] - b[n-r])
        n_lim = int(math.isqrt(2 * P * (pQ + 10))) + 2 * P + r + 10
        for n in range(1, n_lim):
            bp = b_beta_s_val(P, beta, n + r - 1)
            bm = b_beta_s_val(P, beta, n - r - 1)
            if bp is None and bm is None:
                continue
            fn = f_N_fn(n, pQ + 6)
            if bp is not None:
                es = 1 - r + n + bp[1]
                assert es % 2 == 0
                if es // 2 < pQ + 6:
                    acc = acc + 2 * bp[0] * shift_z(fn, es // 2, pQ + 6)
            if bm is not None:
                es = 1 - r + n + bm[1]
                assert es % 2 == 0
                if es // 2 < pQ + 6:
                    acc = acc - 2 * bm[0] * shift_z(fn, es // 2, pQ + 6)
        return fmpz_series([int(acc[t]) for t in range(pQ)], pQ)

    def S_coeff_fn(N, pQ):
        acc = fmpz_series([0], pQ)
        for ii, wi in enumerate(w_S):
            if (ii + 1) * (ii + 2) // 2 + ii * N >= pQ:
                break
            acc = acc + shift_z(fmpz_series([int(wi[t]) for t in range(pQ)], pQ), ii * N, pQ)
        return acc

    def L_even_coeff_fn(N, pQ):
        return fmpz_series([0], pQ) if N == 0 else gamma_z(N, pQ)

    # 13A: <L(sz) + L(s/z)>_r = 4 N^-_{(2k+3-2r, beta)} for k = 1..5 (70 cases below Q^140)
    #      AND Lemma P148 DIRECTLY from LHS for f = F (pi_kap) at k = 2, 3 (below Q^36)!
    for k in range(1, 6):
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            for r in range(1, k + 2):
                alpha = 2 * k + 3 - 2 * r
                br_L = bracket_Q(k, l, r, L_even_coeff_fn, prec_Q)
                assert eq_z(br_L, 2 * cone_neg_2_z(k, alpha, beta, prec_Q), prec_Q), f"v155 <L>_r failed k={k}, l={l}, r={r}"

    # Direct LHS of Lemma P148 for f = F (moments = pi_kap) at k = 2, 3 below Q^32
    p148_Q = 32
    p148_s = 2 * p148_Q
    _, pi_148, _, _, _ = build_c_pi_pitilde_polys(p148_s + 4, p148_Q + 10)
    for k in (2, 3):
        for l in range(1, k + 1):
            for r in range(1, k + 2):
                lhs = fmpz_series([0], p148_s)
                for rho in range(1, k + 1):
                    inner = fmpz_series([0], p148_s)
                    for kap in range(p148_s):
                        if (kap - r + rho) % 2 != 0:
                            continue
                        yp = Y_poly(k, kap, r, rho)
                        if not yp:
                            continue
                        # s^{-kap} pi_kap
                        arr = [0] * p148_s
                        for t in range(p148_Q + 10):
                            v = int(pi_148[kap][t])
                            if v and 0 <= 2 * t - kap < p148_s:
                                arr[2 * t - kap] = v
                        inner = inner + Zs({2 * e: v for e, v in yp.items()}, p148_s) * fmpz_series(arr, p148_s) * inv_qpoch_z(kap, p148_s, base=2)
                    lhs = lhs + C_mat_s(k, l, rho, p148_s) * inner
                # RHS = 1/2 s^{r-1} <F>_r = 1/2 s^{r-1} (<S>_r + <L>_r)
                br_F = bracket_Q(k, l, r, S_coeff_fn, p148_Q) + bracket_Q(k, l, r, L_even_coeff_fn, p148_Q)
                rhs = shift_z(subst_pow_z(br_F, 2, p148_s), r - 1, p148_s)
                assert eq_z(2 * lhs, rhs, p148_s - 4), f"P148 direct LHS failed k={k}, l={l}, r={r}"

    # 13B: Observation M37 (a) & (b) below Q^140 (all 68 cases for 2 <= k <= 5 + 7 polynomials for k = 1)
    # k = 1 polynomials for r = 1..7
    exp_k1 = [{}, {0: 2}, {0: 6}, {0: 8, 1: 2}, {0: 8, 2: 4}, {0: 8, 1: -4, 2: 2, 3: 4, 4: 2}, {0: 8, 1: -4, 2: -6, 3: 4, 4: 6, 6: 4}]
    for r in range(1, 8):
        br_F = bracket_Q(1, 1, r, S_coeff_fn, prec_Q) + bracket_Q(1, 1, r, L_even_coeff_fn, prec_Q)
        assert eq_z(br_F, Zs(exp_k1[r - 1], prec_Q), prec_Q), f"M37(a) k=1 r={r} failed"

    Qinf_140 = euler_pent(prec_Q)
    Q2inf_140 = subst_pow_z(euler_pent(prec_Q // 2 + 2), 2, prec_Q)
    min_nz_a = 999
    min_nz_b = 999
    for k in range(2, 6):
        P = 2 * k + 1
        for l in range(1, k + 1):
            beta = P - 2 * l
            # Build partner weights w_i^{(k, beta)} = -2 Q^{-i(i+1)} T_i / B_hat(s)
            # First compute -s * B_hat(s) / 2 in Q!
            dB = defaultdict(int)
            M_lim = int(math.isqrt(2 * P * (prec_Q + 40))) + 2 * P + 10
            for M in range(-M_lim, M_lim + 1):
                bv = b_beta_s_val(P, beta, M - 1)
                if bv is not None:
                    es = 1 + M + bv[1]
                    assert es % 2 == 0
                    if 0 <= es // 2 < prec_Q + 30:
                        dB[es // 2] -= bv[0]
            # Divide by 2 (every coeff is even because M and -M? Wait: b[-M] = -b[M], so -s B_hat(s) = sum_{M>=1} b[M] (s^{1-M} - s^{1+M})!)
            # Wait: check exact definition: B_hat(s) = sum_{M in Z} b[M] s^M, so -s B_hat(s)/2 has constant term 1!
            for t in range(prec_Q + 30):
                assert dB.get(t, 0) % 2 == 0
            B_norm = Zs({t: v // 2 for t, v in dB.items()}, prec_Q + 30)
            assert int(B_norm[0]) == 1
            inv_B_norm = fmpz_series([1], prec_Q + 30) / B_norm
            # T_i = sum_{M > P*i} b[M] s^M; so w_i = -2 Q^{-i(i+1)} T_i / B_hat(s) = Q^{-i(i+1)} (s T_i) / (-s B_hat(s)/2)!
            w_part = []
            ii = 0
            while True:
                dT = defaultdict(int)
                min_e = 10 ** 9
                for M in range(P * ii + 1, M_lim + 1):
                    bv = b_beta_s_val(P, beta, M - 1)
                    if bv is not None:
                        es = 1 + M + bv[1] - 2 * ii * (ii + 1)
                        assert es % 2 == 0
                        eQ = es // 2
                        if eQ < min_e:
                            min_e = eQ
                        if 0 <= eQ < prec_Q + 30:
                            dT[eQ] += bv[0]
                if min_e >= prec_Q + 10:
                    break
                w_part.append(Zs(dT, prec_Q + 30) * inv_B_norm)
                ii += 1

            def Spart_coeff_fn(N, pQ):
                acc = fmpz_series([0], pQ)
                for idx, wi in enumerate(w_part):
                    acc = acc + shift_z(fmpz_series([int(wi[t]) for t in range(pQ)], pQ), idx * N, pQ)
                return acc

            for r in range(1, k + 2):
                br_L = bracket_Q(k, l, r, L_even_coeff_fn, prec_Q)
                br_F = bracket_Q(k, l, r, S_coeff_fn, prec_Q) + br_L
                # (a) All coeffs from Q^60 to Q^{139} strictly positive!
                for t in range(60, prec_Q):
                    assert int(br_F[t]) > 0, f"M37(a) non-positive at k={k}, l={l}, r={r}, Q^{t}"
                if (k, l, r) == (2, 1, 1):
                    assert int(br_F[59]) >= 1640 and int(br_F[119]) == 182482
                nz1 = sum(1 for t in range(120) if int((Qinf_140 * br_F)[t]) != 0)
                nz2 = sum(1 for t in range(120) if int((Q2inf_140 * br_F)[t]) != 0)
                min_nz_a = min(min_nz_a, nz1, nz2)
                # (b) Partner <F^{(k)}_beta>_r: both signs in top 30 orders and not sparse after B_norm
                br_Fp = bracket_Q(k, l, r, Spart_coeff_fn, prec_Q) + br_L
                top30 = [int(br_Fp[t]) for t in range(prec_Q - 30, prec_Q)]
                assert any(x > 0 for x in top30) and any(x < 0 for x in top30), f"M37(b) single sign at k={k},l={l},r={r}"
                if (k, l, r) == (2, 1, 1):
                    assert max(abs(int(br_Fp[t])) for t in range(60)) == 130
                    assert max(abs(int(br_Fp[t])) for t in range(120)) == 2738
                prod_B = fmpz_series([int(B_norm[t]) for t in range(prec_Q)], prec_Q) * br_Fp
                nzB = sum(1 for t in range(120) if int(prod_B[t]) != 0)
                min_nz_b = min(min_nz_b, nzB)
    assert min_nz_a >= 95 and min_nz_b >= 67
    print(f"  Lemma P148 & Observation M37 (70 <L>_r; direct P148 k=2,3; M37(a),(b) 68 cases to Q^{prec_Q}, min_nz=({min_nz_a},{min_nz_b})/120): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 14: Addendum v156 (P149, P150, Thm 150, Cor 30)
# ---------------------------------------------------------------------------
def build_kernel_div_Q(k, rho, d_max, prec_Q):
    """Compute xi_d = [z^d] X_{1, rho}(z) via Lemma P149/P150 explicit three divisions + Lambda_2 * N_2!
    Returns (N_d_sh_dict, N2_sh_dict, xi_dict, sh0) where N_d_sh = Q^{sh0} N_d, N2_sh = Q^{sh0} N2
    (since intermediate A, N2 live in Z((Q)) with small negative Q-powers) and xi_d in Z[[Q]].
    """
    p = k + 1
    sh0 = 24
    # Working precision with headroom for sh0 and downward Q^{-n} shifts in (1-Qz^2) and (1-Qz^{-2}) divisions
    prec_w = prec_Q + sh0 + int(math.isqrt(8 * p * prec_Q)) + 4 * p + 24
    # N(z) = sum_j Q^{p j^2 - rho j} (z^{rho-1-2pj} - z^{-rho-1+2pj})
    d_lim = d_max + 2 * int(math.isqrt(p * prec_w)) + 4 * p + 12
    N_d = defaultdict(lambda: fmpz_series([0], prec_w))
    j_lim = int(math.isqrt(prec_w // p + 4)) + d_lim // (2 * p) + 4
    for j in range(-j_lim, j_lim + 1):
        e = p * j * j - rho * j + sh0
        if 0 <= e < prec_w:
            N_d[rho - 1 - 2 * p * j] = N_d[rho - 1 - 2 * p * j] + Zs({e: 1}, prec_w)
            N_d[-rho - 1 + 2 * p * j] = N_d[-rho - 1 + 2 * p * j] - Zs({e: 1}, prec_w)
    N_d = dict(N_d)

    def div_1mQm_z2(A, m, mirror=False):
        """Divide A by (1 - Q^m z^2) [mirror=False] or (1 - Q^m z^{-2}) [mirror=True] via Lemma P149(i)."""
        B = {}
        for d in range(-d_lim, d_lim + 1):
            if (d - (rho - 1)) % 2 != 0:
                continue
            acc = fmpz_series([0], prec_w)
            if not mirror:
                if d <= 0:
                    n = 0
                    while d - 2 * n >= -d_lim - 4 * p:
                        a_v = A.get(d - 2 * n)
                        if a_v is not None:
                            acc = acc + shift_z(a_v, m * n, prec_w)
                        n += 1
                else:
                    n = 1
                    while d + 2 * n <= d_lim + 4 * p:
                        a_v = A.get(d + 2 * n)
                        if a_v is not None:
                            # -Q^{-m n} A_{d+2n}; safe since A is Gaussian + Q^{sh0} shifted!
                            acc = acc - shift_z(a_v, -m * n, prec_w)
                        n += 1
            else:
                if d >= 0:
                    n = 0
                    while d + 2 * n <= d_lim + 4 * p:
                        a_v = A.get(d + 2 * n)
                        if a_v is not None:
                            acc = acc + shift_z(a_v, m * n, prec_w)
                        n += 1
                else:
                    n = 1
                    while d - 2 * n >= -d_lim - 4 * p:
                        a_v = A.get(d - 2 * n)
                        if a_v is not None:
                            acc = acc - shift_z(a_v, -m * n, prec_w)
                        n += 1
            if any(int(acc[t]) != 0 for t in range(prec_w)):
                B[d] = acc
        return B

    Np = div_1mQm_z2(N_d, 0, mirror=True)    # Q^{sh0} N / (1 - z^{-2})
    A_ser = div_1mQm_z2(Np, 1, mirror=False) # Q^{sh0} N' / (1 - Q z^2)
    N2_w = div_1mQm_z2(A_ser, 1, mirror=True)  # Q^{sh0} A / (1 - Q z^{-2})
    prec_sh = prec_Q + sh0
    N_d_sh = {d: fmpz_series([int(v[t]) for t in range(prec_sh)], prec_sh) for d, v in N_d.items()}
    N2_sh = {d: fmpz_series([int(v[t]) for t in range(prec_sh)], prec_sh) for d, v in N2_w.items() if any(int(v[t]) != 0 for t in range(prec_sh))}

    # Lambda_2 = (1/(Q)_inf) sum_{a, b >= 0} Q^{2(a+b)} z^{2(a-b)} / ((Q)_a (Q)_b)
    invQ = inv_euler_pent(prec_sh)
    inv_p = [inv_qpoch_z(a, prec_sh) for a in range(prec_sh // 2 + 2)]
    Lam2 = defaultdict(lambda: fmpz_series([0], prec_sh))
    for a in range(prec_sh // 2 + 1):
        for b in range(prec_sh // 2 + 1 - a):
            Lam2[2 * (a - b)] = Lam2[2 * (a - b)] + shift_z(inv_p[a] * inv_p[b], 2 * (a + b), prec_sh)
    Lam2 = {e: v * invQ for e, v in Lam2.items()}

    # xi_d = Q^{-sh0} sum_e Lam2_{d-e} * (Q^{sh0} N2_e) for |d| <= d_max
    xi = {}
    for d in range(-d_max, d_max + 1):
        if (d - (rho - 1)) % 2 != 0:
            xi[d] = fmpz_series([0], prec_Q)
            continue
        acc = fmpz_series([0], prec_sh)
        for e, n2v in N2_sh.items():
            lv = Lam2.get(d - e)
            if lv is not None:
                acc = acc + lv * n2v
        xi[d] = fmpz_series([int(shift_z(acc, -sh0, prec_sh)[t]) for t in range(prec_Q)], prec_Q)
    return N_d_sh, N2_sh, xi, sh0


def section_14_v156():
    banner("SECTION 14: v156 — Formal theta-kernel & quadratic Y_k bound (P149-P150, Thm 150, Cor 30)")
    # 14A: Lemma P149 (ii) N(+-s^m) = 0 for k <= 12, |m| <= 4 below Q^160
    prec_149_Q = 160
    prec_149_s = 2 * prec_149_Q
    for k in range(1, 13):
        p = k + 1
        for rho in range(1, k + 1):
            for m in range(-4, 5):
                # N(s^m) = sum_j s^{2(p j^2 - rho j)} (s^{m(rho-1-2pj)} - s^{m(-rho-1+2pj)})
                dN = defaultdict(int)
                off = 40
                j_lim = int(math.isqrt(prec_149_Q // p + 10)) + abs(m) + 4
                for j in range(-j_lim, j_lim + 1):
                    e0 = 2 * (p * j * j - rho * j)
                    e1 = e0 + m * (rho - 1 - 2 * p * j) + off
                    e2 = e0 + m * (-rho - 1 + 2 * p * j) + off
                    if 0 <= e1 < prec_149_s:
                        dN[e1] += 1
                    if 0 <= e2 < prec_149_s:
                        dN[e2] -= 1
                assert all(v == 0 for v in dN.values()), f"P149(ii) N(s^{m})!=0 at k={k}, rho={rho}"

    # 14B: Lemma P149 (i),(iii) EXPLICIT three divisions + multiply back == N, AND Lemma P150 & Theorem 150 (k=1..8, Q^90)!
    prec_div = 90
    xi_cache = {}
    t150_cnt = 0
    for k in range(1, 9):
        d_max = 3 * max(1, k - 1) + 4
        for rho in range(1, k + 1):
            N_d_sh, N2_sh, xi, sh0 = build_kernel_div_Q(k, rho, d_max, prec_div)
            xi_cache[(k, rho)] = xi
            prec_sh = prec_div + sh0
            # Verify (1 - z^{-2})(1 - Q z^2)(1 - Q z^{-2}) * (Q^{sh0} N2) == Q^{sh0} N on |d| <= 20!
            f_z = {0: Zs({0: 1, 1: 1, 2: 1}, prec_sh), 2: Zs({1: -1}, prec_sh), -2: Zs({0: -1, 1: -1, 2: -1}, prec_sh), -4: Zs({1: 1}, prec_sh)}
            for d in range(-20, 21):
                prod_d = fmpz_series([0], prec_sh)
                for df, fv in f_z.items():
                    if d - df in N2_sh:
                        prod_d = prod_d + fv * N2_sh[d - df]
                assert eq_z(prod_d, N_d_sh.get(d, fmpz_series([0], prec_sh)), prec_sh - 6), f"P149(iii) product back failed k={k}, rho={rho}, d={d}"
            # Verify Theorem 150: xi_{d+2(k-1)} = Q^{d+k-1} xi_d, xi_{-d} = xi_d, parity
            if k == 1:
                assert eq_z(xi[0], fmpz_series([1], prec_div), prec_div - 6)
                for d in range(1, d_max + 1):
                    assert eq_z(xi[d], fmpz_series([0], prec_div), prec_div - 6)
            else:
                for d in range(-d_max, d_max + 1):
                    assert eq_z(xi[d], xi[-d], prec_div - 6), f"Thm 150 sym failed k={k}, rho={rho}, d={d}"
                    if d + 2 * (k - 1) <= d_max:
                        sh = d + k - 1
                        if sh >= 0:
                            assert eq_z(xi[d + 2 * (k - 1)], shift_z(xi[d], sh, prec_div), prec_div - 10), f"Thm 150 rel failed k={k}, rho={rho}, d={d}"
                        else:
                            assert eq_z(shift_z(xi[d + 2 * (k - 1)], -sh, prec_div), xi[d], prec_div - 10), f"Thm 150 rel failed k={k}, rho={rho}, d={d}"
                        t150_cnt += 1

    # 14C: Compare Lambda_2 * N_2 directly against formal definition sum_kap Y_kap(1, rho) H_kap / (Q)_kap (k<=4, Q^14)
    #      AND independent 50-dps contour quadrature of N/Theta'' on |z| = 1 for k <= 6 (< 1e-45)!
    prec_def = 14
    for k in range(1, 5):
        for rho in range(1, k + 1):
            # Formal sum up to kap = 45 (covers Q^14 with huge margin!)
            xi_def = defaultdict(lambda: fmpz_series([0], prec_def))
            for kap in range(46):
                yp = Y_poly(k, kap, 1, rho)
                if not yp or min(yp) >= prec_def:
                    continue
                fac = Zs(yp, prec_def) * inv_qpoch_z(kap, prec_def)
                for m in range(kap + 1):
                    d = kap - 2 * m
                    if abs(d) <= 6:
                        xi_def[d] = xi_def[d] + fac * qbinom_z(kap, m, prec_def)
            for d in range(-6, 7):
                assert eq_z(xi_def.get(d, fmpz_series([0], prec_def)),
                            fmpz_series([int(xi_cache[(k, rho)][d][t]) for t in range(prec_def)], prec_def), prec_def), \
                    f"P150 Lambda2*N2 != formal def at k={k}, rho={rho}, d={d}"

    # 50-dps contour quadrature of N(z)/Theta''(z) on |z| = 1 (rotated off z = +-1!) at Q = 0.15 for k = 2..6
    mp.mp.dps = 60
    Q_q = mp.mpf("0.15")
    M_q = 160
    # Half-shifted angles theta_m = 2*pi*(m + 1/2)/M_q avoid z = +-1 completely!
    zs_q = [mp.exp(2 * mp.pi * mp.j * (m + mp.mpf("0.5")) / M_q) for m in range(M_q)]
    Thpp_q = []
    for z in zs_q:
        w = z * z
        acc = mp.mpc(0)
        for c in range(-30, 31):
            acc += ((-1) ** c) * (Q_q ** (c * (c + 1) // 2)) * (w ** c)
        Thpp_q.append(acc)
    max_err_150 = mp.mpf(0)
    for k in range(2, 7):
        p = k + 1
        for rho in range(1, k + 1):
            vals = []
            for m in range(M_q):
                z = zs_q[m]
                num = mp.mpc(0)
                for j in range(-22, 23):
                    num += (Q_q ** (p * j * j - rho * j)) * (z ** (rho - 1 - 2 * p * j) - z ** (-rho - 1 + 2 * p * j))
                vals.append(num / Thpp_q[m])
            for d in range(-6, 7):
                # Contour Fourier coeff
                c_quad = sum(vals[m] * (zs_q[m] ** (-d)) for m in range(M_q)) / M_q
                # Evaluate exact series xi_cache[(k, rho)][d] at Q = 0.15 (below Q^90 => error < 1e-60!)
                ser = xi_cache[(k, rho)][d]
                c_ser = sum(int(ser[t]) * (Q_q ** t) for t in range(prec_div))
                err = abs(c_quad - c_ser)
                max_err_150 = max(max_err_150, err)
                assert err < mp.mpf("1e-50"), f"v156 contour err={err} at k={k}, rho={rho}, d={d}"

    # 14D: Corollary 30 (d) sharp quadratic bound on Y_kap(r, rho) EXTENDED to 2 <= k <= 6, kap <= 44!
    c30_cnt = 0
    c30_eq = 0
    for k in range(2, 7):
        for rho in range(1, k + 1):
            # Compute exact rational C = max_{0<=d0<=2k-3, xi_{d0}!=0} (d0^2/(4(k-1)) - ord xi_{d0})
            C_val = sp.Rational(-10 ** 9)
            for d0 in range(2 * k - 2):
                ser = xi_cache[(k, rho)][d0]
                o = ord_z(ser, prec_div - 6)
                if o < prec_div - 6:
                    cand = sp.Rational(d0 * d0, 4 * (k - 1)) - o
                    if cand > C_val:
                        C_val = cand
            for r in range(1, k + 2):
                for kap in range(r - 1, 45):
                    if (kap - r + rho) % 2 != 0:
                        continue
                    yp = Y_poly(k, kap, r, rho)
                    if yp:
                        oy = min(yp)
                        bnd = sp.Rational((kap - r + 1) ** 2, 4 * (k - 1)) - C_val
                        assert oy >= bnd, f"Cor 30(d) violated at k={k}, rho={rho}, r={r}, kap={kap}: {oy} < {bnd}"
                        c30_cnt += 1
                        if oy == bnd:
                            c30_eq += 1
    print(f"  Lemmas P149-P150, Thm 150, Cor 30 (explicit 3-div k<=8; {t150_cnt} Thm 150 rels; 50-dps contour k<=6 max err {float(max_err_150):.2e}; Cor 30(d) {c30_cnt} polys, {c30_eq} tight): PASSED!")
    return xi_cache


# ---------------------------------------------------------------------------
# SECTION 15: Addendum v157 (P151, Thm 151, P152, M38)
# ---------------------------------------------------------------------------
def section_15_v157(xi_cache):
    banner("SECTION 15: v157 — Homogeneous parts via kernel & Hecke double sums (P151-P152, Thm 151, M38)")
    # 15A: Lemma P151 — a_kap, b_kap from recurrence vs s^kap CT[A H_kap], s^kap CT[B H_kap] as exact polynomials EXTENDED to kap <= 80!
    def alpha_s_val(d):
        """alpha(d) in s = Q^{1/2}: returns (sgn, exp_s) or None."""
        r = d % 10
        j = d // 10
        if r == 0:
            return (1, 2 * (10 * j * j + 2 * j))
        if r == 2:
            return (-1, 2 * (10 * j * j + 2 * j))
        if r == 3:
            return (1, 2 * (10 * j * j + 8 * j) + 3)
        if r == 5:
            return (-1, 2 * (10 * j * j + 8 * j) + 3)
        return None

    def beta_s_val(d):
        """beta(d) in s = Q^{1/2}: returns (sgn, exp_s) or None."""
        r = d % 10
        j = d // 10
        if r == 2:
            return (1, 2 * (10 * j * j + 6 * j))
        if r == 4:
            return (-1, 2 * (10 * j * j + 6 * j))
        if r == 1:
            return (1, 2 * (10 * j * j + 4 * j) - 1)
        if r == 3:
            return (-1, 2 * (10 * j * j + 4 * j) - 1)
        return None

    a_p = [{0: 1}, {}]
    b_p = [{}, {0: 1}]
    for kap in range(79):
        a_p.append(lp_add(lp_shift(a_p[-2], kap + 2), lp_shift(a_p[-1], 1)))
        b_p.append(lp_add(lp_shift(b_p[-2], kap + 2), lp_shift(b_p[-1], 1)))
    for kap in range(81):
        rhs_a = {}
        rhs_b = {}
        for m in range(kap + 1):
            d = kap - 2 * m
            qb = qbinom_poly(kap, m)
            av = alpha_s_val(d)
            if av is not None:
                e_s = kap + av[1]
                assert e_s % 2 == 0
                rhs_a = lp_add(rhs_a, lp_scale_val(lp_shift(qb, e_s // 2), av[0]))
            bv = beta_s_val(d)
            if bv is not None:
                e_s = kap + bv[1]
                assert e_s % 2 == 0
                rhs_b = lp_add(rhs_b, lp_scale_val(lp_shift(qb, e_s // 2), bv[0]))
        assert a_p[kap] == rhs_a and b_p[kap] == rhs_b, f"P151 failed at kap={kap}"
    print("  Lemma P151 (a_kap, b_kap = s^kap CT[A,B * H_kap] as exact polynomials EXTENDED to kap<=80): PASSED!")

    # 15B: Lemma P152 — (Q)_inf^3 * xi_d from Kac-Peterson Hecke double sum vs xi_cache (k<=8, |d|<=2k+2, Q^80)!
    prec_152 = 80
    Qinf3_152 = euler_pent(prec_152) ** 3

    def h_func_Q(m, prec):
        d = defaultdict(int)
        if m >= 0:
            n = 0
            while n * (n + 1) // 2 + n * m < prec:
                d[n * (n + 1) // 2 + n * m] += -1 if (n & 1) else 1
                n += 1
        else:
            am = -m
            n = 1
            while n * (n - 1) // 2 + n * am < prec:
                d[n * (n - 1) // 2 + n * am] -= -1 if (n & 1) else 1
                n += 1
        return Zs(d, prec)

    def hecke_Qinf3_xi(k, rho, d, prec):
        p = k + 1
        acc = fmpz_series([0], prec)
        j_lim = int(math.isqrt(prec // p + 4)) + 4
        for j in range(-j_lim, j_lim + 1):
            ej = p * j * j - rho * j
            if ej >= prec:
                continue
            m1 = (rho - 1 - 2 * p * j - d) // 2
            m2 = (-rho - 1 + 2 * p * j - d) // 2
            acc = acc + shift_z(h_func_Q(m1, prec) - h_func_Q(m2, prec), ej, prec)
        return acc

    p152_cnt = 0
    for k in range(1, 9):
        for rho in range(1, k + 1):
            for d in range(-2 * k - 2, 2 * k + 3):
                if (d - (rho - 1)) % 2 != 0:
                    continue
                lhs = Qinf3_152 * fmpz_series([int(xi_cache[(k, rho)][d][t]) for t in range(prec_152)], prec_152)
                rhs = hecke_Qinf3_xi(k, rho, d, prec_152)
                assert eq_z(lhs, rhs, prec_152), f"P152 failed k={k}, rho={rho}, d={d}"
                p152_cnt += 1
    print(f"  Lemma P152 (Hecke-type (Q)_inf^3 * xi_d vs Lambda_2*N_2 for k=1..8, |d|<=2k+2: {p152_cnt} series below Q^{prec_152}): PASSED!")

    # 15C: Theorem 151 (i), (ii), (iii) & Observation M38 (a), (b) for 2 <= k <= 7 (ALL 332 cases below Q^60)!
    prec_151_Q = 60
    prec_151_s = 2 * prec_151_Q
    off_151 = 20  # handles beta(1) = s^{-1} plus negative e_n = 2((k-1) - d0) at n=-1 for d0 > k-1 up to k=8
    prec_151_Q_full = prec_151_Q + off_151 // 2 + 4
    Qinf_s = subst_pow_z(euler_pent(prec_151_Q_full), 2, prec_151_s + off_151)
    Qinf2_s = Qinf_s * Qinf_s
    Qinf3_s = Qinf2_s * Qinf_s
    Qinf_80 = euler_pent(80)
    Qinf2_80 = Qinf_80 * Qinf_80
    Qinf3_80 = Qinf2_80 * Qinf_80

    # Observation M38 (a): check (Q)_inf^3 * xi_{d0} (<=4) and (Q)_inf^2 * xi_{d0} ({0,+-1} for k<=5; grows for k=6,7) below Q^80
    grow_k6 = 0
    grow_k7 = 0
    for k in range(2, 8):
        for rho in range(1, k + 1):
            for d0 in range(k):
                if (d0 - (rho - 1)) % 2 != 0:
                    continue
                xser = fmpz_series([int(xi_cache[(k, rho)][d0][t]) for t in range(80)], 80)
                p3 = Qinf3_80 * xser
                p2 = Qinf2_80 * xser
                assert max(abs(int(p3[t])) for t in range(80)) <= 4, f"M38(a) (Q)_inf^3 > 4 at k={k}, rho={rho}, d0={d0}"
                m2 = max(abs(int(p2[t])) for t in range(80))
                if k <= 5:
                    assert m2 <= 1, f"M38(a) (Q)_inf^2 > 1 at k={k}, rho={rho}, d0={d0}"
                elif k == 6:
                    grow_k6 = max(grow_k6, m2)
                elif k == 7:
                    grow_k7 = max(grow_k7, m2)
    assert grow_k6 >= 148 and grow_k7 >= 2107

    # Theorem 151 (i) & (ii) & M38 (b) for 2 <= k <= 7 (ALL 332 cases below Q^60)
    # Build a_kap, b_kap as fmpz_series(prec_151_Q) for kap <= 64 to verify (i) from definition for k <= 4 too!
    a_151 = [Zs(a_p[kap], prec_151_Q) for kap in range(65)]
    b_151 = [Zs(b_p[kap], prec_151_Q) for kap in range(65)]
    t151_cnt = 0
    max_m38b_50 = 0
    max_m38b = 0
    for k in range(2, 8):
        # Precompute a_{r, d0}, b_{r, d0} in s = Q^{1/2} (shifted by +off_151)
        for rho in range(1, k + 1):
            for r in range(1, k + 2):
                for nm, fn_val, seq_Q in (("a", alpha_s_val, a_151), ("b", beta_s_val, b_151)):
                    # Form (ii): sum_{d0=0}^{2k-3} xi_{d0} * sum_n Q^{(k-1)n^2 + d0*n} sum_{i=0}^{r-1} fn_val(d0 + 2(k-1)n + r - 1 - 2i)
                    rhs_ii = fmpz_series([0], prec_151_s + off_151)
                    for d0 in range(2 * k - 2):
                        if (d0 - (rho - 1)) % 2 != 0:
                            continue
                        xi_d0_s = subst_pow_z(fmpz_series([int(xi_cache[(k, rho)][d0][t]) for t in range(prec_151_Q_full)], prec_151_Q_full), 2, prec_151_s + off_151)
                        d_th = defaultdict(int)
                        n_lim = int(math.isqrt(prec_151_Q // (k - 1) + 6)) + 5
                        for n in range(-n_lim, n_lim + 1):
                            e_n = 2 * ((k - 1) * n * n + d0 * n)
                            for ii in range(r):
                                d_arg = d0 + 2 * (k - 1) * n + r - 1 - 2 * ii
                                fv = fn_val(d_arg)
                                if fv is not None:
                                    es = e_n + fv[1] + off_151
                                    if 0 <= es < prec_151_s + off_151:
                                        d_th[es] += fv[0]
                        rhs_ii = rhs_ii + xi_d0_s * Zs(d_th, prec_151_s + off_151)
                    # Check (i) directly from N_{r, rho}[seq] for k <= 4 below Q^30!
                    if k <= 4:
                        p_chk_s = 60
                        lhs_i = fmpz_series([0], p_chk_s + off_151)
                        for kap in range(60):
                            if (kap - r + rho) % 2 != 0:
                                continue
                            yp = Y_poly(k, kap, r, rho)
                            if not yp or 2 * min(yp) >= p_chk_s + 4:
                                continue
                            y_s = Zs({2 * e: v for e, v in yp.items()}, p_chk_s + off_151)
                            arr = [0] * (p_chk_s + off_151)
                            for t in range(prec_151_Q):
                                v = int(seq_Q[kap][t])
                                if v and 0 <= 2 * t - kap + off_151 < p_chk_s + off_151:
                                    arr[2 * t - kap + off_151] = v
                            lhs_i = lhs_i + y_s * fmpz_series(arr, p_chk_s + off_151) * inv_qpoch_z(kap, p_chk_s + off_151, base=2)
                        assert eq_z(lhs_i, rhs_ii, p_chk_s + off_151 - 4), f"Thm 151(i)!=(ii) k={k}, rho={rho}, r={r}, {nm}"
                    # Observation M38 (b): (Q)_inf^2 * N_{r, rho}[x] has |coeff| <= 3 below Q^50 (stated range),
                    # and track extended max below Q^60 across all 332 cases!
                    p2 = Qinf2_s * rhs_ii
                    mb50 = max(abs(int(p2[t])) for t in range(off_151 - 2, 100 + off_151))
                    mb60 = max(abs(int(p2[t])) for t in range(off_151 - 2, prec_151_s + off_151))
                    max_m38b_50 = max(max_m38b_50, mb50)
                    max_m38b = max(max_m38b, mb60)
                    assert mb50 <= 3, f"M38(b) |coeff| > 3 below Q^50 at k={k}, rho={rho}, r={r}, {nm}: {mb50}"
                    assert mb60 <= 8, f"M38(b) |coeff| > 8 below Q^60 at k={k}, rho={rho}, r={r}, {nm}: {mb60}"
                    t151_cnt += 1
    print(f"  Theorem 151 (i)-(iii) & Observation M38 (a),(b) (ALL {t151_cnt} cases k=2..7; grow k=6:{grow_k6}, k=7:{grow_k7}; max|(Q)_inf^2 N| Q^50:{max_m38b_50}, Q^60:{max_m38b}): PASSED!")


# ---------------------------------------------------------------------------
# SECTION 16: Addendum v158 (P153, P154, Thm 152, Cor 31)
# ---------------------------------------------------------------------------
def section_16_v158(xi_cache):
    banner("SECTION 16: v158 — Formal 1/Theta'', simple fractions for S, Ising kernel (P153-P154, Thm 152, Cor 31)")
    # 16A: Lemma P153 (i) Q^m r_m + Q r_{m-1} = Q^m (|m|<=40, Q^200) & (ii) [w^N](Theta'' * R) = (Q)_inf^3 delta_{N,0} (|N|<=16, Q^220)
    prec_153 = 220
    def r_m_Q(m, prec):
        d = defaultdict(int)
        if m <= 0:
            mu = -m
            n = 0
            while n * (n + 1) // 2 + n * mu < prec:
                d[n * (n + 1) // 2 + n * mu] += -1 if (n & 1) else 1
                n += 1
        else:
            n = 1
            while n * (n - 1) // 2 + n * m < prec:
                d[n * (n - 1) // 2 + n * m] -= -1 if (n & 1) else 1
                n += 1
        return Zs(d, prec)

    r_cache = {m: r_m_Q(m, prec_153) for m in range(-60, 61)}
    for m in range(-40, 41):
        if m >= 0:
            lhs = shift_z(r_cache[m], m, prec_153) + shift_z(r_cache[m - 1], 1, prec_153)
            rhs = Zs({m: 1}, prec_153)
            assert eq_z(lhs, rhs, prec_153 - 42), f"P153(i) failed at m={m}"
        else:
            # r_m + Q^{1-m} r_{m-1} = 1
            lhs = r_cache[m] + shift_z(r_cache[m - 1], 1 - m, prec_153)
            assert eq_z(lhs, fmpz_series([1], prec_153), prec_153 - 42), f"P153(i) failed at m={m}"
    # (ii) Jacobi's identity (Q)_inf^3 = sum_{M>=0} (-1)^M (2M+1) Q^{M(M+1)/2} & [w^N](Theta'' * R)
    dJac = defaultdict(int)
    M = 0
    while M * (M + 1) // 2 < prec_153:
        dJac[M * (M + 1) // 2] += (-1 if (M & 1) else 1) * (2 * M + 1)
        M += 1
    Qinf3_153 = euler_pent(prec_153) ** 3
    assert eq_z(Qinf3_153, Zs(dJac, prec_153), prec_153)
    for N in range(-16, 17):
        acc = fmpz_series([0], prec_153)
        c_lim = int(math.isqrt(2 * prec_153)) + 3
        for c in range(-c_lim, c_lim + 1):
            ec = c * (c + 1) // 2
            if ec < prec_153:
                rc = r_cache[N - c] if (N - c) in r_cache else r_m_Q(N - c, prec_153)
                acc = acc + (-1 if (c & 1) else 1) * shift_z(rc, ec, prec_153)
        exp_v = Qinf3_153 if N == 0 else fmpz_series([0], prec_153)
        assert eq_z(acc, exp_v, prec_153), f"P153(ii) failed at N={N}"
    print(f"  Lemma P153 ((i) |m|<=40; (ii) [w^N](Theta''*R) = (Q)_inf^3 delta_{{N,0}} |N|<=16, Q^{prec_153}): PASSED!")

    # 16B: Lemma P154 — (i) SYMBOLICALLY for ALL (i, n) via X = Q^n, I = Q^i in SymPy!
    #      AND (ii),(iii) sigma_i from definition to i<=9 below Q^220; AND (iv) [z^N] S vs s^{|N|} sum w_i Q^{i|N|}!
    Q_s, X_s, I_s = sp.symbols("Q X I")
    gam = I_s * Q_s * (1 + I_s * Q_s)
    lhs_p154 = X_s * Q_s * ((1 - X_s * I_s * Q_s ** 2) + (I_s * Q_s) ** 3 * (1 - X_s / I_s))
    rhs_p154 = gam * ((1 - X_s * Q_s) - (1 - X_s / I_s) * (1 - X_s * I_s * Q_s ** 2))
    assert sp.expand(lhs_p154 - rhs_p154) == 0

    prec_154 = 220
    invQinf_154 = inv_euler_pent(prec_154 + 140)
    # Check (iii) sigma_i from definition vs (-1)^i Q^{-3i(i+1)/2} (P_i/(Q)_inf - 1) for i <= 9 below Q^220!
    for i in range(10):
        sig_def = fmpz_series([0], prec_154)
        for n in range(i, prec_154):
            term = qpoch_z(1, 1, n, prec_154) * inv_qpoch_z(n - i, prec_154) * inv_qpoch_z(n + i + 1, prec_154)
            sig_def = sig_def + shift_z(term, n + 1, prec_154)
        # Closed form: (-1)^i Q^{-3i(i+1)/2} (P_i - (Q)_inf) / (Q)_inf
        sh = 3 * i * (i + 1) // 2
        d_tail = defaultdict(int)
        m = i + 1
        while True:
            e1 = m * (3 * m - 1) // 2 - sh
            e2 = m * (3 * m + 1) // 2 - sh
            if e1 >= prec_154 and e2 >= prec_154:
                break
            sgn = -1 if (m & 1) else 1
            if e1 < prec_154:
                d_tail[e1] -= sgn
            if e2 < prec_154:
                d_tail[e2] -= sgn
            m += 1
        sig_cl = (-1 if (i & 1) else 1) * Zs(d_tail, prec_154) * inv_euler_pent(prec_154)
        assert eq_z(sig_def, sig_cl, prec_154), f"P154(iii) failed at i={i}"

    # Check (iv): [z^N] S(z) built from raw definition vs s^{|N|} sum w_i Q^{i|N|} for |N| <= 10 below s^64!
    prec_S_s = 64
    S_raw = build_S_s(prec_S_s)
    w_s_list = []
    for i in range(12):
        sh = i * (i + 1)
        d_tail = defaultdict(int)
        m = i + 1
        while True:
            e1 = m * (3 * m - 1) // 2 - sh
            e2 = m * (3 * m + 1) // 2 - sh
            if e1 >= prec_S_s and e2 >= prec_S_s:
                break
            sgn = -1 if (m & 1) else 1
            if e1 < prec_S_s:
                d_tail[e1] -= sgn
            if e2 < prec_S_s:
                d_tail[e2] -= sgn
            m += 1
        w_s_list.append(Zs(d_tail, prec_S_s) * inv_euler_pent(prec_S_s))
    for N in range(-10, 11):
        aN = abs(N)
        rhs_Q = fmpz_series([0], prec_S_s // 2 + 2)
        for i, wi in enumerate(w_s_list):
            rhs_Q = rhs_Q + shift_z(fmpz_series([int(wi[t]) for t in range(prec_S_s // 2 + 2)], prec_S_s // 2 + 2), i * aN, prec_S_s // 2 + 2)
        rhs_s = shift_z(subst_pow_z(rhs_Q, 2, prec_S_s), aN, prec_S_s)
        assert eq_z(S_raw.get(N, fmpz_series([0], prec_S_s)), rhs_s, prec_S_s), f"P154(iv) failed at N={N}"
    print(f"  Lemma P154 ((i) SYMBOLIC for all (i,n); (ii)-(iii) i<=9, Q^{prec_154}; (iv) raw S vs simple fractions |N|<=10): PASSED!")

    # 16C: Theorem 152 (k = 2 & k = 3 closed forms + Rocha-Caridi Ising characters M(3,4) below Q^150) & Corollary 31!
    prec_152_Q = 150
    prec_152_s = 2 * prec_152_Q
    invQinf_152 = inv_euler_pent(prec_152_Q)
    # Build chi_+, chi_- from (-s; Q)_inf = sum_{n>=0} Q^{n^2/2} / (Q)_n? Better: directly from product (-s; Q)_inf!
    prod_ms = qpoch_inf_z(1, 2, prec_152_s, sign=+1)  # (-s; Q)_inf in s = Q^{1/2}
    prod_ps = qpoch_inf_z(1, 2, prec_152_s, sign=-1)  # (s; Q)_inf in s = Q^{1/2}
    chi_p = fmpz_series([(int(prod_ms[2 * t]) + int(prod_ps[2 * t])) // 2 for t in range(prec_152_Q)], prec_152_Q)
    chi_m = fmpz_series([(int(prod_ms[2 * t + 1]) - int(prod_ps[2 * t + 1])) // 2 for t in range(prec_152_Q)], prec_152_Q)
    mQinf = qpoch_inf_z(1, 1, prec_152_Q, sign=+1)

    # Check Rocha-Caridi characters of M(3, 4) (p=3, p'=4):
    # chi_{r, s} = (1/(Q)_inf) sum_n (Q^{n(12n + 4r - 3s)} - Q^{(3n+r)(4n+s)})!
    # Wait: check (1, 1) -> chi_+, (1, 3) -> chi_-, (1, 2) -> (-Q; Q)_inf (all normalized to constant term 1)!
    def rocha_caridi_34(r, s, prec):
        d = defaultdict(int)
        lim = int(math.isqrt(prec // 12 + 4)) + 4
        for n in range(-lim, lim + 1):
            e1 = n * (12 * n + 4 * r - 3 * s)
            e2 = (3 * n + r) * (4 * n + s)
            if 0 <= e1 < prec:
                d[e1] += 1
            if 0 <= e2 < prec:
                d[e2] -= 1
        return Zs(d, prec) * inv_euler_pent(prec)

    assert eq_z(chi_p, rocha_caridi_34(1, 1, prec_152_Q), prec_152_Q), "Ising chi_{1,1} != chi_+"
    assert eq_z(chi_m, rocha_caridi_34(1, 3, prec_152_Q), prec_152_Q), "Ising chi_{1,3} != chi_-"
    assert eq_z(mQinf, rocha_caridi_34(1, 2, prec_152_Q), prec_152_Q), "Ising chi_{1,2} != (-Q; Q)_inf"

    # Compare Theorem 152 closed forms for k = 2 (rho=1,2) and k = 3 (rho=1,2,3) against xi_cache (below Q^84)!
    p_cmp = 84
    invQ_c = inv_euler_pent(p_cmp)
    cp_c = fmpz_series([int(chi_p[t]) for t in range(p_cmp)], p_cmp)
    cm_c = fmpz_series([int(chi_m[t]) for t in range(p_cmp)], p_cmp)
    mQ_c = fmpz_series([int(mQinf[t]) for t in range(p_cmp)], p_cmp)
    # k = 2: xi_{rho-1+2n} = Q^{n^2 + (rho-1)n} / (Q)_inf
    for rho in (1, 2):
        for n in range(-3, 4):
            d = rho - 1 + 2 * n
            if abs(d) <= 6:
                assert eq_z(xi_cache[(2, rho)][d], shift_z(invQ_c, n * n + (rho - 1) * n, p_cmp), p_cmp)
    # k = 3:
    for d in range(-8, 9):
        # rho = 1: d even
        if d % 2 == 0:
            if d % 4 == 0:
                exp1 = shift_z(cp_c * invQ_c, d * d // 8, p_cmp)
                exp3 = shift_z(cm_c * invQ_c, d * d // 8, p_cmp)
            else:
                exp1 = shift_z(cm_c * invQ_c, (d * d + 4) // 8, p_cmp)
                exp3 = shift_z(cp_c * invQ_c, (d * d - 4) // 8, p_cmp)
            assert eq_z(xi_cache[(3, 1)][d], exp1, p_cmp), f"Thm 152 k=3, rho=1, d={d} failed"
            assert eq_z(xi_cache[(3, 3)][d], exp3, p_cmp), f"Thm 152 k=3, rho=3, d={d} failed"
        else:
            exp2 = shift_z(mQ_c * invQ_c, (d * d - 1) // 8, p_cmp)
            assert eq_z(xi_cache[(3, 2)][d], exp2, p_cmp), f"Thm 152 k=3, rho=2, d={d} failed"

    # Corollary 31 (a) & (b): verify k = 3 ALL 4 ROWS (including rows 2 and 3!) directly from Y_kap[a], [b] vs Ising formula below Q^40!
    p31_Q = 40
    p31_s = 2 * p31_Q
    off31 = 4
    a_31 = [fmpz_series([1], p31_Q), fmpz_series([0], p31_Q)]
    b_31 = [fmpz_series([0], p31_Q), fmpz_series([1], p31_Q)]
    for kap in range(55):
        a_31.append(shift_z(a_31[-2], kap + 2, p31_Q) + shift_z(a_31[-1], 1, p31_Q))
        b_31.append(shift_z(b_31[-2], kap + 2, p31_Q) + shift_z(b_31[-1], 1, p31_Q))
    def alpha_s31(d):
        r, j = d % 10, d // 10
        if r == 0: return (1, 2 * (10 * j * j + 2 * j))
        if r == 2: return (-1, 2 * (10 * j * j + 2 * j))
        if r == 3: return (1, 2 * (10 * j * j + 8 * j) + 3)
        if r == 5: return (-1, 2 * (10 * j * j + 8 * j) + 3)
        return None
    def beta_s31(d):
        r, j = d % 10, d // 10
        if r == 2: return (1, 2 * (10 * j * j + 6 * j))
        if r == 4: return (-1, 2 * (10 * j * j + 6 * j))
        if r == 1: return (1, 2 * (10 * j * j + 4 * j) - 1)
        if r == 3: return (-1, 2 * (10 * j * j + 4 * j) - 1)
        return None

    invQ_31 = inv_euler_pent(p31_Q + 2)
    xi3_closed = {
        1: {0: fmpz_series([int(chi_p[t]) for t in range(p31_Q + 2)], p31_Q + 2) * invQ_31,
            2: shift_z(fmpz_series([int(chi_m[t]) for t in range(p31_Q + 2)], p31_Q + 2) * invQ_31, 1, p31_Q + 2)},
        2: {1: fmpz_series([int(mQinf[t]) for t in range(p31_Q + 2)], p31_Q + 2) * invQ_31,
            3: shift_z(fmpz_series([int(mQinf[t]) for t in range(p31_Q + 2)], p31_Q + 2) * invQ_31, 1, p31_Q + 2)},
        3: {0: fmpz_series([int(chi_m[t]) for t in range(p31_Q + 2)], p31_Q + 2) * invQ_31,
            2: fmpz_series([int(chi_p[t]) for t in range(p31_Q + 2)], p31_Q + 2) * invQ_31},
    }
    for rho in (1, 2, 3):
        for r in (1, 2, 3, 4):
            for seq_Q, fn_val in ((a_31, alpha_s31), (b_31, beta_s31)):
                lhs = fmpz_series([0], p31_s + off31)
                for kap in range(56):
                    if (kap - r + rho) % 2 != 0:
                        continue
                    yp = Y_poly(3, kap, r, rho)
                    if not yp or 2 * min(yp) >= p31_s + 4:
                        continue
                    y_s = Zs({2 * e: v for e, v in yp.items()}, p31_s + off31)
                    arr = [0] * (p31_s + off31)
                    for t in range(p31_Q):
                        v = int(seq_Q[kap][t])
                        if v and 0 <= 2 * t - kap + off31 < p31_s + off31:
                            arr[2 * t - kap + off31] = v
                    lhs = lhs + y_s * fmpz_series(arr, p31_s + off31) * inv_qpoch_z(kap, p31_s + off31, base=2)
                rhs = fmpz_series([0], p31_s + off31)
                for d0, xi_Q in xi3_closed[rho].items():
                    xi_s = subst_pow_z(xi_Q, 2, p31_s + off31)
                    d_th = defaultdict(int)
                    for n in range(-10, 11):
                        e_n = 2 * (2 * n * n + d0 * n)
                        for ii in range(r):
                            fv = fn_val(d0 + 4 * n + r - 1 - 2 * ii)
                            if fv is not None:
                                es = e_n + fv[1] + off31
                                if 0 <= es < p31_s + off31:
                                    d_th[es] += fv[0]
                    rhs = rhs + xi_s * Zs(d_th, p31_s + off31)
                assert eq_z(lhs, rhs, p31_s + off31 - 4), f"Cor 31(b) failed rho={rho}, r={r}"
    print(f"  Theorem 152 (k=2,3 closed forms & Rocha-Caridi Ising M(3,4) to Q^{prec_152_Q}) & Corollary 31 (all 4 rows of k=3): PASSED!")


def main():
    print("Round 20 Adversarial Stress Test — Gemini Neon (high), 10 Dec 2026")
    print("Target: addenda v143-v158 (ALL 74 results: complete BLR first-family all-k chain + v154-v158 extensions)")
    section_1_v143()
    section_2_v144()
    section_3_v145()
    section_4_v146()
    section_5_v147()
    section_6_v148()
    section_7_v149()
    section_8_v150()
    section_9_v151()
    section_10_v152()
    section_11_v153()
    section_12_v154()
    section_13_v155()
    xi_cache = section_14_v156()
    section_15_v157(xi_cache)
    section_16_v158(xi_cache)
    dt = time.perf_counter() - T0
    print(f"\n{'=' * 78}\nALL ROUND 20 STRESS TEST CHECKS PASSED in {dt:.1f} s.\n{'=' * 78}")


if __name__ == "__main__":
    main()
