"""Proofreading check of main.tex, Section 6 (Claude Opus 5.5, 23 Dec 2026; commit e1d7dc2).

Own code from the text; nothing imported from anc/. Series in Q are dicts {Fraction exponent: Fraction},
truncated above Q^T; z-Laurent series are dicts {z-exponent: series}. s = Q^{1/2}.

 1  Lemma 6.1 (sums over L of Q^{L^2/4} X_L(r,s)/(Q)_L), k <= 5.
 2  Lemma 6.2 (i) the polynomial form of V; (ii), (iii) the rows k and k+1; (iv) the order bound; and (6.?) the
    symmetries X_L(-r,-s) = X_L(r,s), X_L(r,-s) = -Q^{-rs} X_L(r,s).
 3  Lemma 6.4 (i)-(iii): moments from Theta and H_kappa, the expansion of z^N + z^{-N}, the coefficients of G.
 4  Lemma 6.5: the product of two theta series, coefficient by coefficient in z, k <= 4; exponents of B_beta.
 5  Lemma 6.6 (i), (iii) and Theorem 6.8 from the lattice values (double sums of (2.8), relation (2.9)) and
    from Theorem 2.2 (second statement), k <= 3.
 6  Lemma 6.7 (folding) against the cone sums (2.4), k <= 4, all l, 0 <= j <= k.
 Proposition 6.3 is not tested here for general alpha; its three special cases together with Theorem 6.8 are
 Corollary 6.9, which check_sections_1_4_opus.py tests as part of Theorem 2.6 (rule summed from Definition 2.3).
"""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
import sys

T = 16
fails = 0
def report(name, ok, extra=""):
    global fails
    print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
    fails += (not ok)

def tr(a, t=None):
    t = T if t is None else t
    return {e: c for e, c in a.items() if c != 0 and e <= t}
def add(*args):
    r = {}
    for a in args:
        for e, c in a.items():
            r[e] = r.get(e, 0) + c
    return {e: c for e, c in r.items() if c != 0}
def neg(a): return {e: -c for e, c in a.items()}
def sc(a, x): return {e: c * x for e, c in a.items() if c * x != 0}
def sh(a, k): return {e + k: c for e, c in a.items()}
def mul(a, b, t=None):
    t = T if t is None else t
    r = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            if e1 + e2 <= t:
                r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c != 0}
def flip(a): return {-e: c for e, c in a.items()}
ONE = {Fr(0): Fr(1)}
def mono(e, c=1): return {Fr(e): Fr(c)}
def eq(a, b, t=None): return tr(add(a, neg(b)), t) == {}

@lru_cache(None)
def poch_t(n):
    r = dict(ONE)
    for i in range(1, n + 1):
        r = mul(r, {Fr(0): Fr(1), Fr(i): Fr(-1)}, 10 ** 6)
    return tuple(r.items())
def poch(n): return dict(poch_t(n))
@lru_cache(None)
def ipoch_t(n, t):
    # 1/(Q)_n as power series to Q^t
    r = {0: Fr(1)}
    for i in range(1, n + 1):
        # multiply by 1/(1-Q^i)
        nr = dict(r)
        for e in range(i, t + 1):
            nr[e] = nr.get(e, 0) + nr.get(e - i, 0)
        r = nr
    return tuple((Fr(e), c) for e, c in r.items() if c)
def ipoch(n, t=None):
    t = T if t is None else t
    return dict(ipoch_t(n, int(t) + 1))
def ipinf(t=None):
    return ipoch(int((T if t is None else t)) + 2, t)
@lru_cache(None)
def gb_t(A, B):
    if B < 0 or B > A or A < 0:
        return ()
    if B == 0 or B == A:
        return ((Fr(0), Fr(1)),)
    r = add(dict(gb_t(A - 1, B - 1)), sh(dict(gb_t(A - 1, B)), Fr(B)))
    return tuple(r.items())
def gb(A, B): return dict(gb_t(A, B))

def X(k, L, r, s):
    if (L - r + s) % 2:
        return {}
    res = {}
    for j in range(-L - 4, L + 5):
        res = add(res, sh(gb(L, (L - r + s) // 2 - (k + 1) * j), Fr(j * (k * (k + 1) * j + (k + 1) * r - k * s))))
        res = add(res, neg(sh(gb(L, (L - r - s) // 2 - (k + 1) * j), Fr((k * j + r) * ((k + 1) * j + s)))))
    return res
def Nfun(k, rho, sig, t=None):
    t = T if t is None else t
    K = k + 1; pp = 2 * K - 1
    res = {}
    for n in range(-40, 41):
        e1 = n * (K * pp * n + pp * rho - K * sig)
        e2 = (K * n + rho) * (pp * n + sig)
        if e1 <= t:
            res = add(res, mono(e1))
        if e2 <= t:
            res = add(res, mono(e2, -1))
    return res
def Cmat(k, l, rho, t=None):
    return sc(sh(mul(Nfun(k, rho, 2 * l, t), ipinf(t), t), Fr((l - rho) ** 2 + l - 1, 2)), (-1) ** ((l - rho) % 2))
def V(k, kap, r, rho):
    if (kap - r + rho) % 2:
        return {}
    return sh(flip(X(k, kap, r, rho)), Fr(kap * kap - (rho - r) ** 2, 4))
def cone(p, pp, alpha, beta, t=None):
    t = T if t is None else t
    c = Fr(alpha * alpha, 8 * p) - Fr(beta * beta, 8 * pp)
    res = {}
    R = 3 * (int(t) + 6)
    for n in range(-R, R + 1):
        Xv = 2 * p * n + alpha
        for nu in range(-R, R + 1):
            Y = 2 * pp * nu + beta
            if abs(Xv) > abs(Y):
                continue
            e = Fr(Y * Y, 8 * pp) - Fr(Xv * Xv, 8 * p) + c
            if e <= t:
                w = Fr(1, 2) if abs(Xv) == abs(Y) else Fr(1)
                res[e] = res.get(e, 0) + w * (-1) ** ((n + nu) % 2)
    return {e: v for e, v in res.items() if v}

# z-series
def zadd(*args):
    r = {}
    for a in args:
        for d, ser in a.items():
            r[d] = add(r.get(d, {}), ser)
    return {d: s_ for d, s_ in r.items() if s_}
def zmul(a, b, t=None):
    r = {}
    for d1, s1 in a.items():
        for d2, s2 in b.items():
            p_ = mul(s1, s2, t)
            if p_:
                r[d1 + d2] = add(r.get(d1 + d2, {}), p_)
    return {d: s_ for d, s_ in r.items() if s_}

def main():
    # 1
    ok1 = True
    for k in range(2, 6):
        for r in range(1, k + 1):
            for s_ in range(1, k + 1):
                lhs = {}
                for L in range(0, 2 * T + 4):
                    if (L - r + s_) % 2:
                        continue
                    if Fr(L * L, 4) > T + 1:
                        break
                    lhs = add(lhs, mul(sh(X(k, L, r, s_), Fr(L * L, 4)), ipoch(L)))
                rhs = sh(mul(Nfun(k, s_, 2 * r), ipinf()), Fr((r - s_) ** 2, 4))
                ok1 &= eq(lhs, rhs)
    report("1 Lemma 6.1, k <= 5, all 1 <= r, s <= k", ok1)

    # 2
    ok2 = ok2s = ok2iv = True
    for k in range(1, 6):
        K = k + 1
        for L in range(0, 9):
            for r in range(-3, k + 3):
                for s_ in range(-3, k + 3):
                    if (L - r + s_) % 2:
                        continue
                    ok2s &= X(k, L, -r, -s_) == X(k, L, r, s_)
                    ok2s &= X(k, L, r, -s_) == neg(sh(X(k, L, r, s_), Fr(-r * s_)))
        for kap in range(0, 9):
            for rho in range(1, k + 1):
                for r in range(-2, k + 3):
                    if (kap - r + rho) % 2:
                        continue
                    form = {}
                    for j in range(-kap - 3, kap + 4):
                        form = add(form, sh(gb(kap, (kap - r + rho) // 2 - K * j), Fr(K * j * j - rho * j)))
                        if (kap - r - rho) % 2 == 0:
                            form = add(form, neg(sh(gb(kap, (kap - r - rho) // 2 - K * j), Fr(K * j * j + rho * j))))
                    v = V(k, kap, r, rho)
                    ok2 &= v == form and all(e.denominator == 1 and e >= 0 for e in v)
                # (ii)
                if (kap - k + rho) % 2 == 0:
                    ok2 &= V(k, kap, k, rho) == sh(V(k, kap, 1, k + 1 - rho), Fr(k - rho - kap, 2))
                # (iii)
                if kap == 0:
                    ok2 &= V(k, 0, k + 1, rho) == {}
                elif (kap - k - 1 + rho) % 2 == 0:
                    ok2 &= V(k, kap, k + 1, rho) == sh(mul(add(ONE, mono(kap, -1)), V(k, kap - 1, 1, k + 1 - rho), 10 ** 6), Fr(k + 1 - rho - kap, 2))
                # (iv)
                v = V(k, kap, 1, rho)
                if v:
                    ok2iv &= min(v) >= Fr(kap - rho + 1, 4)
    report("2 the symmetries of X_L(r,s) (all r, s in [-3, k+2])", ok2s)
    report("2 Lemma 6.2 (i), (ii), (iii), k <= 5, kappa <= 8", ok2)
    report("2 Lemma 6.2 (iv): ord V_kappa(1,rho) >= (kappa - rho + 1)/4", ok2iv)

    # 3 moments: Theta = (Q)_inf (z^2)_inf (z^{-2})_inf, by Jacobi triple product as a z-series:
    # (Q)(z^2)(Q/z^2) ... we compute Theta directly by its definition: (z^2;Q)_inf (z^{-2};Q)_inf (Q)_inf
    TT = T
    def theta_z():
        th = {0: dict(ONE)}
        for i in range(0, TT + 1):
            th = zmul(th, {0: dict(ONE), 2: sc(mono(i), -1)}, TT)
            th = zmul(th, {0: dict(ONE), -2: sc(mono(i), -1)}, TT)
            if i >= 1:
                th = zmul(th, {0: add(ONE, mono(i, -1))}, TT)
        return th
    Th = theta_z()
    def Hk(kap):
        return {kap - 2 * m: gb(kap, m) for m in range(kap + 1)}
    def mom(N, kap):
        Hz = Hk(kap)
        r = {}
        for d, ser in Hz.items():
            r = add(r, mul(Th.get(-(d + N), {}), ser))
        return tr(r, TT)
    ok3 = True
    for kap in range(0, 7):
        for N in range(-8, 9):
            m_ = mom(N, kap)
            if (N - kap) % 2 or abs(N) < kap:
                ok3 &= m_ == {}
            if abs(N) == kap:
                ok3 &= eq(m_, poch(kap) if kap >= 1 else mono(0, 2), TT)
            ok3 &= m_ == mom(-N, kap)
    # (ii)
    for N in range(-6, 7):
        tot = {}
        for kap in range(0, abs(N) + 1):
            m_ = mom(N, kap)
            for d, ser in Hk(kap).items():
                tot[d] = add(tot.get(d, {}), mul(mul(m_, ser), ipoch(kap)))
        tot = {d: tr(s_, TT - 2) for d, s_ in tot.items() if tr(s_, TT - 2)}
        exp = {N: dict(ONE)} if N != 0 else {0: mono(0, 2)}
        if N != 0:
            exp = {N: dict(ONE), -N: dict(ONE)}
        ok3 &= tot == exp
    # (iii)
    for k in (2, 3):
        K = k + 1
        for r in range(-1, k + 3):
            for rho in range(1, k + 1):
                th_p = {}; th_m = {}
                for j in range(-6, 7):
                    th_p = zadd(th_p, {rho - 2 * K * j: mono(K * j * j - rho * j)})
                    th_m = zadd(th_m, {-rho - 2 * K * j: mono(K * j * j + rho * j)})
                G = zmul({-r: dict(ONE), r: sc(ONE, -1)} if r != 0 else {}, zadd(th_p, {d: neg(s_) for d, s_ in th_m.items()}), 10 ** 6)
                for N in range(-7, 8):
                    lhs = {}
                    for kap in range(0, abs(N) + 1):
                        lhs = add(lhs, mul(mul(V(k, kap, r, rho), mom(N, kap)), ipoch(kap)))
                    ok3 &= eq(lhs, G.get(N, {}), 8)
                    ok3 &= eq(G.get(N, {}), G.get(-N, {}), 40)
    report("3 Lemma 6.4 (i)-(iii) (moments, expansion, coefficients of G and its symmetry)", ok3)

    # 4 Lemma 6.5
    ok4 = okb = True
    for k in range(1, 5):
        K = k + 1; pp = 2 * K - 1
        for l in range(1, k + 1):
            beta = pp - 2 * l
            def bb(m):
                if (m + 1 - l) % pp and (m + 1 + l) % pp:
                    return {}
                e = Fr(m * (m + 2), 2 * pp) + Fr((pp - 2) ** 2 - beta ** 2, 8 * pp)
                return mono(e, (-1) ** ((m // pp) % 2))
            B = {}
            for m in range(-12 * pp, 12 * pp):
                b_ = bb(m)
                if b_:
                    e = next(iter(b_))
                    okb &= (2 * e).denominator == 1 and e >= 0
                    if e <= T:
                        B = zadd(B, {-m: b_})
            J = {}
            for n in range(-12, 13):
                if Fr(n * n, 2) <= T:
                    J = zadd(J, {n: mono(Fr(n * n, 2), (-1) ** (n % 2))})
            rhs = zmul({-1: mono(0, -1)}, zmul(J, B, T), T)
            lhs = {}
            for rho in range(1, k + 1):
                th = {}
                for j in range(-8, 9):
                    th = zadd(th, {rho - 2 * K * j: mono(K * j * j - rho * j)}, {-rho - 2 * K * j: mono(K * j * j + rho * j, -1)})
                coef = sc(sh(Nfun(k, rho, 2 * l), Fr((l - rho) ** 2 + l - 1, 2)), (-1) ** ((l - rho) % 2))
                lhs = zadd(lhs, zmul({0: coef}, th, T))
            for d in range(-10, 11):
                ok4 &= eq(lhs.get(d, {}), rhs.get(d, {}), T - 2)
    report("4 Lemma 6.5: exponents of B_beta non-negative half-integers", okb)
    report("4 Lemma 6.5: the identity, coefficients of z^d for |d| <= 10, k <= 4", ok4)

    # lattice values
    TT2 = T + 20
    u0 = {}; um1 = {}
    for i in range(TT2 + 2):
        for j in range(TT2 + 2 - i):
            if i + j + 1 <= TT2:
                u0 = add(u0, sh(mul(gb(i + j, i), poch(i + j), TT2), Fr(i + j + 1)))
            if 1 <= i + j <= TT2:
                um1 = add(um1, sh(mul(gb(i + j, i), poch(i + j - 1), TT2), Fr(i + j)))
    u0 = tr(sc(u0, Fr(1, 2)), TT2)
    um1 = tr(sh(sc(add(ONE, neg(um1)), Fr(-1, 2)), Fr(1)), TT2)
    U = {0: u0, -1: um1}
    for j in range(1, 30):
        U[j] = tr(add(ONE, neg(sh(U[j - 1], Fr(j - 1))), sh(U[j - 2], Fr(j - 2))), TT2)
    for kap in range(2, 60):
        U[-kap] = tr(add(sh(add(U[2 - kap], neg(ONE)), Fr(kap)), sh(U[1 - kap], Fr(1))), TT2)

    # 5 Theorem 2.2 second statement and Lemma 6.6, Theorem 6.8
    def Ez(t):
        E = {}
        for a in range(0, 2 * t + 2):
            for b in range(0, 2 * t + 2 - a):
                if Fr(a + b, 2) <= t:
                    E = zadd(E, {a - b: mul(mono(Fr(a + b, 2)), mul(ipoch(a, t), ipoch(b, t), t), t)})
        return E
    Ez_ = Ez(T)
    ok5a = True
    for kap in range(0, 6):
        # -1/2 s^kappa CT[Theta E H_kappa L(sz)]
        Lz = {}
        for n in range(1, 2 * T + 2):
            g = {}
            for b in range(n):
                g = add(g, mono(b * (n - 1 - b)))
            if Fr(n, 2) <= T:
                Lz = zadd(Lz, {n: sh(g, Fr(n, 2))})
        prod_ = zmul(zmul(zmul(Th, Ez_, T), {d: s_ for d, s_ in Hk(kap).items()}, T), Lz, T)
        val = sh(sc(prod_.get(0, {}), Fr(-1, 2)), Fr(kap, 2))
        ok5a &= eq(val, U[-kap], T - 2)
    report("5 Theorem 2.2 second statement (from [K1]) for kappa <= 5", ok5a)
    ok5 = True
    for k in (1, 2, 3):
        K = k + 1; p = 2 * K + 1; pp = 2 * K - 1
        for l in range(1, k + 1):
            beta = pp - 2 * l
            for r in range(1, k + 2):
                tot = {}
                for rho in range(1, k + 1):
                    Nr = {}
                    for kap in range(0, 4 * T):
                        v = V(k, kap, r, rho)
                        if not v:
                            continue
                        if min(v) - Fr(kap, 2) + kap > T + 2:
                            continue
                        Nr = add(Nr, mul(mul(sh(v, Fr(-kap, 2)), ipoch(kap), T + 4), U[-kap], T + 4))
                    tot = add(tot, mul(Cmat(k, l, rho, T + 4), Nr, T + 4))
                rhs = neg(sh(cone(p, pp, 2 * k + 3 - 2 * r, 2 * k + 1 - 2 * l, T + 4), Fr(r - 1, 2)))
                ok5 &= eq(tot, rhs, T - 2)
    report("5 Theorem 6.8 from the lattice values, k <= 3, 1 <= r <= k+1, all l", ok5)

    # 6 folding
    ok6 = True
    for k in range(1, 5):
        K = k + 1; p = 2 * K + 1; pp = 2 * K - 1
        for l in range(1, k + 1):
            beta = pp - 2 * l
            def bb(m):
                if (m + 1 - l) % pp and (m + 1 + l) % pp:
                    return {}
                e = Fr(m * (m + 2), 2 * pp) + Fr((pp - 2) ** 2 - beta ** 2, 8 * pp)
                return mono(e, (-1) ** ((m // pp) % 2))
            for j in range(0, k + 1):
                alpha = pp - 2 * j
                rhs = {}
                for a in range(0, 3 * T):
                    for b in range(0, 3 * T):
                        n = a + b + 1
                        base = Fr(a * b) + Fr(n, 2)
                        if base > T + 30:
                            continue
                        rhs = add(rhs, sh(add(bb(n + j), neg(bb(n - j - 2))), base))
                lhs = sh(sc(cone(p, pp, alpha, beta, T + 4), 2), Fr(j, 2))
                ok6 &= eq(lhs, rhs, T)
    report("6 Lemma 6.7 (folding) against (2.4), k <= 4, all l, 0 <= j <= k", ok6)

    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    return fails

if __name__ == "__main__":
    sys.exit(main())
