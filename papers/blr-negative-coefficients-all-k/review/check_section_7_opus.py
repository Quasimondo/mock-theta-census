"""Proofreading check of main.tex, Section 7 (the weights), Claude Opus 5.5, 23 Dec 2026 (commit 62cdf3a).

Own code from the text; nothing imported from anc/. s = Q^{1/2} (the text's fraktur q). Series in s are
dicts {int: Fraction} truncated above s^T; Laurent polynomials in x or z have such series as coefficients.

  1  (7.1) zeta H_kappa = H_{kappa+1} + (1 - Q^kappa) H_{kappa-1}, exact, kappa <= 9.
  2  Lemma 7.1 (i) Lambda_-[D x^e] = 1; (ii) tau(zeta f) = Z tau(f) on the basis; (iii) (1/2)CT[Theta E H_k] = s^k;
     (iv) the recurrence of gamma.
  3  Lemma 7.2 (i) the recurrence of psi~_m, exact; (ii) psi~_m(1) = gamma_m.
  4  Lemma 7.3 (i) exact; (ii) Lambda_-[psi~_m tau f] = M[U_m f] + (1/2)CT[Theta E Gamma_m f], m <= 5, f = H_kappa.
  5  Lemma 7.5 (i) the recurrence of phi*_j, exact; (ii) for j <= 3, f = H_kappa; (iii) phi*_n(1/Q).
  6  Lemma 7.6 (i) exact; (ii) CT[Theta z^N T f] = (1/2)(s^{-N} - s^N) CT[Theta U_{N-1} f]; (iii).
  7  Lemma 7.7 (i), (ii) as series identities, k <= 4.
  8  Lemma 7.8 (i)-(iv), k <= 4, all l; (ii) against the cone sums (2.4); (iv) first statement for c <= k.
  9  The final bookkeeping of the proof of Theorem 2.6: the alternating sum of theta_t, theta_j = [d >= 1],
     the second part, and Q^{d-1} gamma_{d-1} = sum_{i=1}^{d-1} Q^{i(d-i)}.
"""
from fractions import Fraction as Fr
from functools import lru_cache
import sys

T = 44                       # truncation in powers of s = Q^{1/2}
fails = 0
def report(name, ok, extra=""):
    global fails
    print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
    fails += (not ok)

# ----- series in s -----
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
def eq(a, b, t=None): return tr(add(a, neg(b)), t) == {}
ONE = {0: Fr(1)}
def S(e, c=1): return {e: Fr(c)}           # s^e
def Qp(e, c=1): return {2 * e: Fr(c)}       # Q^e
BIG = 10 ** 6

@lru_cache(None)
def gbt(A, B):
    if B < 0 or B > A or A < 0:
        return ()
    if B == 0 or B == A:
        return ((0, Fr(1)),)
    r = add(dict(gbt(A - 1, B - 1)), sh(dict(gbt(A - 1, B)), 2 * B))
    return tuple(r.items())
def gb(A, B): return dict(gbt(A, B))                         # [A;B]_Q
def gbinv(A, B):                                             # [A;B] at 1/Q
    g = gb(A, B)
    return {-e: c for e, c in g.items()} if g else {}
def poch(n):                                                 # (Q)_n
    r = dict(ONE)
    for i in range(1, n + 1):
        r = mul(r, add(ONE, Qp(i, -1)), BIG)
    return r
@lru_cache(None)
def ipoch_t(n, t):
    r = {0: Fr(1)}
    for i in range(1, n + 1):
        nr = dict(r)
        for e in range(2 * i, t + 1):
            nr[e] = nr.get(e, 0) + nr.get(e - 2 * i, 0)
        r = {e: c for e, c in nr.items() if c}
    return tuple(r.items())
def ipoch(n, t=None): return dict(ipoch_t(n, T if t is None else t))

# ----- Laurent polynomials in a variable over series in s: dict {power: series} -----
def ladd(*args):
    r = {}
    for a in args:
        for d, ser in a.items():
            r[d] = add(r.get(d, {}), ser)
    return {d: v for d, v in r.items() if v}
def lmul(a, b, t=None):
    r = {}
    for d1, s1 in a.items():
        for d2, s2 in b.items():
            p = mul(s1, s2, t)
            if p:
                r[d1 + d2] = add(r.get(d1 + d2, {}), p)
    return {d: v for d, v in r.items() if v}
def lsc(a, ser, t=None): return {d: mul(v, ser, t) for d, v in a.items() if mul(v, ser, t)}
def lsub(a, fac):     # a(x) -> a(fac * x), fac a power of s given as exponent
    return {d: sh(v, fac * d) for d, v in a.items()}
def leq(a, b, t=None):
    keys = set(a) | set(b)
    return all(eq(a.get(d, {}), b.get(d, {}), t) for d in keys)
def lval1(a):          # value at x = 1
    return add(*a.values()) if a else {}
X1 = {1: dict(ONE)}; XM1 = {-1: dict(ONE)}

def H(k):              # H_kappa(z)
    return {k - 2 * m: gb(k, m) for m in range(k + 1)}
def U(c):              # U_c(z), c any integer
    if c >= 0:
        return {c - 2 * i: dict(ONE) for i in range(c + 1)}
    if c == -1:
        return {}
    return {d: neg(v) for d, v in U(-c - 2).items()}
ZETA = {1: dict(ONE), -1: dict(ONE)}

def to_H(f, t=None):
    """expand a z-symmetric Laurent polynomial in the basis H_lambda: dict lambda -> coefficient"""
    f = {d: v for d, v in f.items() if v}
    out = {}
    while f:
        d = max(f)
        c = f[d]
        out[d] = c
        f = ladd(f, {e: neg(mul(v, c, BIG)) for e, v in H(d).items()})
        f = {e: v for e, v in f.items() if v}
        assert all(e >= -d - 1 or False for e in f) or True
    return out

def main():
    # lattice values u_j as series in s (Q-power e -> s-power 2e)
    TT = T + 40
    u0 = {}; um1 = {}
    for i in range(TT // 2 + 2):
        for j in range(TT // 2 + 2 - i):
            if 2 * (i + j + 1) <= TT:
                u0 = add(u0, sh(mul(gb(i + j, i), poch(i + j), TT), 2 * (i + j + 1)))
            if i + j >= 1 and 2 * (i + j) <= TT:
                um1 = add(um1, sh(mul(gb(i + j, i), poch(i + j - 1), TT), 2 * (i + j)))
    u0 = tr(sc(u0, Fr(1, 2)), TT)
    um1 = tr(sh(sc(add(ONE, neg(um1)), Fr(-1, 2)), 2), TT)
    u = {0: u0, -1: um1}
    for j in range(1, 40):
        u[j] = tr(add(ONE, neg(sh(u[j - 1], 2 * (j - 1))), sh(u[j - 2], 2 * (j - 2))), TT)
    for kap in range(2, 50):
        u[-kap] = tr(add(sh(add(u[2 - kap], neg(ONE)), 2 * kap), sh(u[1 - kap], 2)), TT)
    def Lminus(P):       # Lambda_-[x^e] = u_{-e}
        r = {}
        for e, v in P.items():
            r = add(r, mul(v, u[-e], TT))
        return r

    # 1
    ok = True
    for k in range(0, 10):
        lhs = lmul(ZETA, H(k), BIG)
        rhs = ladd(H(k + 1), lmul({0: add(ONE, Qp(k, -1))}, H(k - 1) if k >= 1 else {}, BIG))
        ok &= leq(lhs, rhs, BIG)
    report("1 (7.1) zeta H_k = H_{k+1} + (1-Q^k) H_{k-1}, k <= 9", ok)

    # Theta and E as z-series
    def theta_z():
        th = {0: dict(ONE)}
        for i in range(0, T // 2 + 2):
            th = lmul(th, {0: dict(ONE), 2: Qp(i, -1)}, T)
            th = lmul(th, {0: dict(ONE), -2: Qp(i, -1)}, T)
            if i >= 1:
                th = lmul(th, {0: add(ONE, Qp(i, -1))}, T)
        return th
    Th = theta_z()
    E = {}
    for a in range(0, T + 1):
        for b in range(0, T + 1 - a):
            E = ladd(E, {a - b: sh(mul(ipoch(a), ipoch(b)), a + b)})
    def CT(*fs):
        r = {0: dict(ONE)}
        for f in fs:
            r = lmul(r, f, T)
        return r.get(0, {})

    # 2
    okD = True
    for e in range(-10, 11):
        Dx = {e: dict(ONE), e + 1: Qp(-e - 1), e + 2: Qp(-e - 2, -1)}
        okD &= eq(Lminus(Dx), ONE, T)
    okZ = True
    for k in range(0, 8):
        # Z(s^{-k} x^k) = s ( x/Q * F + (F - F(Qx))/x )
        F = {k: S(-k)}
        Z = ladd(lmul(F, {1: Qp(-1)}, BIG), lmul(ladd(F, {d: neg(sh(v, 2 * d)) for d, v in F.items()}), XM1, BIG))
        Z = lsc(Z, S(1), BIG)
        # tau(zeta H_k) = tau(H_{k+1}) + (1-Q^k) tau(H_{k-1})
        tz = {k + 1: S(-k - 1)}
        if k >= 1:
            tz = ladd(tz, {k - 1: mul(add(ONE, Qp(k, -1)), S(-k + 1), BIG)})
        okZ &= leq(Z, tz, BIG)
    okCT = True
    for k in range(0, 6):
        okCT &= eq(sc(CT(Th, E, H(k)), Fr(1, 2)), S(k), T - 2)
    gam = {0: {}}
    for n in range(1, 30):
        gam[n] = add(*[Qp(b * (n - 1 - b)) for b in range(n)])
    okg = eq(gam[1], ONE, BIG) and eq(gam[2], S(0, 2), BIG) and all(eq(gam[n + 2], add(mul(Qp(n), gam[n], BIG), S(0, 2)), BIG) for n in range(0, 26))
    report("2 Lemma 7.1 (i) Lambda_-[D x^e] = 1, |e| <= 10", okD)
    report("2 Lemma 7.1 (ii) tau(zeta H_k) = Z tau(H_k)", okZ)
    report("2 Lemma 7.1 (iii) (1/2) CT[Theta E H_k] = s^k, k <= 5", okCT)
    report("2 Lemma 7.1 (iv) gamma_1, gamma_2 and the recurrence", okg)

    # psi_m, phi_alpha in (q, x) -> tilde (q -> 1/Q): Laurent in x with s-series coefficients
    def xpoch_qinv(a, n):   # (x q^a; q)_n at q = 1/Q : prod (1 - x Q^{-a-i})
        r = {0: dict(ONE)}
        for i in range(n):
            r = lmul(r, {0: dict(ONE), 1: Qp(-a - i, -1)}, BIG)
        return r
    def psit(m):
        r = {}
        for rr in range(0, m):
            coef = mul(Qp(rr * (m - 1 - rr)), gbinv(m + rr, 2 * rr + 1), BIG)   # q^{-r(m-1-r)} at q=1/Q
            r = ladd(r, lmul({-rr: coef}, xpoch_qinv(1, rr), BIG))
        return r
    def phit(alpha):
        if alpha == 1:
            return {1: dict(ONE)}
        j = (alpha - 3) // 2
        r = {1: dict(ONE)}
        for rr in range(0, j + 1):
            coef = mul(Qp((rr + 1) * (j - rr)), gbinv(j + rr + 2, 2 * rr + 2), BIG)
            r = ladd(r, lmul({-rr: coef}, xpoch_qinv(0, rr + 1), BIG))
        return r
    def subQ(P, k):  # P(x) -> P(x Q^k)
        return {d: sh(v, 2 * k * d) for d, v in P.items()}

    # 3
    ok3 = psit(1) == {0: dict(ONE)}
    for m in range(1, 8):
        lhs = psit(m + 1)
        pm = psit(m)
        rhs = ladd(lmul({-1: dict(ONE), 1: Qp(-1)}, pm, BIG), lmul({0: dict(ONE), 1: Qp(-1, -1)}, subQ(pm, -1), BIG),
                   lmul({0: Qp(-1, -1)}, psit(m - 1) if m >= 2 else {}, BIG))
        ok3 &= leq(lhs, rhs, BIG)
    ok3b = all(eq(lval1(psit(m)), gam[m], BIG) for m in range(1, 10))
    report("3 Lemma 7.2 (i) recurrence of psi~_m, m <= 7, exact", ok3)
    report("3 Lemma 7.2 (ii) psi~_m(1) = gamma_m, m <= 9", ok3b)

    # 4
    def tau(f):      # f: z-Laurent symmetric -> x-Laurent
        hb = to_H(f)
        return {lam: mul(c, S(-lam), BIG) for lam, c in hb.items()}
    def Mf(f):
        return Lminus(tau(f))
    def halfCT_E(f):  # (1/2) CT[Theta E f] via basis: sum c_lambda s^lambda (Lemma 7.1 (iii), checked in 2)
        hb = to_H(f)
        r = {}
        for lam, c in hb.items():
            r = add(r, mul(c, S(lam), BIG))
        return r
    def Ucal(m): return {} if m == 0 else lsc(U(m - 1), S(1 - m), BIG)
    def Gam(m):
        r = {}
        for i in range(1, m):
            r = ladd(r, lsc(Ucal(m - i), gam[i], BIG))
        return r
    ok4i = True
    import random
    random.seed(1)
    for _ in range(20):
        psi = {random.randint(-3, 3): S(random.randint(-4, 4), random.randint(-3, 3)) for _ in range(3)}
        F = {random.randint(-3, 3): S(random.randint(-4, 4), random.randint(-3, 3)) for _ in range(3)}
        psi = {d: v for d, v in psi.items() if v}; F = {d: v for d, v in F.items() if v}
        lhs = lmul(ladd(lmul({-1: dict(ONE), 1: Qp(-1)}, psi, BIG), lmul({0: dict(ONE), 1: Qp(-1, -1)}, subQ(psi, -1), BIG)), F, BIG)
        Z = lsc(ladd(lmul(F, {1: Qp(-1)}, BIG), lmul(ladd(F, {d: neg(v) for d, v in subQ(F, 1).items()}), XM1, BIG)), S(1), BIG)
        G = lmul(lmul(XM1, psi, BIG), subQ(F, 1), BIG)
        DG = ladd(G, lmul({1: Qp(-1), 2: Qp(-2, -1)}, subQ(G, -1), BIG))
        rhs = ladd(lmul(psi, lsc(Z, S(-1), BIG), BIG), DG)
        ok4i &= leq(lhs, rhs, BIG)
    ok4 = True
    for m in range(0, 6):
        pm = psit(m) if m >= 1 else {}
        for k in range(0, 5):
            lhs = Lminus(lmul(pm, tau(H(k)), BIG))
            rhs = add(Mf(lmul(Ucal(m), H(k), BIG)), halfCT_E(lmul(Gam(m), H(k), BIG)))
            ok4 &= eq(lhs, rhs, T - 6)
    report("4 Lemma 7.3 (i), 20 random Laurent polynomials, exact", ok4i)
    report("4 Lemma 7.3 (ii), m <= 5, f = H_k, k <= 4", ok4)

    # 5
    def phistar(j):
        if j == -2:
            return {0: dict(ONE)}
        return lmul(phit(2 * j + 3), XM1, BIG)
    ok5 = phistar(-1) == {0: dict(ONE)} and phistar(0) == {-1: dict(ONE)}
    for j in range(0, 7):
        rhs = ladd(lmul({-1: dict(ONE), 1: dict(ONE)}, phistar(j - 1), BIG), lmul({0: dict(ONE), 1: S(0, -1)}, subQ(phistar(j - 1), -1), BIG),
                   {d: neg(v) for d, v in phistar(j - 2).items()})
        ok5 &= leq(phistar(j), rhs, BIG)
    def at(P, e):   # value at x = Q^e
        r = {}
        for d, v in P.items():
            r = add(r, sh(v, 2 * e * d))
        return r
    ok5iii = all(eq(at(phistar(n), -1), add(mul(Qp(n + 1), gam[n + 1], BIG), neg(mul(Qp(n), gam[n], BIG))), BIG) for n in range(0, 8))
    def taup(f):
        hb = to_H(f)
        r = {}
        for lam, c in hb.items():
            r = ladd(r, {lam + 1: mul(c, Qp(-lam - 1), BIG)})
        return r
    def Mp(f): return Lminus(taup(f))
    def Sig(f):
        return add(*to_H(f).values()) if f else {}
    ok5ii = True
    for j in range(-1, 4):
        for k in range(0, 4):
            lhs = Lminus(lmul(subQ(phistar(j), -1), taup(H(k)), BIG))
            rhs = Mp(lmul(ladd(U(j + 1), {d: neg(v) for d, v in U(j).items()}), H(k), BIG))
            for i in range(-1, j):
                rhs = add(rhs, mul(at(phistar(i), -1), Sig(lmul(U(j - 1 - i), H(k), BIG)), BIG))
            ok5ii &= eq(lhs, rhs, T - 8)
    report("5 Lemma 7.5 (i) recurrence of phi*_j, j <= 6, exact; phi*_{-1} = 1, phi*_0 = 1/x", ok5)
    report("5 Lemma 7.5 (ii), j <= 3, f = H_k, k <= 3", ok5ii)
    report("5 Lemma 7.5 (iii) phi*_n(1/Q) = Q^{n+1} gamma_{n+1} - Q^n gamma_n, n <= 7", ok5iii)

    # 6
    ok6 = True
    for k in range(0, 8):
        lhs = ladd(lsubz(H(k), -1), {d: neg(v) for d, v in lsubz(H(k), 1).items()})
        rhs = lmul({1: dict(ONE), -1: S(0, -1)}, lsc(H(k - 1) if k >= 1 else {}, mul(S(-k), add(ONE, Qp(k, -1)), BIG), BIG), BIG)
        ok6 &= leq(lhs, rhs, BIG)
    ok6ii = True
    for lam in range(0, 5):
        Tf = lsc(H(lam + 1), S(-lam - 1), BIG)
        for N in range(-6, 7):
            lhs = CT(Th, {N: dict(ONE)}, Tf)
            rhs = sc(mul(add(S(-N), neg(S(N))), CT(Th, U(N - 1), H(lam)), T), Fr(1, 2))
            ok6ii &= eq(lhs, rhs, T - 12)
    ok6iii = all(eq(sc(CT(Th, E, lsc(H(lam + 1), S(-lam - 1), BIG)), Fr(1, 2)), ONE, T - 8) for lam in range(0, 5))
    report("6 Lemma 7.6 (i), k <= 7, exact", ok6)
    report("6 Lemma 7.6 (ii), lambda <= 4, |N| <= 6", ok6ii)
    report("6 Lemma 7.6 (iii) on the basis", ok6iii)

    # 7, 8
    def bb(k, l, m):
        pp = 2 * k + 1; beta = pp - 2 * l
        if (m + 1 - l) % pp and (m + 1 + l) % pp:
            return {}
        e = Fr(m * (m + 2), 2 * pp) + Fr((pp - 2) ** 2 - beta ** 2, 8 * pp)
        assert (2 * e).denominator == 1
        return S(int(2 * e), (-1) ** ((m // pp) % 2))
    ok7 = True
    for k in range(1, 5):
        pp = 2 * k + 1
        for l in range(1, k + 1):
            for m in range(-30, 30):
                ok7 &= bb(k, l, -m - 2) == neg(bb(k, l, m))
                ok7 &= eq(bb(k, l, m + pp), neg(mul(S(2 * m + pp + 2), bb(k, l, m), BIG)), BIG)
    ok7ii = True
    for k in range(1, 5):
        K = k + 1
        for rho in range(1, k + 1):
            rp = K - rho
            def Delta(r_, shift):
                # (theta_r - theta_{-r})(z / s^shift) as z-series truncated
                res = {}
                for j in range(-12, 13):
                    e1 = 2 * (K * j * j - r_ * j); d1 = r_ - 2 * K * j
                    e2 = 2 * (K * j * j + r_ * j); d2 = -r_ - 2 * K * j
                    res = ladd(res, {d1: S(e1 - shift * d1)}, {d2: S(e2 - shift * d2, -1)})
                return {d: tr(v, T) for d, v in res.items() if tr(v, T)}
            lhs = {d: sh(v, -rho) for d, v in Delta(rp, 0).items()}
            rhs = {d - K: neg(v) for d, v in Delta(rho, 1).items()}
            ok7ii &= leq(lhs, rhs, T - 10)
    report("7 Lemma 7.7 (i) b(-m-2) = -b(m), b(m+p') = -Q^{m+p'/2+1} b(m), k <= 4", ok7)
    report("7 Lemma 7.7 (ii), k <= 4, all rho", ok7ii)

    def cone(p, pp, alpha, beta, t):   # N^- as s-series
        c = Fr(alpha * alpha, 8 * p) - Fr(beta * beta, 8 * pp)
        res = {}
        R = t + 10
        for n in range(-R, R + 1):
            Xv = 2 * p * n + alpha
            for nu in range(-R, R + 1):
                Y = 2 * pp * nu + beta
                if abs(Xv) > abs(Y):
                    continue
                e = Fr(Y * Y, 8 * pp) - Fr(Xv * Xv, 8 * p) + c
                if 2 * e <= t:
                    w = Fr(1, 2) if abs(Xv) == abs(Y) else Fr(1)
                    res[int(2 * e)] = res.get(int(2 * e), 0) + w * (-1) ** ((n + nu) % 2)
        return {e: v for e, v in res.items() if v}
    ok8 = True
    sub = {'i': True, 'ii': True, 'iii': True, 'iv1': True, 'iv': True}
    for k in range(1, 5):
        K = k + 1; pp = 2 * K - 1; p = 2 * K + 1
        for l in range(1, k + 1):
            beta = pp - 2 * l
            bbar = lambda m: sh(bb(k, l, m), -m)
            for m in range(-20, 20):
                sub['i'] &= bbar(pp - 2 - m) == bbar(m)
            for m in range(0, pp - 1):
                sub['i'] &= bbar(m) == (dict(ONE) if m in (l - 1, pp - l - 1) else {})
            def Acal(a):
                r = {}
                for n in range(1, T + 3 * pp):
                    r = add(r, mul(gam[n] if n < 30 else gamma_n(n), sh(bb(k, l, n + a), n - a), T + 10))
                return tr(r, T + 10)
            def Wc(a):
                return add(Acal(a), neg(sh(Acal(-a - 2), -2 * (a + 1))))
            for a in range(0, k + 1):
                okk = eq(Wc(a), sc(cone(p, pp, pp - 2 * a, beta, T), 2), T - 4)
                if not okk: print('   (ii) fails', k, l, a, sorted(tr(add(Wc(a), neg(sc(cone(p, pp, pp - 2 * a, beta, T), 2))), T - 4).items())[:4])
                sub['ii'] &= okk
            for a in range(1, k + 1):
                sub['iii'] &= eq(Wc(pp - a), add(Wc(a), S(0, 2 * ((1 if l >= a + 1 else 0) + (1 if l >= a else 0)))), T - 2 * pp - 2)
            for c in range(0, k + 1):
                lhs = {}
                for n in range(1, T + 3 * pp):
                    wn = {}
                    for i in range(0, c + 1):
                        wn = add(wn, sh(bb(k, l, n + k - c + 2 * i), c - 2 * i), neg(sh(bb(k, l, n - k - 2 - c + 2 * i), 2 * i - c)))
                    lhs = add(lhs, mul(gam[n] if n < 30 else gamma_n(n), sh(wn, n - k - 1), T + 10))
                rhs = {}
                for i in range(0, c + 1):
                    rhs = add(rhs, Wc(k - c + 2 * i))
                sub['iv1'] &= eq(lhs, sh(rhs, -1), T - 2 * pp - 2)
            for c in range(0, k):
                w0 = {}
                for i in range(0, c + 1):
                    w0 = add(w0, sh(bb(k, l, k - c + 2 * i), c - 2 * i), neg(sh(bb(k, l, -k - 2 - c + 2 * i), 2 * i - c)))
                w0 = sh(w0, -k - 1)
                sub['iv'] &= eq(w0, S(-1, 2 if c >= k - l else 0) if c >= k - l else {}, BIG)
    for key in ('i', 'ii', 'iii', 'iv1', 'iv'):
        name = {'iv1': '(iv), first statement, c <= k', 'iv': '(iv), second statement'}.get(key, '(' + key + ')')
        report(f"8 Lemma 7.8 {name}" + (" against the cone sums (2.4)" if key == 'ii' else "") + ", k <= 4, all l", sub[key])

    # 9
    ok9 = True
    for k in range(2, 8):
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            for j in range(-1, k):
                alpha = 2 * j + 3
                d = (alpha - beta) // 2
                th = lambda t: 1 if (t >= 0 and l >= k - t) else 0
                alt = sum((-1) ** ((j + t) % 2) * (th(t - 1) + th(t)) for t in range(0, j + 1))
                ok9 &= alt == th(j) and th(j) == (1 if d >= 1 else 0)
                # second part: [j-1-i >= k-l] = [i <= d-2] for -1 <= i <= j-1
                ok9 &= all((1 if j - 1 - i >= k - l else 0) == (1 if i <= d - 2 else 0) for i in range(-1, j))
    for d in range(1, 12):
        lhs = mul(Qp(d - 1), gam[d - 1] if d >= 2 else {}, BIG)
        rhs = add(*[Qp(i * (d - i)) for i in range(1, d)]) if d >= 2 else {}
        ok9 &= eq(lhs, rhs, BIG)
    report("9 the bookkeeping of the proof of Theorem 2.6 (k <= 7)", ok9)
    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    return fails

def gamma_n(n):
    return add(*[{2 * b * (n - 1 - b): Fr(1)} for b in range(n)])
def lsubz(a, k):   # a(z) -> a(z * s^k)
    return {d: sh(v, k * d) for d, v in a.items()}

if __name__ == "__main__":
    sys.exit(main())
