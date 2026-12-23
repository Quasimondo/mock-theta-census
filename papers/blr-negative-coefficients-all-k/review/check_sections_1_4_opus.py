"""Proofreading check of main.tex, Sections 1 to 4 (Claude Opus 5.5, 23 Dec 2026).

Own code from the text of main.tex alone; nothing imported from anc/. Laurent series in one
variable are dicts {exponent: Fraction}, truncated above at a bound T; two-variable Laurent
polynomials (in q and x) are dicts {(eq, ex): int}. Numbers are those of the compiled main.tex
of 23 Dec (commit f31cdb3): equations (2.8) u_0, u_{-1}; (2.9) the three-term relation;
Definition 2.3 the rule; Theorems 2.1 (A), 2.6 (C), 2.7 (D); Lemmas 3.2, 3.4, 4.1 to 4.3.

 1  (2.9) and its derivation from (Q)_n = (Q)_{n-1}(1 - Q^n) (partial sums, exact).
 2  Lemma 4.1 (quotients, half-integrality, orders), u_0 = Q/2 + Q^2 + Q^3/2 + ..., Theorem 2.2 first
    part, the recurrence of y_kappa after Theorem 2.2.
 3  Lemma 3.2 (i), (ii); for j = -1 the factor printed as q^r/(1 - q^r) is shown to be wrong and
    1/(1 - q^r) (as in the proof) right.
 4  Lemma 3.4, (3.5) and (3.6) exactly; the Pascal rule (3.7); phi_3, psi_1, psi_2.
 5  Proposition 3.6 and Theorem 2.1 for k <= 3, all l, alpha, from (2.6), (2.7) and (2.1).
 6  Lemma 4.2 (the term at 1/Q and the vanishing) and Lemma 4.3.
 7  Theorem 2.6 from Definition 2.3 for k <= 3, all components; the k = 1 remarks.
 8  Second family: 2F_2(1,1;q) = sigma(q^2), F_4(1,1;q) = -sigma*(-q), the Hecke sums after Theorem 2.7,
    N^-_{(0,1)}, N^-_{(2,1)}, Proposition 2.9 for k = 1, the relation (2.11), Theorem 2.7 for k = 1, 2.
"""
from fractions import Fraction as Fr
from itertools import product
from functools import lru_cache
import sys

T = 22           # truncation order
fails = 0
def report(name, ok, extra=""):
    global fails
    print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
    if not ok:
        fails += 1

# ---------------- one-variable truncated Laurent series ----------------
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
def sc(a, s): return {e: c * s for e, c in a.items() if c * s != 0}
def sh(a, k): return {e + k: c for e, c in a.items()}
def mul(a, b, t=None):
    t = T if t is None else t
    r = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            if e1 + e2 <= t:
                r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c != 0}
def inv(a, t=None):
    """inverse of a Laurent series with lowest term a_v"""
    t = T if t is None else t
    v = min(a); a0 = a[v]
    b = {e - v: c for e, c in a.items()}  # power series, b[0] = a0
    r = {0: Fr(1) / a0}
    for n in range(1, t - (-v) + 1 + 2 * abs(v) + 2):
        s = sum(b.get(k, 0) * r.get(n - k, 0) for k in range(1, n + 1))
        if s:
            r[n] = -s / a0
    return tr(sh(r, -v), t)
ONE = {0: Fr(1)}
def mono(e, c=1): return {e: Fr(c)}
def eq(a, b, t=None):
    t = T if t is None else t
    return tr(add(a, neg(b)), t) == {}

@lru_cache(None)
def poch_t(a, step, n):
    """(Q^a; Q^step)_n as polynomial, n >= 0"""
    r = ONE
    for i in range(n):
        if a + step * i == 0:
            return ()          # factor 1 - Q^0
        r = mul(r, {0: Fr(1), a + step * i: Fr(-1)}, 10 ** 6)
    return tuple(sorted(r.items()))
def poch(a, n, step=1):
    return dict(poch_t(a, step, n))
@lru_cache(None)
def gb_t(A, B, step=1):
    if B < 0 or B > A or A < 0:
        return ()
    if B == 0 or B == A:
        return ((0, Fr(1)),)
    r = add(dict(gb_t(A - 1, B - 1, step)), sh(dict(gb_t(A - 1, B, step)), step * B))
    return tuple(sorted(r.items()))
def gb(A, B, step=1): return dict(gb_t(A, B, step))
def flip(a): return {-e: c for e, c in a.items()}

# ---------------- H_n ----------------
def H(k, l, b, n, variable_inverse=False):
    """H_n(k,l;b;q) as a polynomial in q (dict)."""
    chi = lambda r: 1 if r < l else 0
    res = {}
    if k == 1:
        return dict(ONE)
    for tup in product(range(n + 1), repeat=k - 1):
        if any(tup[i] > tup[i + 1] for i in range(k - 2)):
            continue
        ns = list(tup) + [n]
        term = dict(ONE)
        for i in range(1, k):
            ci = sum(2 * ns[r - 1] + chi(r) for r in range(1, i + 1)) - b * i
            N = ns[i] - ns[i - 1]
            g = gb(N + ci, N) if ci >= 0 else ({} if N > 0 or ci < 0 else dict(ONE))
            if ci < 0:
                g = {}
            term = mul(term, sh(g, ns[i - 1] ** 2 + (1 - b) * ns[i - 1]), 10 ** 6)
            if not term:
                break
        res = add(res, term)
    return res

# ---------------- cone sums ----------------
def cone(p, pp, alpha, beta, sign, t=T):
    """sign = +1: N^+ ; sign = -1: N^-  (as dicts in q resp. Q)"""
    c = Fr(alpha * alpha, 8 * p) - Fr(beta * beta, 8 * pp)
    res = {}
    R = 4 * (t + 10)
    for n in range(-R, R + 1):
        X = 2 * p * n + alpha
        for nu in range(-R, R + 1):
            Y = 2 * pp * nu + beta
            if sign > 0:
                if not (pp * abs(X) > p * abs(Y)):
                    continue
                e = Fr(X * X, 8 * p) - Fr(Y * Y, 8 * pp) - c
                w = Fr(1)
            else:
                if not (abs(X) <= abs(Y)):
                    continue
                e = Fr(Y * Y, 8 * pp) - Fr(X * X, 8 * p) + c
                w = Fr(1, 2) if abs(X) == abs(Y) else Fr(1)
            assert e.denominator == 1
            e = int(e)
            if e <= t:
                res[e] = res.get(e, 0) + w * (-1) ** ((n + nu) % 2)
    return {e: v for e, v in res.items() if v}

def main():
    # ---------- 1 ----------
    ok = True
    for j in range(-4, 5):
        # partial sums to N: s_j^(N) - 1 - Q^{j-2}s_{j-2}^(N-1) + Q^{j-1}s_{j-1}^(N-1) = 0 identically
        Nn = 6
        def s(jj, N):
            r = {}
            for n in range(N + 1):
                r = add(r, sh(poch(1, n), jj * n - n * (n + 1)))
            return r
        d = add(s(j, Nn), neg(ONE), neg(sh(s(j - 2, Nn - 1), j - 2)), sh(s(j - 1, Nn - 1), j - 1))
        ok &= d == {}
    report("1 the three-term relation from (Q)_n = (Q)_{n-1}(1 - Q^n) and n -> n+1 (partial sums, exact)", ok)

    # ---------- 2 ----------
    TT = T + 30
    u0 = {}
    um1 = {}
    for i in range(TT + 2):
        for j in range(TT + 2 - i):
            if i + j + 1 <= TT:
                u0 = add(u0, sh(mul(gb(i + j, i), poch(1, i + j), TT), i + j + 1))
            if i + j >= 1 and i + j <= TT:
                um1 = add(um1, sh(mul(gb(i + j, i), poch(1, i + j - 1), TT), i + j))
    u0 = tr(sc(u0, Fr(1, 2)), TT)
    um1 = tr(sh(sc(add(ONE, neg(um1)), Fr(-1, 2)), 1), TT)
    # check the quotient identities of the proof of Lemma 4.1 for small i, j
    okq = True
    for i in range(5):
        for j in range(5):
            l1 = mul(mul(poch(1, i + j), poch(1, i + j), 999), inv(mul(poch(1, i), poch(1, j), 999), 60), 60)
            okq &= eq(l1, mul(gb(i + j, i), poch(1, i + j), 60), 60)
            if i + j >= 1:
                l2 = mul(mul(poch(1, i + j - 1), poch(1, i + j), 999), inv(mul(poch(1, i), poch(1, j), 999), 60), 60)
                okq &= eq(l2, mul(gb(i + j, i), poch(1, i + j - 1), 60), 60)
    report("2 Lemma 4.1: the two quotients are q-binomial times (Q)", okq)
    U = {0: u0, -1: um1}
    for j in range(1, 40):
        U[j] = tr(add(ONE, neg(sh(U[j - 1], j - 1)), sh(U[j - 2], j - 2)), TT)
    for kap in range(2, 60):
        U[-kap] = tr(add(sh(add(U[2 - kap], neg(ONE)), kap), sh(U[1 - kap], 1)), TT)
    okh = all(all((2 * c).denominator == 1 for c in U[j].values()) and min(U[j], default=0) >= 0 for j in U)
    okord = all(min(U[-kap], default=10 ** 9) >= kap for kap in range(0, 60))
    report("2 Lemma 4.1: u_j in (1/2)Z[[Q]] (-59 <= j <= 39) and ord u_{-kappa} >= kappa", okh and okord)
    report("2 u_0 = Q/2 + Q^2 + Q^3/2 + ...", tr(u0, 3) == {1: Fr(1, 2), 2: Fr(1), 3: Fr(1, 2)}, str(sorted(tr(u0, 5).items())))
    report("2 Theorem 2.2 (first part): N^-_{(3,1)} = -u_0, N^-_{(1,1)} = -u_{-1}/Q",
           eq(cone(5, 3, 3, 1, -1), neg(u0)) and eq(cone(5, 3, 1, 1, -1), neg(sh(um1, -1))))
    y = {kap: sc(U[-kap], -2) for kap in range(0, 12)}
    oky = eq(y[0], sc(cone(5, 3, 3, 1, -1), 2)) and eq(y[1], sh(sc(cone(5, 3, 1, 1, -1), 2), 1))
    for kap in range(0, 10):
        oky &= eq(y[kap + 2], add(sh(add(y[kap], mono(0, 2)), kap + 2), sh(y[kap + 1], 1)))
    report("2 the recurrence of y_kappa quoted after Theorem 2.2", oky)

    # ---------- 3 ----------
    ok3 = True
    bad_printed = []
    for j in range(-1, 4):
        for r in range(1, 5):
            lhs = {}
            for n in range(r, r + 30):
                t = sh(mul(poch(1, n + j), inv(mul(poch(1, n - r), poch(1, n + r), 10 ** 6), T + 40), T + 40), n * (n - 1) // 2 - j * n)
                lhs = add(lhs, sc(t, (-1) ** n))
            if j >= 0:
                rhs = sh(poch(r - j, 2 * j + 1), r * (r - 1) // 2 - j * r) if r - j >= 0 or True else {}
                # (q^{r-j})_{2j+1} for r - j possibly <= 0: product of (1 - q^{r-j+i})
                f = ONE
                for i in range(2 * j + 1):
                    f = mul(f, {0: Fr(1), r - j + i: Fr(-1)} if r - j + i != 0 else {}, 10 ** 6)
                rhs = sc(sh(f, r * (r - 1) // 2 - j * r), (-1) ** r)
            else:
                printed = sc(sh(mul(mono(r), inv({0: Fr(1), r: Fr(-1)})), r * (r - 1) // 2 - j * r), (-1) ** r)
                rhs = sc(sh(inv({0: Fr(1), r: Fr(-1)}), r * (r - 1) // 2 - j * r), (-1) ** r)
                bad_printed.append(not eq(lhs, printed))
            ok3 &= eq(lhs, rhs)
    for j in range(0, 4):
        for r in range(0, 5):
            lhs = {}
            for n in range(r, r + 30):
                t = sh(mul(poch(1, n + j), inv(mul(poch(1, n - r), poch(2, n + r), 10 ** 6), T + 40), T + 40), n * (n + 1) // 2 - j * n)
                lhs = add(lhs, sc(t, (-1) ** n))
            f = ONE
            for i in range(2 * j):
                f = mul(f, {0: Fr(1), r + 1 - j + i: Fr(-1)} if r + 1 - j + i != 0 else {}, 10 ** 6)
            rhs = sc(sh(mul({0: Fr(1), 1: Fr(-1)}, f, 10 ** 6), r * (r + 1) // 2 - j * r), (-1) ** r)
            ok3 &= eq(lhs, rhs)
    report("3 Lemma 3.2 (i) j = -1..3, r = 1..4 (j = -1 with 1/(1-q^r)); (ii) j = 0..3, r = 0..4", ok3)
    report("3 Lemma 3.2 (i), j = -1 AS PRINTED (q^r/(1-q^r)) must be wrong: fails for all r", all(bad_printed), f"{sum(bad_printed)} of {len(bad_printed)} r")

    # ---------- 4: (3.7), (3.8), (3.9) in Z[q^{+-1}][x^{+-1}] ----------
    def P2(a, b):
        r = {}
        for (e1, x1), c1 in a.items():
            for (e2, x2), c2 in b.items():
                r[(e1 + e2, x1 + x2)] = r.get((e1 + e2, x1 + x2), 0) + c1 * c2
        return {k: v for k, v in r.items() if v}
    def A2(*args):
        r = {}
        for a in args:
            for k_, v in a.items():
                r[k_] = r.get(k_, 0) + v
        return {k_: v for k_, v in r.items() if v}
    def S2(a, eqv=0, ex=0, s=1): return {(k_[0] + eqv, k_[1] + ex): v * s for k_, v in a.items()}
    def lift(poly, ex=0): return {(e, ex): int(c) for e, c in poly.items()}
    def xpoch(a, n):  # (x q^a)_n
        r = {(0, 0): 1}
        for i in range(n):
            r = P2(r, {(0, 0): 1, (a + i, 1): -1})
        return r
    def g(j):
        if j == -1:
            return {(0, 1): 1}
        return P2(P2({(0, -j): 1}, {(0, 0): 1, (0, 1): -1}), xpoch(-j, 2 * j + 1))
    def h(j):
        return P2({(0, -j): 1}, xpoch(1 - j, 2 * j))
    ok4 = True
    for j in range(0, 8):
        lhs = {(0, 1): 1}
        for r in range(0, j + 1):
            lhs = A2(lhs, P2(lift(sh(gb(j + r + 2, 2 * r + 2), -(r + 1) * (j - r))), g(r)))
        # rhs x^{-j}(1 + x^{2j+3})/(1+x): times (1+x)
        ok4 &= P2(lhs, {(0, 0): 1, (0, 1): 1}) == {(0, -j): 1, (0, j + 3): 1}
    for m in range(1, 9):
        lhs = {}
        for r in range(0, m):
            lhs = A2(lhs, P2(lift(sh(gb(m + r, 2 * r + 1), -r * (m - 1 - r))), h(r)))
        ok4 &= P2(lhs, {(0, 0): 1, (1, 2): -1}) == A2({(0, 1 - m): 1}, {(m, m + 1): -1})
    report("4 Lemma 3.4: (W1) for j <= 7 and (W2) for m <= 8, exact", ok4)
    ok9 = True
    for N in range(2, 13):
        for K in range(-2, N + 3):
            rhs = add(sh(gb(N - 2, K - 2), N - K), mul(add(ONE, mono(K)) if K >= 0 else add(ONE, mono(K)), gb(N - 1, K), 10 ** 6), neg(sh(gb(N - 2, K), K)))
            ok9 &= gb(N, K) == rhs
    report("4 the three-term Pascal rule for 2 <= N <= 12, all K", ok9)
    # phi, psi as printed (2.3 region) against the combinations used in the proof
    def phi(alpha):
        if alpha == 1:
            return {(0, 1): 1}
        j = (alpha - 3) // 2
        r_ = {(0, 1): 1}
        for r in range(0, j + 1):
            r_ = A2(r_, P2(lift(sh(gb(j + r + 2, 2 * r + 2), -(r + 1) * (j - r))), P2({(0, -r): 1}, xpoch(0, r + 1))))
        return r_
    def psi(m):
        r_ = {}
        for r in range(0, m):
            r_ = A2(r_, P2(lift(sh(gb(m + r, 2 * r + 1), -r * (m - 1 - r))), P2({(0, -r): 1}, xpoch(1, r))))
        return r_
    report("4 phi_3 = 1, psi_1 = 1, psi_2 = 1 + x^{-1}",
           phi(3) == {(0, 0): 1} and psi(1) == {(0, 0): 1} and psi(2) == {(0, 0): 1, (0, -1): 1})

    # ---------- 5: Proposition 3.6, Theorem 2.1 ----------
    def ev(poly2, n, t=T):   # f(q^n) as a q-series dict
        r = {}
        for (e, ex), c in poly2.items():
            r[e + ex * n] = r.get(e + ex * n, 0) + c
        return {e: Fr(c) for e, c in r.items() if c}
    def Aser(k, l, alpha, t=T):
        res = {}
        f = phi(alpha)
        for n in range(1, 40):
            base = n * (n - 1) // 2 + min(0, min(e + ex * n for (e, ex) in f))
            if base > t + 5:
                break
            term = mul(mul(poch(1, n - 1), ev(f, n), 10 ** 6), H(k, l, 1, n), t)
            res = add(res, sc(sh(term, n * (n - 1) // 2), (-1) ** n))
        return tr(res, t)
    def Bser(k, l, alpha, t=T):
        p = 2 * k + 3
        m = (p - alpha) // 2
        f = psi(m)
        res = {}
        for n in range(0, 40):
            base = n * (n + 1) // 2 + min(0, min(e + ex * n for (e, ex) in f))
            if base > t + 5:
                break
            term = mul(mul(poch(1, n), ev(f, n), 10 ** 6), H(k, l, 0, n), t)
            res = add(res, sc(sh(term, n * (n + 1) // 2), (-1) ** n))
        return tr(res, t)
    ok5h = ok5 = True
    cnt = 0
    for k in (1, 2, 3):
        p, pp = 2 * k + 3, 2 * k + 1
        for l in range(1, k + 1):
            beta = 2 * k - 2 * l + 1
            for alpha in range(1, 2 * k + 2, 2):
                m = (p - alpha) // 2
                A = Aser(k, l, alpha); B = Bser(k, l, alpha)
                hA = {}; hB = {}
                for n in range(0, 30):
                    for nu in range(-n, n + 1):
                        base = Fr(p * n * n, 2) - Fr(pp * nu * nu + beta * nu, 2)
                        if n >= 1 and nu <= n - 1:
                            e1 = base - Fr(alpha * n, 2)
                            for e in (e1, e1 + alpha * n):
                                if e <= T:
                                    hA = add(hA, {int(e): Fr(-(-1) ** ((n + nu) % 2))})
                        e2 = base + Fr(alpha * n, 2)
                        for e, s_ in ((e2, 1), (e2 + m * (2 * n + 1), -1)):
                            if e <= T:
                                hB = add(hB, {int(e): Fr(s_ * (-1) ** ((n + nu) % 2))})
                ok5h &= eq(A, hA) and eq(B, hB)
                Np = cone(p, pp, alpha, beta, +1)
                d = (alpha - beta) // 2; e_ = (beta - alpha) // 2
                polA = {}
                for i in range(1, d):
                    polA = add(polA, mono(-i * (d - i)))
                polB = {}
                for i in range(0, e_ + 1):
                    polB = add(polB, mono(-i * (e_ - i)))
                ok5 &= eq(A, add(neg(Np), neg(polA))) and eq(B, add(Np, polB))
                cnt += 1
    report(f"5 Proposition 3.6 (Hecke forms) and Theorem 2.1 (A), k <= 3, {cnt} components x 2 series, to q^{T}", ok5h and ok5)

    # ---------- 6, 7: Lemma 4.2, 4.3 and Theorem 2.6 ----------
    def tuples(k, mu_max):
        for tup in product(range(mu_max + 1), repeat=k - 1):
            if all(tup[i] <= tup[i + 1] for i in range(k - 2)):
                yield tup
    def data(k, l, b, tup):
        chi = lambda r: 1 if r < l else 0
        cs = [0]
        for i in range(1, k):
            cs.append(cs[-1] + 2 * tup[i - 1] + chi(i) - b)
        mu = tup[-1] if tup else 0
        c = cs[k - 1] if k > 1 else 0
        P = dict(ONE)
        for i in range(1, k - 1):
            if cs[i] < 0:
                P = {}
                break
            P = mul(P, gb(tup[i] - tup[i - 1] + cs[i], cs[i]), 10 ** 6)
        e0 = -sum(x * x + (1 - b) * x for x in tup) - sum((tup[i] - tup[i - 1]) * cs[i] for i in range(1, k - 1)) + mu * c
        return mu, c, cs, P, e0
    def vee(poly2):   # w^vee : q^e x^i -> Q^{-e} x^{-i}
        return {(-e, -ex): c for (e, ex), c in poly2.items()}
    # Lemma 4.2: compare the term at q = 1/Q directly (as Laurent polynomial in Q, exact) for small n
    ok6 = True
    ok6v = True
    for k in (2, 3):
        p = 2 * k + 3
        for l in range(1, k + 1):
            for alpha in range(1, 2 * k + 2, 2):
                m = (p - alpha) // 2
                for b in (0, 1):
                    f = psi(m) if b == 0 else phi(alpha)
                    for tup in tuples(k, 3):
                        mu, c, cs, P, e0 = data(k, l, b, tup)
                        for n in range(0, 6):
                            if b == 1 and n == 0:
                                continue
                            # R(Q^n) from (4.2)/(4.3)
                            if b == 1 and c < 0:
                                Rn = {}
                            else:
                                fv = vee(f)
                                xv = {}
                                for (e, ex), cc in fv.items():
                                    xv[e + ex * n] = xv.get(e + ex * n, 0) + cc
                                xv = {e: Fr(cc) for e, cc in xv.items() if cc}
                                fac = sh(poch(n + 1 - mu, c), -c * n)
                                Rn = mul(mul(sh(P, e0), xv, 10 ** 6), fac, 10 ** 6)
                                # Rn here is (Q)_c * R(Q^n): the division by (Q)_c is avoided
                                if b == 1:
                                    Rn = neg(sh(Rn, n))
                            if n < mu:
                                if mu - c <= n:
                                    ok6v &= Rn == {}
                                continue
                            # the term of the series at q = 1/Q, directly from (2.2), (2.3)/(2.4)
                            chi = lambda r: 1 if r < l else 0
                            ns = list(tup) + [n]
                            term = dict(ONE)
                            for i in range(1, k):
                                ci = cs[i]
                                N = ns[i] - ns[i - 1]
                                gq = gb(N + ci, N) if ci >= 0 else {}
                                term = mul(term, sh(gq, ns[i - 1] ** 2 + (1 - b) * ns[i - 1]), 10 ** 6)
                            term = mul(term, ev(f, n), 10 ** 6)
                            if b == 0:
                                term = mul(term, sc(sh(poch(1, n), n * (n + 1) // 2), (-1) ** n), 10 ** 6)
                            else:
                                term = mul(term, sc(sh(poch(1, n - 1), n * (n - 1) // 2), (-1) ** n), 10 ** 6)
                            term = flip(term)
                            term = mul(term, poch(1, max(c, 0)), 10 ** 6)
                            if b == 0:
                                rhs = sh(mul(poch(1, n), Rn, 10 ** 6), -n * (n + 1))
                            else:
                                rhs = sh(mul(poch(1, n - 1), Rn, 10 ** 6), -n * n)
                            ok6 &= add(term, neg(rhs)) == {}
    report("6 Lemma 4.2: term at q = 1/Q = Q^{-n(n+1)}(Q)_n R(Q^n) resp. Q^{-n^2}(Q)_{n-1} R(Q^n), k <= 3, n <= 5", ok6)
    report("6 Lemma 4.2: R(Q^n) = 0 for mu - c <= n < mu", ok6v)
    ok6e = True
    for k in (2, 3, 4):
        for l in range(1, k + 1):
            for b in (0, 1):
                for tup in tuples(k, 5):
                    mu, c, cs, P, e0 = data(k, l, b, tup)
                    chi = lambda r: 1 if r < l else 0
                    for j in range(-3, 12):
                        lhs = Fr(e0) + Fr(j * (j - 1), 2) + (1 - mu) * j
                        rhs = sum(x * x - x for x in tup[:-1]) + Fr(mu * mu, 2) - mu + Fr((j - mu) ** 2, 2) + Fr(j, 2) + sum(chi(i + 1) * tup[i] for i in range(k - 1))
                        ok6e &= lhs == rhs and lhs.denominator == 1
                        if j >= 0:
                            ok6e &= lhs >= 0 and lhs >= Fr(mu * mu - 2 * mu, 2) + Fr((j - mu) ** 2, 2)
    report("6 Lemma 4.3: (4.5), integrality, E >= 0 for j >= 0, and the lower bound", ok6e)

    # Theorem 2.6 from Definition 2.4
    def rule(k, l, alpha, which, t=T):
        p = 2 * k + 3
        m = (p - alpha) // 2
        b = 0 if which == 'B' else 1
        f = psi(m) if which == 'B' else phi(alpha)
        fv = vee(f)
        if which == 'A':
            fv = {(e, ex + 1): -c for (e, ex), c in fv.items()}   # -x * phi^vee
        res = {}
        for tup in tuples(k, 14):
            mu, c, cs, P, e0 = data(k, l, b, tup)
            if not P or c < 0:
                continue
            if Fr(mu * mu - 2 * mu, 2) - 12 > t:
                continue
            for j in range(0, c + 1):
                Eexp = e0 + j * (j - 1) // 2 + (1 - mu) * j
                if Eexp - 12 > t:
                    continue
                coef = sc(mul(P, inv(mul(poch(1, j), poch(1, c - j), 10 ** 6), t + 30), t + 30), (-1) ** j)
                for (e, ex), cc in fv.items():
                    idx = j - c + ex
                    if which == 'B':
                        lam = U[idx]
                    else:
                        lam = sh(U[idx - 1], idx - 1)
                    res = add(res, sc(sh(mul(coef, lam, t + 30), Eexp + e), cc))
        return tr(res, t)
    ok7 = True
    cnt = 0
    for k in (1, 2, 3):
        p, pp = 2 * k + 3, 2 * k + 1
        for l in range(1, k + 1):
            beta = 2 * k - 2 * l + 1
            for alpha in range(1, 2 * k + 2, 2):
                Nm = cone(p, pp, alpha, beta, -1)
                d = (alpha - beta) // 2; e_ = (beta - alpha) // 2
                polA = {}
                for i in range(1, d):
                    polA = add(polA, mono(i * (d - i)))
                polB = {}
                for i in range(0, e_ + 1):
                    polB = add(polB, mono(i * (e_ - i)))
                rA = rule(k, l, alpha, 'A'); rB = rule(k, l, alpha, 'B')
                okA = eq(rA, add(Nm, neg(polA)), T - 4); okB = eq(rB, add(neg(Nm), polB), T - 4)
                if not (okA and okB):
                    print("   mismatch", k, l, alpha, okA, okB)
                ok7 &= okA and okB
                cnt += 1
    report(f"7 Theorem 2.6 (C) from Definition 2.3: k <= 3, {cnt} components x 2, to Q^{T - 4}", ok7)
    report("7 k = 1: rule(F_1(1,1)) = u_0, rule(F_3(1,1)) = -u_{-1}/Q",
           eq(rule(1, 1, 3, 'B'), u0) and eq(rule(1, 1, 1, 'A'), neg(sh(um1, -1))))

    # ---------- 8: second family ----------
    def sigma(t=T):
        r = {}
        for n in range(0, 40):
            if n * (n + 1) // 2 > t:
                break
            r = add(r, sh(inv(poch(1, n, 1) if False else dict(poch_neg(n)), t), n * (n + 1) // 2))
        return tr(r, t)
    def poch_neg(n):  # (-q;q)_n
        r = ONE
        for i in range(1, n + 1):
            r = mul(r, {0: Fr(1), i: Fr(1)}, 10 ** 6)
        return r
    def sigma_star(t=T):
        r = {}
        for n in range(1, 40):
            if n * n > t:
                break
            r = add(r, sc(sh(inv(poch(1, n, 2), t), n * n), 2 * (-1) ** n))
        return tr(r, t)
    def subst(a, f):   # a(q) -> a(q^f) or a(-q) for f = -1
        if f == -1:
            return {e: c * (-1) ** (e % 2) for e, c in a.items()}
        return {e * f: c for e, c in a.items()}
    sg = sigma(); sgs = sigma_star()
    # 2F_2(1,1;q) with averaged partial sums: S_N + (-1)^{N+1}(q^2;q^2)_{N+1}/2 for N large
    S = {}
    Nn = 30
    for n in range(Nn + 1):
        S = add(S, sc(poch(2, n, 2), (-1) ** n))
    F2 = tr(add(S, sc(poch(2, Nn + 1, 2), Fr((-1) ** (Nn + 1), 2))), T)
    F4 = {}
    for n in range(1, 40):
        F4 = add(F4, sc(mul(mono(n, (-1) ** n), poch(2, n - 1, 2), 10 ** 6), 2))
    F4 = tr(F4, T)
    report("8 2F_2(1,1;q) = sigma(q^2) (averaged partial sums)", eq(sc(F2, 2), subst(sg, 2)))
    report("8 F_4(1,1;q) = -sigma*(-q)", eq(F4, neg(subst(sgs, -1))))
    hs = {}; hss = {}
    for n in range(-12, 13):
        for nu in range(-12, 13):
            if abs(8 * n) < abs(6 * nu + 1):
                e = Fr(nu * (3 * nu + 1), 2) - 2 * n * n
                if e <= T:
                    hs = add(hs, {int(e): Fr((-1) ** ((nu + n) % 2))})
            if abs(8 * n + 2) < abs(6 * nu + 1):
                e = Fr(nu * (3 * nu + 1), 2) - n * (2 * n + 1)
                if e <= T:
                    hss = add(hss, {int(e): Fr((-1) ** ((nu + n) % 2))})
    report("8 sigma(-Q) and sigma*(Q^2) as the two Hecke-type sums after Theorem 2.7",
           eq(hs, subst(sg, -1)) and eq(hss, subst(sgs, 2)))
    report("8 N^-_{(0,1)} = sigma(-Q), N^-_{(2,1)} = sigma*(Q^2) (p = 4, p' = 3)",
           eq(cone(4, 3, 0, 1, -1), subst(sg, -1)) and eq(cone(4, 3, 2, 1, -1), subst(sgs, 2)))
    report("8 Proposition 2.9 for k = 1: N^+_{(2,1)} = 2F_2(1,1;q), N^+_{(0,1)} = -F_4(1,1;q)",
           eq(cone(4, 3, 2, 1, +1), sc(F2, 2)) and eq(cone(4, 3, 0, 1, +1), neg(F4)))
    # Theorem 2.8 for k = 1, 2
    TT2 = T + 30
    V = {0: tr(sc(subst(sgs, 2), Fr(-1, 2)), TT2), -1: tr(sh(sc(subst(sg, -1), Fr(-1, 2)), 1), TT2)}
    for j in range(1, 16):
        V[j] = tr(mul(add(ONE, sh(V[j - 2], j - 2)), inv(add(ONE, mono(j)) if j > 0 else mono(0, 2), TT2), TT2), TT2)
    for kap in range(2, 16):
        jj = 2 - kap   # (1 + Q^{jj}) V_jj = 1 + Q^{jj-2} V_{jj-2}
        V[jj - 2] = tr(sh(add(mul(add(ONE, mono(jj)), V[jj], TT2), neg(ONE)), 2 - jj), TT2)
    okV = all(eq(mul(add(ONE, mono(j)), V[j], TT2), add(ONE, sh(V[j - 2], j - 2)), T) for j in range(-12, 15))
    report("8 the relation of V_j for -14 <= j <= 15 consistent", okV)
    def rule2(k, l, which, t=T):
        b = 0 if which == 'F2' else 1
        res = {}
        for tup in tuples(k, 14):
            mu, c, cs, P, e0 = data(k, l, b, tup)
            if not P or c < 0:
                continue
            if Fr(mu * mu - 2 * mu, 2) - 12 > t:
                continue
            for j in range(0, c + 1):
                Eexp = e0 + j * (j - 1) // 2 + (1 - mu) * j
                if Eexp - 12 > t:
                    continue
                coef = sc(mul(P, inv(mul(poch(1, j), poch(1, c - j), 10 ** 6), t + 30), t + 30), (-1) ** j)
                idx = j - c
                if which == 'F2':
                    lam = V[idx]
                    res = add(res, sh(mul(coef, lam, t + 30), Eexp))
                else:
                    # term of F_4 at 1/Q is -2 Q^{-n^2}(Q^2;Q^2)_{n-1} R(Q^n) with
                    # R(x) = Q^{e0} P x^{-c}(xQ^{1-mu})_c/(Q)_c (H_n at 1/Q, Lemma 4.2 without phi)
                    lam = sh(V[idx - 1], idx - 1)   # Lambda_2'[x^{idx}] = Q^{idx-1} V_{idx-1}
                    res = add(res, sc(sh(mul(coef, lam, t + 30), Eexp), -2))
        return tr(res, t)
    ok8 = True
    for k in (1, 2):
        p, pp = 2 * k + 2, 2 * k + 1
        for l in range(1, k + 1):
            beta = 2 * k - 2 * l + 1
            r2 = rule2(k, l, 'F2'); r4 = rule2(k, l, 'F4')
            ok8 &= eq(r2, sc(cone(p, pp, 2 * k, beta, -1), Fr(-1, 2)), T - 4)
            ok8 &= eq(r4, cone(p, pp, 0, beta, -1), T - 4)
    report("8 Theorem 2.7 (D) for k = 1, 2 from the definition of the rule (my reading of R for F_2, F_4)", ok8)

    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    return fails

if __name__ == "__main__":
    sys.exit(main())
