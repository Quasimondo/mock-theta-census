#!/usr/bin/env python3
"""Addendum v142: k = 4, the coefficients of the collapse are the finitized
characters of M(4,5); Observation M28 proved.

1. Lemma P114: the functions Y_L(u, v), X_L(r, s): symmetries, walls, the
   recurrence (R1), exact.
2. Theorem 137: the sixteen coefficient sequences of Theorem 136 (b) are
   X_s(l, rho) up to a monomial, exact; the first-order relations.
3. Lemma P115: sum_L Q^{L^2/4} X_L(r, s)/(Q)_L against the characters, series.
4. Theorem 138 (M28 (a)): the sixteen series from their definition, series.
5. Theorem 139 (M28 (b)): the determinant; the Macdonald identity of type C_n
   numerically; the count of the classes; other k.
6. The weighted generating functions (the q-difference systems), exact.
"""
from functools import lru_cache
import sys, time

T0 = time.time()
OK = True


class L:
    """Laurent polynomial in Q."""
    __slots__ = ("d",)

    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v}

    def __add__(self, o):
        r = dict(self.d)
        for k, v in o.d.items():
            r[k] = r.get(k, 0) + v
        return L(r)

    def __neg__(self):
        return L({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if isinstance(o, int):
            return L({k: v * o for k, v in self.d.items()})
        r = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                r[k1 + k2] = r.get(k1 + k2, 0) + v1 * v2
        return L(r)

    def sh(self, n):
        return L({k + n: v for k, v in self.d.items()})

    def inv(self):
        return L({-k: v for k, v in self.d.items()})

    def __eq__(self, o):
        return self.d == o.d

    def __repr__(self):
        if not self.d:
            return "0"
        return " + ".join("%d*Q^%d" % (v, k) for k, v in sorted(self.d.items()))


ZERO, ONE = L(), L({0: 1})


def qp(n):
    return L({n: 1})


def poly(*c):
    """poly(c0, c1, ...) = c0 + c1 Q + ..."""
    return L({k: v for k, v in enumerate(c)})


@lru_cache(maxsize=None)
def gb(n, k):
    if k < 0 or n < 0 or k > n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    return gb(n - 1, k - 1) + gb(n - 1, k).sh(k)


def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-78s %s" % (name, "ok" if cond else "FAIL"))


@lru_cache(maxsize=None)
def P(eps, delta, M, kappa):
    """P^{(eps,delta)}_{M,kappa} of v137, sum over a >= 0, d >= 2a."""
    tot = ZERO
    if M < 0:
        return tot
    for a in range(0, M // 3 + 2):
        for d in range(2 * a, (M + a) // 2 + 2):
            g = gb(d + eps, 2 * a + eps) * gb(M + a + eps + delta, 2 * d + eps + delta)
            if g.d:
                e = 2 * (a * a - a * d + d * d) + (eps - delta) * a + (eps + 2 * delta - kappa) * d
                tot = tot + g.sh(e)
    return tot


@lru_cache(maxsize=None)
def Ke(par, top, i, m):
    """par = 0: K, L of v137 (kappa = 2i, M = i+m); par = 1: K°, L° of v138 (kappa = 2i+1, M = i+m+1)."""
    tot = ZERO
    n = i + m + par
    if n < 0:
        return tot
    for a in range(0, n // 3 + 3):
        for d in range(0, (n + a) // 2 + 2):
            g = gb(d + top, 2 * a) * gb(n + a, 2 * d)
            if g.d:
                tot = tot + g.sh(2 * (a * a - a * d + d * d) - (2 * i + par) * d)
    return tot


def K(i, m): return Ke(0, 0, i, m)
def J(i, m): return Ke(0, 0, i, m) - Ke(0, 1, i, m)
def Ko(i, m): return Ke(1, 0, i, m)
def Jo(i, m): return Ke(1, 0, i, m) - Ke(1, 1, i, m)


IMAX = 8
U = [Ko(i, 0) for i in range(IMAX + 6)]
V = [Ko(i, 1) for i in range(IMAX + 6)]

# the coefficient sequences of Theorems 131 (b), 132 (b), 133 (b), 134 (b)
MM = 34
def nxt(u1, u0, x, s0, sx):
    return (u1 + u1.sh(1)) - (u0.sh(1) - u0.sh(s0)) - x.sh(sx)
a_, b_, c_, e_ = [ONE, ONE], [ZERO, -ONE], [ZERO, -qp(2)], [ONE, poly(1, 1)]
A, B, co, eo = [ONE, ZERO], [ZERO, ONE], [poly(1, 1, -1), poly(1, 1, 0, 0, -1)], [-ONE, -poly(1, 0, 1)]
for m in range(0, MM - 1):
    a_.append(nxt(a_[m + 1], a_[m], c_[m], 2 * m + 2, 2 * m + 2))
    b_.append(nxt(b_[m + 1], b_[m], e_[m], 2 * m + 2, 2 * m + 2))
    c_.append(nxt(c_[m + 1], c_[m], a_[m + 1], 2 * m + 3, 2 * m + 4))
    e_.append(nxt(e_[m + 1], e_[m], b_[m + 1], 2 * m + 3, 2 * m + 4))
    A.append(nxt(A[m + 1], A[m], co[m], 2 * m + 3, 2 * m + 2))
    B.append(nxt(B[m + 1], B[m], eo[m], 2 * m + 3, 2 * m + 2))
    co.append(nxt(co[m + 1], co[m], A[m + 1], 2 * m + 4, 2 * m + 6))
    eo.append(nxt(eo[m + 1], eo[m], B[m + 1], 2 * m + 4, 2 * m + 6))
g = [(c_[m] - c_[m + 1]).sh(-m - 2) for m in range(MM - 1)]
h = [(e_[m] - e_[m + 1]).sh(-m - 2) for m in range(MM - 1)]
go = [ONE] + [(co[m - 1] - co[m]).sh(-m - 2) for m in range(1, MM - 1)]
ho = [ZERO] + [(eo[m - 1] - eo[m]).sh(-m - 2) for m in range(1, MM - 1)]
def Ge(n): return (g[n + 2] - g[n + 1]).sh(-n - 3) - a_[n + 2].sh(-1)
def He(n): return (h[n + 2] - h[n + 1]).sh(-n - 3) - b_[n + 2].sh(-1)
def GO(n): return (go[n + 2] - go[n + 1]).sh(-n - 2) - A[n + 1]
def HO(n): return (ho[n + 2] - ho[n + 1]).sh(-n - 2) - B[n + 1]


def table(l, s):
    """(parity of kappa, exponent, alpha, beta) of Theorem 136 (b)."""
    if l == 1:
        m = s // 2
        return (0, m * m, a_[m], b_[m]) if s % 2 == 0 else (1, m * m + m, A[m], B[m])
    if l == 2:
        m = s // 2
        return (0, m * m + m + 1, g[m], h[m]) if s % 2 == 1 else (1, m * m, go[m], ho[m])
    if l == 3:
        if s % 2 == 0:
            n = s // 2 - 1
            return (0, n * n + 2 * n + 3, Ge(n), He(n))
        n = (s - 1) // 2
        return (1, n * n + n + 1, GO(n), HO(n))
    if s % 2 == 1:
        n = (s - 3) // 2
        return (0, n * n + 4 * n + 6, Ge(n), He(n))
    n = s // 2 - 1
    return (1, n * n + 3 * n + 3, GO(n), HO(n))




# ---------------------------------------------------------------- definitions
def Y(Lv, u, v):
    """Y_L(u, v) = sum_k Q^(20 k^2 + u k) [L; v - 5k]"""
    t = ZERO
    for k in range(-Lv // 5 - 3, Lv // 5 + 4):
        b = gb(Lv, v - 5 * k)
        if b.d:
            t = t + b.sh(20 * k * k + u * k)
    return t


@lru_cache(maxsize=None)
def X(Lv, r, s):
    """X_L(r, s) = Y_L(5r - 4s, (L - r + s)/2) - Q^(rs) Y_L(5r + 4s, (L - r - s)/2), L = r - s mod 2"""
    assert (Lv - r + s) % 2 == 0
    return Y(Lv, 5 * r - 4 * s, (Lv - r + s) // 2) - Y(Lv, 5 * r + 4 * s, (Lv - r - s) // 2).sh(r * s)


RHO = {1: 1, 2: 3, 3: 2, 4: 4}          # rho_j for the columns j = 1, 2, 3, 4
# eta_{l,j} = (sign, power of Q): the table of Observation M28 (a)
ETA = {1: [(1, 0), (-1, 1), (-1, 0), (-1, 2)],
       2: [(-1, 1), (1, 0), (1, 0), (1, 0)],
       3: [(1, 3), (-1, 0), (-1, 1), (-1, -1)],
       4: [(-1, 6), (1, 1), (1, 3), (1, -1)]}

# ---------------------------------------------------------------- 1. Lemma P114
ok_h1 = ok_h2 = ok_h3 = ok_s1 = ok_s2 = ok_w = ok_r = ok_0 = True
cnt = 0
for Lv in range(0, 13):
    for u in range(-45, 46, 3):
        for v in range(-3, Lv + 4):
            ok_h1 = ok_h1 and Y(Lv, u, v) == Y(Lv, -u, Lv - v)
            ok_h2 = ok_h2 and Y(Lv, u, v) == Y(Lv, u + 40, v - 5).sh(20 + u)
            if Lv >= 1:
                ok_h3 = ok_h3 and Y(Lv, u, v) == Y(Lv - 1, u, v - 1) + Y(Lv - 1, u - 5, v).sh(v)
    for r in range(-6, 9):
        for s in range(-11, 12):
            if (Lv - r + s) % 2:
                continue
            x = X(Lv, r, s)
            ok_s1 = ok_s1 and x == X(Lv, -r, -s)
            ok_s2 = ok_s2 and X(Lv, r, -s) == -x.sh(-r * s)
            if r == 0 or s == 0 or s == 5:
                ok_w = ok_w and not x.d
            if Lv >= 1:
                ok_r = ok_r and x == X(Lv - 1, 4 - r, 5 - s) + X(Lv - 1, r - 1, s).sh((Lv - r + s) // 2)
            else:
                e = (1 if (r - s) % 10 == 0 else 0, 1 if (r + s) % 10 == 0 else 0)
                want = ZERO
                if e[0]:
                    k = (s - r) // 10
                    want = want + qp(20 * k * k + (5 * r - 4 * s) * k)
                if e[1]:
                    k = -(r + s) // 10
                    want = want - qp(20 * k * k + (5 * r + 4 * s) * k + r * s)
                ok_0 = ok_0 and x == want
            cnt += 1
check("1a. Y_L(u,v) = Y_L(-u, L-v), Y_L(u,v) = Q^(20+u) Y_L(u+40, v-5), Y_L(u,v) = Y_{L-1}(u,v-1) + Q^v Y_{L-1}(u-5,v), L <= 12", ok_h1 and ok_h2 and ok_h3)
check("1b. X_L(-r,-s) = X_L(r,s); X_L(r,-s) = -Q^(-rs) X_L(r,s): %d (L, r, s)" % cnt, ok_s1 and ok_s2)
check("1c. walls: X_L(0,s) = X_L(r,0) = X_L(r,5) = 0", ok_w)
check("1d. (R1) X_L(r,s) = X_{L-1}(4-r,5-s) + Q^((L-r+s)/2) X_{L-1}(r-1,s), -6 <= r <= 8, |s| <= 11, 1 <= L <= 12", ok_r)
check("1e. X_0(r,s): the two monomials", ok_0)
ok = all(X(0, r, s) == (ONE if r == s else ZERO) for r in range(1, 5) for s in range(1, 5) if (r - s) % 2 == 0)
check("1f. X_0(r,s) = delta_{rs} for 1 <= r, s <= 4", ok)
ok = True
for Lv in range(1, 15):
    for s in range(-3, 9):
        if (Lv - s) % 2 == 0:
            ok = ok and X(Lv, 4, s) == X(Lv, 1, 5 - s).sh((Lv - 4 + s) // 2)
            if Lv >= 2:
                ok = ok and X(Lv, 2, s) - X(Lv - 2, 2, s) == X(Lv - 2, 1, 5 - s).sh((Lv + 2 - s) // 2) + X(Lv - 1, 1, s).sh((Lv - 2 + s) // 2)
        else:
            ok = ok and X(Lv, 1, s) == X(Lv - 1, 3, 5 - s)
check("1g. X_L(1,s) = X_{L-1}(3,5-s); X_L(4,s) = Q^((L-4+s)/2) X_L(1,5-s); (D2) for X_L(2,s) - X_{L-2}(2,s); L <= 14, -3 <= s <= 8", ok)

# ---------------------------------------------------------------- 2. Theorem 137
SMAX = 27
ok, cnt = True, 0
for l in (1, 2, 3, 4):
    for s in range(0, SMAX + 1):
        par, gg, al, be = table(l, s)
        js = (1, 2) if par == 0 else (3, 4)
        cfs = (al, be) if par == 0 else (al + be * poly(1, 1), be)
        for j, cf in zip(js, cfs):
            sg, c = ETA[l][j - 1]
            e4 = s * s - (l - RHO[j]) ** 2
            assert e4 % 4 == 0
            lhs = cf.sh(gg) * (-1 if s % 2 else 1)
            ok = ok and lhs == X(s, l, RHO[j]).sh(c + e4 // 4) * sg
            cnt += 1
check("2a. (-1)^s Q^g coef_{l,j}(s) = eta_{l,j} Q^((s^2-(l-rho_j)^2)/4) X_s(l, rho_j): %d cases, s <= %d" % (cnt, SMAX), ok)

MX = 12
ok = all(a_[m] == X(2 * m, 1, 1) and b_[m] == -X(2 * m, 1, 3)
         and c_[m] == -X(2 * m, 3, 1).sh(2) and e_[m] == X(2 * m, 3, 3) for m in range(MX + 1))
check("2b. a_m = X_2m(1,1), b_m = -X_2m(1,3), c_m = -Q^2 X_2m(3,1), e_m = X_2m(3,3), m <= %d" % MX, ok)
ok = all(A[m] + B[m] * poly(1, 1) == X(2 * m + 1, 1, 2) and B[m] == X(2 * m + 1, 1, 4)
         and co[m] + eo[m] * poly(1, 1) == -X(2 * m + 1, 3, 2).sh(2) and eo[m] == -X(2 * m + 1, 3, 4) for m in range(MX + 1))
check("2c. A_m+(1+Q)B_m = X_{2m+1}(1,2), B_m = X_{2m+1}(1,4), c°_m+(1+Q)e°_m = -Q^2 X_{2m+1}(3,2), e°_m = -X_{2m+1}(3,4)", ok)
ok = all(g[m] == X(2 * m + 1, 2, 1) and h[m] == -X(2 * m + 1, 2, 3).sh(-1)
         and go[m] + ho[m] * poly(1, 1) == X(2 * m, 2, 2) and ho[m] == X(2 * m, 2, 4).sh(-1) for m in range(MX + 1))
check("2d. g_m = X_{2m+1}(2,1), h_m = -Q^-1 X_{2m+1}(2,3), g°_m+(1+Q)h°_m = X_2m(2,2), h°_m = Q^-1 X_2m(2,4)", ok)
ok = all(Ge(n) == X(2 * n + 2, 3, 1) and He(n) == -X(2 * n + 2, 3, 3).sh(-2)
         and Ge(n) == X(2 * n + 3, 4, 1).sh(-n) and He(n) == -X(2 * n + 3, 4, 3).sh(-n - 3) for n in range(-1, MX))
ok = ok and all(GO(n) + HO(n) * poly(1, 1) == X(2 * n + 2, 4, 2).sh(-n) and HO(n) == X(2 * n + 2, 4, 4).sh(-n - 3) for n in range(-1, MX))
ok = ok and all(GO(n) + HO(n) * poly(1, 1) == X(2 * n + 1, 3, 2) and HO(n) == X(2 * n + 1, 3, 4).sh(-2) for n in range(0, MX))
check("2e. G_n, H_n, G°_n+(1+Q)H°_n, H°_n as X(3,.) and as Q^(-n) X(4,.), -1 <= n < %d" % MX, ok)

ok = True
for s in (1, 2, 3, 4):
    for Lv in range(2 + (s + 1) % 2, 2 * MX, 2):
        x1, x2, x3 = X(Lv - 2, 1, s), X(Lv - 2, 2, 5 - s), X(Lv - 2, 3, s)
        ok = ok and X(Lv, 1, s) == x1 + x2.sh((Lv + 1 - s) // 2)
        ok = ok and X(Lv, 2, 5 - s) == x2 + x1.sh((Lv - 3 + s) // 2) + x3.sh((Lv + 3 - s) // 2)
        ok = ok and X(Lv, 3, s) == x3 + x2.sh((Lv - 3 + s) // 2) + x1.sh(Lv - 3 + s)
check("2f. the three-term system in steps of 2 for (X(1,s), X(2,5-s), X(3,s)), s = 1..4", ok)

def one(n): return ONE - qp(n)
ok = all(c_[m + 1] - c_[m] == -a_[m + 1].sh(1) + (one(2 * m + 1) * a_[m]).sh(1)
         and e_[m + 1] - e_[m] == -b_[m + 1].sh(1) + (one(2 * m + 1) * b_[m]).sh(1)
         and co[m + 1] - co[m] == -A[m + 1].sh(2) + (one(2 * m + 2) * A[m]).sh(2)
         and eo[m + 1] - eo[m] == -B[m + 1].sh(2) + (one(2 * m + 2) * B[m]).sh(2) for m in range(0, 2 * MX))
check("2g. c_{m+1}-c_m = -Q a_{m+1} + Q(1-Q^(2m+1)) a_m (also e, b); c°_{m+1}-c°_m = -Q^2 A_{m+1} + Q^2(1-Q^(2m+2)) A_m (also e°, B)", ok)
ok = all(J(i, m + 1) - J(i, m) == -K(i, m + 1).sh(1) + (one(2 * m + 1) * K(i, m)).sh(1)
         and Jo(i, m + 1) - Jo(i, m) == -Ko(i, m + 1).sh(1) + (one(2 * m + 2) * Ko(i, m)).sh(1)
         for i in range(0, 7) for m in range(0, 7))
check("2h. from the sums: J(i,m+1)-J(i,m) = -Q K(i,m+1) + Q(1-Q^(2m+1)) K(i,m); J°: the same with Q^(2m+2); i, m <= 6", ok)
ok = all(K(0, m) == X(2 * m, 1, 1) and K(1, m) == X(2 * m, 1, 1) + X(2 * m, 1, 3) for m in range(0, 11))
check("2i. the double sums: K(0,m) = X_2m(1,1), K(1,m) = X_2m(1,1) + X_2m(1,3), m <= 10", ok)

# ---------------------------------------------------------------- series
import flint
N, SH = 220, 40
NT = N + SH
flint.ctx.cap = NT
S = flint.fmpz_series
def ser(p, extra=0):
    """Q^{SH + extra} p as a series"""
    out = [0] * NT
    for k, v in p.d.items():
        e = k + extra + SH
        assert e >= 0
        if e < NT:
            out[e] += v
    return S(out)
LMAX = 2 * int((N + 30) ** 0.5) + 6
invq = [S([1])]
for j in range(1, LMAX + 2):
    invq.append(invq[-1] * S([1 if k % j == 0 else 0 for k in range(NT)]))
qinf = S([1])
for j in range(1, NT):
    qinf = qinf * S([1] + [0] * (j - 1) + [-1])
def same(x, y, n):
    return all(int(x[k]) == int(y[k]) for k in range(n))
def num(rho, sig, p=5, pp=9):
    """N(rho, sigma) of M(p, p'), any integers rho, sigma"""
    d = {}
    for n in range(-14, 15):
        for ex, v in ((n * (p * pp * n + pp * rho - p * sig), 1), ((p * n + rho) * (pp * n + sig), -1)):
            d[ex] = d.get(ex, 0) + v
    return L(d)

# ---------------------------------------------------------------- 3. Lemma P115
SH3 = 90
ok, cnt = True, 0
for r in range(-2, 7):
    for s in range(-3, 8):
        tot = S([0])
        d2 = (r - s) ** 2
        for Lv in range((r - s) % 2, LMAX, 2):
            e4 = Lv * Lv - d2
            x = X(Lv, r, s)
            if x.d and e4 // 4 + min(x.d) + SH3 < NT:
                tot += ser(x, e4 // 4 + SH3 - SH) * invq[Lv]
        ok = ok and same(tot * qinf, ser(num(s, 2 * r), SH3 - SH), N)
        cnt += 1
check("3. sum_L Q^((L^2-(r-s)^2)/4) X_L(r,s)/(Q)_L = N(s,2r)/(Q)_inf: %d pairs (r,s), -2 <= r <= 6, -3 <= s <= 7, below Q^%d" % (cnt, N - SH3), ok)

# ---------------------------------------------------------------- 4. Theorem 138
Lam = []
for l in (1, 2, 3, 4):
    row = [S([0]) for _ in range(4)]
    for s in range(0, LMAX + 1):
        par, gg, al, be = table(l, s)
        sg = -1 if s % 2 else 1
        if par == 0:
            row[0] += sg * ser(al, gg) * invq[s]
            row[1] += sg * ser(be, gg) * invq[s]
        else:
            row[2] += sg * ser(al + be * poly(1, 1), gg) * invq[s]
            row[3] += sg * ser(be, gg) * invq[s]
    Lam.append(row)
ok = True
for l in (1, 2, 3, 4):
    for j in range(4):
        sg, c = ETA[l][j]
        ok = ok and same(Lam[l - 1][j] * qinf, sg * ser(num(RHO[j + 1], 2 * l), c), N)
check("4. (Q)_inf Lambda_{l,j} = eta_{l,j} N(rho_j, 2l) from the definition of Lambda: sixteen series below Q^%d" % (N - SH), ok)

# ---------------------------------------------------------------- 5. Theorem 139
def det(Mt, zero):
    n = len(Mt)
    if n == 1:
        return Mt[0][0]
    tot = zero
    for j in range(n):
        tot = tot + (-1 if j % 2 else 1) * Mt[0][j] * det([r[:j] + r[j + 1:] for r in Mt[1:]], zero)
    return tot
# exponents and signs of the table: c(l,rho) + rho l = l(l+1)/2 + f(rho); sign = (-1)^(l+1) * (+ for rho = 1, - else)
f = {1: 0, 2: 1, 3: 3, 4: 5}
ok = True
for l in (1, 2, 3, 4):
    for j in (1, 2, 3, 4):
        sg, c = ETA[l][j - 1]
        rho = RHO[j]
        ok = ok and c + rho * l == l * (l + 1) // 2 + f[rho] and sg == (-1) ** (l + 1) * (1 if rho == 1 else -1)
check("5a. eta_{l,j}: exponent c + rho l = l(l+1)/2 + f(rho), f = 0, 1, 3, 5; sign (-1)^(l+1) (+, -, -, -)", ok)
from fractions import Fraction as Fr
E = sum(l * (l + 1) // 2 for l in range(1, 5)) + sum(f.values()) - Fr(9 * 30, 20) - Fr(5 * 30, 9) + Fr(1, 6)
check("5b. total exponent 20 + 9 - 27/2 - 50/3 + 1/6 = -1", E == -1)
# the theta determinant itself, as series: det (eta N) = Q^-1 (Q)_inf^4
flint.ctx.cap = NT
Mth = [[ETA[l][j][0] * ser(num(RHO[j + 1], 2 * l), ETA[l][j][1]) for j in range(4)] for l in (1, 2, 3, 4)]
D = det(Mth, S([0]))
tgt = qinf * qinf * qinf * qinf
okd = all(int(D[k]) == (int(tgt[k - 4 * SH + 1]) if k >= 4 * SH - 1 else 0) for k in range(NT))
check("5c. det (eta_{l,j} N(rho_j, 2l)) = Q^-1 (Q)_inf^4 below Q^%d" % (NT - 4 * SH), okd)
D2 = det(Lam, S([0]))
check("5d. det Lambda = Q^-1 below Q^%d (from the definition of Lambda)" % (NT - 4 * SH),
      int(D2[4 * SH - 1]) == 1 and all(int(D2[k]) == 0 for k in range(NT) if k != 4 * SH - 1))

# the Macdonald identity of type C_n in the form of Rosengren and Schlosser, Proposition 6.1, numerically
import mpmath as mp
mp.mp.dps = 40
def theta(x, p):
    r = mp.mpf(1)
    for j in range(0, 400):
        t = p ** j
        if abs(t) < mp.mpf(10) ** (-60):
            break
        r *= (1 - x * t) * (1 - p * t / x)
    return r
def poch(p):
    r = mp.mpf(1)
    for j in range(1, 400):
        t = p ** j
        if abs(t) < mp.mpf(10) ** (-60):
            break
        r *= 1 - t
    return r
worst = mp.mpf(0)
for n in (1, 2, 3, 4):
    p = mp.mpf("0.11")
    xs = [mp.mpc(mp.mpf("0.7") + mp.mpf("0.13") * i, mp.mpf("0.21") - mp.mpf("0.09") * i) for i in range(1, n + 1)]
    P = p ** (2 * n + 2)
    Mt = mp.matrix(n, n)
    for i in range(n):
        for j in range(1, n + 1):
            Mt[i, j - 1] = xs[i] ** (j - n - 1) * theta(-p ** j * xs[i] ** (2 * n + 2), P) \
                - xs[i] ** (n + 1 - j) * theta(-p ** j * xs[i] ** (-2 * n - 2), P)
    W = mp.mpf(1)
    for i in range(n):
        W *= theta(xs[i] ** 2, p) / xs[i]
        for j in range(i + 1, n):
            W *= theta(xs[i] * xs[j], p) * theta(xs[i] / xs[j], p) / xs[i]
    rhs = poch(p) ** n / poch(P) ** n * W
    worst = max(worst, abs(mp.det(Mt) / rhs - 1))
print("    Macdonald C_n, n = 1..4, p = 0.11, complex x: largest relative difference %s" % mp.nstr(worst, 3))
check("5e. the determinant form of the Macdonald identity of type C_n holds numerically, n = 1, 2, 3, 4 (10^-30)", worst < mp.mpf(10) ** (-30))

# the count of the classes: for x_l = Q^l, p = Q^(2k+1) every class {a, 2k+1-a}, a = 1..k, occurs k times
ok = True
for k in range(1, 13):
    cntc = {}
    vals = [2 * l for l in range(1, k + 1)]
    vals += [i + j for i in range(1, k + 1) for j in range(i + 1, k + 1)]
    vals += [j - i for i in range(1, k + 1) for j in range(i + 1, k + 1)]
    for v in vals:
        a = v % (2 * k + 1)
        a = min(a, 2 * k + 1 - a)
        cntc[a] = cntc.get(a, 0) + 1
    ok = ok and cntc == {a: k for a in range(1, k + 1)}
check("5f. among 2l, l_i + l_j, l_j - l_i (1 <= l, l_i < l_j <= k) every class {a, 2k+1-a} occurs k times, k <= 12", ok)

# other k: det (Q^(-rho l) N^{(k)}(rho, 2l)), rho, l = 1..k, for M(k+1, 2k+1), is a monomial times (Q)_inf^k
ok = True
for k in (1, 2, 3, 4, 5):
    Mk = [[num(rho, 2 * l, k + 1, 2 * k + 1).sh(-rho * l) for rho in range(1, k + 1)] for l in range(1, k + 1)]
    lo = min(min(x.d) for row in Mk for x in row)
    shk = max(0, -lo)
    Ms = [[ser(x, shk - SH) for x in row] for row in Mk]
    Dk = det(Ms, S([0]))
    cs = [int(Dk[i]) for i in range(NT)]
    first = next(i for i, v in enumerate(cs) if v)
    tk = S([1])
    for _ in range(k):
        tk = tk * qinf
    lim = 120
    ok = ok and abs(cs[first]) == 1 and all(cs[first + i] == cs[first] * int(tk[i]) for i in range(lim))
    print("    k = %d: det = %s Q^%d (Q)_inf^%d below Q^%d" % (k, "+" if cs[first] > 0 else "-", first - k * shk, k, lim))
check("5g. det (Q^(-rho l) N(rho, 2l)) of M(k+1, 2k+1) = +-Q^e (Q)_inf^k, k = 1..5", ok)

# ---------------------------------------------------------------- 6. the weighted generating functions
# omega_m = Q^(m^2)/(Q)_2m, omega°_m = Q^(m^2+m)/(Q)_(2m+1), T x^m = Q^(2m) x^m
# p(T) = Q/T - (1+Q) + T = omega_{m-1}/omega_m at T = Q^(2m); p°(T) = 1/T - (1+Q) + Q T = omega°_{m-1}/omega°_m
ok = True
for m in range(0, 14):
    T = qp(2 * m)
    p_e = qp(1 - 2 * m) - poly(1, 1) + T
    p_o = qp(-2 * m) - poly(1, 1) + T.sh(1)
    ok = ok and p_e == (one(2 * m - 1) * one(2 * m)).sh(1 - 2 * m) if m >= 1 else ok and not p_e.d
    ok = ok and p_o == (one(2 * m) * one(2 * m + 1)).sh(-2 * m)
check("6a. p(Q^2m) = Q^(1-2m)(1-Q^(2m-1))(1-Q^2m), p(1) = 0; p°(Q^2m) = Q^(-2m)(1-Q^2m)(1-Q^(2m+1)), p°(1) = 0", ok)
# coefficient of x^(m+2) of the four equations, divided by omega_m resp. omega°_m
ok = True
for m in range(0, 14):
    for (u, w) in ((a_, c_), (b_, e_)):
        ok = ok and u[m + 2] == u[m + 1] * poly(1, 1) - u[m].sh(1) + (u[m] - w[m]).sh(2 * m + 2)
        ok = ok and w[m + 2] == w[m + 1] * poly(1, 1) - w[m].sh(1) + w[m].sh(2 * m + 3) - u[m + 1].sh(2 * m + 4)
    for (u, w) in ((A, co), (B, eo)):
        ok = ok and u[m + 2] == u[m + 1] * poly(1, 1) - u[m].sh(1) + u[m].sh(2 * m + 3) - w[m].sh(2 * m + 2)
        ok = ok and w[m + 2] == w[m + 1] * poly(1, 1) - w[m].sh(1) + w[m].sh(2 * m + 4) - u[m + 1].sh(2 * m + 6)
check("6b. the four homogeneous q-difference equations, coefficient by coefficient, m <= 13", ok)

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
