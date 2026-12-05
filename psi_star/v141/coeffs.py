#!/usr/bin/env python3
"""Addendum v141: k = 4, the coefficient series of the collapse.

1. The coefficients of the terms as functions of s (Theorem 136 (b)), exactly.
2. The orders in Q of the coefficients and of the weights (Lemma P113).
3. The sixteen coefficient series against the characters of M(5,9), and the
   determinant (Observation M28), as power series (python-flint).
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
MM = 30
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


def chi(l): return [1 if l > j else 0 for j in (1, 2, 3)]
def Fexp(l, s, k):
    c1, c2, c3 = chi(l); c = c1 + c2 + c3
    M = (s + k - c) // 2
    return M * M + M * (c1 + c2 + 2 * c3 - k) + c + c1 * c2 + c1 * c3 + c2 * c3 - k * c + k * (k - 1) // 2, M

# 1. the terms: Q^F P^{(l)}_{M,kappa} = Q^{g + i^2 - i} (alpha K(i,0) + beta J(i,0)) and the odd analogue
ok, cnt = True, 0
SMAX = 13
for l in (1, 2, 3, 4):
    c1, c2, c3 = chi(l)
    for s in range(0, SMAX + 1):
        par, gg, al, be = table(l, s)
        for i in range(0, IMAX + 1):
            k = 2 * i + par
            f, M = Fexp(l, s, k)
            lhs = P(c1, c2, M, k).sh(f)
            if par == 0:
                rhs = (al * K(i, 0) + be * J(i, 0)).sh(gg + i * i - i)
            else:
                rhs = (al * U[i] + be * V[i]).sh(gg + i * i)
            ok = ok and lhs == rhs
            cnt += 1
check("1. Q^F P^{(l)}_{M,kappa} = Q^{g + i^2 - i}(alpha K(i,0) + beta J(i,0)) resp. Q^{g + i^2}(alpha U_i + beta V_i): %d cases" % cnt, ok)

# 2. orders
def low(p): return min(p.d) if p.d else 10 ** 9
def deg(p): return max(p.d) if p.d else -10 ** 9
S2 = 48
ok = all(4 * low(x.sh(gg)) >= s * s - 4 * s - 20
         for l in (1, 2, 3, 4) for s in range(0, S2 + 1) for (par, gg, al, be) in [table(l, s)] for x in (al, be))
check("2a. order of Q^g alpha, Q^g beta >= s^2/4 - s - 5, l = 1..4, s <= %d" % S2, ok)
I2 = 14
ok = all(3 * deg(K(0, m)) <= 2 * m * m and 3 * deg(K(1, m)) <= 2 * m * m
         and 12 * deg(Ko(0, m)) <= 2 * (2 * m + 1) ** 2 and 12 * deg(Ko(1, m)) <= 2 * (2 * m + 1) ** 2 for m in range(I2 + 1))
check("2b. deg K(0,m), K(1,m) <= 2m^2/3; deg K°(0,m), K°(1,m) <= (2/3)(m + 1/2)^2, m <= %d" % I2, ok)
ok = all(3 * low(K(i, 0).sh(i * i - i)) >= i * i - 3 * i and 3 * low(K(i, 1).sh(i * i - i)) >= i * i - 3 * i
         and 6 * low(Ko(i, 0).sh(i * i)) >= 2 * i * i - 4 * i - 1 and 6 * low(Ko(i, 1).sh(i * i)) >= 2 * i * i - 4 * i - 1
         for i in range(I2 + 1))
check("2c. order of the weights >= i^2/3 - i (even), >= i^2/3 - 2i/3 - 1/6 (odd), i <= %d" % I2, ok)

# 3. the coefficient series
import flint
N, SH = 300, 12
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
invq = [S([1])]
for j in range(1, S2 + 2):
    invq.append(invq[-1] * S([1 if k % j == 0 else 0 for k in range(NT)]))
qinf = S([1])
for j in range(1, NT):
    qinf = qinf * S([1] + [0] * (j - 1) + [-1])
Lam = []
smax_used = 0
for l in (1, 2, 3, 4):
    r = [S([0]) for _ in range(4)]
    for s in range(0, S2 + 1):
        par, gg, al, be = table(l, s)
        if 4 * (N + 8) < s * s - 4 * s - 20:
            continue
        smax_used = max(smax_used, s)
        sg = -1 if s % 2 else 1
        if par == 0:
            r[0] += sg * ser(al, gg) * invq[s]
            r[1] += sg * ser(be, gg) * invq[s]
        else:
            r[2] += sg * ser(al + be * poly(1, 1), gg) * invq[s]
            r[3] += sg * ser(be, gg) * invq[s]
    Lam.append(r)
print("    terms up to s = %d used; series to Q^%d" % (smax_used, N))

def num59(rho, sig):
    d = {}
    for n in range(-5, 6):
        for ex, v in ((n * (45 * n + 9 * rho - 5 * sig), 1), ((5 * n + rho) * (9 * n + sig), -1)):
            d[ex] = d.get(ex, 0) + v
    return L(d)
# (sign, power of Q, rho) for the four columns; sigma = 2 l
expect = {1: [(1, 0, 1), (-1, 1, 3), (-1, 0, 2), (-1, 2, 4)],
          2: [(-1, 1, 1), (1, 0, 3), (1, 0, 2), (1, 0, 4)],
          3: [(1, 3, 1), (-1, 0, 3), (-1, 1, 2), (-1, -1, 4)],
          4: [(-1, 6, 1), (1, 1, 3), (1, 3, 2), (1, -1, 4)]}
def same(x, y, n):
    return all(int(x[k]) == int(y[k]) for k in range(n))
ok = True
for l in (1, 2, 3, 4):
    for j in range(4):
        sign, pw, rho = expect[l][j]
        ok = ok and same(Lam[l - 1][j] * qinf, sign * ser(num59(rho, 2 * l), pw), N)
check("3a. (Q)_inf Lambda_{l,j} = sign Q^c N(rho_j, 2l), rho = 1, 3, 2, 4: sixteen series below Q^%d" % (N - SH), ok)
def det(Mt):
    n = len(Mt)
    if n == 1:
        return Mt[0][0]
    tot = S([0])
    for j in range(n):
        tot += (-1 if j % 2 else 1) * Mt[0][j] * det([r[:j] + r[j + 1:] for r in Mt[1:]])
    return tot
D = det(Lam)
cs = [int(D[k]) for k in range(NT)]
ND = N - 3 * SH
check("3b. det Lambda = Q^{-1} below Q^%d" % (ND - 4 * SH), cs[4 * SH - 1] == 1 and all(v == 0 for k, v in enumerate(cs[:ND]) if k != 4 * SH - 1))
m_e = Lam[0][0] * Lam[1][1] - Lam[0][1] * Lam[1][0]
m_o = Lam[0][2] * Lam[1][3] - Lam[0][3] * Lam[1][2]
check("3c. minors of rows l = 1, 2: columns 1, 2: 1 + O(Q); columns 3, 4: -1 + O(Q)",
      all(int(m_e[k]) == 0 for k in range(2 * SH)) and int(m_e[2 * SH]) == 1
      and all(int(m_o[k]) == 0 for k in range(2 * SH)) and int(m_o[2 * SH]) == -1)
print("    first terms of Lambda_{1,1}: %s" % [int(Lam[0][0][SH + k]) for k in range(12)])

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
