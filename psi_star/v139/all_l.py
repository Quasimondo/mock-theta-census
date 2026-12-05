#!/usr/bin/env python3
"""Addendum v139: k = 4, l = 2, 3, 4.  The sums P^{(1,0)} and P^{(1,1)} lie in
the spaces of l = 1 (Theorems 133, 134); Observation M27 (b), (c) for all l.

Exact arithmetic: Laurent polynomials in Q with integer coefficients
(dictionaries), polynomials in w = 1/z with such coefficients.
No series are truncated; every check is an identity of finite sums.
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


IMAX, MMAX = 9, 7
U = [Ko(i, 0) for i in range(IMAX + 1)]
V = [Ko(i, 1) for i in range(IMAX + 1)]

# 1. the termwise identities of Theorem 133 (a)
check("1a. (E) P10_{i+m,2i} = Q^{i-m-2} (J(i,m) - J(i,m+1)), i <= %d, m <= %d" % (IMAX, MMAX),
      all(P(1, 0, i + m, 2 * i) == (J(i, m) - J(i, m + 1)).sh(i - m - 2)
          for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("1b. (O) P10_{i+m,2i+1} = Q^{i-m-1} (J°(i,m-1) - J°(i,m)), m >= 0",
      all(P(1, 0, i + m, 2 * i + 1) == (Jo(i, m - 1) - Jo(i, m)).sh(i - m - 1)
          for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("1c. Lemma P112: J°(i,-1) - J°(i,0) = Q U_i, i <= %d" % IMAX,
      all(Jo(i, -1) - Jo(i, 0) == U[i].sh(1) for i in range(IMAX + 1)))
check("1d. (O0) P10_{i,2i+1} = Q^i U_i", all(P(1, 0, i, 2 * i + 1) == U[i].sh(i) for i in range(IMAX + 1)))

# the coefficient sequences of Theorems 131 (b) and 132 (b)
MM = 12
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

g = [(c_[m] - c_[m + 1]).sh(-m - 2) for m in range(MM)]
h = [(e_[m] - e_[m + 1]).sh(-m - 2) for m in range(MM)]
go = [ONE] + [(co[m - 1] - co[m]).sh(-m - 2) for m in range(1, MM)]
ho = [ZERO] + [(eo[m - 1] - eo[m]).sh(-m - 2) for m in range(1, MM)]

# 2. Theorem 133 (b)
check("2a. P10_{i+m,2i} = Q^i (g_m K(i,0) + h_m J(i,0)), i <= %d, m <= %d" % (IMAX, MMAX),
      all(P(1, 0, i + m, 2 * i) == (g[m] * K(i, 0) + h[m] * J(i, 0)).sh(i)
          for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("2b. P10_{i+m,2i+1} = Q^i (g°_m U_i + h°_m V_i), i <= %d, m <= %d" % (IMAX, MMAX),
      all(P(1, 0, i + m, 2 * i + 1) == (go[m] * U[i] + ho[m] * V[i]).sh(i)
          for i in range(IMAX + 1) for m in range(MMAX + 1)))
det_e = P(1, 0, 0, 0) * P(1, 0, 2, 2) - P(1, 0, 1, 0) * P(1, 0, 1, 2)
det_o = P(1, 0, 0, 1) * P(1, 0, 2, 3) - P(1, 0, 1, 1) * P(1, 0, 1, 3)
check("2c. minors at i, m <= 1: even kappa Q^2, odd kappa 1", det_e == qp(2) and det_o == ONE)
print("    even: %r   odd: %r" % (det_e, det_o))

# 3. Theorem 134
check("3a. (*) P11_{M-2,k} = Q^{k-1} [Q^{-M} (P10_{M,k} - P10_{M-1,k}) - P00_{M,k}], M <= 10, k = -1..8",
      all(P(1, 1, M - 2, k) == ((P(1, 0, M, k) - P(1, 0, M - 1, k)).sh(-M) - P(0, 0, M, k)).sh(k - 1)
          for M in range(0, 11) for k in range(-1, 9)))
NMAX = 6
def ge(n): return (g[n + 2] - g[n + 1]).sh(-n - 3) - a_[n + 2].sh(-1)
def he(n): return (h[n + 2] - h[n + 1]).sh(-n - 3) - b_[n + 2].sh(-1)
def gO(n): return (go[n + 2] - go[n + 1]).sh(-n - 2) - A[n + 1]
def hO(n): return (ho[n + 2] - ho[n + 1]).sh(-n - 2) - B[n + 1]
check("3b. P11_{i+n,2i} = Q^{2i} (G_n K(i,0) + H_n J(i,0)), i <= %d, -1 <= n <= %d" % (IMAX, NMAX),
      all(P(1, 1, i + n, 2 * i) == (ge(n) * K(i, 0) + he(n) * J(i, 0)).sh(2 * i)
          for i in range(IMAX + 1) for n in range(-1, NMAX + 1)))
check("3c. P11_{i+n,2i+1} = Q^{2i} (G°_n U_i + H°_n V_i), i <= %d, -1 <= n <= %d" % (IMAX, NMAX),
      all(P(1, 1, i + n, 2 * i + 1) == (gO(n) * U[i] + hO(n) * V[i]).sh(2 * i)
          for i in range(IMAX + 1) for n in range(-1, NMAX + 1)))
d3e = P(1, 1, 0, 0) * P(1, 1, 2, 2) - P(1, 1, 1, 0) * P(1, 1, 1, 2)
d3o = P(1, 1, 0, 1) * P(1, 1, 2, 3) - P(1, 1, 1, 1) * P(1, 1, 1, 3)
check("3d. minors of P11 at i, n in {0, 1} are not zero", bool(d3e.d) and bool(d3o.d))
print("    even: %r   odd: %r" % (d3e, d3o))
print("    G_-1, H_-1 = %r, %r ; G°_-1, H°_-1 = %r, %r" % (ge(-1), he(-1), gO(-1), hO(-1)))

# 4. Corollary 17: with the exponent F of M27 (a), all four l in the space of l = 1
def chi(l): return [1 if l > j else 0 for j in (1, 2, 3)]
def F(l, s, k):
    c1, c2, c3 = chi(l); c = c1 + c2 + c3
    M2 = s + k - c
    assert M2 % 2 == 0
    M = M2 // 2
    return M * M + M * (c1 + c2 + 2 * c3 - k) + c + c1 * c2 + c1 * c3 + c2 * c3 - k * c + k * (k - 1) // 2, M
ok_e = ok_o = True
count = 0
for l in (1, 2, 3, 4):
    c1, c2, c3 = chi(l); c = c1 + c2 + c3
    for s in range(0, 14):
        for par in (0, 1):
            if (s + par - c) % 2:
                continue
            X = []
            for i in range(0, IMAX):
                k = 2 * i + par
                f, M = F(l, s, k)
                X.append(P(c1, c2, M, k).sh(f - (i * i - i if par == 0 else i * i)))
            if par == 0:
                al, be = X[0] * 2 - X[1], X[1] - X[0]
                good = all(X[i] == al * K(i, 0) + be * K(i, 1) for i in range(IMAX))
                ok_e = ok_e and good
            else:
                al, be = V[1] * X[0] - V[0] * X[1], X[1] - U[1] * X[0]
                good = all(X[i] == al * U[i] + be * V[i] for i in range(IMAX))
                ok_o = ok_o and good
            count += 1
check("4a. Q^{F - i^2 + i} P^{(l)}_{M,2i} in span(K(i,0), K(i,1)), l = 1..4, s <= 13, i <= %d" % (IMAX - 1), ok_e)
check("4b. Q^{F - i^2} P^{(l)}_{M,2i+1} in span(U_i, V_i), l = 1..4, s <= 13, i <= %d" % (IMAX - 1), ok_o)
print("    rows tested: %d" % count)

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
