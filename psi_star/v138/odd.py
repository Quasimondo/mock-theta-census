#!/usr/bin/env python3
"""Addendum v138: k = 4, l = 1, odd kappa and odd s.  The array
K_odd(i, m) = P_{i+m+1, 2i+1} has rank two (Theorem 132).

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
def Ke(top, i, m):
    """sum Q^{2(a^2-ad+d^2)-(2i+1)d} [d+top; 2a] [i+m+1+a; 2d]; top = 0: K_odd, top = 1: L_odd."""
    tot = ZERO
    n = i + m + 1
    if n < 0:
        return tot
    for a in range(0, n // 3 + 3):
        for d in range(0, (n + a) // 2 + 2):
            g = gb(d + top, 2 * a) * gb(n + a, 2 * d)
            if g.d:
                tot = tot + g.sh(2 * (a * a - a * d + d * d) - (2 * i + 1) * d)
    return tot


def K(i, m):
    return Ke(0, i, m)


def J(i, m):
    return Ke(0, i, m) - Ke(1, i, m)


def Pv136(M, kappa):
    tot = ZERO
    for n1 in range(0, M + 1):
        for n2 in range(n1, M + 1):
            if n1 + 2 * n2 <= M:
                H = 2 * n1 * n1 + 2 * n1 * n2 + 2 * n2 * n2 - kappa * (n1 + n2)
                tot = tot + (gb(n1 + n2, n2 - n1) * gb(M + n1, M - n1 - 2 * n2)).sh(H)
    return tot


IMAX, MMAX = 9, 8
U = [K(i, 0) for i in range(IMAX + 1)]
V = [K(i, 1) for i in range(IMAX + 1)]

# 1. the array, the reflection, the basis rows
check("1a. K_odd(i,m) = P_{i+m+1,2i+1} of v136, i <= %d, m <= %d" % (IMAX, MMAX),
      all(K(i, m) == Pv136(i + m + 1, 2 * i + 1) for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("1b. reflection K_odd(i,m)(Q) = K_odd(m,i)(1/Q), i, m <= %d" % MMAX,
      all(K(i, m) == K(m, i).inv() for i in range(MMAX + 1) for m in range(MMAX + 1)))
check("1c. U_0 = 1, V_0 = 1+Q, U_1 = 1+1/Q, V_1 = Q+3+1/Q; determinant 1",
      U[0] == ONE and V[0] == poly(1, 1) and U[1] == poly(1, 1).sh(-1) and V[1] == poly(1, 3, 1).sh(-1)
      and U[0] * V[1] - V[0] * U[1] == ONE)

# 2. Lemma P111 (b): the certificate with two parameters, as a polynomial identity in w
def wadd(p, r):
    out = dict(p)
    for k, v in r.items():
        out[k] = out.get(k, ZERO) + v
    return {k: v for k, v in out.items() if v.d}

def wscale(p, c, wshift=0):
    return {k + wshift: v * c for k, v in p.items() if (v * c).d}

def wneg(p):
    return {k: -v for k, v in p.items()}

def wlin(p, e):
    return wadd(p, wscale(p, -qp(e), 1))

def R(n):
    return {a: gb(n, 2 * a).sh(2 * a * a) for a in range(0, n // 2 + 1) if gb(n, 2 * a).d}

def cert(d, c3, c4):
    # Q w T_d (Qw;Q)_{2d}  ==  Q w [N_{d+1} - N_d (1 - Q^{2d-1} w)(1 - Q^{2d} w)]
    Qc1 = poly(-1, -1, 0, 0, 1) * c4 + poly(-1, -1, 1) * c3      # Q c1
    Qc2 = poly(1, 0, 1) * c4 + ONE * c3                          # Q c2
    C = c3 + c4
    diff = wadd(R(d), wneg(R(d + 1)))                            # Q^d S_d
    lhs = wscale(R(d), Qc1.sh(2 * d), 1)
    lhs = wadd(lhs, wscale(R(d), Qc2.sh(4 * d), 2))
    lhs = wadd(lhs, wscale(diff, qp(2 * d + 1) * c3, 1))
    lhs = wadd(lhs, wscale(diff, qp(4 * d + 1) * c4, 2))
    n1 = wadd(wscale(R(d + 1), qp(1) * (-C)), wadd(wscale(R(d), qp(2 * d + 4) * c4, 1), wscale(R(d), qp(2) * C)))
    n0 = wadd(wscale(R(d), qp(1) * (-C)), wadd(wscale(R(d - 1), qp(2 * d + 2) * c4, 1), wscale(R(d - 1), qp(2) * C)))
    n0 = wlin(wlin(n0, 2 * d - 1), 2 * d)
    return lhs == wadd(n1, wneg(n0))

DMAX = 12
for (c3, c4) in ((1, 0), (0, 1), (2, -3), (5, 7)):
    check("2. certificate, (c3, c4) = (%d, %d), 1 <= d <= %d" % (c3, c4, DMAX),
          all(cert(d, c3, c4) for d in range(1, DMAX + 1)))

# 3. Theorem 132 (a): the system on the finite sums, with the terms at negative i
def d_(c):
    return ONE if c else ZERO

sA = all(J(i, 0).sh(1) - poly(1, 1, -1) * K(i, 0) + K(i, 1)
         == d_(i == -2) + poly(0, -1, 1) * d_(i == -1) for i in range(-3, IMAX + 1))
sB = all(J(i, 1).sh(1) - poly(1, 1, 0, 0, -1) * K(i, 0) + poly(1, 0, 1) * K(i, 1)
         == poly(1, 0, 1) * d_(i == -2) + poly(0, -1, 1) * d_(i == -1) for i in range(-3, IMAX + 1))
sa = all(K(i, m + 2) - (K(i, m + 1) + K(i, m + 1).sh(1)) + (K(i, m).sh(1) - K(i, m).sh(2 * m + 3))
         + J(i, m).sh(2 * m + 3) == d_(i == -m - 3) - d_(i == -m - 2).sh(1)
         for m in range(0, MMAX - 1) for i in range(-m - 4, IMAX + 1))
sb = all(J(i, m + 2) - (J(i, m + 1) + J(i, m + 1).sh(1)) + (J(i, m).sh(1) - J(i, m).sh(2 * m + 4))
         + K(i, m + 1).sh(2 * m + 5) == ZERO
         for m in range(0, MMAX - 1) for i in range(-m - 4, IMAX + 1))
check("3a. (A) Q J(i,0) = (1+Q-Q^2) K(i,0) - K(i,1), i >= 0 (terms at i = -2, -1)", sA)
check("3b. (B) Q J(i,1) = (1+Q-Q^4) K(i,0) - (1+Q^2) K(i,1), i >= 0 (terms at i = -2, -1)", sB)
check("3c. (a) K(i,m+2) = (1+Q)K(i,m+1) - Q(1-Q^{2m+2})K(i,m) - Q^{2m+3}J(i,m), m <= %d" % (MMAX - 2), sa)
check("3d. (b) J(i,m+2) = (1+Q)J(i,m+1) - Q(1-Q^{2m+3})J(i,m) - Q^{2m+5}K(i,m+1), m <= %d" % (MMAX - 2), sb)

# 4. Theorem 132 (b), (c): the coefficients from the recurrences, and rank two
MM = 12
A, B = [ONE, ZERO], [ZERO, ONE]
c, e = [poly(1, 1, -1), poly(1, 1, 0, 0, -1)], [-ONE, -poly(1, 0, 1)]      # Q J = c U + e V
for m in range(0, MM - 1):
    def nxt(u1, u0, x, s0, sx):
        return (u1 + u1.sh(1)) - (u0.sh(1) - u0.sh(s0)) - x.sh(sx)
    A.append(nxt(A[m + 1], A[m], c[m], 2 * m + 3, 2 * m + 2))
    B.append(nxt(B[m + 1], B[m], e[m], 2 * m + 3, 2 * m + 2))
    c.append(nxt(c[m + 1], c[m], A[m + 1], 2 * m + 4, 2 * m + 6))
    e.append(nxt(e[m + 1], e[m], B[m + 1], 2 * m + 4, 2 * m + 6))
check("4a. A_m, B_m from the recurrences = from the rows i = 0, 1, m <= %d" % MM,
      all(A[m] == V[1] * K(0, m) - V[0] * K(1, m) and B[m] == K(1, m) - U[1] * K(0, m) for m in range(MM + 1)))
check("4b. K_odd(i,m) = A_m U_i + B_m V_i, i <= %d, m <= %d" % (IMAX, MMAX),
      all(K(i, m) == A[m] * U[i] + B[m] * V[i] for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("4c. Q J_odd(i,m) = c_m U_i + e_m V_i, i <= %d, m <= %d" % (IMAX, MMAX),
      all(J(i, m).sh(1) == c[m] * U[i] + e[m] * V[i] for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("4d. A_2 = Q(Q^3-Q-1), B_2 = 1+Q+Q^2",
      A[2] == poly(0, -1, -1, 0, 1) and B[2] == poly(1, 1, 1))
check("4e. A_3 = Q(Q^2+Q+1)(Q^5-Q^4+Q^2-Q-1), B_3 = 1+Q+2Q^2+Q^3+Q^4+Q^5+Q^6",
      A[3] == qp(1) * poly(1, 1, 1) * poly(-1, -1, 1, 0, -1, 1) and B[3] == poly(1, 1, 2, 1, 1, 1, 1))
check("4f. K_odd(0,3) = P_{4,1} = 1+Q+Q^2+2Q^3+2Q^4+2Q^5+2Q^6+Q^7+Q^8",
      K(0, 3) == poly(1, 1, 1, 2, 2, 2, 2, 1, 1))
check("4g. A_m, B_m have no negative powers of Q, m <= %d" % MM,
      all(min(list(p.d) + [0]) >= 0 for p in A + B))

print()
print("A_m, B_m (coefficients, lowest power first):")
for m in range(0, 6):
    def co(p):
        if not p.d:
            return "0"
        lo, hi = min(p.d), max(p.d)
        s = str([p.d.get(k, 0) for k in range(lo, hi + 1)])
        return ("Q^%d * " % lo if lo else "") + s
    print("  m = %d  A = %s" % (m, co(A[m])))
    print("         B = %s" % co(B[m]))
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
