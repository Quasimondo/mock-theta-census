#!/usr/bin/env python3
"""Addendum v137: k = 4, l = 1, even kappa and even s.  The array
K(i, m) = P_{i+m, 2i} has rank two (Theorem 131).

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


@lru_cache(maxsize=None)
def gb(n, k):
    """Gaussian binomial [n; k]; zero unless 0 <= k <= n."""
    if k < 0 or n < 0 or k > n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    return gb(n - 1, k - 1) + gb(n - 1, k).sh(k)


def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-74s %s" % (name, "ok" if cond else "FAIL"))


# ---------------------------------------------------------------- the sums
@lru_cache(maxsize=None)
def P(eps, delta, M, kappa):
    """P^{(eps,delta)}_{M,kappa}, sum over a >= 0, d >= 2a."""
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
def Ke(top, i, m):
    """sum Q^{2(a^2-ad+d^2)-2id} [d+top; 2a] [i+m+a; 2d]; top = 0: K, top = 1: L."""
    tot = ZERO
    n = i + m
    if n < 0:
        return tot
    for a in range(0, n // 3 + 3):
        for d in range(0, (n + a) // 2 + 2):
            g = gb(d + top, 2 * a) * gb(n + a, 2 * d)
            if g.d:
                tot = tot + g.sh(2 * (a * a - a * d + d * d) - 2 * i * d)
    return tot


def K(i, m):
    return Ke(0, i, m)


def J(i, m):
    return Ke(0, i, m) - Ke(1, i, m)


IMAX, MMAX = 9, 8

# 1. K against the definition of v136 (P_{M,kappa} for l = 1) and the reflection
def Pv136(M, kappa):
    tot = ZERO
    for n1 in range(0, M + 1):
        for n2 in range(n1, M + 1):
            if n1 + 2 * n2 <= M:
                H = 2 * n1 * n1 + 2 * n1 * n2 + 2 * n2 * n2 - kappa * (n1 + n2)
                tot = tot + (gb(n1 + n2, n2 - n1) * gb(M + n1, M - n1 - 2 * n2)).sh(H)
    return tot

check("1a. K(i,m) = P_{i+m,2i} of v136, i <= %d, m <= %d" % (IMAX, MMAX),
      all(K(i, m) == Pv136(i + m, 2 * i) for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("1b. reflection K(i,m)(Q) = K(m,i)(1/Q), i, m <= %d" % MMAX,
      all(K(i, m) == K(m, i).inv() for i in range(MMAX + 1) for m in range(MMAX + 1)))
check("1c. K(0,0) = K(0,1) = K(1,0) = 1, K(1,1) = 2",
      K(0, 0) == ONE and K(0, 1) == ONE and K(1, 0) == ONE and K(1, 1) == ONE * 2)

# 2. Lemma P110: contiguous relations of the family P^{(eps,delta)}
rng = [(dl, M, kp) for dl in range(-3, 4) for M in range(0, 9) for kp in range(-1, 7)]
check("2a. (C1) P(e,d;M+1) = P(e,d;M) + Q^{M+1} P(e,d-1;M+1), e = 0, 1, M >= -e-d",
      all(P(e, dl, M + 1, kp) == P(e, dl, M, kp) + P(e, dl - 1, M + 1, kp).sh(M + 1)
          for e in (0, 1) for (dl, M, kp) in rng if M >= -e - dl))
bad = [(e, dl, M) for e in (0, 1) for (dl, M, kp) in rng if kp == 0
       and P(e, dl, M + 1, kp) != P(e, dl, M, kp) + P(e, dl - 1, M + 1, kp).sh(M + 1)]
check("2a'. (C1) fails in the range only at (e, d, M) = (0,-2,1), (1,-3,1): [0;0] is not covered",
      bad == [(0, -2, 1), (1, -3, 1)])
check("2b. (C2) P(1,d;M) = P(0,d+1;M) + Q^{3+2d-k} P(1,d+2;M-2)",
      all(P(1, dl, M, kp) == P(0, dl + 1, M, kp) + P(1, dl + 2, M - 2, kp).sh(3 + 2 * dl - kp)
          for (dl, M, kp) in rng))
check("2c. (C3) P(0,d;M) = Q^{6+3d-2k} P(1,d+3;M-3) + Q^{2+2d-k} P(0,d+2;M-2) + [M+d; d]",
      all(P(0, dl, M, kp) == P(1, dl + 3, M - 3, kp).sh(6 + 3 * dl - 2 * kp)
          + P(0, dl + 2, M - 2, kp).sh(2 + 2 * dl - kp) + gb(M + dl, dl)
          for (dl, M, kp) in rng))
check("2d. K(i,m+1) - K(i,m) = Q^{i+m+1} P(0,-1;i+m+1,2i)",
      all(K(i, m + 1) - K(i, m) == P(0, -1, i + m + 1, 2 * i).sh(i + m + 1)
          for i in range(IMAX + 1) for m in range(MMAX)))

# 3. Lemma P109 (b), (d): the polynomials R_d, S_d and the two certificates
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
    """p * (1 - Q^e w)"""
    return wadd(p, wscale(p, -qp(e), 1))

def R(n):
    return {a: gb(n, 2 * a).sh(2 * a * a) for a in range(0, n // 2 + 1) if gb(n, 2 * a).d}

def S(n):
    """S_n = Q^{-n}(R_n - R_{n+1})"""
    return wscale(wadd(R(n), wneg(R(n + 1))), qp(-n))

DMAX = 12
check("3a. S_n = -sum_a Q^{2a^2-2a+1} w^a [n; 2a-1], n <= %d" % DMAX,
      all(S(n) == {a: -gb(n, 2 * a - 1).sh(2 * a * a - 2 * a + 1)
                   for a in range(1, n // 2 + 2) if gb(n, 2 * a - 1).d} for n in range(DMAX + 1)))
check("3b. S_d = S_{d-1} - Q^d w R_{d-1}, 1 <= d <= %d" % DMAX,
      all(S(d) == wadd(S(d - 1), wscale(R(d - 1), -qp(d), 1)) for d in range(1, DMAX + 1)))
check("3c. (R) R_{d+1} = (1+Q) R_d - Q (1 - Q^{2d-1} w) R_{d-1}, 1 <= d <= %d" % DMAX,
      all(R(d + 1) == wadd(wscale(R(d), ONE + qp(1)), wneg(wlin(wscale(R(d - 1), qp(1)), 2 * d - 1)))
          for d in range(1, DMAX + 1)))

def cert1(d):
    # w Q^d (R_{d+1} - Q^{2d} w R_d)  ==  w (Qw;Q)_{2d} (G_{d+1} - G_d),  G_d = z Q^{1-d}(R_d - R_{d-1})/(Qw;Q)_{2d-2}
    lhs = wadd(wscale(R(d + 1), qp(d), 1), wscale(R(d), -qp(3 * d), 2))
    g1 = wscale(wadd(R(d + 1), wneg(R(d))), qp(-d))
    g0 = wlin(wlin(wscale(wadd(R(d), wneg(R(d - 1))), qp(1 - d)), 2 * d - 1), 2 * d)
    return lhs == wadd(g1, wneg(g0))

def cert2(d):
    # numerator of the d-th term of H_1 - (1+Q) H_0 + Q^2 F_0, times w, against
    # G_d = [Q^{2-d} z (R_d - R_{d-1}) + Q^{d+1} R_{d-1}]/(Qw;Q)_{2d-2}
    diff = wadd(R(d), wneg(R(d + 1)))
    lhs = wadd(wadd(wscale(diff, qp(3 * d), 2), wscale(diff, -(qp(d) + qp(d + 1)), 1)),
               wscale(R(d), qp(d + 2), 1))
    g1 = wadd(wscale(wadd(R(d + 1), wneg(R(d))), qp(1 - d)), wscale(R(d), qp(d + 2), 1))
    g0 = wadd(wscale(wadd(R(d), wneg(R(d - 1))), qp(2 - d)), wscale(R(d - 1), qp(d + 1), 1))
    g0 = wlin(wlin(g0, 2 * d - 1), 2 * d)
    return lhs == wadd(g1, wneg(g0))

check("3d. first certificate (relation (A)), 1 <= d <= %d" % DMAX, all(cert1(d) for d in range(1, DMAX + 1)))
check("3e. second certificate (relation (B)), 1 <= d <= %d" % DMAX, all(cert2(d) for d in range(1, DMAX + 1)))

# 4. Theorem 131 (a): the system, as identities of finite sums, with the terms at negative i
def d_(c):
    return ONE if c else ZERO

sysA = all(K(i, 1) - K(i, 0) + J(i, 0) == d_(i == -1) for i in range(-1, IMAX + 1))
sysB = all(J(i, 1) - (J(i, 0) + J(i, 0).sh(1)) + K(i, 0).sh(2) == ZERO for i in range(-1, IMAX + 1))
sysa = all(K(i, m + 2) - (K(i, m + 1) + K(i, m + 1).sh(1)) + (K(i, m).sh(1) - K(i, m).sh(2 * m + 2))
           + J(i, m).sh(2 * m + 2) == d_(i == -m - 2) - d_(i == -m - 1).sh(1)
           for m in range(0, MMAX - 1) for i in range(-m - 2, IMAX + 1))
sysb = all(J(i, m + 2) - (J(i, m + 1) + J(i, m + 1).sh(1)) + (J(i, m).sh(1) - J(i, m).sh(2 * m + 3))
           + K(i, m + 1).sh(2 * m + 4) == ZERO
           for m in range(0, MMAX - 1) for i in range(-m - 2, IMAX + 1))
check("4a. (A) K(i,1) = K(i,0) - J(i,0), i >= 0 (and the term at i = -1)", sysA)
check("4b. (B) J(i,1) = (1+Q) J(i,0) - Q^2 K(i,0), i >= -1", sysB)
check("4c. (a) K(i,m+2) = (1+Q)K(i,m+1) - Q(1-Q^{2m+1})K(i,m) - Q^{2m+2}J(i,m), m <= %d" % (MMAX - 2), sysa)
check("4d. (b) J(i,m+2) = (1+Q)J(i,m+1) - Q(1-Q^{2m+2})J(i,m) - Q^{2m+4}K(i,m+1), m <= %d" % (MMAX - 2), sysb)

# 5. Theorem 131 (b), (c): the coefficients from the recurrences, and rank two
MM = 12
a_, b_, c_, e_ = [ONE, ONE], [ZERO, -ONE], [ZERO, -qp(2)], [ONE, ONE + qp(1)]
for m in range(0, MM - 1):
    def nxt(u1, u0, x, shift_u0, shift_x):
        return (u1 + u1.sh(1)) - (u0.sh(1) - u0.sh(shift_u0)) - x.sh(shift_x)
    a_.append(nxt(a_[m + 1], a_[m], c_[m], 2 * m + 2, 2 * m + 2))
    b_.append(nxt(b_[m + 1], b_[m], e_[m], 2 * m + 2, 2 * m + 2))
    c_.append(nxt(c_[m + 1], c_[m], a_[m + 1], 2 * m + 3, 2 * m + 4))
    e_.append(nxt(e_[m + 1], e_[m], b_[m + 1], 2 * m + 3, 2 * m + 4))
C = [K(0, m) for m in range(MM + 1)]
D = [K(1, m) for m in range(MM + 1)]
check("5a. a_m = C_m and b_m = C_m - D_m from the recurrences, m <= %d" % MM,
      all(a_[m] == C[m] and b_[m] == C[m] - D[m] for m in range(MM + 1)))
check("5b. K(i,m) = C_m K(i,0) + (D_m - C_m)(K(i,1) - K(i,0)), i <= %d, m <= %d" % (IMAX, MMAX),
      all(K(i, m) == C[m] * K(i, 0) + (D[m] - C[m]) * (K(i, 1) - K(i, 0))
          for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("5c. J(i,m) = c_m K(i,0) + e_m J(i,0), i <= %d, m <= %d" % (IMAX, MMAX),
      all(J(i, m) == c_[m] * K(i, 0) + e_[m] * J(i, 0) for i in range(IMAX + 1) for m in range(MMAX + 1)))
check("5d. symmetric form K(i,m) = u_i(Q) u_m(1/Q) + v_i(Q) v_m(1/Q)",
      all(K(i, m) == K(i, 0) * K(m, 0).inv() + (K(i, 1) - K(i, 0)) * (K(m, 1) - K(m, 0)).inv()
          for i in range(MMAX + 1) for m in range(MMAX + 1)))
check("5e. K(i,2) = (1+Q+Q^2) K(i,1) - Q K(i,0), i <= %d" % IMAX,
      all(K(i, 2) == (ONE + qp(1) + qp(2)) * K(i, 1) - K(i, 0).sh(1) for i in range(IMAX + 1)))
check("5f. one-term forms: K(i,1)-K(i,0) = Q^{i+1} P(0,-1;i+1,2i) = Q^{2-2i} P(1,1;i-1,2i)",
      all(K(i, 1) - K(i, 0) == P(0, -1, i + 1, 2 * i).sh(i + 1)
          and K(i, 1) - K(i, 0) == P(1, 1, i - 1, 2 * i).sh(2 - 2 * i) for i in range(IMAX + 1)))

print()
print("C_m, D_m (lowest power first, coefficients):")
for m in range(0, 7):
    def co(p):
        lo, hi = min(p.d), max(p.d)
        return "Q^%d * %s" % (lo, [p.d.get(k, 0) for k in range(lo, hi + 1)]) if lo else str([p.d.get(k, 0) for k in range(lo, hi + 1)])
    print("  m = %d  C = %s" % (m, co(C[m])))
    print("         D = %s" % co(D[m]))
print("c_m, e_m for m = 2, 3:")
for m in (2, 3):
    print("  m = %d  c = %r" % (m, c_[m]))
    print("         e = %r" % e_[m])
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
