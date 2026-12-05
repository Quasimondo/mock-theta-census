#!/usr/bin/env python3
"""Addendum v140: k = 4, the terms T_l[s, kappa] of the rule (Theorem 135,
part (a) of Observation M27).

1. The exponent identity, symbolically (sympy).
2. The terms of the rule against Q^F P^{(l)}_{M,kappa}, as Laurent polynomials in Q.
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


import sympy as sp

# 1. the exponent identity
a, b, M, kap, x1, x2, x3 = sp.symbols("n1 n2 M kappa chi1 chi2 chi3")
chi = x1 + x2 + x3
m = M - a - b
s = 2 * M + chi - kap
c1, c2, c = 2 * a + x1, 2 * (a + b) + x1 + x2, 2 * M + chi
e0 = -(a * a + a) - (b * b + b) - (m * m + m) - (b - a) * c1 - (m - b) * c2 + m * c
Eexp = e0 + s * (s - 1) / 2 + (1 - m) * s
Fs = M * M + M * (x1 + x2 + 2 * x3 - kap) + chi + x1 * x2 + x1 * x3 + x2 * x3 - kap * chi + kap * (kap - 1) / 2
Hs = 2 * a * a + 2 * a * b + 2 * b * b + (2 * x1 + x2 - kap) * a + (x1 + 2 * x2 - kap) * b
rest = sum(x * (x - 1) for x in (x1, x2, x3)) / 2
check("1a. e0 + s(s-1)/2 + (1-m)s = F + H + (1/2) sum chi_r (chi_r - 1), as polynomials",
      sp.expand(Eexp - Fs - Hs - rest) == 0)
check("1b. e0 = n1^2 + n2^2 - n1 - n2 + chi1 n1 + chi2 n2 + m^2 + m (chi3 - 1)",
      sp.expand(e0 - (a * a + b * b - a - b + x1 * a + x2 * b + m * m + m * (x3 - 1))) == 0)

# 2. the terms of the rule against the formula
def rule_terms(l, s_, k_):
    """sum over 0 <= n1 <= n2 <= m with j = s, c - j = kappa of Q^{e0 + s(s-1)/2 + (1-m)s} [..][..]"""
    X = [1 if l > j else 0 for j in (1, 2, 3)]
    ch = sum(X)
    tot = ZERO
    two = s_ + k_ - ch
    if two < 0 or two % 2:
        return tot, None
    Mv = two // 2
    for n1 in range(0, Mv + 1):
        for n2 in range(n1, Mv + 1):
            mv = Mv - n1 - n2
            if mv < n2:
                continue
            C1, C2, C = 2 * n1 + X[0], 2 * (n1 + n2) + X[0] + X[1], 2 * (n1 + n2 + mv) + ch
            assert C == s_ + k_
            E0 = -(n1 * n1 + n1) - (n2 * n2 + n2) - (mv * mv + mv) - (n2 - n1) * C1 - (mv - n2) * C2 + mv * C
            ex = E0 + s_ * (s_ - 1) // 2 + (1 - mv) * s_
            tot = tot + (gb(n2 - n1 + C1, C1) * gb(mv - n2 + C2, C2)).sh(ex)
    return tot, Mv

def formula(l, s_, k_, Mv):
    X = [1 if l > j else 0 for j in (1, 2, 3)]
    ch = sum(X)
    Fv = Mv * Mv + Mv * (X[0] + X[1] + 2 * X[2] - k_) + ch + X[0] * X[1] + X[0] * X[2] + X[1] * X[2] - k_ * ch + k_ * (k_ - 1) // 2
    tot = ZERO
    for n1 in range(0, Mv + 1):
        for n2 in range(n1, Mv + 1):
            if n1 + 2 * n2 <= Mv:
                Hv = 2 * n1 * n1 + 2 * n1 * n2 + 2 * n2 * n2 + (2 * X[0] + X[1] - k_) * n1 + (X[0] + 2 * X[1] - k_) * n2
                tot = tot + (gb(n1 + n2 + X[0], n2 - n1) * gb(Mv + n1 + X[0] + X[1], Mv - n1 - 2 * n2)).sh(Hv)
    return tot.sh(Fv)

SMAX = KMAX = 12
good, zero_ok, n_cases, n_zero = True, True, 0, 0
for l in (1, 2, 3, 4):
    for s_ in range(0, SMAX + 1):
        for k_ in range(0, KMAX + 1):
            t, Mv = rule_terms(l, s_, k_)
            if Mv is None:
                zero_ok = zero_ok and not t.d
                n_zero += 1
            else:
                good = good and (t == formula(l, s_, k_, Mv))
                n_cases += 1
check("2a. rule terms = Q^F P^{(l)}_{M,kappa}, l = 1..4, s, kappa <= %d (%d cases)" % (SMAX, n_cases), good)
check("2b. no terms when s + kappa - chi is odd or negative (%d cases)" % n_zero, zero_ok)

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
