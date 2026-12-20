"""Comparison of G_m (g_3 paper, Theorem A) with Folsom-Metacarpa, Res. Math. Sci. 11 (2024) 41.

Check 1: G_m(x;q) = -1/x - x^(-m-2) (1-x)/(1-x^m-x^(-m)) * sum_{n<m} x^(n+1) (x/q;1/q)_n
         (their Proposition 3.1, right-hand side, as a rational function of x).
Check 2: G_m(x;q) = q^(-1) x^(1-m)/(1-x^m-x^(-m)) * sum_{n<m} (x/q;1/q)_n (x/q)^n
         (their equation (3.2), solved for the truncated g_3 and multiplied by Delta/(Delta-1)).
Check 3: at x^m = 1: G_m(x;q) = -1/x + x^(-2)(1-x) F(x;1/q), F(w;q) = sum_{n<m} w^(n+1)(wq;q)_n
         (their Theorem 1.2), and = -1/x + x^(-2) sum_{j=1}^m (q/x;q)_{j-1}(x;q)_j q^j
         (first expression of Theorem A; their identity (1.2)).
40 digits; all primitive m-th roots q for m <= 12; random x with a fixed seed. Written by Claude Fable 5.2, 20 Dec 2026.
"""
import random
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi
mp.dps = 40
random.seed(253)
def root(h, m, e=1):
    return exp(2j * pi * mpf((h * e) % m) / m)
def G(m, h, x):
    s = 0
    for j in range(1, m + 1):
        s += (-1) ** j * x ** (3 * j - 2) * root(h, m, -((3 * j + 1) * j) // 2) * (root(h, m, j) + x)
    return s / (1 + x ** (3 * m))
def kz(m, h, x):            # sum_{n<m} x^(n+1) (x/q;1/q)_n
    s, p = 0, mpf(1)
    for n in range(m):
        if n: p *= 1 - x * root(h, m, -n)
        s += x ** (n + 1) * p
    return s
def fm31(m, h, x):
    return -1 / x - x ** (-m - 2) * (1 - x) / (1 - x ** m - x ** (-m)) * kz(m, h, x)
def fm32(m, h, x):
    s, p = 0, mpf(1)
    for n in range(m):
        if n: p *= 1 - x * root(h, m, -n)
        s += p * (x * root(h, m, -1)) ** n
    return root(h, m, -1) * x ** (1 - m) / (1 - x ** m - x ** (-m)) * s
def first(m, h, x):         # first expression of Theorem A at x^m = 1
    s = 0
    for j in range(1, m + 1):
        p = mpf(1)
        for i in range(j - 1): p *= 1 - root(h, m, i + 1) / x
        for i in range(j): p *= 1 - x * root(h, m, i)
        s += p * root(h, m, j)
    return -1 / x + s / x ** 2
w1 = w2 = w3 = mpf(0); n1 = n3 = 0
for m in range(1, 13):
    for h in range(1, m + 1):
        if gcd(h, m) != 1: continue
        for _ in range(3):
            x = mpc(random.uniform(-1.3, 1.3), random.uniform(-1.3, 1.3))
            g = G(m, h, x); sc = max(1, abs(g))
            w1 = max(w1, abs(g - fm31(m, h, x)) / sc); w2 = max(w2, abs(g - fm32(m, h, x)) / sc); n1 += 1
        for a in range(m):
            x = exp(2j * pi * mpf(a) / m)
            g = G(m, h, x)
            w3 = max(w3, abs(g - (-1 / x + (1 - x) * kz(m, h, x) / x ** 2)), abs(g - first(m, h, x))); n3 += 1
ok = lambda w: "PASS" if w < mpf(10) ** (-30) else "FAIL"
print("Check 1 (Proposition 3.1 of FM = G_m), %d points, largest deviation %s: %s" % (n1, mp.nstr(w1, 3), ok(w1)))
print("Check 2 (equation (3.2) of FM), %d points, largest deviation %s: %s" % (n1, mp.nstr(w2, 3), ok(w2)))
print("Check 3 (x^m = 1: Theorem 1.2 of FM and the first expression), %d points, largest deviation %s: %s" % (n3, mp.nstr(w3, 3), ok(w3)))
