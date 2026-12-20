"""Comparison of G_m (g_3 paper, Theorem A) with Folsom-Metacarpa, Res. Math. Sci. 11 (2024) 41.

Check 1: G_m(x;q) = -1/x - x^(-m-2) (1-x)/(1-x^m-x^(-m)) * sum_{n<m} x^(n+1) (x/q;1/q)_n
         (their Proposition 3.1, right-hand side, as a rational function of x).
Check 2: G_m(x;q) = q^(-1) x^(1-m)/(1-x^m-x^(-m)) * sum_{n<m} (x/q;1/q)_n (x/q)^n
         (their equation (3.2), solved for the truncated g_3 and multiplied by Delta/(Delta-1)).
Check 3: at x^m = 1: G_m(x;q) = -1/x + x^(-2)(1-x) F(x;1/q), F(w;q) = sum_{n<m} w^(n+1)(wq;q)_n
         (their Theorem 1.2), and = -1/x + x^(-2) sum_{j=1}^m (q/x;q)_{j-1}(x;q)_j q^j
         (first expression of Theorem A; their identity (1.2)).
Check 4: Lovejoy's polynomial identity as quoted in Folsom-Metacarpa, arXiv:2507.03824v2, (2.11):
         sum_{n<m} (b;q)_n z^n = b^(m-1) sum_{n<m} (b;q)_n (q/z;q)_n (z/b)^n q^(-n^2-n), random b, z.
Check 5: its case (q -> 1/q, b = x/q, z = x): sum_{n<m} x^(n+1)(x/q;1/q)_n = x^m/(1-x) * sum_{j=1}^m (q/x;q)_{j-1}(x;q)_j q^j
         (fourth expression = first expression of Theorem A, for general x).
Check 6: its case (q -> 1/q, b = z = 1/x) with (3.2) of FM: sum_{n<m} q^n (x;q)_n (q/x;q)_n = Delta_m(x) * sum_{j=1}^m q^(j(j-1))/((x;q)_j (q/x;q)_j)
         (third expression = second expression, for general x).
         Check 5 is Theorem 1.2 of Folsom-Ki-Vu-Yang, J. Number Theory 170 (2017) 315-346 (= (1.18) of Lovejoy, Quantum q-series identities);
         check 4 is (2.3) there.
Check 7: (1-x) sum_{n>=0} x^n (xq;q)_n = sum_{n>=0} (-1)^n x^(3n) q^(n(3n+1)/2) (1 - x^2 q^(2n+1)) for |q| < 1, |x| < 1
         (Zagier, Topology 40 (2001), as quoted in Folsom-Ki-Vu-Yang, (3.6), (3.7); Zagier's paper itself was not at hand), 12 random points.
Check 8: the same at a primitive m-th root of unity, summed in blocks of m: with rho = 1/q,
         sum_{n<m} x^(n+1)(x rho;rho)_n = x (1 - x^m + x^(2m)) / ((1-x)(1 + x^(3m))) * sum_{n<m} (-1)^n x^(3n) rho^(n(3n+1)/2) (1 - x^2 rho^(2n+1));
         with check 1 this is the closed formula G_m.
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
def poch(a, h, m, n, e=1):
    p = mpf(1)
    for i in range(n): p *= 1 - a * root(h, m, e * i)
    return p
w4 = w5 = w6 = mpf(0); n4 = 0
for m in range(1, 13):
    for h in range(1, m + 1):
        if gcd(h, m) != 1: continue
        for _ in range(3):
            b_ = mpc(random.uniform(-1.3, 1.3), random.uniform(-1.3, 1.3)); z = mpc(random.uniform(-1.3, 1.3), random.uniform(-1.3, 1.3))
            q = root(h, m)
            L = sum(poch(b_, h, m, n) * z ** n for n in range(m))
            R = b_ ** (m - 1) * sum(poch(b_, h, m, n) * poch(q / z, h, m, n) * (z / b_) ** n * root(h, m, -n * n - n) for n in range(m))
            w4 = max(w4, abs(L - R) / max(1, abs(L)))
            x = z
            S1 = sum(poch(q / x, h, m, j - 1) * poch(x, h, m, j) * root(h, m, j) for j in range(1, m + 1))
            w5 = max(w5, abs(kz(m, h, x) - x ** m * S1 / (1 - x)) / max(1, abs(S1)))
            S3 = sum(root(h, m, n) * poch(x, h, m, n) * poch(q / x, h, m, n) for n in range(m))
            g3t = sum(root(h, m, j * (j - 1)) / (poch(x, h, m, j) * poch(q / x, h, m, j)) for j in range(1, m + 1))
            w6 = max(w6, abs(S3 - (1 - x ** m) * (1 - x ** (-m)) * g3t) / max(1, abs(S3))); n4 += 1
w7 = w8 = mpf(0); n8 = 0
for _ in range(12):
    q = mpc(random.uniform(-0.5, 0.5), random.uniform(-0.5, 0.5)); x = mpc(random.uniform(-0.6, 0.6), random.uniform(-0.6, 0.6))
    L, p = 0, mpf(1)
    for n in range(400):
        if n: p *= 1 - x * q ** n
        L += x ** n * p
    L *= 1 - x
    R = sum((-1) ** n * x ** (3 * n) * q ** (n * (3 * n + 1) // 2) * (1 - x * x * q ** (2 * n + 1)) for n in range(60))
    w7 = max(w7, abs(L - R))
for m in range(1, 13):
    for h in range(1, m + 1):
        if gcd(h, m) != 1: continue
        for _ in range(3):
            x = mpc(random.uniform(-1.3, 1.3), random.uniform(-1.3, 1.3))
            Pt = sum((-1) ** n * x ** (3 * n) * root(h, m, -(n * (3 * n + 1) // 2)) * (1 - x * x * root(h, m, -(2 * n + 1))) for n in range(m))
            c = x * (1 - x ** m + x ** (2 * m)) / ((1 - x) * (1 + x ** (3 * m))) * Pt
            w8 = max(w8, abs(kz(m, h, x) - c) / max(1, abs(c))); n8 += 1
ok = lambda w: "PASS" if w < mpf(10) ** (-30) else "FAIL"
print("Check 1 (Proposition 3.1 of FM = G_m), %d points, largest deviation %s: %s" % (n1, mp.nstr(w1, 3), ok(w1)))
print("Check 2 (equation (3.2) of FM), %d points, largest deviation %s: %s" % (n1, mp.nstr(w2, 3), ok(w2)))
print("Check 3 (x^m = 1: Theorem 1.2 of FM and the first expression), %d points, largest deviation %s: %s" % (n3, mp.nstr(w3, 3), ok(w3)))
print("Check 4 (Lovejoy's identity as quoted in arXiv:2507.03824v2, (2.11)), %d points, largest deviation %s: %s" % (n4, mp.nstr(w4, 3), ok(w4)))
print("Check 5 (fourth expression = first expression, general x), %d points, largest deviation %s: %s" % (n4, mp.nstr(w5, 3), ok(w5)))
print("Check 6 (third expression = second expression, general x), %d points, largest deviation %s: %s" % (n4, mp.nstr(w6, 3), ok(w6)))
print("Check 7 (Zagier's identity as quoted in Folsom-Ki-Vu-Yang (3.6), (3.7), |q| < 1), 12 points, largest deviation %s: %s" % (mp.nstr(w7, 3), ok(w7)))
print("Check 8 (the same at roots of unity: closed form of the truncated Kontsevich-Zagier sum), %d points, largest deviation %s: %s" % (n8, mp.nstr(w8, 3), ok(w8)))
