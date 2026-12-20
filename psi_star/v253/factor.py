#!/usr/bin/env python3
"""Addendum v253: the cyclic sum T_m of Lemma P326 (v242) as a Gauss sum times two sums with one Pochhammer symbol.

Checks, for every m <= 12, every primitive m-th root of unity q0 and three random points of the curve
(1 - x1^m)(1 - x2^m) = 1 (with random choices of the m-th roots), at 40 digits:
  1. Theorem 281:  T_m(x1, x2) = (g/m) s(x1; gamma) s(q0 x2; q0/gamma)
  2. u^m = (-1)^(m-1) and |g|^2 = m
  3. (2.1): the m-th power of s(a; z) (Baxter's formula in the limit beta -> 0)
  4. (2.2): the m-th power of the Gauss sum g
  5. Lemma P326 (a) of v242 itself, and that 1, 3, 4 together give it
Needs mpmath. About 10 seconds.
"""
import random, sys, time
from math import gcd
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, fabs

mp.dps = 40
random.seed(253)
t0 = time.time()


def poch(a, q, l):
    p = mpf(1)
    for i in range(l): p *= 1 - a * q**i
    return p


def s(a, z, q, m):
    return sum(poch(a, q, l) * z**l for l in range(m))


err = [mpf(0)] * 6
n = 0
for m in range(1, 13):
    for h in range(1, m + 1):
        if gcd(h, m) != 1: continue
        q = exp(2j * pi * h / m)
        D = mpf(1)
        for j in range(1, m): D *= (1 - q**j)**j
        for trial in range(3):
            x1 = mpc(random.uniform(-1.5, 1.5), random.uniform(-1.5, 1.5))
            x2 = exp(log(1 - 1 / (1 - x1**m)) / m) * q**random.randrange(m)
            gam = exp(-log(1 - x1**m) / m) * q**random.randrange(m)
            T = sum(q**r * poch(x1, q, r) * poch(q * x2, q, r) for r in range(m))
            u = -q * x2 / (x1 * gam)
            g = sum(u**k * q**(-(k * (k - 1) // 2)) for k in range(m))
            s1, s2 = s(x1, gam, q, m), s(q * x2, q / gam, q, m)
            err[0] = max(err[0], fabs(T - g * s1 * s2 / m) / max(1, fabs(T)))
            err[1] = max(err[1], fabs(u**m - (-1)**(m - 1)), fabs(fabs(g)**2 - m))

            def spow(a, z):                       # right side of (2.1)
                P = mpf(1)
                for j in range(1, m): P *= ((1 - q**j * z) / (1 - q**j * a))**j
                return (-1)**((m - 1) * (m + 2) // 2) * q**(-((m - 1) * m * (m + 1) // 3)) * D * z**(-(m * (m - 1) // 2)) * P
            for a, z, sv in ((x1, gam, s1), (q * x2, q / gam, s2)):
                err[2] = max(err[2], fabs(sv**m / spow(a, z) - 1))
            gpow = (-1)**(m * (m + 3) // 2) * q**(2 * ((m - 1) * m * (m + 1) // 3)) * mpf(m)**m / D * u**(m * (m + 1) // 2)
            err[3] = max(err[3], fabs(g**m / gpow - 1))
            Pl = mpf(1)
            for i in range(m): Pl *= (1 - x1 * q**i)**i * (1 - x2 * q**(i + 1))**(i + 1)
            C = (-1)**(m * (m + 1) // 2) * q**(m * (m + 1) * (2 * m + 1) // 6) * D
            rhs = C * x1**(m * (m - 3) // 2) * x2**(m * (m + 1) // 2)
            err[4] = max(err[4], fabs(T**m * Pl / rhs - 1))
            err[5] = max(err[5], fabs(gpow / mpf(m)**m * spow(x1, gam) * spow(q * x2, q / gam) * Pl / rhs - 1))
            n += 1
names = ["1. Theorem 281 (factorisation)", "2. u^m = (-1)^(m-1), |g|^2 = m", "3. (2.1) the m-th power of s", "4. (2.2) the m-th power of g",
         "5a. Lemma P326 (a) of v242", "5b. (2.1), (2.2) and Theorem 281 give Lemma P326 (a)"]
ok = True
for nm, e in zip(names, err):
    good = e < mpf(10)**(-25); ok = ok and good
    print(("PASS  " if good else "FAIL  ") + nm + "   largest deviation %s" % mp.nstr(e, 3))
print("%d points (m <= 12, every primitive root, 3 points each); %.0f seconds" % (n, time.time() - t0))
sys.exit(0 if ok else 1)
