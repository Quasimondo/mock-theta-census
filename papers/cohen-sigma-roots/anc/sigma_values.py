#!/usr/bin/env python3
"""Checks for 'The size of Cohen's function sigma(q) at roots of unity'.

Runs without arguments (Python 3 with mpmath), about one minute.

 1. The values of sigma at the roots of unity of order 1, 2, 3, 4, 6 that are
    used in Remark 7.3 (i), from the terminating series.
 2. Lemma 2.1 (a) and (e) at all primitive roots of even order N <= 40:
    sigma = 2 sum_{n<N} (-1)^n (zeta;zeta)_n = -2 sum_{i<M} (-zeta;zeta)_i.
 3. |sigma(zeta)| >= 2 at all roots of unity of order <= 100, with equality
    only at +1 and -1 (Remark 7.3 (ii)).
 4. Lemma 3.1 (a), the bound for finite products near a root of unity, for
    k <= 8, both signs kappa, real and complex s with |Im s| <= C (Re s)^2.
 5. Table 1 of the introduction.
"""
import math, cmath
from fractions import Fraction as F
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr

mp.dps = 70
fails = 0
def check(name, ok, info=""):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + ("   " + info if info else ""))
    if not ok: fails += 1

def e(x): return exp(2j * pi * x)

def sigma_first(z, d):
    """1 + sum_{n<d} (-1)^n z^(n+1) (z;z)_n at a root of unity z of order d."""
    s = mpc(1); p = mpc(1); zz = mpc(1)
    for n in range(d):
        zz *= z
        s += (-1) ** n * zz * p
        p *= (1 - zz)
    return s

def sigma_second(z, d):
    """2 sum_{n<d} (-1)^n (z;z)_n."""
    s = mpc(0); p = mpc(1); zz = mpc(1)
    for n in range(d):
        s += (-1) ** n * p
        zz *= z; p *= (1 - zz)
    return 2 * s

# 1
om = e(mpf(1) / 3)
vals = [(1, 1, mpc(2)), (1, 2, mpc(-2)), (1, 3, 2 * om + 6), (1, 4, mpc(-4, -2)), (3, 4, mpc(-4, 2))]
err = max(abs(sigma_first(e(mpf(a) / d), d) - v) for a, d, v in vals)
check("1  sigma(1) = 2, sigma(-1) = -2, sigma(e(1/3)) = 2e(1/3)+6, sigma(+-i) = -4 -+ 2i", err < mpf(10) ** -60, "max error " + nstr(err, 3))
sq = [(1, 3, 28), (2, 3, 28), (1, 4, 20), (3, 4, 20), (1, 6, 52), (5, 6, 52)]
err = max(abs(abs(sigma_first(e(mpf(a) / d), d)) ** 2 - v) for a, d, v in sq)
check("1  |sigma|^2 = 28, 20, 52 at the orders 3, 4, 6", err < mpf(10) ** -60, "max error " + nstr(err, 3))

# 2
worst_a = worst_e = mpf(0)
for N in range(2, 41, 2):
    for a in range(N):
        if math.gcd(a, N) == 1:
            z = e(mpf(a) / N); s1 = sigma_first(z, N)
            worst_a = max(worst_a, abs(s1 - sigma_second(z, N)))
            A = mpc(0); p = mpc(1); zz = mpc(1)
            for i in range(N // 2):
                A += p; zz *= z; p *= (1 + zz)
            worst_e = max(worst_e, abs(s1 + 2 * A))
check("2  Lemma 2.1 (a) at all primitive roots of even order <= 40", worst_a < mpf(10) ** -50, "max error " + nstr(worst_a, 3))
check("2  Lemma 2.1 (e): sigma = -2 sum (-zeta;zeta)_i, the same roots", worst_e < mpf(10) ** -50, "max error " + nstr(worst_e, 3))

# 3
count = 0; low = []; mn = mpf(10)
for d in range(1, 101):
    for a in range(d):
        if math.gcd(a, d) == 1:
            v = abs(sigma_second(e(mpf(a) / d), d)); count += 1
            mn = min(mn, v)
            if v < mpf("2.000001"): low.append((a, d))
check("3  |sigma| >= 2 at the %d roots of unity of order <= 100; equality only at 1, -1" % count,
      abs(mn - 2) < mpf(10) ** -40 and low == [(0, 1), (1, 2)], "minimum " + nstr(mn, 12) + " at " + str(low))

# 4  (double precision is enough: the logarithms are compared)
def K(k):
    if k == 1: return math.e
    dk = min(0.5, math.sin(math.pi / k))
    return math.e * 2 ** (k - 1) * math.exp(5 * (k - 1) / dk)
worst = -1e9; cases = 0
for k in (1, 2, 3, 4, 5, 6, 8):
    for kappa in ([1, -1] if k % 2 == 0 else [1]):
        for h in range(1, k + 1):
            if math.gcd(h, k) != 1: continue
            xi = [cmath.exp(2j * math.pi * h * i / k) for i in range(k)]
            for C in (0.0, 1.0, -1.0, 3.0):
                for s0 in (0.02 / k ** 2, 0.004 / k ** 2, 0.0005 / k ** 2):
                    s = complex(s0, C * s0 * s0); cases += 1
                    lp = 0.0; lb = math.log(K(k)); a_prev = 0
                    for n in range(1, int(40 / (s0 * k)) + 1):
                        lp += math.log(abs(1 - kappa * xi[n % k] * cmath.exp(-s * n)))
                        a = n // k
                        if a != a_prev:
                            lb += math.log(min(1.0, 2 * k * k * a * s0)); a_prev = a
                        worst = max(worst, lp - lb)
check("4  Lemma 3.1 (a) in %d cases (k <= 8, C = 0, 1, -1, 3)" % cases, worst < 0, "largest log(product/bound) = %.3f" % worst)

# 5
co = [F(2), F(-2), F(5), F(-55, 3), F(1073, 12), F(-32671, 60), F(286333, 72)]
table = {50: ["1.95", "0.23", "3.0e-2", "1.3e-2", "1.1e-2"], 51: ["1.95", "0.23", "2.9e-2", "1.1e-2", "9.4e-3"],
         200: ["2.00", "0.063", "5.6e-4", "1.6e-5", "9.7e-7"]}
ok = True
for N in (50, 51, 200):
    v = sigma_first(e(-mpf(1) / N), N)
    main = (-1) ** (N + 1) * sqrt(2) * N * e(-mpf(N) / 48 + mpf(1) / (24 * N))
    tau = 2j * pi / N; row = []
    for J, printed in zip((0, 1, 3, 5, 7), table[N]):
        ap = main + sum(mpf(c.numerator) / c.denominator * tau ** j for j, c in enumerate(co[:J]))
        d = abs(v - ap); row.append(nstr(d, 3))
        ok = ok and abs(d / mpf(printed) - 1) < mpf("0.05")
    print("      N = %3d   sigma = %s   errors %s" % (N, nstr(v, 10), "  ".join(row)))
check("5  Table 1 (within 5 per cent of the two digits printed)", ok)

print()
print("ALL PASS" if fails == 0 else "%d FAILURES" % fails)
