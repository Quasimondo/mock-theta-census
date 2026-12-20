#!/usr/bin/env python3
"""Addendum v253, second part: the formulas of Kashaev-Mangazeev-Stroganov (Int. J. Mod. Phys. A 8 (1993) 1399-1409,
Appendices A-C), as read from a scan, tested numerically, and the limiting case x = u = 0 that gives Lemma P326 (a).

Notation of that paper: omega a primitive N-th root of unity, w(x|l) = 1/prod_{s=1..l} (1 - x omega^s),
  f(x, y|z) = sum_{s<N} w(x|s)/w(y|s) z^s                  with z^N = (1 - x^N)/(1 - y^N)                  (A.1), (A.2)
  F(x u; y v|z) = sum_{s<N} w(x|s) w(u|s)/(w(y|s) w(v|s)) z^s  with z^N = (1-x^N)(1-u^N)/((1-y^N)(1-v^N))     (B.1), (B.2)
  D(x) = prod_{j=1..N-1} (1 - x omega^j)^j                                                                  (C.3)
Checks (N <= 10, every primitive root, random parameters, 40 digits):
  1. (A.6)  f(x, y|z omega)/f(x, y|z) = (1 - z)/(x - y z omega)
  2. (C.7)  f(x, y|z)^N = (y omega)^(N(N-1)/2) D(1) D(y omega/x) D(x/(y z)) / (D(1/x) D(y omega) D(omega/z))
  3. (B.10) F(x u; y v|omega) = (1/N) f(x, y|xi) f(u, v|omega/xi) f(y xi/x, u xi/(v omega^2)|v omega/x)
  4. (C.8)  F(x u; y v|omega)^N = u^(N(N-1)/2) D(1) D(xu/(yv omega)) D(x omega) D(y omega/u) D(v omega/u)
                                   / (D(y omega) D(v omega) D(x/y) D(x/v) D(1/u))
  5. the limit x, u -> 0 of the right side of (C.8), computed in closed form, against T_m = F(0 0; x1/omega, x2|omega):
       T_m^m = (-1)^((m-1)(m+2)/2) omega^((m-1)m(2m-1)/6) D(1) (x1 x2)^(m(m-1)/2) / (D(x1) D(omega x2))
  6. that 5 is Lemma P326 (a) of v242 on the curve (1 - x1^m)(1 - x2^m) = 1, with the constant C_m
  7. (C.8) itself at x = u = 10^-12 against the same value (the limit is approached)
Needs mpmath. A few seconds.
"""
import random, sys, time
from math import gcd
from mpmath import mp, mpf, mpc, exp, log, pi, fabs

mp.dps = 40
random.seed(1993)
t0 = time.time()
rnd = lambda r=1.3: mpc(random.uniform(-r, r), random.uniform(-r, r))


def run():
    err = [mpf(0)] * 7
    n = 0
    for N in range(2, 11):
        for h in range(1, N):
            if gcd(h, N) != 1: continue
            om = exp(2j * pi * h / N)
            w = lambda x, l: 1 / mp.fprod(1 - x * om**s for s in range(1, l + 1))
            D = lambda x: mp.fprod((1 - x * om**j)**j for j in range(1, N))
            root = lambda c: exp(log(c) / N) * om**random.randrange(N)
            f = lambda x, y, z: sum(w(x, s) / w(y, s) * z**s for s in range(N))
            F = lambda x, u, y, v, z: sum(w(x, s) * w(u, s) / (w(y, s) * w(v, s)) * z**s for s in range(N))
            E = N * (N - 1) // 2
            for trial in range(2):
                # 1, 2
                x, y = rnd(), rnd()
                z = root((1 - x**N) / (1 - y**N))
                err[0] = max(err[0], fabs(f(x, y, z * om) / f(x, y, z) - (1 - z) / (x - y * z * om)))
                rhs = (y * om)**E * D(1) * D(y * om / x) * D(x / (y * z)) / (D(1 / x) * D(y * om) * D(om / z))
                err[1] = max(err[1], fabs(f(x, y, z)**N / rhs - 1))
                # 3, 4: (B.2) with z = omega: choose x, u, y and solve for v
                x, u, y = rnd(), rnd(), rnd()
                v = root(1 - (1 - x**N) * (1 - u**N) / (1 - y**N))
                xi = root((1 - x**N) / (1 - y**N))
                Fv = F(x, u, y, v, om)
                err[2] = max(err[2], fabs(Fv - f(x, y, xi) * f(u, v, om / xi) * f(y * xi / x, u * xi / (v * om**2), v * om / x) / N) / max(1, fabs(Fv)))
                rhs = u**E * D(1) * D(x * u / (y * v * om)) * D(x * om) * D(y * om / u) * D(v * om / u) / (D(y * om) * D(v * om) * D(x / y) * D(x / v) * D(1 / u))
                err[3] = max(err[3], fabs(Fv**N / rhs - 1))
                # 5, 6: the curve of Lemma P326
                x1 = rnd(1.5)
                x2 = root(1 - 1 / (1 - x1**N))
                T = sum(om**r * mp.fprod(1 - x1 * om**i for i in range(r)) * mp.fprod(1 - x2 * om**(i + 1) for i in range(r)) for r in range(N))
                err[4] = max(err[4], fabs(T - F(0, 0, x1 / om, x2, om)))
                lim = (-1)**((N - 1) * (N + 2) // 2) * om**((N - 1) * N * (2 * N - 1) // 6) * D(1) * (x1 * x2)**E / (D(x1) * D(om * x2))
                err[4] = max(err[4], fabs(T**N / lim - 1))
                Pl = mp.fprod((1 - x1 * om**i)**i * (1 - x2 * om**(i + 1))**(i + 1) for i in range(N))
                C = (-1)**(N * (N + 1) // 2) * om**(N * (N + 1) * (2 * N + 1) // 6) * D(1)
                err[5] = max(err[5], fabs(lim * Pl / (C * x1**(N * (N - 3) // 2) * x2**(N * (N + 1) // 2)) - 1))
                # 7: (C.8) near x = u = 0, with (B.2) kept exactly
                x = u = mpf(10)**(-12)
                y = x1 / om
                v = exp(log(1 - (1 - x**N) * (1 - u**N) / (1 - y**N)) / N)
                v *= om**min(range(N), key=lambda k: fabs(v * om**k - x2))          # the root next to x2
                rhs = u**E * D(1) * D(x * u / (y * v * om)) * D(x * om) * D(y * om / u) * D(v * om / u) / (D(y * om) * D(v * om) * D(x / y) * D(x / v) * D(1 / u))
                err[6] = max(err[6], fabs(rhs / lim - 1))
                n += 1
    return err, n


err, n = run()
names = ["1. (A.6)", "2. (C.7)", "3. (B.10)", "4. (C.8)", "5. T_m = F(0 0; x1/omega, x2|omega) and the limit of (C.8)",
         "6. the limit is Lemma P326 (a) with the constant C_m", "7. (C.8) at x = u = 1e-12 against the limit (tolerance 1e-9)"]
ok = True
for i, (nm, e) in enumerate(zip(names, err)):
    good = e < (mpf(10)**(-9) if i == 6 else mpf(10)**(-22)); ok = ok and good
    print(("PASS  " if good else "FAIL  ") + nm + "   largest deviation %s" % mp.nstr(e, 3))
print("%d parameter sets (N <= 10, every primitive root, 2 each); %.0f seconds" % (n, time.time() - t0))
sys.exit(0 if ok else 1)
