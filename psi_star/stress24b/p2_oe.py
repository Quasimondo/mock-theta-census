"""Round 24b, Priority 2: OE(n) with all the roots of unity of v215, v216 (recipe coefficients) subtracted, n <= 33 000.
R0 = OE - M_J - (-1)^n W_J (v232, Theorem 243 without F4), then
Z4_K(n) = 2 Re(i^{-n} sum_{j<K} [d+_j B(iV/8, n, j) + d-_j B(-iV/8, n, j)])                (q = +-i; K = 1 is F4 of v232),
Z3_K(n) = 2 Re(omega^{-n} sum_{j<K} d_j B(pi^2/180, n, j))                                   (q = omega, omega^2),
Z6_K(n) = 2 Re(zeta^{-n} sum_{j<K} [d+_j B(iV/18, n, j) + d-_j B(-iV/18, n, j)])            (q = e^{+-i pi/3}),
B(A, n, j) = (A/n)^{(j+1)/2} I_{j+1}(2 sqrt(An)) (the Bessel transform of e^{A/tau} tau^j).
Question of the brief: the remainder of Theorem 243 had period 3 at moderate n (round 23c); does it give way to the q = +-i
term at larger n?"""
import sys, os, time, math
import mpmath as mp
from p1 import dpi, dmi, dp6, dm6, dw
import importlib.util
spec = importlib.util.spec_from_file_location("c23", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c", "p1.py"))
c23 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c23)

T0 = time.time()
pr = lambda s: print(s, flush=True)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 33000
O = c23.O_ser(N)
beta = c23.load_beta(); alpha = c23.load_alpha()
mp.mp.dps = 200
V = mp.clsin(2, mp.pi / 3)
I = mp.mpc(0, 1)
om = mp.expjpi(mp.mpf(2) / 3); ze = mp.expjpi(mp.mpf(1) / 3)
B = c23.B


def Z4(n, K):
    return 2 * (I ** (-n) * mp.fsum(dpi[j] * B(I * V / 8, n, j) + dmi[j] * B(-I * V / 8, n, j) for j in range(K))).real


def Z3(n, K):
    return 2 * (om ** (-n) * mp.fsum(dw[j] * B(mp.pi ** 2 / 180, n, j) for j in range(K))).real


def Z6(n, K):
    return 2 * (ze ** (-n) * mp.fsum(dp6[j] * B(I * V / 18, n, j) + dm6[j] * B(-I * V / 18, n, j) for j in range(K))).real


pr("== 24b.2 OE(n) minus the series at 1, -1, +-i, omega, e^{+-i pi/3} (series to q^%d, %.0f s) ==" % (N - 1, time.time() - T0))
pr("  check: Z4_1 = F4 of round 23c at n = 1000: |diff| = %.1e" % abs(Z4(1000, 1) - c23.F4_OE(1000)))
w4 = lambda n: mp.sqrt(V * n) / 2              # +-i:   e^{0.5037 sqrt n}
w3 = lambda n: 2 * mp.sqrt(mp.pi ** 2 * n / 180)  # omega: e^{0.4683 sqrt n}
w6 = lambda n: mp.sqrt(V * n) / 3              # sixth: e^{0.3358 sqrt n}
pr("  exponents: +-i %.4f sqrt n, omega %.4f sqrt n, e^{i pi/3} %.4f sqrt n" % (mp.sqrt(V) / 2, 2 * mp.pi / mp.sqrt(180), mp.sqrt(V) / 3))
pr("  columns: n, J; R0 n^{3/4} e^{-w4} (the F4 level); (R0 - Z4_1) n^{5/4} e^{-w4} [Thm 243]; |R0 - Z4_8| n^{3/4} e^{-w3} (the omega level);")
pr("           |R0 - Z4_8 - Z3_8| n^{3/4} e^{-w6} (the sixth-root level); |R0 - Z4_8 - Z3_8 - Z6_8| e^{-w6}; the J-dependence (M_J - M_{J-5}) e^{-w6}")
for n in c23.grid(400, N - 1, 18) + [N - 2, N - 1]:
    J = min(int(math.isqrt(n) // 2), 80)
    MJ = c23.M_J(n, J, alpha); WJ = c23.W_J(n, J, beta)
    R0 = O[n] - MJ - (-1) ** n * WJ
    a = R0 * mp.mpf(n) ** 0.75 * mp.exp(-w4(n))
    b = (R0 - Z4(n, 1)) * mp.mpf(n) ** 1.25 * mp.exp(-w4(n))
    r4 = R0 - Z4(n, 8)
    cc = abs(r4) * mp.mpf(n) ** 0.75 * mp.exp(-w3(n))
    r3 = r4 - Z3(n, 8)
    d = abs(r3) * mp.mpf(n) ** 0.75 * mp.exp(-w6(n))
    r6 = r3 - Z6(n, 8)
    e = abs(r6) * mp.exp(-w6(n))
    dM = abs(MJ - c23.M_J(n, J - 5, alpha)) * mp.exp(-w6(n))
    pr("  n = %5d J = %2d: %8.4f  %8.4f  %10.4f  %10.4f  %10.2e  %8.1e   [%.0f s]" % (n, J, float(a), float(b), float(cc), float(d), float(e), float(dM), time.time() - T0))
pr("-- the residues of n modulo 12 in R0 - Z4_1 (Thm 243's R4) and in R0 - Z4_8, in windows of 12 consecutive n, scaled by e^{-w3} n^{3/4} --")
for start in (1200, 4000, 12000, 20000, 32000):
    if start + 12 > N:
        continue
    r1 = []; r8 = []
    for n in range(start, start + 12):
        J = min(int(math.isqrt(n) // 2), 80)
        R0 = O[n] - c23.M_J(n, J, alpha) - (-1) ** n * c23.W_J(n, J, beta)
        sc = mp.mpf(n) ** 0.75 * mp.exp(-w3(n))
        r1.append(float((R0 - Z4(n, 1)) * sc)); r8.append(float((R0 - Z4(n, 8)) * sc))
    pr("  n = %d..%d: R4: %s" % (start, start + 11, " ".join("%7.2f" % x for x in r1)))
    pr("  %s   after Z4_8: %s" % (" " * len("n = %d..%d" % (start, start + 11)), " ".join("%7.3f" % x for x in r8)))
pr("  [%.0f s]" % (time.time() - T0))
