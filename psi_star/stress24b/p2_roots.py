"""Round 24b, Priority 2: the recipe coefficients at q = +-i and q = e^{+-i pi/3} against exact coefficients.
- v219 Theorem 232 / v220 Corollary 85 (b): (-1)^n V1(n) = C4_J'(n) + ..., and c(n) - C_J(n) - C4_J'(n), for fixed J' = 1..8;
  scaled by n^{(J'+1)/2} e^{-w}, w = sqrt(Vn)/2 (bounded <=> the d+-_j at q = +-i are those of the function).
- v221 Theorem 234: -2p(n) - C_J(n) - C6_J'(n), scaled by n^{(J'+1)/2} e^{-x}, x = sqrt(Vn)/3.
Exact series and C_J from my round-23c code; d+-_j from my recipe (p1.py)."""
import sys, os, time, math
import mpmath as mp
from p1 import dpi, dmi, dp6, dm6
import importlib.util
spec = importlib.util.spec_from_file_location("c23", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c", "p1.py"))
c23 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c23)

T0 = time.time()
pr = lambda s: print(s, flush=True)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 33000
O = c23.O_ser(N); c = c23.theta4_times(O, N); P = c23.P_ser(N); v1 = c23.v1_ser(N)
beta = c23.load_beta()
mp.mp.dps = 170
V = mp.clsin(2, mp.pi / 3)
I = mp.mpc(0, 1)
zeta6 = mp.expjpi(mp.mpf(1) / 3)
pr("== 24b.2 the roots +-i and e^{+-i pi/3} against exact coefficients (series to q^%d, %.0f s) ==" % (N - 1, time.time() - T0))
bad = sum(1 for i in range(N) if c[i] != (v1[i] if i % 2 == 0 else -v1[i]) - 2 * P[i])
pr("  control: theta4 O = v1(-q) - 2P for all coefficients: %s" % (bad == 0))


def Bm(A, n, j):
    """v192: (A/n)^{(2j+1)/4} I_{-j-1/2}(2 sqrt(A n))"""
    return (A / n) ** (mp.mpf(2 * j + 1) / 4) * mp.besseli(-j - mp.mpf(1) / 2, 2 * mp.sqrt(A * n))


def C4(n, J):
    s = mp.fsum(dpi[j] * Bm(I * V / 8, n, j) + dmi[j] * Bm(-I * V / 8, n, j) for j in range(J))
    return mp.sqrt(mp.pi) * (I ** (-n) * (1 - I) * s).real


def C6(n, J):
    s = mp.fsum(dm6[j] * Bm(-I * V / 18, n, j) + dp6[j] * Bm(I * V / 18, n, j) for j in range(J))
    return 2 * mp.sqrt(mp.pi / 3) * (-I * zeta6 ** (-n) * s).real


def CJ(n, J):
    s = mp.fsum(beta[j] * Bm(I * V / 2, n, j) for j in range(J))
    return (-1) ** n * mp.sqrt(mp.pi) * ((1 + I) * mp.sqrt(2 / mp.sqrt(3)) * s).real


def env4(n, J):
    return mp.sqrt(mp.pi) * abs(1 - I) * (abs(dpi[J] * Bm(I * V / 8, n, J)) + abs(dmi[J] * Bm(-I * V / 8, n, J)))


def env6(n, J):
    return 2 * mp.sqrt(mp.pi / 3) * (abs(dp6[J] * Bm(I * V / 18, n, J)) + abs(dm6[J] * Bm(-I * V / 18, n, J)))


ns = c23.grid(400, N - 1, 16)
Js = (1, 2, 3, 4, 5, 6, 7)
pr("   rho_J' = |remainder after J' terms| / (envelope of the term J'), the envelope being the sum of the moduli of its two parts;")
pr("   it must stay <= 1 + O(n^{-1/2}) while the recipe terms are those of the function and the next roots of unity are below them")
pr("-- Corollary 85 (b) (v220) with fixed J': (-1)^n V1(n) - C4_J'(n); columns J' = " + ", ".join(map(str, Js)) + " --")
for n in ns:
    lhs = (-1) ** n * v1[n]
    row = [float(abs(lhs - C4(n, J)) / env4(n, J)) for J in Js]
    J4 = int(math.isqrt(n) // 8)
    r85 = float(abs(lhs - C4(n, min(max(J4, 1), 8))) * mp.exp(-mp.mpf("0.4999") * mp.sqrt(n)))
    pr("  n = %5d: " % n + "  ".join("%7.3f" % x for x in row) + "   | J4 = %2d (used %d): |rem| e^{-0.4999 sqrt n} = %.1e   [%.0f s]" % (J4, min(max(J4, 1), 8), r85, time.time() - T0))
pr("-- Theorem 232 (v219) with fixed J': c(n) - C_J(n) - C4_J'(n), J = floor(sqrt(n)/2) --")
for n in ns:
    J = int(math.isqrt(n) // 2)
    base = c[n] - CJ(n, J)
    row = [float(abs(base - C4(n, Jp)) / env4(n, Jp)) for Jp in Js]
    pr("  n = %5d: " % n + "  ".join("%7.3f" % x for x in row) + "   [%.0f s]" % (time.time() - T0))
pr("-- Theorem 234 (v221) with fixed J': -2p(n) - C_J(n) - C6_J'(n) --")
for n in ns:
    J = int(math.isqrt(n) // 2)
    base = -2 * P[n] - CJ(n, J)
    row = [float(abs(base - C6(n, Jp)) / env6(n, Jp)) for Jp in Js]
    floor = float((base - C6(n, 8)) * mp.exp(-mp.sqrt(V * n) / 5))
    pr("  n = %5d: " % n + "  ".join("%7.3f" % x_ for x_ in row) + "   | after J' = 8, times e^{-sqrt(Vn)/5}: %8.4f   [%.0f s]" % (floor, time.time() - T0))
pr("  (a column that grows beyond some n has reached the next contribution: for V1 the roots of order 8, for p the tenth roots (v221 M87: e^{sqrt(Vn)/5}))")
