"""Round 24a, Priority 2: Theorem 236 / Corollary 91 (b) (v225) against the exact p(n) to n = 33000.
-2p(n) = C_J(n) + S6(n) + O(n^{-1} e^x), x = sqrt(Vn)/3, S6 = 3^{-7/12} n^{-1/2} e^x cos(x + pi n/3 + pi/4).
Reuses my round-23c code (stress23c/p1.py: P_ser, C_J, load_beta)."""
import sys, os, time, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c"))
import mpmath as mp
import p1
from p1 import P_ser, C_J, load_beta, grid

T0 = time.time()
N = 33000
P = P_ser(N)
beta = load_beta()
mp.mp.dps = 170
V = mp.clsin(2, mp.pi / 3)
c6 = mp.mpf(3) ** (-mp.mpf(7) / 12)
print("== 24a.2 Theorem 236 / Corollary 91 (b): (-2p - C_J - S6) n e^{-x}, x = sqrt(Vn)/3, J = floor(sqrt(n)/2) ==  [p(n) to %d, %.0f s]" % (N - 1, time.time() - T0), flush=True)
def row(n, extra=True):
    J = int(math.isqrt(n) // 2)
    x = mp.sqrt(V * n) / 3
    CJ = C_J(n, J, beta)
    S6 = c6 / mp.sqrt(n) * mp.exp(x) * mp.cos(x + mp.pi * n / 3 + mp.pi / 4)
    r = (-2 * P[n] - CJ - S6) * n * mp.exp(-x)
    r91 = (-2 * P[n] - CJ) * mp.sqrt(n) * mp.exp(-x)
    out = [n, J, float(r), float(r91)]
    if extra:
        J2 = min(int(0.77 * math.sqrt(n)), 100)
        out.append(J2); out.append(float((C_J(n, J2, beta) - CJ) * mp.exp(-x)))
    return out
print("  n, J, (-2p - C_J - S6) n e^{-x} [Cor 91 (b)], (-2p - C_J) sqrt(n) e^{-x} [Cor 91 (c), limsup 0.5268], J' = min(floor(0.77 sqrt n), 100), (C_J' - C_J) e^{-x} [Thm 236: any J in the range]")
allv = []
for n in grid(400, N - 1, 24):
    r = row(n)
    allv.append(r[2])
    print("  n = %5d J = %2d: %9.4f  %9.5f   J' = %3d: %9.1e   [%.0f s]" % (r[0], r[1], r[2], r[3], r[4], r[5], time.time() - T0), flush=True)
for start in (1000, 6400, 16000, 32940):
    vals = [row(n, False) for n in range(start, start + 60)]
    rs = [v[2] for v in vals]
    print("  window n = %d..%d (60 consecutive n): (-2p - C_J - S6) n e^{-x} in [%.4f, %.4f]; max |(-2p - C_J)| sqrt(n) e^{-x} = %.5f   [%.0f s]" % (
        start, start + 59, min(rs), max(rs), max(abs(v[3]) for v in vals), time.time() - T0), flush=True)
    allv += rs
print("  over all n tested: (-2p - C_J - S6) n e^{-x} in [%.4f, %.4f] (text: -0.82 to 0.26 for ten n from 400 to 6402)" % (min(allv), max(allv)))
