"""Round 24a, Priority 2: Corollary 90 (v224) against exact c(n) and -2p(n) to n = 33000; Corollary 89 (c) (v223) arithmetic.
Exact series from my round-23c code."""
import sys, os, time, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c"))
import mpmath as mp
from p1 import O_ser, theta4_times, P_ser, grid

T0 = time.time()
N = 33000
O = O_ser(N); c = theta4_times(O, N); P = P_ser(N)
mp.mp.dps = 60
V = mp.clsin(2, mp.pi / 3)
kap = 17 * mp.sqrt(3 * V) / 432
print("== 24a.2 Corollary 90: kappa = 17 sqrt(3V)/432 = %s (text 0.068667) ==" % mp.nstr(kap, 6))
print("  n * [ (-1)^n 3^{1/4} sqrt(n) e^{-sqrt(Vn)} a(n) - ((1 + k/sqrt n) cos X + (k/sqrt n) sin X) ], X = sqrt(Vn) + pi/4, for a = c and a = -2p (bounded if the O(1/n) holds);")
print("  and the same without the kappa terms, times sqrt(n) (bounded away from 0 if the kappa term is real)")
mx = [0, 0]
for n in grid(400, N - 1, 20):
    X = mp.sqrt(V * n) + mp.pi / 4
    br = (1 + kap / mp.sqrt(n)) * mp.cos(X) + kap / mp.sqrt(n) * mp.sin(X)
    sc = mp.mpf(3) ** 0.25 * mp.sqrt(n) * mp.exp(-mp.sqrt(V * n))
    vals = []
    for a in (c[n], -2 * P[n]):
        y = (-1) ** n * sc * a
        vals.append((float((y - br) * n), float((y - mp.cos(X)) * mp.sqrt(n))))
    mx[0] = max(mx[0], abs(vals[0][0])); mx[1] = max(mx[1], abs(vals[1][0]))
    print("  n = %5d: c: %8.4f (%8.4f);  -2p: %8.4f (%8.4f)" % (n, vals[0][0], vals[0][1], vals[1][0], vals[1][1]))
print("  largest |bracket error| * n: %.4f (c), %.4f (-2p)   [%.0f s]" % (mx[0], mx[1], time.time() - T0))
print("-- Corollary 89 (c): V/36 + 0.0265 = %.5f < V/18 = %.5f: %s" % (V / 36 + 0.0265, V / 18, V / 36 + 0.0265 < V / 18))
