# 26a, Priority 1: v212 Theorem 225: OE(n) - M_J(n) - (-1)^n W_{J'}(n) = O(e^{0.994 sqrt n}), J = floor(0.5162 sqrt n),
# J' = floor(sqrt n / 4), with exact OE(n) and the exact a_j, b_j of p1_coeffs.py; 22 n from 10^3 to 10^5.
# Precision: dps = 1.405 sqrt(n)/ln 10 + 40, and twice for three n to confirm.
import sys, math, time, pickle
import mpmath as mp
from bessel26 import *

def run(n, extra=0):
    mp.mp.dps = int(1.405 * math.sqrt(n) / math.log(10)) + 40 + extra
    J = int(math.floor(0.5162 * math.sqrt(n))); Jp = int(math.floor(math.sqrt(n) / 4))
    # J(n) = floor(0.26 (4n/V)^{1/2}) by definition; compare with floor(0.5162 sqrt n)
    V = mp.clsin(2, mp.pi / 3)
    Jdef = int(mp.floor(mp.mpf('0.26') * mp.sqrt(4 * n / V))); Jpdef = int(mp.floor(V**0.5 / 8 * mp.sqrt(4 * n / V)))
    av = coeff_values(C, 'a', J); bv = coeff_values(C, 'b', Jp)
    M = M_series(av, n, J); W = W_series(bv, n, Jp)
    E = OE[n] - M - (-1)**n * W
    return J, Jp, Jdef, Jpdef, M, W, E

if __name__ == "__main__":
    t0 = time.time()
    C = load_coeffs(); OE = pickle.load(open("oe_200001.pkl", "rb"))["OE"]
    ns = sorted(set([int(round(10**(3 + 2 * i / 20))) for i in range(21)] + [1001, 99999]))
    print("    n   J  J'  | J, J' from the definitions | log|OE|/sqrt n | log|W|/sqrt n | log|E|/sqrt n | |E|/e^{0.994 sqrt n}")
    worst = 0
    for n in ns:
        J, Jp, Jd, Jpd, M, W, E = run(n)
        r = abs(E) / mp.exp(mp.mpf('0.994') * mp.sqrt(n))
        worst = max(worst, r)
        print("  %6d %3d %3d | %3d %3d | %.5f | %.5f | %.5f | %.2e [%.0f s]" % (n, J, Jp, Jd, Jpd, float(mp.log(OE[n]) / mp.sqrt(n)),
              float(mp.log(abs(W)) / mp.sqrt(n)), float(mp.log(abs(E)) / mp.sqrt(n)), float(r), time.time() - t0), flush=True)
    print("largest |E|/e^{0.994 sqrt n}: %.2e" % float(worst))
    for n in (1000, 10000, 99999):
        a = run(n)[6]; b = run(n, extra=int(0.7 * math.sqrt(n)))[6]
        print("  precision check n = %d: |E(dps) - E(more dps)| / |E| = %.1e" % (n, float(abs(a - b) / abs(a))))
    print("[%.0f s]" % (time.time() - t0))
