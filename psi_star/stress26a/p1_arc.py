# 26a, Priority 1: v210 Theorem 221 (M*(n) = M_{J(n)}(n) + O(n^C e^{0.99355 sqrt n})), v211 Theorem 222 / v212 Theorem 224
# (W*(n) = W_{J'(n)}(n) + O(e^{c2 sqrt n}), with J' = floor(kappa (4n/V)^{1/2}); explicit: kappa = sqrt(V)/8, c2 = 0.9067),
# Corollary 73 (OE = M_J + (-1)^n W* + O(e^{0.994 sqrt n})). The arc integrals from the exact coefficients up to k = 8n
# (first version, kmax = 8n, was not enough: the terms near k = 8n are of size e^{0.45 sqrt n}). Now kmax = 13n, where
# the terms are below e^{-0.98 sqrt n} times the largest; checked by comparing kmax = 11n and 13n. So n <= 15000.
import sys, math, time, pickle
import mpmath as mp
from bessel26 import *

if __name__ == "__main__":
    t0 = time.time()
    C = load_coeffs(); D = pickle.load(open("oe_200001.pkl", "rb"))
    OE = D["OE"]; G = list(zip(D["R"], D["I"]))
    ns = [400, 900, 1600, 2500, 4000, 6000, 9000, 12000, 15000]
    V = float(mp.clsin(2, mp.pi / 3))
    print("exponents log|x|/sqrt n:  x = M* - M_J  (bound 0.99355 + C log n/sqrt n) | W* - W_J', kappa = 0.05, 0.10, sqrt(V)/8 (bound 0.9067 for the last) |"
          " OE - M_J - (-1)^n W* (bound 0.994) | kmax 11n vs 13n, for M* and W*")
    for n in ns:
        mp.mp.dps = int(0.65 * math.sqrt(n)) + 40
        J = int(math.floor(0.5162 * math.sqrt(n)))
        Ms = arc(OE, n, 13 * n + 1); Ms6 = arc(OE, n, 11 * n + 1)
        Js = arc(G, n, 13 * n + 1); Js11 = arc(G, n, 11 * n + 1); Ws = mp.re((1 + 1j) * Js)
        av = coeff_values(C, 'a', J)
        M = M_series(av, n, J)
        sq = mp.sqrt(n)
        e1 = float(mp.log(abs(Ms - M)) / sq)
        ew = []
        for kap in (0.05, 0.10, math.sqrt(V) / 8):
            Jp = int(math.floor(kap * math.sqrt(4 * n / V)))
            bv = coeff_values(C, 'b', max(Jp, 1))
            W = W_series(bv, n, Jp) if Jp > 0 else mp.mpf(0)
            ew.append((Jp, float(mp.log(abs(Ws - W)) / sq)))
        e3 = float(mp.log(abs(OE[n] - M - (-1)**n * Ws)) / sq)
        print("  n = %5d (J = %3d): %.4f | %s | %.4f | %.1e, %.1e [%.0f s]" % (n, J, e1, ", ".join("J'=%d: %.4f" % x for x in ew), e3,
              float(abs(Ms - Ms6) / abs(Ms - M)), float(abs(mp.re((1 + 1j) * (Js - Js11))) / abs(Ws - W)), time.time() - t0), flush=True)
