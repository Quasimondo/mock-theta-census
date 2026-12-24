# 25d, Priority 1: the bump of X|rho1| near a = 0. Hypothesis (from p1_edge, p1_edge_large): rho1 contains
# a term of modulus |W| e^{-2 kappa}, the size of T_dec of Corollary 2.x, so that X|rho1| peaks near X = pi/Vol(z)
# at |W| pi/(e Vol(z)) ~ 0.6/a, and tends to ~1.15 only for X >> 1/a.
# Printed: R = (rho1 - (e^{t/6} - 1)) / (W e^{-2 kappa}) (should be a unimodular phase up to O(1/X) / (W e^{-2kappa})).
import sys, math, cmath, time
from p1_edge import *

if __name__ == "__main__":
    t0 = time.time()
    for a, Xs in [(0.01, [50, 100, 150, 250]), (0.02, [50, 75, 125]), (0.05, [30, 50, 70])]:
        W, W1, w0, w1 = shape(a); V = vol(a)
        print("== a = %g: W = %s, |W| = %.5f, Vol = %.6f, predicted peak |W| pi/(e Vol) = %.2f at X = pi/Vol = %.0f ==" % (a, W, abs(W), V, abs(W) * math.pi / (math.e * V), math.pi / V), flush=True)
        for X in Xs:
            x = 1.0 / X; t = -2j * math.pi * x
            F = Faddeev(x)
            I0, _ = I_grow(a, x, F)
            P = P_real(x); ph = cmath.exp(-1j * math.pi * a)
            Pi = (1 + W) * cmath.exp(w0 / 2) * cmath.sqrt(math.pi / (t * (1 + 2 * W))) * cmath.exp((Vk(w0, a, -1) + math.pi**2 / 12) / t)
            r1 = (-1j * P * ph * I0) / Pi - 1
            kap = X * V / (2 * math.pi)
            R = (r1 - (cmath.exp(t / 6) - 1)) / (W * math.exp(-2 * kap))
            print("  X = %4d: X rho1 = %+.3f %+.3fi, X|W|e^{-2 kappa} = %.3f, R = %+.4f %+.4fi, |R| = %.4f, arg R / pi = %+.4f, a X mod 2 = %.3f [%.0f s]"
                  % (X, (X * r1).real, (X * r1).imag, X * abs(W) * math.exp(-2 * kap), R.real, R.imag, abs(R), cmath.phase(R) / math.pi, (a * X) % 2, time.time() - t0), flush=True)
