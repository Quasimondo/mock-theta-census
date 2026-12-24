# 26c: validation of fad26 (J on L, I(a/b) on the horizontal line through w1, I((a-1)/b) on L for X <= 6 or on the line
# through w0 in the direction of steepest descent) by Theorem 2.4 (the finite sum), at moderate X and a = 0.3, 0.5, 0.95;
# and J on L at two angles (delta = pi/12, pi/8), I(a/b) on Gamma against L at X <= 6.
import math, cmath, time
import numpy as np, mpmath as mp
from fad26 import Fad, line
from zcommon26 import shape, P_val, F_root

def Is(F, a):
    W, W1, w0, w1, vol = shape(a)
    x = F.x
    J, _ = line(F, a, 0j, cmath.exp(-1j * math.pi / 12), kernel=True)
    J2, _ = line(F, a, 0j, cmath.exp(-1j * math.pi / 8), kernel=True)
    I1, _ = line(F, a, complex(w1), 1.0) if a > 0.5 else line(F, a, complex(w1), cmath.exp(-0.1j))
    # I((a-1)/b): steepest-descent line through w0: exponent ~ V''(w-w0)^2/(2t), V'' = -(1+2W)/(1+W)
    t = -2j * math.pi * x
    Vpp = complex(-(1 + 2 * W) / (1 + W))
    d = cmath.sqrt(-t / Vpp); d = d / abs(d)
    I0, _ = line(F, a - 1, complex(w0), d)
    return J, J2, I1, I0

if __name__ == "__main__":
    t0 = time.time()
    for a in (0.3, 0.5, 0.95, 0.05):
        for X in (10, 20, 40, 80):
            F = Fad(X)
            J, J2, I1, I0 = Is(F, a)
            P = complex(P_val(X)); z = cmath.exp(2j * math.pi * a); ph = cmath.exp(-1j * math.pi * a)
            rhs = 1j * P * ph * (J - I0 + z**X * I1)
            lhs = complex(F_root(a, X))
            print("a = %.2f X = %3d: Theorem 2.4 with these integrals: rel. diff %.1e;  J at delta = pi/12 vs pi/8: %.1e [%.0f s]"
                  % (a, X, abs(rhs - lhs) / abs(lhs), abs(J - J2) / abs(J), time.time() - t0), flush=True)
