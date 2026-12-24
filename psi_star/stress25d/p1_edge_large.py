# 25d, Priority 1: Theorem 2.5 at a = 0.01, 0.02, 0.05 beyond X = 400, with rho1 as a complex number, to see
# where X rho1 settles (C(a) as a limit, not as a maximum over the computed X).
# Lemma 8.x of the paper: the first term is Pi e^{t/6} (1 + O(t)), so X rho1 -> -2 pi i/6 + c1(a) (-2 pi i).
import sys, math, cmath, time
from p1_edge import *

if __name__ == "__main__":
    t0 = time.time()
    As = [float(s) for s in sys.argv[1].split(",")] if len(sys.argv) > 1 else [0.01, 0.02, 0.05]
    Xs = [int(s) for s in sys.argv[2].split(",")] if len(sys.argv) > 2 else [100, 200, 400, 800, 1600]
    for a in As:
        print("== a = %g ==" % a, flush=True)
        for X in Xs:
            x = 1.0 / X; t = -2j * math.pi * x
            F = Faddeev(x); W, W1, w0, w1 = shape(a)
            I0, _ = I_grow(a, x, F); I1 = I_dec(a, x, F); J = J_line(a, x, F)
            P = P_real(x); z = cmath.exp(2j * math.pi * a); ph = cmath.exp(-1j * math.pi * a)
            fs = F_root(a, X); chk = abs(1j * P * ph * (J - I0 + z**X * I1) - fs) / abs(fs)
            Pi = (1 + W) * cmath.exp(w0 / 2) * cmath.sqrt(math.pi / (t * (1 + 2 * W))) * cmath.exp((Vk(w0, a, -1) + math.pi**2 / 12) / t)
            r1 = (-1j * P * ph * I0) / Pi - 1
            # c1 estimate: (rho1 + 1) e^{-t/6} = 1 + c1 t + ...
            c1 = ((r1 + 1) * cmath.exp(-t / 6) - 1) / t
            print("  X = %5d  chk %.1e  X rho1 = %s  |X rho1| = %.3f  c1(X) = %s [%.0f s]" % (X, chk, "%+.4f %+.4fi" % ((X * r1).real, (X * r1).imag), X * abs(r1), "%+.3f %+.3fi" % (c1.real, c1.imag), time.time() - t0), flush=True)
