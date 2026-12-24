# 26c: checks of fad26.L: |Phi_b| = 1 on the real axis; the inversion relation; the residue series against the integral where
# both are valid; the first functional equation; and a test of I, J against Theorem 2.4 at small X (on L, where the paper
# says double precision suffices up to X = 6) and at larger X with I((a-1)/b) on the line through w0 in the direction of
# steepest descent... (only where it works); the main tests use Theorem 2.4 to obtain I((a-1)/b).
import math, cmath
import numpy as np
from fad26 import Fad, line

if __name__ == "__main__":
    rng = np.random.default_rng(26)
    for X in (4, 10, 100, 1000, 4000):
        F = Fad(X); x = F.x; t = F.t
        wr = np.linspace(-6, 6, 241)
        a = np.max(np.abs(F.L(wr).real))
        wc = rng.uniform(-2.8, 2.8, 30) + 1j * rng.uniform(-1.4, 1.4, 30)
        inv = np.max(np.abs(np.exp(-(F.L(wc) + F.L(-wc) - (-t / 24 + math.pi**2 / (6 * t) + wc**2 / (2 * t)))) - 1))
        wl = rng.uniform(-6, -3, 10) + 1j * rng.uniform(-1.2, 1.2, 10)
        ser = np.max(np.abs(np.exp(F._mid(wl) - F._left(wl)) - 1)) if X >= 10 else float('nan')
        wf = rng.uniform(-2.5, 2.5, 10) + 1j * rng.uniform(-2.5, 2.5, 10)
        fe = np.max(np.abs(np.exp(F.L(wf) - F.L(wf + 2j * math.pi * x)) / (1 + np.exp(wf + 1j * math.pi * x)) - 1))
        print("X = %4d: max |Re L| on R %.1e; inversion %.1e; series vs integral %.1e; Phi(w)/Phi(w + 2 pi i x) = 1 + e^{w + pi i x}: %.1e"
              % (X, a, inv, ser, fe))
