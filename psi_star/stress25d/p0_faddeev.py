# 25d, block 0: the Faddeev implementation of zlib25 against itself and against its defining properties.
#  (a) complex x: exp(Lambda) against the product formula (-q^{1/2} e^{w}; q)_inf / (-p e^{w/x}; p^2)_inf
#  (b) real x = 1/X: |Phi_b| = 1 on the real w axis, and the inversion relation, at X = 10, 100, 400
#  (c) real x: the residue series (Re w <= -3) against the trapezoid core
import math, cmath
import numpy as np, mpmath as mp
from zlib25 import Faddeev

def Lam_products(w, x):
    # Phi_b(w/(2 pi b)) = (-q^{1/2} e^{w}; q)_inf / (-p e^{w/x}; p^2)_inf with q = e^{2 pi i x}, p = e^{-pi i/x}
    # (the ratio of the two q-Pochhammer symbols; log taken so only exp(-Lambda) is compared)
    q = mp.exp(2j * mp.pi * x); p = mp.exp(-1j * mp.pi / x)
    num = mp.qp(-mp.sqrt(q) * mp.exp(w), q); den = mp.qp(-p * mp.exp(w / x), p * p)
    return num / den

if __name__ == "__main__":
    mp.mp.dps = 25
    rng = np.random.default_rng(25)
    print("(a) complex x: |exp(Lambda) / product formula - 1| at 6 random w with |Im w| < 2, |Re w| < 2")
    for x in (0.2 + 0.1j, 0.1 + 0.15j, 0.05 * cmath.exp(1j * math.pi / 3)):
        F = Faddeev(x)
        ws = rng.uniform(-2, 2, 6) + 1j * rng.uniform(-2, 2, 6)
        L = F.Lam(ws)
        err = max(abs(complex(Lam_products(complex(w), complex(x))) / np.exp(l) - 1) for w, l in zip(ws, L))
        print("  x = %s: %.1e" % (x, err))
    print("(b), (c) real x = 1/X")
    for X in (10, 100, 400):
        x = 1.0 / X; t = -2j * math.pi * x; F = Faddeev(x)
        wr = np.linspace(-8, 8, 161)
        uni = np.max(np.abs(F.Lam(wr).real))
        wc = rng.uniform(-2.5, 2.5, 20) + 1j * rng.uniform(-2.5, 2.5, 20)
        inv = np.max(np.abs(F.Lam(wc) + F.Lam(-wc) - (-t / 24 + np.pi**2 / (6 * t) + wc**2 / (2 * t))))
        wl = rng.uniform(-6, -3, 10) + 1j * rng.uniform(-1.5, 1.5, 10)
        ser = np.max(np.abs(np.exp(-F._series(wl)) / np.exp(-F._Lam_general(wl)) - 1))
        print("  X = %3d: max |Re Lambda| on R: %.1e;  inversion defect: %.1e;  series against core: %.1e" % (X, uni, inv, ser))
