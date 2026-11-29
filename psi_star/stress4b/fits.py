"""The expansions needed by the other blocks, fitted here by interpolation at Chebyshev nodes (round 4, F3), and cached as
text in fits_cache.txt (one line per coefficient: name j real imag).

 beta:   G(i; e^{-eps}) = sqrt(2/sqrt3) e^{i Cl2/(2 eps)} sum beta_j eps^j       (the expansion at q = -1 through O(-q) = Re[(1+i) G(i; q)])
 check:  the same from O(-e^{-w}) itself on the ray arg w = 1.2 (where the e^{+A1/w} part dominates)
"""
import os
import sys
import time
from core4b import *

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "fits_cache.txt")


def save(name, cs):
    with open(CACHE, "a") as f:
        for j, c in enumerate(cs):
            f.write("%s %d %s %s\n" % (name, j, mp.nstr(mp.re(c), 300), mp.nstr(mp.im(c), 300)))


def load(name):
    out = {}
    if not os.path.exists(CACHE):
        return None
    with mp.workdps(320):
        for line in open(CACHE):
            n, j, a, b = line.split()
            if n == name:
                out[int(j)] = mp.mpc(mp.mpf(a), mp.mpf(b))
    return [out[j] for j in sorted(out)] if out else None


def beta(D=150):
    """beta_j, two fits (for the error); returns (coefficients, digits of agreement per j)"""
    lead = lambda e: mp.sqrt(2 / mp.sqrt(3)) * mp.exp(I * mp.clsin(2, PI / 3) / (2 * e))
    f = lambda e: G(I, mp.exp(-e), mp.mp.dps + 5) / lead(e)
    c1 = fit_series(f, mp.mpf(1) / 2000, mp.mpf(1) / 500, D, 820)
    c2 = fit_series(f, mp.mpf(1) / 1800, mp.mpf(1) / 560, D - 10, 820)
    with mp.workdps(320):
        agree = [-float(mp.log10(abs(c1[j] - c2[j]) / abs(c1[j]))) for j in range(D - 10)]
    return c1, agree


if __name__ == "__main__":
    T0 = time.time()
    if os.path.exists(CACHE):
        os.remove(CACHE)
    print("beta_j: G(i; e^{-eps}) / leading term at 151 Chebyshev nodes in [1/2000, 1/500], 820 digits; second fit [1/1800, 1/560], degree 140")
    c1, ag = beta()
    save("beta", c1[:120])
    with mp.workdps(60):
        for j in (0, 1, 2, 4, 8, 16, 30, 45, 60, 80, 100):
            print("   beta_%-3d = %-45s agreement of the two fits: %.0f digits" % (j, mp.nstr(c1[j], 30), ag[j]))
    print("   [%.0f s]" % (time.time() - T0))
    # a cross-check that uses O(-q) directly, on a ray off the radius: O(-e^{-w}) = (1+i)/2 G(i; e^{-w}) + (1-i)/2 G(-i; e^{-w});
    # on arg w = 1.2 the first part dominates by e^{-2 Cl2 sin(1.2)/(2t)}
    t = time.time()
    lam = lambda: mp.sqrt(2 / mp.sqrt(3))
    A1 = lambda: I * mp.clsin(2, PI / 3) / 2
    cr = rayfit(lambda q: G(1, q, mp.mp.dps + 5), -1, A1, 1.2, 800, 300, 60, 700)
    with mp.workdps(60):
        lam_ = mp.sqrt(2 / mp.sqrt(3))
        print("cross-check from O(-e^{-w}) on arg w = 1.2: |coefficient_j / ((1+i)/2 lambda beta_j) - 1| for j = 0, 1, 2, 5, 10:",
              ", ".join("%.1e" % float(abs(cr[j] / ((1 + I) / 2 * lam_ * c1[j]) - 1)) for j in (0, 1, 2, 5, 10)), "[%.0f s]" % (time.time() - t))
    print("run time %.0f s" % (time.time() - T0))
