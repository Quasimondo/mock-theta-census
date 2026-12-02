"""Priority 2 (v85): Observation M1 at the nine roots of v85 and four more. P(Q) from its definition (the cone sum with Zwegers'
weights), Q = zeta e^{-eps}, summed in numpy (complex128, all |terms| <= 1); the radial limit by least squares in eps
(polynomial of degree D over eps = 1/(k^2 m), m = 24 .. 400); target -G(-1; 1/zeta), the finite sum."""
import sys
import cmath
import math
import numpy as np


def P_at(h, k, eps, cut=46.0):
    """sum over |10n+3| <= |6nu+1| (weight 1/2 on equality) of (-1)^{n+nu} Q^E, E = (3nu^2+nu)/2 - (5n^2+3n)/2"""
    Emax = cut / eps
    numax = int(math.sqrt(Emax / 0.5)) + 3
    tot = 0j
    nus = np.arange(-numax, numax + 1)
    for nu in nus:
        Y = abs(6 * nu + 1)
        # n with |10 n + 3| <= Y
        nlo = math.ceil((-Y - 3) / 10)
        nhi = math.floor((Y - 3) / 10)
        if nhi < nlo:
            continue
        n = np.arange(nlo, nhi + 1)
        E = (3 * nu * nu + nu) // 2 - (5 * n * n + 3 * n) // 2
        w = np.where(np.abs(10 * n + 3) == Y, 0.5, 1.0)
        sgn = np.where((n + nu) % 2 == 0, 1.0, -1.0)
        m = E <= Emax
        if not m.any():
            continue
        E, w, sgn = E[m], w[m], sgn[m]
        ph = np.exp(2j * np.pi * ((h * E) % k) / k)
        tot += np.sum(w * sgn * ph * np.exp(-eps * E))
    return tot


def target(h, k):
    z = cmath.exp(-2j * math.pi * h / k)   # 1/zeta
    s, pz, n = 0j, 1 + 0j, 0
    while True:
        s += (-1) ** n * z ** (n * (n + 1) // 2) * pz
        n += 1
        pz *= 1 - z ** n
        if abs(pz) < 1e-12 or n > 4 * k + 4:
            return -s


def main():
    roots = [(0, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (1, 6), (1, 7), (3, 8), (2, 7), (3, 7), (1, 8), (5, 12)]
    print("Observation M1 (v85): lim_{eps->0} P(zeta e^{-eps}) = -G(-1; 1/zeta). P from the cone sum, eps = 1/(k^2 m), m = 24 .. 400;")
    print("limit = constant term of least-squares polynomials of degree D = 6, 8, 10 in eps (the spread is the error estimate)")
    for h, k in roots:
        ms = list(range(24, 401, 8))
        eps = np.array([1.0 / (k * k * m) for m in ms])
        vals = np.array([P_at(h, k, e) for e in eps])
        lims = []
        for D in (6, 8, 10):
            V = np.vander(eps / eps.max(), D + 1, increasing=True)
            c, *_ = np.linalg.lstsq(V, vals, rcond=None)
            lims.append(c[0])
        t = target(h, k)
        print("   h/k = %d/%d: limit %s (spread %.0e); target %s; |limit - target| = %.1e" %
              (h, k, "%.10f%+.10fi" % (lims[1].real, lims[1].imag), max(abs(x - lims[1]) for x in lims), "%.10f%+.10fi" % (t.real, t.imag),
               abs(lims[1] - t)))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
