"""Priority 5 (v48 §5): Stokes constants from own coefficients.

 For a series e^{E/w} sum c_j w^j with Borel singularity S: c_j S^j/(c_0 Gamma(j)) -> K, Richardson extrapolation in 1/j,
 using only coefficients on which two independent fits (different rays and windows) agree to 1e-20.
   q = 1:  S = -2 pi^2/5, K = 1/pi (v48);
   q = -1: S = +-i Cl2 (E = +-i Cl2/2), |K| = 1/(2 pi);
   q = i:  E = -i Cl2/8: S = -i Cl2/4, |K| = 0.0823846607888; E = +i Cl2/8: S = +i Cl2/4, |K| = 0.307463739828
           (v48: |c_0'/(2 pi c_0)| with c_0' the constant of the other exponential).
"""
import time
from core5 import *
import dual
import count

T0 = time.time()


def rich(seq, j0, order):
    js = list(range(j0, j0 + order + 1))
    A = mp.matrix([[mp.mpf(1) / mp.mpf(j) ** k for k in range(order + 1)] for j in js])
    return mp.lu_solve(A, mp.matrix([seq[j] for j in js]))[0]


def fits(key):
    N, p, sg = key
    if N == 1:
        c1 = count.fit_N1()
        F = lambda w: O_direct(mp.exp(-w), mp.mp.dps)[0]
        c2 = rayfit(F, lambda: PI ** 2 / 20, 0.0, 900, 280, 100, 300)
        return c1, c2
    return dual.primary_fit(N, p, sg)


def main():
    for key, S, ref, tag in [((1, 0, 1), lambda: -2 * PI ** 2 / 5, lambda: 1 / PI, "q = 1, K -> 1/pi"),
                             ((2, 1, 1), lambda: I * mp.clsin(2, PI / 3), lambda: 1 / (2 * PI), "q = -1, E = +i Cl2/2, |K| -> 1/(2 pi)"),
                             ((4, 1, -1), lambda: -I * mp.clsin(2, PI / 3) / 4, lambda: mp.mpf("0.0823846607888"),
                              "q = i, E = -i Cl2/8, |K| -> 0.0823846607888"),
                             ((4, 1, 1), lambda: I * mp.clsin(2, PI / 3) / 4, lambda: mp.mpf("0.307463739828"),
                              "q = i, E = +i Cl2/8, |K| -> 0.307463739828")]:
        t = time.time()
        c1, c2 = fits(key)
        with mp.workdps(250):
            J = 0
            while J < min(len(c1), len(c2)) and abs(c1[J] - c2[J]) < mp.mpf(10) ** -20 * abs(c1[J]):
                J += 1
            s = S()
            seq = {j: c1[j] * s ** j / (c1[0] * mp.gamma(j)) for j in range(2, J)}
            lim = rich(seq, J - 10, 8)
            lim2 = rich(seq, J - 14, 8)
            val = lim if key[0] == 1 else abs(lim)
            print("%-48s %d agreed coefficients: K = %s (start %d: %s); |K - claim|/claim = %.1e  [%.0f s]" %
                  (tag, J, mp.nstr(lim, 14), J - 14, mp.nstr(lim2, 12), float(abs(val - ref()) / ref()), time.time() - t))
    s3 = mp.sqrt(3)
    cp, cm = (3 * (2 + s3)) ** (-mp.mpf(1) / 4), (3 * (2 - s3)) ** (-mp.mpf(1) / 4)
    print("closed forms of v48's two constants at q = i: |c0(+)|/(2 pi |c0(-)|) = %s, |c0(-)|/(2 pi |c0(+)|) = %s" %
          (mp.nstr(cp / (2 * PI * cm), 13), mp.nstr(cm / (2 * PI * cp), 13)))
    print("run time %.0f s" % (time.time() - T0))


if __name__ == "__main__":
    main()
