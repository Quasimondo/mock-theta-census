"""Priority 1 (continued): the source of the remainder R(n) = -2 p(n) - C(n).

 (a) which roots of unity carry exponentials in -2P = theta4 O - v1(-q): rays w = t e^{+-1.2 i}, t = 1/400, 1/800, 1/1600,
     fit log|-2P(zeta e^{-w})| = B/t + a log t + c; orders 3, 4, 5, 6, 8, 10, 12;
 (b) the expansions at the roots of order 6 and 10 by interpolation on rays (as fits.py), prefactor w^{-1/2}:
       -2P(zeta e^{-w}) = sum_{+-} e^{Phi_+-/w} w^{-1/2} sum_k a_k^{+-} w^k,
     Phi = +-i Cl2/18 at e(1/6), +-i Cl2/50 at e(1/10), e(3/10);
 (c) Z6(n), Z10(n) from these by the transform of conj.py, against R(n) to n = 20000.
"""
import sys
import time
import pickle
from core4b import *
import fits

T0 = time.time()
Cl = mp.clsin(2, PI / 3)


def mP(q, d):
    return theta4(q, d) * G(1, q, d) - v1(-q, d)


def part_a():
    print("(a) exponentials of -2P = theta4 O - v1(-q) at roots of unity: fitted B (in Re(Phi e^{-i theta})/t) and the power a of t")
    for j, k in [(1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (3, 8), (1, 10), (3, 10), (1, 12), (5, 12)]:
        row = []
        for th in (-1.2, 1.2):
            vals = []
            for N_ in (400, 800, 1600):
                t = mp.mpf(1) / N_
                with mp.workdps(int(float(PI ** 2 / (20 * t)) / 2.3) + 60):
                    v = mP(mp.exp(2 * PI * I * j / k) * mp.exp(-t * mp.exp(I * th)), mp.mp.dps)
                    vals.append((t, mp.log(abs(v))))
            sol = mp.lu_solve(mp.matrix([[1 / t, mp.log(t), 1] for t, _ in vals]), mp.matrix([l for _, l in vals]))
            m = (k // 2) ** 2 * 2
            row.append("theta %+.1f: B = %-11s a = %-7s" % (th, mp.nstr(sol[0], 6), mp.nstr(sol[1], 3)))
        ref = "  (Cl2 sin(1.2)/(2 (k/2)^2) = %s)" % mp.nstr(Cl * mp.sin(1.2) / (2 * (k / 2) ** 2), 6) if k % 4 == 2 else ""
        print("   e(%d/%d): %s%s" % (j, k, "; ".join(row), ref))


def fit_root(jk, Phi_c, th, t1, t2, D, dps):
    j, k = jk
    return rayfit(lambda q: mP(q, mp.mp.dps + 5), lambda: mp.exp(2 * PI * I * j / k), lambda: Phi_c[0] * I * mp.clsin(2, PI / 3) / Phi_c[1], th, t1, t2, D, dps,
                  pref=lambda w: w ** (-mp.mpf(1) / 2))


def part_b():
    print("\n(b) the expansions at the roots of order 6 and 10 (rays arg w = +-1.2; order 6: t in [1/8000, 1/2400], degree 40; order 10: [1/12000, 1/4000],"
          " degree 36; 320 digits; a second fit on arg w = +-1.0 on a shifted interval gives the error)")
    res = {}
    # no cancellation in these sums (measured: the largest term exceeds the sum by at most 10^15 at t = 1/8000), so 320 digits
    # (Phi = sg i Cl2 / den: the denominator stays an integer, so Phi is exact at the working precision; a 15-digit 1/18
    #  costs 14 digits in the fit)
    specs = [((1, 6), 18, (8000, 2400), (7000, 2600), 40, 320),
             ((1, 10), 50, (12000, 4000), (11000, 4400), 36, 320),
             ((3, 10), 50, (12000, 4000), (11000, 4400), 36, 320)]
    for jk, c_, iv, iv2, D, dps in specs:
        for sg in (1, -1):
            t = time.time()
            a1 = fit_root(jk, (sg, c_), 1.2 * sg, iv[0], iv[1], D, dps)
            a2 = fit_root(jk, (sg, c_), 1.0 * sg, iv2[0], iv2[1], D - 4, dps)
            res[(jk, sg)] = a1
            with mp.workdps(30):
                print("   e(%d/%d), Phi = %si Cl2/%d: a_0 = %s, a_1 = %s, a_2 = %s; the two rays agree to %.0e, %.0e, %.0e  [%.0f s]" %
                      (jk[0], jk[1], "+" if sg > 0 else "-", c_, mp.nstr(a1[0], 15), mp.nstr(a1[1], 15), mp.nstr(a1[2], 12),
                       float(abs(a1[0] - a2[0])), float(abs(a1[1] - a2[1])), float(abs(a1[2] - a2[2])), time.time() - t))
    return res


def part_c(res):
    print("\n(c) R(n) = -2p(n) - C(n) against the contributions Z6 (roots of order 6) and Z10 (order 10)")
    import conj
    mp.mp.dps = 120
    def Zr(jk, n, Kt=24):
        """optimal truncation of each series"""
        j, k = jk
        zeta = mp.exp(2 * PI * I * j / k)
        s = 0
        for sg in (1, -1):
            Phi = sg * I * Cl / ((k // 2) ** 2 * 2)
            a = [mp.mpc(x) for x in res[(jk, sg)]]
            z = 2 * mp.sqrt(Phi * n)
            terms = [a[kk] * (Phi / n) ** (mp.mpf(2 * kk + 1) / 4) * mp.besseli(-(kk + mp.mpf(1) / 2), z) for kk in range(Kt)]
            nz = [kk for kk in range(Kt) if abs(terms[kk]) > 0]
            kmin = min(nz[1:], key=lambda kk: abs(terms[kk]))
            s += sum(terms[:kmin])
        return 2 * mp.re(zeta ** (-n) * s)
    print("   n      R(n)             log|R|/sqrt(n)   R/Z6 - 1        R/(Z6+Z10) - 1    log|R - Z6 - Z10|/sqrt(n)")
    for n in [400, 800, 1600, 1601, 3000, 3200, 5000, 6000, 6001, 8000, 10000, 12000, 15000, 15001, 18000, 20000]:
        R = -2 * conj.Ps[n] - conj.Cn(n)
        z6, z10 = Zr((1, 6), n), Zr((1, 10), n) + Zr((3, 10), n)
        print("   %-6d %-16s %-16s %-15s %-17s %s" % (n, mp.nstr(R, 6), mp.nstr(mp.log(abs(R)) / mp.sqrt(n), 4), mp.nstr(R / z6 - 1, 3),
                                                   mp.nstr(R / (z6 + z10) - 1, 3), mp.nstr(mp.log(abs(R - z6 - z10)) / mp.sqrt(n), 4)))
    print("   growth rates Re 2 sqrt(Phi): order 6: %s, order 10: %s, order 14: %s" %
          tuple(mp.nstr(mp.re(2 * mp.sqrt(I * Cl / (2 * m * m))), 5) for m in (3, 5, 7)))


if __name__ == "__main__":
    part_a()
    res = part_b()
    part_c(res)
    print("\nrun time %.0f s" % (time.time() - T0))
