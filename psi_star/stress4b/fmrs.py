"""Priority 2: v1 against Folsom-Males-Rolen-Storzer (arXiv:2305.16654).

 (a) Theorem 1.2 (2), (3) at zeta = i and zeta = -i: v1(zeta e^{-z}) = e^{V/z} sqrt(2 pi i/z) g+(z) + e^{-V/z} sqrt(2 pi i/(-z)) g-(z),
     V = i Cl2/8 (= i D(e(1/6))/8), principal square roots. g+ from the ray arg z = +1.2 (where e^{V/z} dominates), g- from
     arg z = -1.2, by interpolation at Chebyshev nodes (second fit on +-1.0 for the error), with the phase;
     against the paper's gamma^+- = 1/(2 (3(2 -+ sqrt3))^{1/4}) and the coefficients of z, z^2; and gamma^+-_(1/4) = conj gamma^-+_(3/4);
 (b) Theorem 1.3: V1(n) against its main term, (V1 - main)/(e^{sqrt(2|V|n)}/sqrt n) times sqrt(n) (bounded if the error is
     O(n^{-1/2}) relative), to n = 20000;
 (c) V1(n) against the full contribution of q = +-i (Bessel transform of the fitted series), and the size of what is left
     against the paper's O(n^{-1/2} e^{sqrt(|V| n/2)}) (the roots of order 8).
"""
import time
import math
from core4b import *

T0 = time.time()


def part_a():
    print("(a) the expansions of v1 at q = +-i (rays arg z = +-1.2, t in [1/6000, 1/2000], degree 40, 320 digits; no cancellation in the sum)")
    out = {}
    for zeta, tag in ((I, "i"), (-I, "-i")):
        for sg in (1, -1):
            t = time.time()
            V = lambda: I * mp.clsin(2, PI / 3) / 8
            Phi = (lambda: V()) if sg > 0 else (lambda: -V())
            pref = (lambda z: mp.sqrt(2 * PI * I / z)) if sg > 0 else (lambda z: mp.sqrt(2 * PI * I / (-z)))
            F = lambda q: v1(q, mp.mp.dps + 5)
            c1 = rayfit(F, zeta, Phi, 1.2 * sg, 6000, 2000, 40, 320, pref=pref)
            c2 = rayfit(F, zeta, Phi, 1.0 * sg, 5500, 2200, 36, 320, pref=pref)
            out[(tag, sg)] = c1
            with mp.workdps(30):
                print("   zeta = %-2s g%s: g(0) = %s; g_1/g_0 = %s; g_2/g_0 = %s;  two rays agree to %.0e, %.0e, %.0e  [%.0f s]" %
                      (tag, "+" if sg > 0 else "-", mp.nstr(c1[0], 16), mp.nstr(c1[1] / c1[0], 16), mp.nstr(c1[2] / c1[0], 14),
                       float(abs(c1[0] - c2[0])), float(abs(c1[1] - c2[1])), float(abs(c1[2] - c2[2])), time.time() - t))
    with mp.workdps(40):
        s3 = mp.sqrt(3)
        gp, gm = 1 / (2 * (3 * (2 - s3)) ** (mp.mpf(1) / 4)), 1 / (2 * (3 * (2 + s3)) ** (mp.mpf(1) / 4))
        paper = {1: (gp, (mp.mpf(1) / 3 - 77 * s3 / 216) * I, -mp.mpf(89449) / 31104 + 647 * s3 / 648),
                 -1: (gm, (mp.mpf(1) / 3 + 77 * s3 / 216) * I, -mp.mpf(89449) / 31104 - 647 * s3 / 648)}
        print("   the paper, Theorem 1.2 (3), zeta = i (alpha = 1/4):")
        for sg in (1, -1):
            c = out[("i", sg)]
            g0, a1, a2 = paper[sg]
            print("      gamma%s: |g(0) - gamma| / gamma = %.1e (gamma = %s, g(0) = %s); coefficient of z: %.1e; of z^2: %.1e" %
                  ("+" if sg > 0 else "-", float(abs(c[0] - g0) / g0), mp.nstr(g0, 12), mp.nstr(c[0], 12),
                   float(abs(c[1] / c[0] - a1)), float(abs(c[2] / c[0] - a2))))
        print("   round 4 (F2) found O(i e^{-w}) = C+ e^{i Cl2/(8w)}(...) + C- e^{-i Cl2/(8w)}(...) with C+ = 0.54667951372142 i, C- = 1.0561037220133."
              " Through theta4 O = v1(-q) - 2P and theta4(i e^{-w}) = (1-i)/2 sqrt(pi/w)(1 + ...), these should be 2i gamma- and 2 gamma+:")
        print("      2 gamma- = %s, 2 gamma+ = %s; e+_1 = -0.9507773712 i, e-_1 = 0.2841107046 i (round 4) against the coefficients of z"
              " in gamma-, gamma+ with z -> -z: %s, %s" % (mp.nstr(2 * gm, 14), mp.nstr(2 * gp, 14), mp.nstr(-out[("i", -1)][1] / out[("i", -1)][0], 10),
                                                        mp.nstr(-out[("i", 1)][1] / out[("i", 1)][0], 10)))
        for sg in (1, -1):
            c, d = out[("i", sg)], out[("-i", -sg)]
            print("      gamma%s_(1/4)(z) = conj gamma%s_(3/4)(z): max over the first 6 coefficients %.1e" %
                  ("+" if sg > 0 else "-", "-" if sg > 0 else "+", float(max(abs(c[j] - mp.conj(d[j])) for j in range(6)))))
    return out


def part_bc(fit):
    import conj
    v1s = conj.v1s
    mp.mp.dps = 100
    V = I * mp.clsin(2, PI / 3) / 8
    aV = abs(V)
    s3 = mp.sqrt(3)
    gp, gm = 1 / (2 * (3 * (2 - s3)) ** (mp.mpf(1) / 4)), 1 / (2 * (3 * (2 + s3)) ** (mp.mpf(1) / 4))

    def main13(n):
        x = mp.sqrt(2 * aV * n)
        return (-1) ** (n // 2) * mp.exp(x) / mp.sqrt(n) * (gp + (-1) ** n * gm) * (mp.cos(x) - (-1) ** n * mp.sin(x))

    def Zi(n, Kt=30):
        """optimal truncation of each of the two series"""
        s = 0
        for sg, ph in ((1, mp.exp(I * PI / 4)), (-1, mp.exp(-I * PI / 4))):
            c = [mp.mpc(z) for z in fit[("i", sg)]]
            A = sg * V
            z = 2 * mp.sqrt(A * n)
            terms = [mp.sqrt(2 * PI) * ph * c[k] * (A / n) ** (mp.mpf(2 * k + 1) / 4) * mp.besseli(-(k + mp.mpf(1) / 2), z) for k in range(Kt)]
            kmin = min(range(Kt), key=lambda k: abs(terms[k]))
            s += sum(terms[:kmin])
        return 2 * mp.re(I ** (-n) * s)

    print("\n(b), (c) V1(n): the main term of Theorem 1.3, and the full contribution Zi of q = +-i")
    print("   n      V1(n)            (V1 - main)/env   times sqrt(n)    V1/Zi - 1        (V1 - Zi) / (n^{-1/2} e^{sqrt(|V|n/2)})   log|V1 - Zi|/sqrt(n)")
    worst = 0
    for n in [100, 101, 102, 103, 400, 401, 1000, 1001, 1002, 1003, 3000, 3001, 6000, 6001, 6002, 6003, 10000, 10001, 15000, 20000]:
        env = mp.exp(mp.sqrt(2 * aV * n)) / mp.sqrt(n)
        e = (v1s[n] - main13(n)) / env
        zi = Zi(n)
        r = v1s[n] - zi
        print("   %-6d %-16s %-17s %-16s %-16s %-42s %s" %
              (n, mp.nstr(mp.mpf(v1s[n]), 6), mp.nstr(e, 4), mp.nstr(e * mp.sqrt(n), 4), mp.nstr(v1s[n] / zi - 1, 3),
               mp.nstr(r / (mp.exp(mp.sqrt(aV * n / 2)) / mp.sqrt(n)), 4), mp.nstr(mp.log(abs(r)) / mp.sqrt(n), 4)))
    print("   sqrt(2|V|) = %s, sqrt(|V|/2) = %s" % (mp.nstr(mp.sqrt(2 * aV), 6), mp.nstr(mp.sqrt(aV / 2), 6)))
    # sup of sqrt(n) |V1 - main|/env over all n in [500, 20000]
    sup, arg = 0, None
    for n in range(500, 20001, 7):
        env = mp.exp(mp.sqrt(2 * aV * n)) / mp.sqrt(n)
        val = abs((v1s[n] - main13(n)) / env) * mp.sqrt(n)
        if val > sup:
            sup, arg = val, n
    print("   max of sqrt(n) |V1 - main|/env over n = 500, 507, ..., 20000: %s at n = %d (bounded: the O(n^{-1/2}) of Theorem 1.3)" % (mp.nstr(sup, 4), arg))


if __name__ == "__main__":
    fit = part_a()
    part_bc(fit)
    print("\nrun time %.0f s" % (time.time() - T0))
