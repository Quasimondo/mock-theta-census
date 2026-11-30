"""Priority 4 (v48 §3, §4): closed forms and zeros, from own fits (interpolation at Chebyshev nodes of direct sums on rays).

 (a) N = 3: c_1/c_0 ... c_4/c_0 against v48; N = 4: c_1/c_0 ... c_3/c_0 (both exponentials); N = 6: both exponentials, the zero
     c_0^+ = 0 at e(1/6) and c_1^+ = e^{pi i/4} 3^{1/12}, c_2^+/c_1^+ = -439 sqrt3 i/72, c_3^+/c_1^+ = -642881/3456;
     c_0^- = e^{pi i/4} 3^{-1/12}, c_1^-/c_0^- = -5 sqrt3 i/72, c_2^-/c_0^- = 101/128, c_3^-/c_0^- = 19480177 sqrt3 i/3732480;
 (b) the leading constants for every class with N even <= 22 and N = 30 (both exponentials) and N odd <= 21: zeros?
 (c) N odd: v(zeta) = (sqrt5/2)|c_0|^2 over the classes p < N/2; are the elementary symmetric functions integers?
"""
import sys
import time
import itertools
from core5 import *

T0 = time.time()


def fit_class(N, p, sg, D=30, dps=100, lo=1000, hi=300):
    """returns coefficients of O(zeta e^{-w}) e^{-E/w} in w; even N on arg w = 1.2 sg, odd N on the real ray"""
    s = N * N / 4 if N % 2 == 0 else N / 2
    F = lambda w: O_direct(e(mp.mpf(p) / N) * mp.exp(-w), mp.mp.dps)[0]
    if N % 2:
        Phi = lambda: PI ** 2 / (20 * N * N)
        th = 0.0
    else:
        Phi = lambda: sg * 2 * I * mp.clsin(2, PI / 3) / (N * N)
        th = 1.2 * sg
    return rayfit(F, Phi, th, int(lo * s), int(hi * s), D, dps)


def part_a():
    print("(a) closed forms at N = 3, 4, 6 (degree 60, 200 digits; a second fit with degree 54 on a shorter window for the error)")
    mp.mp.dps = 60          # the claimed values at 60 digits (at 15 they limit the comparison to 1e-16)
    s3, s5, s15 = mp.sqrt(3), mp.sqrt(5), mp.sqrt(15)
    claims = {
        (3, 1, 1): [None, -11 * s5 / 40 - I * s3 / 20, mp.mpf(4089) / 3200 + 17 * I * s15 / 160,
                    -1137419 * s5 / 384000 - I * 195559 * s3 / 192000, mp.mpf(939698507) / 20480000 + I * 5229373 * s15 / 1536000],
        (4, 1, 1): [None, -(mp.mpf(1) / 3 + 77 * s3 / 216) * I, -mp.mpf(89449) / 31104 - 647 * s3 / 648,
                    (mp.mpf(1281421) / 93312 + 1342779241 * s3 / 100776960) * I],
        (4, 1, -1): [None, -(mp.mpf(1) / 3 - 77 * s3 / 216) * I, -mp.mpf(89449) / 31104 + 647 * s3 / 648,
                     (mp.mpf(1281421) / 93312 - 1342779241 * s3 / 100776960) * I],
        (6, 1, -1): [None, -5 * s3 * I / 72, mp.mpf(101) / 128, 19480177 * s3 * I / 3732480],
    }
    c0claims = {(3, 1, 1): ("c0^2", (mp.mpf(3) / 2 - s5 / 10 + I * (s3 / 2 + s15 / 10))),
                (4, 1, 1): ("c0", I * (3 * (2 + s3)) ** (-mp.mpf(1) / 4)),
                (4, 1, -1): ("c0", (3 * (2 - s3)) ** (-mp.mpf(1) / 4)),
                (6, 1, -1): ("c0", mp.exp(PI * I / 4) * mp.mpf(3) ** (-mp.mpf(1) / 12))}
    for key in [(3, 1, 1), (4, 1, 1), (4, 1, -1), (6, 1, -1), (6, 1, 1)]:
        t = time.time()
        N, p, sg = key
        c = fit_class(N, p, sg, D=60, dps=200)
        c2 = fit_class(N, p, sg, D=54, dps=200, lo=900, hi=330)
        with mp.workdps(220):
            if key == (6, 1, 1):
                print("   e(1/6), +i Cl2/18: |c_0| = %.1e (two fits: %.1e); c_1 / (e^{pi i/4} 3^{1/12}) - 1 = %.1e; "
                      "c_2/c_1 + 439 sqrt3 i/72 = %.1e; c_3/c_1 + 642881/3456 = %.1e  [%.0f s]" %
                      (float(abs(c[0])), float(abs(c2[0])), float(abs(c[1] / (mp.exp(PI * I / 4) * mp.mpf(3) ** (mp.mpf(1) / 12)) - 1)),
                       float(abs(c[2] / c[1] + 439 * mp.sqrt(3) * I / 72)), float(abs(c[3] / c[1] + mp.mpf(642881) / 3456)), time.time() - t))
                continue
            nm, val = c0claims[key]
            v0 = c[0] ** 2 if nm == "c0^2" else c[0]
            cells = ["%s: %s" % (nm, mp.nstr(abs(v0 - val) / abs(val), 2))]
            for j in range(1, len(claims[key])):
                cells.append("c_%d/c_0: %s (fits agree %s)" % (j, mp.nstr(abs(c[j] / c[0] - claims[key][j]) / abs(claims[key][j]), 2),
                                                             mp.nstr(abs(c[j] / c[0] - c2[j] / c2[0]) / abs(c[j] / c[0]), 2)))
            print("   e(%d/%d), %s: %s  [%.0f s]" % (p, N, "+" if sg > 0 else "-" if N % 2 == 0 else "", "; ".join(cells), time.time() - t))
        sys.stdout.flush()


def part_b():
    print("\n(b) leading constants |c_0| (and |c_1| where c_0 is small) for every class; degree 30, 100 digits")
    for N in [6, 8, 10, 12, 14, 16, 18, 20, 22, 30]:
        for p in classes(N):
            row = []
            for sg in (1, -1):
                t = time.time()
                c = fit_class(N, p, sg)
                flag = " ZERO" if abs(c[0]) < mp.mpf(10) ** -20 * abs(c[1]) else ""
                row.append("%s: |c0| = %.6e, |c1/c0| = %.4e%s" % ("+" if sg > 0 else "-", float(abs(c[0])),
                                                                 float(abs(c[1] / c[0])) if abs(c[0]) > 0 else 0, flag))
            print("   e(%d/%d): %s" % (p, N, ";  ".join(row)))
            sys.stdout.flush()


def part_c():
    print("\n(c) N odd: v = (sqrt5/2)|c_0|^2 over p < N/2, elementary symmetric functions e_1 ... e_k")
    for N in [3, 5, 7, 9, 11, 13, 15, 17, 19, 21]:
        t = time.time()
        vs = []
        for p in classes(N):
            c = fit_class(N, p, 1, D=30, dps=100, lo=400, hi=100)
            with mp.workdps(100):
                vs.append(mp.sqrt(5) / 2 * abs(c[0]) ** 2)
        with mp.workdps(100):
            es = []
            for k in range(1, len(vs) + 1):
                es.append(sum(mp.fprod(cmb) for cmb in itertools.combinations(vs, k)))
            cells = ["e_%d = %s (off %s)" % (k + 1, mp.nstr(mp.nint(x), 20), mp.nstr(abs(x - mp.nint(x)), 2)) for k, x in enumerate(es)]
        print("   N = %2d (%d classes): %s  [%.0f s]" % (N, len(vs), "; ".join(cells), time.time() - t))
        sys.stdout.flush()


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "abc"
    for w in which:
        {"a": part_a, "b": part_b, "c": part_c}[w]()
    print("\nrun time %.0f s" % (time.time() - T0))
