"""Round 12b, item 1 (second part): the rest of v86's M4 (round 10 stopped by restarts): x = -1.1 - 0.4i at the four a not done, and
x = 0.25 - 0.35i at all five a. My round 10 code (stress10/v86.py part_c: Ghat^(j)(z; Q) - L[Ghat^(k)], B0'(1/2) by an 8-point
central difference at 45 digits) with the fast j(d; B) of m6.py. One line per point, appended to logs/m4rest.txt as it finishes.
usage: m4rest.py [start]"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import m6                      # noqa: E402,F401  (patches v86.jB)
import v86                     # noqa: E402
import mpmath as mp            # noqa: E402

I, PI = mp.mpc(0, 1), mp.pi


def main(start=0):
    mp.mp.dps = 45
    h = mp.mpf("1e-6")
    w8 = [(1, mp.mpf(4) / 5), (2, -mp.mpf(1) / 5), (3, mp.mpf(4) / 105), (4, -mp.mpf(1) / 280)]
    x1, x2 = mp.mpc(-1.1, -0.4), mp.mpc(0.25, -0.35)
    pts = [(x1, a) for a in (mp.mpc(0.6, -0.05), mp.mpc(0.45, 0.2), mp.mpf(1) / 2, mp.mpf(1) / 2 + x1)]
    pts += [(x2, a) for a in (mp.mpc(0.37, 0.1), mp.mpc(0.6, -0.05), mp.mpc(0.45, 0.2), mp.mpf(1) / 2, mp.mpf(1) / 2 + x2)]
    for x, a in pts[start:]:
        t0 = time.time()
        P = mp.exp(PI * I / x)
        SQ = v86.Mem(-2 * PI * I * x)
        SP = v86.Mem(2 * PI * I / x)
        b = mp.sqrt(x)
        nub = -(1 / (2 * PI * b)) * v86._poch(P * P, P * P) / (mp.exp(PI * I * x / 4) * SQ.QQ)
        z = mp.exp(2 * PI * I * a)
        Tv = mp.exp(PI * I * (2 * a - 1) / x)
        dB = mp.mpc(0)
        for k, wk in w8:
            dB += wk * (v86.B0(x, a, mp.mpf(1) / 2 + k * h)[0] - v86.B0(x, a, mp.mpf(1) / 2 - k * h)[0])
        dB /= h
        B0h, I1, I0 = v86.B0(x, a, mp.mpf(1) / 2)
        pref = nub * mp.exp(-PI * I * a + PI * I / (4 * x) - PI * I * a / x)
        L = {}
        for k in (1, 2, 3):
            g1, g2 = SP.G_set(-Tv / P ** 2, k), SP.G_set(-Tv / P ** 4, k)
            L[k] = pref * (dB + (2 * PI * I / x) * (-Tv / P * I1 * g1 + Tv ** 2 / P ** 4 * I0 * g2))
        Gq = {j: SQ.G_set(z, j) for j in (1, 2, 3)}
        cells = ["%d->%d %s" % (j, k, mp.nstr(abs(Gq[j] - L[k]), 2)) for j, k in ((1, 1), (2, 3), (3, 2), (2, 2), (1, 2), (3, 3))]
        line = "   x = %-11s a = %-14s |B0(1/2)| %s; %s; |G1 - G2| %s [%.0f s]" % (mp.nstr(x, 3), mp.nstr(a, 4), mp.nstr(abs(B0h), 2),
                "  ".join(cells), mp.nstr(abs(Gq[1] - Gq[2]), 2), time.time() - t0)
        with open(os.path.join(HERE, "logs", "m4rest.txt"), "a") as fh:
            fh.write(line + "\n")
        print(line)
        sys.stdout.flush()


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
