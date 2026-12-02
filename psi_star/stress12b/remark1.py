"""Round 12b, item 5a: v86 §3 Remark 1 (single directions): with one direction on each side the law of M4 fails; v86's candidate
pairing alpha -> alpha/x + 1/4 - 1/(4x) for d = e^{2 pi i alpha} fails for general alpha. Tested with my round 10 code (the law L[g] of
M4 with B0'(1/2) by the 8-point difference, as in m4rest.py) at x = 0.3 - 0.6i, a = 0.37 + 0.1i: |Ghat_d(z; Q) - L[Ghat_{d'}]| for
single directions and for the means over {d, 1/d}, d' from four candidate pairings; reference: the set C_1 = {i, -i} -> C_1 (M4, holds)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import m6                      # noqa: E402,F401
import v86                     # noqa: E402
import mpmath as mp            # noqa: E402

I, PI = mp.mpc(0, 1), mp.pi


def main():
    mp.mp.dps = 45
    x, a = mp.mpc(0.3, -0.6), mp.mpc(0.37, 0.1)
    h = mp.mpf("1e-6")
    w8 = [(1, mp.mpf(4) / 5), (2, -mp.mpf(1) / 5), (3, mp.mpf(4) / 105), (4, -mp.mpf(1) / 280)]
    P = mp.exp(PI * I / x)
    SQ, SP = v86.Mem(-2 * PI * I * x), v86.Mem(2 * PI * I / x)
    b = mp.sqrt(x)
    nub = -(1 / (2 * PI * b)) * v86._poch(P * P, P * P) / (mp.exp(PI * I * x / 4) * SQ.QQ)
    z = mp.exp(2 * PI * I * a)
    Tv = mp.exp(PI * I * (2 * a - 1) / x)
    dB = sum(wk * (v86.B0(x, a, mp.mpf(1) / 2 + k * h)[0] - v86.B0(x, a, mp.mpf(1) / 2 - k * h)[0]) for k, wk in w8) / h
    _, I1, I0 = v86.B0(x, a, mp.mpf(1) / 2)
    pref = nub * mp.exp(-PI * I * a + PI * I / (4 * x) - PI * I * a / x)

    def L(gfun):
        return pref * (dB + (2 * PI * I / x) * (-Tv / P * I1 * gfun(-Tv / P ** 2) + Tv ** 2 / P ** 4 * I0 * gfun(-Tv / P ** 4)))
    ref = abs(SQ.G_set(z, 1) - L(lambda w: SP.G_set(w, 1)))
    print("v86 §3 Remark 1 at x = %s, a = %s (45 digits). Reference M4 (set C1 -> C1): %s" % (mp.nstr(x, 3), mp.nstr(a, 3), mp.nstr(ref, 3)))
    for alpha in (mp.mpc(0.13, 0.05), mp.mpc(-0.31, 0.12)):
        d = mp.exp(2 * PI * I * alpha)
        cands = {"alpha/x": alpha / x, "alpha/x + 1/4 - 1/(4x) (v86)": alpha / x + mp.mpf(1) / 4 - 1 / (4 * x),
                 "-alpha/x": -alpha / x, "-(alpha/x + 1/4 - 1/(4x))": -(alpha / x + mp.mpf(1) / 4 - 1 / (4 * x))}
        Gs = SQ.G_d(z, d)
        Gm = (SQ.G_d(z, d) + SQ.G_d(z, 1 / d)) / 2
        out = []
        for lab, al2 in cands.items():
            d2 = mp.exp(2 * PI * I * al2)
            single = abs(Gs - L(lambda w: SP.G_d(w, d2))) / abs(Gs)
            mean = abs(Gm - L(lambda w: (SP.G_d(w, d2) + SP.G_d(w, 1 / d2)) / 2)) / abs(Gm)
            out.append("%s: single %s, mean {d,1/d} %s" % (lab, mp.nstr(single, 3), mp.nstr(mean, 3)))
        print("   alpha = %s: %s" % (mp.nstr(alpha, 3), "; ".join(out)))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
