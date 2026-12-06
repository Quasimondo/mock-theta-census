"""Round 16d, block 2: Lemma P5 (ii) of v52 near the cut of -1/x: M(x) = 2 kappa c0(x) S [E(-1/x) - Y(-1/x)].
Own code from earlier rounds: M by the kernel integrals J(1/b), J(b + 1/b) with weight 1 (kappa = x/2), each by my Theorem 38
(round 6b, thm3738.thm38 with c0 = 0: J(1/b) = thm38(x, 1, 0), J(b + 1/b) = thm38(x, x + 1, 0)) instead of quadrature;
M = (2i q^{11/60} P J(1/b), 2i q^{29/60} P J(b + 1/b)) as in round 12b. E: round 6's core6.E_vert; Y on the straight segment in n pieces with the substitution 1 - lambda = s^2
(Y_sub; it is the badly conditioned part). Control: the first sheet (principal root, core6.Pi_any).
First at -0.3 - 0.05i, where round 12b had the kernel quadrature (agreement 9e-14 there).
Usage: p5d.py <re> <im> <dps> <pieces...>"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress6b", "stress6", "stress4"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
import mpmath as mp
import core6 as C6
import thm3738 as T
c4 = C6.c4
I = mp.mpc(0, 1)


def Y_sub(tp, n):
    """Y = int_0^{-tp} g^AB(z)(z + tp)^{-1/2} dz on the straight segment, with 1 - lambda = s^2 (removes the endpoint
    singularity; round 6's Y_seg_n divides by zero there at 30 digits): 2 (-tp) tp^{-1/2} int_0^1 g^AB(-(1 - s^2) tp) ds"""
    def f(s):
        z = -(1 - s * s) * tp
        if abs(z) < mp.mpf(10) ** -25:      # z = 0 exactly (s = 1 in floating point): the integrand vanishes there
            return mp.matrix([0, 0])
        return C6.gAB(z) * (-tp) * 2 / mp.sqrt(tp)
    pts = [mp.mpf(k) / n for k in range(n + 1)]
    return mp.matrix([mp.quad(lambda s: f(s)[0], pts), mp.quad(lambda s: f(s)[1], pts)])


def M_T(x):
    b = c4.sqrtp(x)
    P = c4.c3.Pfac(x)
    J1 = T.thm38(x, mp.mpf(1), mp.mpf(0))
    J2 = T.thm38(x, x + 1, mp.mpf(0))
    return mp.matrix([2 * I * c4.qpow(x, mp.mpf(11) / 60) * P * J1, 2 * I * c4.qpow(x, mp.mpf(29) / 60) * P * J2])


def main():
    re_, im_, dps = mp.mpf(sys.argv[1]), mp.mpf(sys.argv[2]), int(sys.argv[3])
    pieces = [int(a) for a in sys.argv[4:]] or [64, 256]
    mp.mp.dps = dps
    x = mp.mpc(re_, im_)
    t0 = time.time()
    M = M_T(x); tM = time.time() - t0
    with mp.workdps(dps + 10):
        M2 = M_T(x)
    pref = 2 * C6.kappa() * C6.c0x(x) * C6.Smat()
    tp = -1 / x
    out = []
    for n in pieces:
        t1 = time.time()
        EY = pref * (C6.E_vert(tp) - Y_sub(tp, n))
        out.append("%d pieces: %s [%.0f s]" % (n, mp.nstr(C6.mnorm(EY - M) / C6.mnorm(M), 3), time.time() - t1))
    first = pref * C6.Pi_any("AB", tp)
    print("x = %s, %d digits: |M| = %s; M by Theorem 38 at %d and %d digits agree to %s [%.0f s];  E - Y vs M: %s;  first sheet vs M: %s" % (
        mp.nstr(x, 4), dps, mp.nstr(C6.mnorm(M), 5), dps, dps + 10, mp.nstr(C6.mnorm(M - M2) / C6.mnorm(M2), 3), tM,
        "; ".join(out), mp.nstr(C6.mnorm(first - M) / C6.mnorm(M), 3)), flush=True)


if __name__ == "__main__":
    main()
