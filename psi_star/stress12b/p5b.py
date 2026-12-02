"""Round 12b, item 3: Lemma P5 (ii) of v52 near the cuts, own code (round 6's core6: g^{AB}, Pi_up, Pi_rho, E_vert, Y_seg_n,
c0x, S, kappa; round 6's M_kernel idea with J by round 12a's graded adaptive quadrature on v35's lines, which works where
round 4's trapezoid gives up).
 a: continuation of M(x) = 2 kappa c0(x) S Pi(-1/x) (Im x > 0) across the positive real axis along two straight paths that land at
    the same point x0 = 1 - 0.05i (vertical, and at 60 degrees), by polynomial extrapolation from nodes above the axis with a
    node-halving test; against the second sheet 2 kappa c0 S Pi^rho(-1/x0) and against M by kernel integrals; control: the
    first sheet (principal root) at x0; and a path across the negative axis landing at -0.5 - 0.05i (c0 has its cut there)
 b: near the cut of -1/x (Re x < 0, close to the axis): 2 kappa c0 S [E - Y](-1/x) against M by kernel integrals, x = -0.5 - 0.01i
    (round 6: could not test), -2 - 0.1i, -0.3 - 0.05i; Y on the straight segment with 64 and 256 pieces"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress6"))
sys.path.insert(0, HERE)     # y35.py here is a copy of my round 12a script (branch stress-test-v12a)
import core6 as C6           # noqa: E402
import mpmath as mp          # noqa: E402
import y35                   # noqa: E402

I, PI = mp.mpc(0, 1), mp.pi
c4 = C6.c4
T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def pref(x):
    return 2 * C6.kappa() * C6.c0x(x) * C6.Smat()


def M_up(x):
    return pref(x) * C6.Pi_up(-1 / x)


def M_rho(x):
    return pref(x) * C6.Pi_rho(-1 / x)


def M_EY(x, nsub):
    tp = -1 / x
    return pref(x) * (C6.E_vert(tp) - C6.Y_seg_n(tp, nsub))


def M_kernel(x):
    """M = (2i q^{11/60} P J(1/b), 2i q^{29/60} P J(b + 1/b)) (round 6, p5.M_kernel), J with weight 1 at kappa = x/2 (y = -q)"""
    b = c4.sqrtp(x)
    P = c4.c3.Pfac(x)
    J = lambda v: y35.J_adapt(v, mp.mpf(1), x / 2, x, 0)[0]     # noqa: E731
    return mp.matrix([2 * I * c4.qpow(x, mp.mpf(11) / 60) * P * J(1 / b), 2 * I * c4.qpow(x, mp.mpf(29) / 60) * P * J(b + 1 / b)])


def extrap(x0, dirn, s0, m, h):
    """Lagrange extrapolation of M_up from x0 + s dirn (s = s0 + k h, all above the axis) to s = 0"""
    ss = [s0 + k * h for k in range(m)]
    vals = [M_up(x0 + s * dirn) for s in ss]
    out = mp.matrix(2, 1)
    for i, si in enumerate(ss):
        w = mp.mpf(1)
        for j, sj in enumerate(ss):
            if j != i:
                w *= (0 - sj) / (si - sj)
        out += w * vals[i]
    return out


def rel(a, b):
    return mp.nstr(C6.mnorm(a - b) / C6.mnorm(b), 3)


def part_a():
    mp.mp.dps = 20
    print("(a) continuation of M across the real axis by extrapolation from above (nodes s0 + k h along the path, 8 nodes h = 0.04 and")
    print("    15 nodes h = 0.02, s0 chosen so that the first node is at Im x = 0.05); 20 digits")
    x0 = mp.mpc(1, -0.05)
    ref_rho, ref_k = M_rho(x0), M_kernel(x0)
    first = pref(x0) * C6.Pi_any("AB", -1 / x0)
    print("   x0 = %s: second sheet Pi^rho vs kernel integrals %s; first sheet (principal root) vs kernel %s %s" %
          (mp.nstr(x0, 3), rel(ref_rho, ref_k), rel(first, ref_k), el()))
    for th in (PI / 2, PI / 3):
        dirn = mp.exp(I * th)
        s0 = mp.mpf("0.1") / mp.sin(th)
        e1 = extrap(x0, dirn, s0, 8, mp.mpf("0.04"))
        e2 = extrap(x0, dirn, s0, 15, mp.mpf("0.02"))
        print("   path at %d degrees (crosses the axis at %s): extrapolation vs kernel %s (8 nodes), %s (15 nodes); halving %s; "
              "vs Pi^rho %s %s" % (int(th * 180 / PI + 0.5), mp.nstr(mp.re(x0 + dirn * mp.mpf("0.05") / mp.sin(th)), 3), rel(e1, ref_k),
                                   rel(e2, ref_k), rel(e1, e2), rel(e2, ref_rho), el()))
        sys.stdout.flush()
    x1 = mp.mpc(-0.5, -0.05)
    k1 = M_kernel(x1)
    e1 = extrap(x1, I, mp.mpf("0.1"), 8, mp.mpf("0.04"))
    e2 = extrap(x1, I, mp.mpf("0.1"), 15, mp.mpf("0.02"))
    print("   control: vertical path across the negative axis to %s: extrapolation vs kernel %s (8), %s (15); halving %s %s" %
          (mp.nstr(x1, 3), rel(e1, k1), rel(e2, k1), rel(e1, e2), el()))


def part_b():
    mp.mp.dps = 20
    print("\n(b) near the cut of -1/x: 2 kappa c0 S [E - Y](-1/x) (Y on the straight segment, 64 and 256 pieces) against M by kernel")
    print("    integrals (graded adaptive quadrature); and the first sheet 2 kappa c0 S Pi(-1/x) (principal root) as control; 20 digits")
    import signal

    class Out(Exception):
        pass

    def handler(sig, fr):
        raise Out()
    signal.signal(signal.SIGALRM, handler)
    for x in (mp.mpc(-0.3, -0.05), mp.mpc(-2, -0.1), mp.mpc(-0.5, -0.01)):
        signal.alarm(1200)
        try:
            K = M_kernel(x)
            signal.alarm(0)
        except Out:
            print("   x = %-12s kernel integrals: DROPPED after 1200 s (the dual nome |e^{-pi i x}| = %s is close to 1 on the nearly flat lines)" %
                  (mp.nstr(x, 3), mp.nstr(abs(mp.exp(-PI * I * x)), 3)))
            sys.stdout.flush()
            continue
        r = [rel(M_EY(x, n), K) for n in (64, 256)]
        first = pref(x) * C6.Pi_any("AB", -1 / x)
        print("   x = %-12s E - Y vs kernel: %s (64), %s (256); first sheet vs kernel %s; |M| %s %s" % (mp.nstr(x, 3), r[0], r[1], rel(first, K),
              mp.nstr(C6.mnorm(K), 3), el()))
        sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": part_b}[sys.argv[1]]()
