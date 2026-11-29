"""Block 26/27: v34 Theorem 26, v35 Proposition M (ii) and Theorem 27.

 (a) the S-law K J(S P) R S_y = Delta_y J(P) at random (a, kappa, x), at kappa near the sector (both sides),
     |x| small and large, Re x < 0, and the T-law J(T P) = C_T J(P);
 (b) S^2 -> (1/z, q/y) and (S T)^3 = S^2 tau exactly on (a0, kappa, x) (sympy); S^2 on the frames (two S-laws
     chained); the lattice-shift lemma J(Q+) = Lambda_lat J(Q) A_lat;
 (c) Theorem 27, conj W(Q') W(Q) A_lat(Q) = 1: generic points, y = -q (c0 = 0), near the poles y = q^k, Re x < 0,
     inside the sector; the exponent identity E(a, c0, x) - E(-A, -C, -X) = 2 c0 (sympy); delta_y and 1/k against
     their closed forms; the scalar identity.
"""
import time
import random
import sympy as sp
import mpmath as mp
import core4 as c

random.seed(26)
T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi


def slaw(P):
    W = c.Rmat(P) * c.Sy(P)
    lhs = c.Kmat(P) * c.frame(P.S()) * W
    rhs = c.Dy(P) * c.frame(P)
    return c.mnorm(lhs - rhs) / c.mnorm(rhs), W


def part_a():
    print("(a) the S-law and the T-law (20 digits)")
    mp.mp.dps = 20
    pts = []
    for _ in range(10):
        x = mp.mpc(random.uniform(-1.5, 1.5), random.uniform(0.15, 1.5))
        kap = mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2))
        a = mp.mpc(random.uniform(-1, 1.5), random.uniform(-0.4, 0.4))
        pts.append(("random", a, kap, x))
    x = mp.mpc(0.5, 0.4)
    apex = -(x + 1) / 2
    b = c.sqrtp(x)
    for sgn, tag in ((1, "just inside"), (-1, "just outside")):
        g = I * b
        nrm = g * I / abs(g)
        pts.append((tag + " the sector", mp.mpc(0.3), apex + 0.8 * g + sgn * 1e-4 * nrm, x))
    pts += [("|x| = 0.07", mp.mpc(0.3), mp.mpc(0.1, 0.05), mp.mpc(0.05, 0.05)),
            ("|x| = 8.6", mp.mpc(0.3), mp.mpc(1.0, 2.0), mp.mpc(5, 7)),
            ("Re x = -1.3", mp.mpc(0.2, 0.1), mp.mpc(-0.3, 0.2), mp.mpc(-1.3, 0.25)),
            ("Re a = 2.3", mp.mpc(2.3, 0.1), mp.mpc(0.3, 0.1), mp.mpc(0.4, 0.5))]
    worst = 0
    for tag, a, kap, x in pts:
        P = c.Pt(a, kap - x / 2, x)
        t = time.time()
        try:
            e, W = slaw(P)
            worst = max(worst, e)
            if tag != "random":
                print("   %-22s a = %-12s kappa = %-16s x = %-12s: %.1e  (|W| %.1e, sector %s)  [%.0f s]" %
                      (tag, mp.nstr(a, 3), mp.nstr(kap, 4), mp.nstr(x, 3), float(e), float(c.mnorm(W)),
                       c.sector_contains(kap, x, 0), time.time() - t))
        except Exception as ex:
            print("   %s: %s" % (tag, ex))
    print("   max over all %d points (10 random) %.1e" % (len(pts), float(worst)))
    w = 0
    for _ in range(6):
        x = mp.mpc(random.uniform(-1, 1), random.uniform(0.2, 1))
        P = c.Pt(mp.mpc(random.uniform(-1, 1), 0.1), mp.mpc(random.uniform(-1, 1), random.uniform(-1, 1)), x)
        w = max(w, c.mnorm(c.frame(P.Tm()) - c.CT() * c.frame(P)) / c.mnorm(c.frame(P)))
    print("   T-law at 6 random points: %.1e" % float(w))


def part_b():
    print("\n(b) group relations")
    a0, k, x = sp.symbols('a0 kappa x')
    S = lambda P: (P[0] / P[2], P[1] / P[2], -1 / P[2])
    T = lambda P: (P[0], P[1] + sp.Rational(1, 2), P[2] + 1)
    P = (a0, k, x)
    S2 = S(S(P))
    print("   S^2 (a0, kappa, x) =", tuple(sp.simplify(v) for v in S2), "(a0 -> -a0 is z -> 1/z; kappa -> -kappa is y -> q/y)")
    ST = lambda P: S(T(P))
    P3 = ST(ST(ST(P)))
    tauP = (a0, k + 1 + x, x)
    rhs = S(S(tauP))
    print("   (S T)^3 P == S^2 tau P with tau: kappa -> kappa + 1 + x:", all(sp.simplify(u - v) == 0 for u, v in zip(P3, rhs)))
    print("   (S T)^3 P =", tuple(sp.simplify(v) for v in P3))
    # y from kappa: y = -q^{1/2} e^{2 pi i kappa}; check S^2: y -> q/y and tau: y -> y q
    print("   y(-kappa) y(kappa) = q, y(kappa + 1 + x) = q y(kappa): exact by y = -q^{1/2} e^{2 pi i kappa}")
    mp.mp.dps = 20
    w = 0
    for a, kap, x in [(0.3, mp.mpc(0.2, 0.1), mp.mpc(0.4, 0.5)), (0.1 + 0.1j, mp.mpc(-0.3, 0.2), mp.mpc(-0.5, 0.7))]:
        P = c.Pt(a, kap - x / 2, x)
        SP = P.S()
        S2P = SP.S()
        WP = c.Wmat(P)
        WSP = c.Wmat(SP)
        LS = lambda Q: c.inv(c.Kmat(Q)) * c.Dy(Q)
        lhs = c.frame(S2P)
        rhs = LS(SP) * LS(P) * c.frame(P) * c.inv(WP) * c.inv(WSP)
        w = max(w, c.mnorm(lhs - rhs) / c.mnorm(lhs))
        w = max(w, abs(S2P.z - 1 / P.z) + abs(S2P.y - P.q / P.y) + abs(S2P.x - P.x))
    print("   S^2 on the frames (J(S^2 P) from two S-laws) and (z, y) -> (1/z, q/y): %.1e" % float(w))
    w = 0
    for _ in range(5):
        x = mp.mpc(random.uniform(-1, 1), random.uniform(0.2, 1))
        Q = c.Pt(mp.mpc(random.uniform(-1, 1), 0.1), mp.mpc(random.uniform(-1, 1), random.uniform(-0.5, 0.5)), x)
        Qp = c.Pt(Q.a + x - 1, Q.c0 - x, x)
        r = Q.q / Q.y - 1
        Llat = mp.matrix([[1, 0, 0], [0, 0, -1 / r], [0, -1 / r, 0]])
        w = max(w, c.mnorm(c.frame(Qp) - Llat * c.frame(Q) * c.Alat(Q)) / c.mnorm(c.frame(Qp)))
    print("   the lattice-shift lemma J(Q+) = Lambda_lat J(Q) A_lat, all rows, 5 random points: %.1e" % float(w))


def part_c():
    print("\n(c) Theorem 27: conj W(Q') W(Q) A_lat(Q) = 1 (20 digits)")
    mp.mp.dps = 20
    pts = [("y = -q", 0.3, 0.0, mp.mpc(0.4, 0.5)), ("y = -q, Re x < 0", 0.2 + 0.1j, 0.0, mp.mpc(-0.7, 0.4)),
           ("generic", 0.35, mp.mpc(0.2, -0.1), mp.mpc(0.3, 0.6)), ("Re x = -1.2", 0.1, mp.mpc(-0.2, 0.15), mp.mpc(-1.2, 0.5)),
           ("kappa in the sector", 0.3, mp.mpc(-1.2, 0.3) - mp.mpc(0.25, 0.2), mp.mpc(0.5, 0.4)),
           ("|x| = 0.11", 0.3, mp.mpc(0.05, 0.02), mp.mpc(0.08, 0.08))]
    x = mp.mpc(0.4, 0.5)
    for m, n in ((0, 0), (1, 0)):
        k0 = (m + mp.mpf(1) / 2) * x + n + mp.mpf(1) / 2
        for eps in (1e-3, 1e-6):
            pts.append(("y = q^%d + O(%.0e)" % (m + 1, eps), 0.3, k0 + eps * mp.exp(0.4j) - x / 2, x))
    for tag, a, c0, x in pts:
        Q = c.Pt(a, c0, x)
        t = time.time()
        try:
            W = c.Wmat(Q)
            Qp = c.rho(c.Stilde(Q))
            Wp = c.Wmat(Qp)
            e = c.mnorm(Wp.apply(mp.conj) * W * c.Alat(Q) - mp.eye(3))
            print("   %-22s kappa = %-16s kappa(Q') = %-16s: %.1e  (|W| %.1e, |W(Q')| %.1e)  [%.0f s]" %
                  (tag, mp.nstr(Q.kappa, 4), mp.nstr(Qp.kappa, 4), float(e), float(c.mnorm(W)), float(c.mnorm(Wp)), time.time() - t))
        except Exception as ex:
            print("   %s: %s" % (tag, ex))
    # the pole points again at 35 digits: the residual at 20 digits scales with |W| (cancellation in W A_lat, A_lat ~ q/y - 1)
    mp.mp.dps = 35
    x = mp.mpc(0.4, 0.5)
    for m, n in ((0, 0), (1, 0)):
        k0 = (m + mp.mpf(1) / 2) * x + n + mp.mpf(1) / 2
        Q = c.Pt(mp.mpf(0.3), k0 + mp.mpf(1e-6) * mp.exp(0.4j) - x / 2, x)
        W = c.Wmat(Q)
        Wp = c.Wmat(c.rho(c.Stilde(Q)))
        e = c.mnorm(Wp.apply(mp.conj) * W * c.Alat(Q) - mp.eye(3))
        print("   y = q^%d + O(1e-06) at 35 digits: %.1e" % (m + 1, float(e)))
    mp.mp.dps = 20
    # the exponent identity
    a, c0, x = sp.symbols('a c0 x')
    E1 = lambda a, c0, x: -a + c0 ** 2 / x - 2 * a * c0 / x - x / 3 - 1 / (12 * x) - (a - c0) ** 2 / (2 * x)
    Ek = lambda a, c0, x: 2 * c0 / x - 1 / (2 * x) + (a - c0) / x
    E = lambda a, c0, x: E1(a, c0, x) + Ek(a, c0, x)
    A, C, X = (a - sp.Rational(1, 2)) / x + sp.Rational(1, 2), (c0 + sp.Rational(1, 2)) / x - sp.Rational(1, 2), -1 / x
    print("   exponent identity E(a, c0, x) - E(-A, -C, -X) - 2 c0 =", sp.simplify(E(a, c0, x) - E(-A, -C, -X) - 2 * c0))
    # delta_y and 1/k against the closed forms, and the scalar identity
    w1 = w2 = w3 = 0
    for _ in range(6):
        x = mp.mpc(random.uniform(-1, 1), random.uniform(0.2, 1))
        Q = c.Pt(mp.mpc(random.uniform(-1, 1), 0.1), mp.mpc(random.uniform(-0.5, 0.5), random.uniform(-0.3, 0.3)), x)
        e1 = complex(E1(Q.a, Q.c0, Q.x)) if False else (-Q.a + Q.c0 ** 2 / x - 2 * Q.a * Q.c0 / x - x / 3 - 1 / (12 * x) - (Q.a - Q.c0) ** 2 / (2 * x))
        ek = 2 * Q.c0 / x - 1 / (2 * x) + (Q.a - Q.c0) / x
        dcf = I * mp.exp(-PI * I / 4) / (mp.sqrt(2) * Q.b) * Q.phib_ikb() * mp.exp(PI * I * e1)
        kcf = 1 / (-2 * mp.exp(PI * I * ek))
        w1 = max(w1, abs(c.Dy(Q)[1, 1] / dcf - 1))
        w2 = max(w2, abs(c.Kmat(Q)[1, 1] / kcf - 1))
        Qp = c.rho(c.Stilde(Q))
        r = Q.q / Q.y - 1
        val = c.Dy(Q)[1, 1] * mp.conj(c.Dy(Qp)[1, 1]) / (2 * c.Kmat(Q)[1, 1] * mp.conj(c.Kmat(Qp)[1, 1]))
        w3 = max(w3, abs(val + 1 / r) * abs(r))
    print("   delta_y, 1/k against their closed forms: %.1e, %.1e; scalar identity delta conj delta'/(2 k conj k') = -1/r: %.1e"
          % (float(w1), float(w2), float(w3)))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    print("\nrun time %.0f s" % (time.time() - T0))
