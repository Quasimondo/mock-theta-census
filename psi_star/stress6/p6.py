"""Priority 6 (v53, v54): the law of the chi-pair and its continuation (Theorem 35 (i)), f below the axis (Theorem 35 (iii)),
the outside of the chi q-series (the 2/3), Lemma P6 (in p5.py part d2), and order 3 (W3), Theorem 36, f* -- own code only.
chi0, chi1, f, omega, psi summed directly; period integrals by core6.Pi_any (axis with the root continued + 2 x termwise cut)."""
import sys
import time
from core6 import *
import x_block  # noqa: E402  round 4, own


def qpoch_series(q, kind):
    """chi0 = sum q^n/(q^{n+1};q)_n, chi1 = sum q^n/(q^{n+1};q)_{n+1}; direct, |q| != 1"""
    s = mp.mpc(0)
    n = 0
    tol = mp.mpf(10) ** (-mp.mp.dps - 5)
    small = 0
    while True:
        den = mp.mpc(1)
        for j in range(n + 1, 2 * n + 1 + (1 if kind == 1 else 0)):
            den *= 1 - q ** j
        t = q ** n / den
        s += t
        if abs(t) < tol * max(1, abs(s)):
            small += 1
            if small > 5:
                return s
        else:
            small = 0
        n += 1
        if n > 20000:
            raise RuntimeError("no convergence")


def Xi(u):
    qq = mp.exp(2 * PI * I * u)
    return mp.matrix([mp.exp(2 * PI * I * u * mp.mpf(71) / 120) * qpoch_series(qq, 1),
                      mp.exp(-2 * PI * I * u / 120) * (qpoch_series(qq, 0) - 2)])


def Nchi(u):
    return -3 * kappa() * J0 * Pi_any("AB", 2 * u)


def Xi_other(u):
    th = ThetaAB(2 * u)          # (Theta_A, -Theta_B)
    return -mp.mpf(3) / 2 * mp.matrix([-th[1], th[0]])


def rel(a, b):
    return mp.nstr(mnorm(a - b) / mnorm(b), 3)


def part_a():
    print("(a) the law (Q2) of (chi1, chi0 - 2) from the q-series against N_chi = -3 kappa J0 Pi(2u) (own period integral);")
    print("    and h(-1/w) = -(-iw)^{3/2} S J0 h(w), h(w) = J0 g^AB(2w).  dps = %d" % mp.mp.dps)
    SJ = Smat() * J0
    for w in [mp.mpc(0.3, 0.9), mp.mpc(-1.2, 0.4)]:
        h = lambda z: J0 * gAB(2 * z)
        print("   h-law at w = %-12s %s" % (mp.nstr(w, 3), rel(-mp.power(-I * w, 1.5) * SJ * h(w), h(-1 / w))))
    for u in [mp.mpc(0, 1), mp.mpc(0.3, 0.9), mp.mpc(-0.45, 0.6), mp.mpc(0.2, 0.1), mp.mpc(-0.5, 0.05), mp.mpc(0.05, 0.05),
              mp.mpc(3, 0.2), mp.mpc(-7, 0.3), mp.mpc(0.1, 2.5)]:
        t = time.time()
        try:
            lhs = Xi(u) - ctau(u) * SJ * Xi(-1 / u)
            rhs = Nchi(u)
            print("   u = %-12s |N_chi| = %-9s rel. diff %s  [%.0f s]" % (mp.nstr(u, 3), mp.nstr(mnorm(rhs), 5), rel(lhs, rhs), time.time() - t))
        except Exception as ex:   # noqa: BLE001
            print("   u = %-12s %s" % (mp.nstr(u, 3), ex))
        sys.stdout.flush()


def part_b():
    print("\n(b) Theorem 35 (i) below the axis: G = -3/2 (Theta_B, Theta_A)(2u) in G(u) - c(u) S J0 G(-1/u) = N_chi(u),")
    print("    N_chi continued by the own period integral; and the outside of the q-series, G_qs = (Q^{49/120}(-Q B(Q))..., ")
    print("    Q^{1/120}(-A(Q))) = (2/3) G, in the same law.  dps = %d" % mp.mp.dps)
    SJ = Smat() * J0
    for u in [mp.mpc(0.5, -0.6), mp.mpc(0.4, -0.02), mp.mpc(-0.4, -0.02), mp.mpc(2, -0.05), mp.mpc(-2, -0.05),
              mp.mpc(0.01, -0.01), mp.mpc(-0.01, -0.01), mp.mpc(5, -7), mp.mpc(-1, -1e-3)]:
        t = time.time()
        G = Xi_other(u)
        res = G - ctau(u) * SJ * Xi_other(-1 / u)
        N = Nchi(u)
        G2 = mp.mpf(2) / 3 * G
        res2 = G2 - ctau(u) * SJ * (mp.mpf(2) / 3 * Xi_other(-1 / u))
        print("   u = %-14s |N| = %-9s law: %-9s  q-series outside: residual/N = %s  [%.0f s]" %
              (mp.nstr(u, 3), mp.nstr(mnorm(N), 4), rel(res, N), mp.nstr(mnorm(res2 - N) / mnorm(N), 4), time.time() - t))
        sys.stdout.flush()


def part_c():
    print("\n(c) chi0, chi1 outside the disc by their own series against 2 - A(q), -q B(q) and 2 - (3/2) A, -(3/2) q B  (dps %d)" % mp.mp.dps)
    for X in [mp.mpc(1.3, 0.6), mp.mpc(-0.9, 1.1), mp.mpc(0.2, -1.5), mp.mpc(1.02, 0.05), mp.mpc(-1.03, 0.02)]:
        q = 1 / X
        A = x_block.Aser(q, x_block.chiA, 1)
        B = x_block.Aser(q, x_block.chiB, 49)
        c0v = qpoch_series(X, 0)
        c1v = qpoch_series(X, 1)
        print("   X = %-12s chi0: vs 2-A %-9s vs 2-3A/2 %-9s | chi1: vs -qB %-9s vs -3qB/2 %-9s" %
              (mp.nstr(X, 3), mp.nstr(abs(c0v - (2 - A)), 3), mp.nstr(abs(c0v - (2 - 1.5 * A)), 3),
               mp.nstr(abs(c1v + q * B), 3), mp.nstr(abs(c1v + 1.5 * q * B), 3)))
        sys.stdout.flush()


def part_d():
    print("\n(d) Theorem 35 (iii): f-hat° = M - c0 S Theta^AB(-1/x) with M from the round-4 kernel integrals, against")
    print("    (Theta_B, Theta_A)(4x); (iv) psi° - f° etc. are then algebra.  dps = %d" % mp.mp.dps)
    import p5
    for x in [mp.mpc(0.6, -0.5), mp.mpc(0.5, -0.05), mp.mpc(-0.5, -0.05), mp.mpc(2, -0.1), mp.mpc(0.05, -0.02), mp.mpc(-3, -4)]:
        t = time.time()
        try:
            M = p5.M_kernel(x)
            fh = M - c0x(x) * Smat() * ThetaAB(-1 / x)
            th = ThetaAB(4 * x)
            print("   x = %-12s %s  [%.0f s]" % (mp.nstr(x, 3), rel(fh, mp.matrix([-th[1], th[0]])), time.time() - t))
        except Exception as ex:   # noqa: BLE001
            print("   x = %-12s %s" % (mp.nstr(x, 3), str(ex)[:60]))
        sys.stdout.flush()


if __name__ == "__main__":
    mp.mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d}[sys.argv[1]]()
