"""Block C/30: v37 Lemma C and Theorem 30 (y = -q, Gamma_0(2), the cocycle of v33 is a cocycle).

Uses the round-3 code for the v33 words (T^n, Sigma_m) and Omega_g = prod S(P_j)^{-1} S^c(P_j').
 (a) Lemma C: (C1) Omega_g(a + x) = A(z)^{-1} Omega_g(a) M_D(z_g, q_g), (C2) Omega_g(a + 1) = Omega_g(a) M_{-C}(z_g, q_g),
     five g, above and below the axis;
 (b) Theorem 30 (i): Omega_{g1 g2}(P) = Omega_{g2}(P) Omega_{g1}(g2 P) on pairs, most of them with a product word that is
     not the concatenation of the two words, above and below the axis;
 (c) the hidden step: Y = Omega_{g2} Omega_{g1}(g2 .) Omega_{g1 g2}^{-1} - 1 below the axis, and its two hypotheses
     Y(a + 1) = Y(a), Y(a + x) = A^{-1} Y(a) A, at points where Y is computed independently at a, a + 1, a + x.
"""
import os
import sys
import time
import random
from math import gcd
import mpmath as mp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress3"))
import core3 as c3          # noqa: E402
import w_block as wb        # noqa: E402

random.seed(30)
T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi


def Om(g, a, x):
    levels, n0, bad = wb.word(g)
    L, pts, end = wb.Lam_word(levels, n0, mp.mpc(a), mp.mpc(x))
    if minim(pts) < 0.02:
        raise ValueError("a modulus of the word within 0.02 of the axis")
    return wb.Omega_word(pts), pts


def Mn(n, z, q):
    if n >= 0:
        M = mp.eye(3)
        for j in range(n):
            M = M * c3.Amat(z * q ** j, q)
        return M
    return c3.inv(Mn(-n, z * q ** n, q))


def gact(g, a, x):
    (A, B), (C, D) = g
    return a / (C * x + D), (A * x + B) / (C * x + D)


def minim(pts):
    return min(min(abs(mp.im(P[1])), abs(mp.im(Pp[1]))) for P, Pp in pts)


def part_a():
    print("(a) Lemma C (22 digits)")
    mp.mp.dps = 22
    for g in (((1, 0), (2, 1)), ((3, 2), (4, 3)), ((5, 2), (12, 5)), ((1, 0), (4, 1)), ((7, 2), (10, 3))):
        line = "   g = %-18s" % str(g)
        (A, B), (C, D) = g
        for sgn in (1, -1):
            a = mp.mpc(0.3, 0.05)
            O = None
            for dx, xi in ((0.3, 0.35), (0.5, 0.6), (0.2, 0.15), (1.0, 0.8)):
                x = mp.mpc(-mp.mpf(D) / C + dx, sgn * xi)
                try:
                    O, pts = Om(g, a, x)
                    break
                except ValueError:
                    continue
            if O is None:
                line += "  (no point with all moduli away from the axis)"
                continue
            Ox, _ = Om(g, a + x, x)
            O1, _ = Om(g, a + 1, x)
            ag, xg = gact(g, a, x)
            zg, qg = mp.exp(2 * PI * I * ag), mp.exp(2 * PI * I * xg)
            z, q = mp.exp(2 * PI * I * a), mp.exp(2 * PI * I * x)
            e1 = c3.mnorm(Ox - c3.inv(c3.Amat(z, q)) * O * Mn(D, zg, qg)) / c3.mnorm(Ox)
            e2 = c3.mnorm(O1 - O * Mn(-C, zg, qg)) / c3.mnorm(O1)
            line += "  Im x %+.2f: (C1) %.0e (C2) %.0e [min Im %.2f]" % (float(mp.im(x)), float(e1), float(e2), float(minim(pts)))
        print(line)


def rand_g(cmax):
    while True:
        C = 2 * random.randint(1, cmax // 2)
        D = random.randint(-2 * C, 2 * C)
        if gcd(C, D) == 1:
            break
    A0 = pow(D, -1, C)
    B0 = (A0 * D - 1) // C
    k = random.randint(-1, 1)
    return ((A0 + k * C, B0 + k * D), (C, D))


def concatenated(g1, g2):
    l1, n01, _ = wb.word(g1)
    l2, n02, _ = wb.word(g2)
    l12, n012, _ = wb.word(wb.mul(g1, g2))
    ms = lambda L: [m for (n, m, G, gp) in L]
    return ms(l12) == ms(l1) + ms(l2)


def part_b():
    print("\n(b) Theorem 30 (i): Omega_{g1 g2}(P) = Omega_{g2}(P) Omega_{g1}(g2 P) (22 digits)")
    mp.mp.dps = 22
    pairs = [(((1, -2), (2, -3)), ((7, 5), (4, 3)))]
    tries = 0
    while len(pairs) < 12 and tries < 5000:
        tries += 1
        g1, g2 = rand_g(8), rand_g(8)
        g12 = wb.mul(g1, g2)
        if g12[1][0] <= 0:
            continue
        if not concatenated(g1, g2) or len(pairs) < 3:
            pairs.append((g1, g2))
    for g1, g2 in pairs:
        g12 = wb.mul(g1, g2)
        cat = concatenated(g1, g2)
        line = "   %-18s x %-18s = %-20s %s:" % (str(g1), str(g2), str(g12), "concat" if cat else "other word")
        D2, C2 = g2[1][1], g2[1][0]
        D12, C12 = g12[1][1], g12[1][0]
        x0 = max(-mp.mpf(D2) / C2, -mp.mpf(D12) / C12)
        for sg in (1, -1):
          for dx, xi0 in ((0.4, 0.3), (0.3, 0.6), (0.8, 0.5), (0.15, 0.2), (1.5, 1.0)):
            xi = sg * xi0
            x = mp.mpc(x0 + dx, xi)
            a = mp.mpc(0.25, 0.05)
            t = time.time()
            try:
                O2, p2 = Om(g2, a, x)
                ag, xg = gact(g2, a, x)
                O1, p1 = Om(g1, ag, xg)
                O12, p12 = Om(g12, a, x)
                e = c3.mnorm(O2 * O1 - O12) / c3.mnorm(O12)
                mi = min(minim(p2), minim(p1), minim(p12))
                line += "  x = %s: %.0e (min Im %.3f, %.0f s)" % (mp.nstr(x, 3), float(e), float(mi), time.time() - t)
                break
            except ValueError:
                continue
        print(line)


def part_c():
    print("\n(c) Y below the axis and the hypotheses of Lemma U for it (22 digits)")
    mp.mp.dps = 22
    g1, g2 = ((1, -2), (2, -3)), ((7, 5), (4, 3))
    g12 = wb.mul(g1, g2)

    def Y(a, x):
        O2, _ = Om(g2, a, x)
        ag, xg = gact(g2, a, x)
        O1, _ = Om(g1, ag, xg)
        O12, _ = Om(g12, a, x)
        return O2 * O1 * c3.inv(O12)
    for x in (mp.mpc(-0.2, -0.3), mp.mpc(0.3, -0.8)):
        a = mp.mpc(0.3, 0.1)
        y0, y1, yx = Y(a, x), Y(a + 1, x), Y(a + x, x)
        z, q = mp.exp(2 * PI * I * a), mp.exp(2 * PI * I * x)
        A = c3.Amat(z, q)
        print("   x = %s: |Y - 1| = %.1e; |Y(a+1) - Y(a)| = %.1e; |Y(a+x) - A^-1 Y A| = %.1e; Y has the block form: %s" %
              (mp.nstr(x, 3), float(c3.mnorm(y0 - mp.eye(3))), float(c3.mnorm(y1 - y0)),
               float(c3.mnorm(yx - c3.inv(A) * y0 * A)), abs(y0[1, 0]) + abs(y0[2, 0]) < 1e-15 and abs(y0[0, 0] - 1) < 1e-15))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    print("\nrun time %.0f s" % (time.time() - T0))
