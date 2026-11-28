"""Block W: v33 Lemma W (the Euclid word), Lemma Sigma, Theorem 24, and the multiplicativity of Lambda_g.

 (a) Lemma W exactly (integers, fractions): all g in Gamma_0(2) with 0 < c <= CMAX, d in [-2c, 2c] coprime,
     three representatives (a, b) per (c, d).  The word reproduces g and terminates; every stated inequality;
     the positivity chain at x -> (-d/c)+, at large x and at random rationals; at every level of the
     iterated word the moduli computed by acting with the matrices satisfy xi > 0 and xi' < 0;
     the closed forms of xi, xi' against the acted values;
 (b) Lemma Sigma numerically (m = -2 .. 3) and the move B(x~ + 2) = E B(x~);
 (c) Theorem 24 (i) for words of length 1 to 4 (series against the product formula); the hard point of the
     v33 check, (17 5; 44 13) at (0.3, 0.3 + 0.25i), with multiple precision (first row; the series of the
     H-rows would need ~400 digits there); Theorem 24 (iii) for c < 0;
 (d) not proved in v33: Lambda_{g1 g2}(P) = Lambda_{g1}(g2 P) Lambda_{g2}(P) on random pairs.
Run:  python3 w_block.py [CMAX]
"""
import sys
import time
import random
from fractions import Fraction as Fr
from math import gcd, floor, ceil
import mpmath as mp
import core3 as c

random.seed(24)
T0 = time.time()
I = mp.mpc(0, 1)
CMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 300


def mul(A, B):
    return ((A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]))


def Tn(n):
    return ((1, n), (0, 1))


def Sig(m):
    return ((-1, 0), (2 * m, -1))


def floordiv(a, c_):
    return a // c_          # exact floor for integers


def word(g):
    """the Euclid word of Lemma W; returns [(n_k, m_k), ..., (n_1, m_1)], n_0 and the checks."""
    (a, b), (c_, d) = g
    levels = []
    bad = []
    G = g
    while True:
        (a, b), (c_, d) = G
        n = floordiv(a, c_) + 1
        c1, d1 = n * c_ - a, n * d - b
        m = -((-c_) // (2 * c1))            # ceil(c/(2 c1))
        c2, d2 = 2 * m * c1 - c_, 2 * m * d1 - d
        gp = ((c1, d1), (c2, d2))
        if not (0 < c1 < c_):
            bad.append("0<c1<c")
        if not m >= 1:
            bad.append("m>=1")
        if not (0 <= c2 < c_):
            bad.append("0<=c2<c")
        if c2 % 2:
            bad.append("c2 even")
        if c1 * d2 - d1 * c2 != 1:
            bad.append("det g'")
        if mul(mul(Tn(n), Sig(m)), gp) != G:
            bad.append("g = T^n Sigma_m g'")
        levels.append((n, m, G, gp))
        if c2 == 0:
            if not (c1 == 1 and d2 == 1):
                bad.append("c2 = 0 => g' = T^d1")
            n0 = d1
            break
        G = gp
        if len(levels) > 200:
            bad.append("no termination")
            break
    return levels, n0, bad


def act_x(g, x):
    (a, b), (c_, d) = g
    return (a * x + b) / (c_ * x + d)


def moduli(levels, n0, x):
    """P1 = T^{n0} x, P_j' = Sigma_{m_j} P_j, P_{j+1} = T^{n_j} P_j'; levels are outer-to-inner."""
    inner = list(reversed(levels))
    xi = x + n0
    out = []
    for j, (n, m, G, gp) in enumerate(inner):
        xip = act_x(Sig(m), xi)
        out.append((xi, xip))
        xi = xip + n
    return out, xi


def part_a():
    print("(a) Lemma W exactly: 0 < c <= %d (c even), d in [-2c, 2c] coprime, 3 representatives (a, b) each" % CMAX)
    nwords = 0
    nbad = 0
    maxlen = 0
    npos = 0
    posbad = 0
    modbad = 0
    formbad = 0
    finalbad = 0
    examples = {}
    for c_ in range(2, CMAX + 1, 2):
        for d in range(-2 * c_, 2 * c_ + 1):
            if gcd(c_, d) != 1:
                continue
            # a d - b c = 1
            a0 = pow(d, -1, c_) if c_ > 1 else 1
            b0 = (a0 * d - 1) // c_
            for k in (-1, 0, 2):
                a, b = a0 + k * c_, b0 + k * d
                g = ((a, b), (c_, d))
                levels, n0, bad = word(g)
                nwords += 1
                maxlen = max(maxlen, len(levels))
                if bad:
                    nbad += 1
                    if nbad < 5:
                        print("   FAIL", g, bad)
                # reproduce g from the word
                W = Tn(levels[0][0])
                for j, (n, m, G, gp) in enumerate(levels):
                    W = mul(W, Sig(m)) if j == 0 else mul(mul(W, Tn(n)), Sig(m))
                W = mul(W, Tn(n0))
                if W != g:
                    nbad += 1
                # positivity at real x with cx + d > 0
                xs = [Fr(-d, c_) + Fr(1, 10 ** e) for e in (1, 6, 30)] + [Fr(10 ** 6), Fr(10 ** 30)]
                xs += [Fr(-d, c_) + Fr(random.randint(1, 10 ** 6), random.randint(1, 10 ** 4)) for _ in range(3)]
                for x in xs:
                    npos += 1
                    # the one-level chain of Lemma W at every level
                    for (n, m, G, gp) in levels:
                        (aa, bb), (cc, dd) = G
                        (c1, d1), (c2, d2) = gp
                    mods, last = moduli(levels, n0, x)
                    if any(not (xi > 0 and xip < 0) for xi, xip in mods):
                        modbad += 1
                    if last != act_x(g, x):
                        finalbad += 1
                    # the stated closed forms at the outermost level
                    n, m, G, gp = levels[0]
                    (c1, d1), (c2, d2) = gp
                    xi_cf = Fr(c1 * x + d1) / (c2 * x + d2) if (c2 * x + d2) != 0 else None
                    xip_cf = -Fr(c1 * x + d1) / (c_ * x + d)
                    if xi_cf != mods[-1][0] or xip_cf != mods[-1][1]:
                        formbad += 1
                    # positivity of the linear forms along the chain
                    for (n, m, G, gp) in levels:
                        (aa, bb), (cc, dd) = G
                        (c1, d1), (c2, d2) = gp
                        if cc * x + dd > 0 and not (c1 * x + d1 > 0 and c2 * x + d2 > 0):
                            posbad += 1
                if g in (((1, 0), (2, 1)), ((3, 2), (4, 3)), ((17, 5), (44, 13))):
                    examples[g] = (levels, n0)
    for g in (((1, 0), (2, 1)), ((3, 2), (4, 3)), ((17, 5), (44, 13))):
        if g in examples:
            levels, n0 = examples[g]
            s = "T^%d" % levels[0][0]
            for j, (n, m, G, gp) in enumerate(levels):
                s += (" Sigma_%d" % m) if j == 0 else (" T^%d Sigma_%d" % (n, m))
            s += " T^%d" % n0
            print("   word of %s: %s" % (str(g), s))
    print("   %d words, longest %d levels; failed inequalities or reproduction: %d" % (nwords, maxlen, nbad))
    print("   %d (g, x) pairs with real x, cx + d > 0 (x - (-d/c) = 1e-1, 1e-6, 1e-30, x = 1e6, 1e30, 3 random):" % npos)
    print("     linear forms not positive: %d; acted moduli with xi <= 0 or xi' >= 0 at some level: %d;"
          " closed forms of xi, xi' wrong: %d; word applied to x != g x: %d" % (posbad, modbad, formbad, finalbad))
    return examples


def Lam_word(levels, n0, a, x):
    """Lambda_g and the points of the word (Theorem 24)."""
    inner = list(reversed(levels))
    CTm = c.CT()
    L = CTm ** n0 if n0 >= 0 else c.inv(CTm) ** (-n0)
    pts = []
    P = (a, x + n0)
    for j, (n, m, G, gp) in enumerate(inner):
        al, xi = P
        Pp = (al / (2 * m * xi - 1), -xi / (2 * m * xi - 1))
        D = c.inv(c.Delta(*Pp)) * (c.Emat ** (m % 2)) * c.Delta(*P)
        L = D * L
        pts.append((P, Pp))
        nxt = n                                  # T^{n_j} follows Sigma_{m_j}
        L = (CTm ** nxt if nxt >= 0 else c.inv(CTm) ** (-nxt)) * L
        P = (Pp[0], Pp[1] + nxt)
    return L, pts, P


def Omega_word(pts):
    O = mp.eye(3)
    for P, Pp in pts:
        O = O * c.inv(c.Smat(*P)) * c.Sc(*Pp)
    return O


def g_act(g, a, x):
    (A, B), (C, D) = g
    return a / (C * x + D), (A * x + B) / (C * x + D)


def part_b():
    print("\n(b) Lemma Sigma: J(P') = Delta(P')^{-1} E^m Delta(P) J(P) S(P)^{-1} S^c(P') (22 digits)")
    mp.mp.dps = 22
    worst = 0
    for m in (-2, -1, 1, 2, 3):
        for al, xi in [(0.3 + 0.1j, 0.4 + 0.5j), (0.2, -0.3 + 0.6j)]:
            al, xi = mp.mpc(al), mp.mpc(xi)
            Pp = (al / (2 * m * xi - 1), -xi / (2 * m * xi - 1))
            if mp.im(Pp[1]) <= 0.02:
                continue
            lhs = c.Jframe(*Pp)
            rhs = c.inv(c.Delta(*Pp)) * (c.Emat ** (m % 2)) * c.Delta(al, xi) * c.Jframe(al, xi) * c.inv(c.Smat(al, xi)) * c.Sc(*Pp)
            e = c.mnorm(lhs - rhs) / c.mnorm(lhs)
            worst = max(worst, e)
    print("   m = -2..3, two points each: max relative %.1e" % float(worst))
    w2 = 0
    for a, x in [(0.3, 0.2 + 0.3j), (0.1 + 0.2j, -0.4 + 0.7j)]:
        a, x = mp.mpc(a), mp.mpc(x)
        at, xt = a / x, -1 / x
        x2 = -1 / (xt + 2)
        a2 = at * x2
        w2 = max(w2, c.mnorm(c.Jdual(a2, x2) - c.Emat * c.Jdual(a, x)) / c.mnorm(c.Jdual(a, x)))
    print("   B(a~; x~ + 2) = E B(a~; x~): %.1e" % float(w2))


def part_c(examples):
    print("\n(c) Theorem 24 (i): |Lambda_g J(P) Omega_g - J(g P)| / |J(g P)| (22 digits)")
    mp.mp.dps = 22
    cases = [(((1, 0), (2, 1)), (0.3, 0.2 + 0.3j)), (((3, 2), (4, 3)), (0.2 + 0.1j, -0.6 + 0.2j)),
             (((5, 2), (12, 5)), (0.25, -0.35 + 0.15j)), (((1, 0), (4, 1)), (0.4, -0.2 + 0.2j)),
             (((7, 2), (10, 3)), (0.3, -0.25 + 0.12j)), (((17, 5), (44, 13)), (0.3, -13 / 44 + 0.05j)),
             (((17, 5), (44, 13)), (0.25 + 0.1j, -0.2 + 0.4j)), (((11, 4), (30, 11)), (0.15, -0.35 + 0.06j))]
    for g, (a, x) in cases:
        a, x = mp.mpc(a), mp.mpc(x)
        levels, n0, bad = word(g)
        t = time.time()
        L, pts, Pend = Lam_word(levels, n0, a, x)
        O = Omega_word(pts)
        ag, xg = g_act(g, a, x)
        lhs = L * c.Jframe(a, x) * O
        rhs = c.Jframe(ag, xg)
        e = c.mnorm(lhs - rhs) / c.mnorm(rhs)
        mods = [mp.nstr(Pp[1], 3) for P, Pp in pts]
        print("   g = %-20s %d levels, at (%s, %s): %.1e   (Im gx = %.1e; moduli xi' = %s)  [%.0f s]" %
              (str(g), len(levels), mp.nstr(a, 3), mp.nstr(x, 4), float(e), float(mp.im(xg)), ", ".join(mods), time.time() - t))
    # the hard point
    print("   the point of the v33 check: g = (17 5; 44 13) at (0.3, 0.3 + 0.25i), first row only, 30 digits")
    mp.mp.dps = 30
    g = ((17, 5), (44, 13))
    a, x = mp.mpc(0.3), mp.mpc(0.3, 0.25)
    levels, n0, bad = word(g)
    t = time.time()
    L, pts, Pend = Lam_word(levels, n0, a, x)
    for P, Pp in pts:
        print("     points: xi = %s, xi' = %s" % (mp.nstr(P[1], 6), mp.nstr(Pp[1], 6)))
    O = Omega_word(pts)
    ag, xg = g_act(g, a, x)
    lhs = (L * c.Jframe(a, x) * O)
    with mp.workdps(90):
        qg = c.qpow(mp.mpc(xg), 1)
        zg = mp.exp(2 * mp.pi * I * mp.mpc(ag))
        r1 = [c.Fser(zg, qg), c.Fser(zg * qg, qg)]
    e = max(abs(lhs[0, 1] - r1[0]), abs(lhs[0, 2] - r1[1])) / max(abs(r1[0]), abs(r1[1]))
    print("     |first row of Lambda J Omega - (F(z_g), F(z_g q_g))| / |F| = %.1e  (|F| = %.1e)  [%.0f s]" %
          (float(e), float(max(abs(r1[0]), abs(r1[1]))), time.time() - t))
    # (iii) c < 0 by reflection
    print("   Theorem 24 (iii), c < 0: Omega_g(a, x) = conj Omega_{g*}(-abar, -xbar), Lambda_g likewise")
    mp.mp.dps = 22
    for g, (a, x) in [(((1, 0), (-2, 1)), (0.3, 0.3 + 0.3j)), (((3, -2), (-4, 3)), (0.2, 0.6 + 0.2j)),
                      (((13, -5), (-44, 17)), (0.1 + 0.1j, 0.385 + 0.06j))]:
        a, x = mp.mpc(a), mp.mpc(x)
        (A, B), (C, D) = g
        gs = ((A, -B), (-C, D))
        levels, n0, bad = word(gs)
        L, pts, Pend = Lam_word(levels, n0, -mp.conj(a), -mp.conj(x))
        O = Omega_word(pts)
        Lg, Og = L.apply(mp.conj), O.apply(mp.conj)
        ag, xg = g_act(g, a, x)
        e = c.mnorm(Lg * c.Jframe(a, x) * Og - c.Jframe(ag, xg)) / c.mnorm(c.Jframe(ag, xg))
        print("   g = %-20s at (%s, %s): %.1e" % (str(g), mp.nstr(a, 3), mp.nstr(x, 4), float(e)))


def rand_g(cmax=40):
    while True:
        c_ = 2 * random.randint(1, cmax // 2)
        d = random.randint(-3 * c_, 3 * c_)
        if gcd(c_, d) == 1:
            break
    a0 = pow(d, -1, c_)
    b0 = (a0 * d - 1) // c_
    k = random.randint(-3, 3)
    return ((a0 + k * c_, b0 + k * d), (c_, d))


def part_d():
    print("\n(d) multiplicativity of Lambda (not proved in v33): |Lambda_{g1 g2}(P) - Lambda_{g1}(g2 P) Lambda_{g2}(P)|")
    mp.mp.dps = 30
    worst = 0
    worst_case = None
    n = 0
    sizes = 0
    tested = 0
    while tested < 600:
        g1, g2 = rand_g(), rand_g()
        g12 = mul(g1, g2)
        if g12[1][0] <= 0:
            continue
        tested += 1
        a = mp.mpc(random.uniform(-1, 1), random.uniform(-0.5, 0.5))
        x = mp.mpc(random.uniform(-1, 1), random.uniform(0.05, 1))
        l2, _, _ = Lam_word(*word(g2)[:2], a, x)
        a2, x2 = g_act(g2, a, x)
        l1, _, _ = Lam_word(*word(g1)[:2], a2, x2)
        l12, _, _ = Lam_word(*word(g12)[:2], a, x)
        e = c.mnorm(l12 - l1 * l2) / c.mnorm(l12)
        if e > worst:
            worst, worst_case = e, (g1, g2)
    print("   600 random pairs with c1, c2, c12 > 0 (|c| up to 40), random P: max relative %.1e  (worst %s)" %
          (float(worst), str(worst_case)))
    # with T and the empty word
    w = 0
    for _ in range(200):
        g2 = rand_g()
        n_ = random.randint(-3, 3)
        a = mp.mpc(random.uniform(-1, 1), random.uniform(-0.5, 0.5))
        x = mp.mpc(random.uniform(-1, 1), random.uniform(0.05, 1))
        l2, _, _ = Lam_word(*word(g2)[:2], a, x)
        lt = c.CT() ** n_ if n_ >= 0 else c.inv(c.CT()) ** (-n_)
        g12 = mul(Tn(n_), g2)
        l12, _, _ = Lam_word(*word(g12)[:2], a, x)
        w = max(w, c.mnorm(l12 - lt * l2) / c.mnorm(l12))
        g21 = mul(g2, Tn(n_))
        l21, _, _ = Lam_word(*word(g21)[:2], a, x)
        l2s, _, _ = Lam_word(*word(g2)[:2], a, x + n_)
        lt2 = c.CT() ** n_ if n_ >= 0 else c.inv(c.CT()) ** (-n_)
        w = max(w, c.mnorm(l21 - l2s * lt2) / c.mnorm(l21))
    print("   with g1 or g2 = T^n (200 cases each): max relative %.1e" % float(w))


if __name__ == "__main__":
    ex = part_a()
    print("   [%.0f s]" % (time.time() - T0))
    part_b()
    part_c(ex)
    part_d()
    print("\nrun time %.0f s" % (time.time() - T0))
