"""Block W2/29: v37 Lemma W2 (the word with ceilings), Theorem 29, the case y = -q.

 (a) Lemma W2 exactly: all g in SL2(Z) with 0 < C <= CMAX, D in [-2C, 2C], three (A, B) per (C, D): the word reproduces
     g, 0 <= nC - A < C, slope 0 => g' = T^D, n_j >= 1 inside, and every partial form a_j x + b_j, c_j x + d_j is
     positive on the whole ray x > -D/C (exactly: slope >= 0 and value >= 0 at -D/C, not both zero);
 (b) Theorem 29 (i): J(g^ P) = Lambda_g^(P) J(P) Omega_g^(P) along words with 4 to 6 applications of S, generic kappa,
     20 digits; one word whose moduli come within 0.01 of the axis at 30 digits;
 (c) y = -q, g = (1 0; 2 1): Omega_g^ = Omega_gamma M with the rational M of v37 §3; det Omega_g^ near x = -1/4:
     |det| against |x + 1/4|^2 and the winding number on a circle (a double zero).
Run:  python3 w2_block.py [CMAX]
"""
import sys
import time
import random
from fractions import Fraction as Fr
from math import gcd
import mpmath as mp
import core4 as c

random.seed(29)
T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi
CMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 300


def mul(A, B):
    return ((A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]))


Tn = lambda n: ((1, n), (0, 1))
Sg = ((0, -1), (1, 0))


def word(g):
    """[n_k, n_{k-1}, ..., n_0] with g = T^{n_k} S T^{n_{k-1}} S ... S T^{n_0}; and the failures."""
    ns = []
    bad = []
    G = g
    while True:
        (A, B), (C, D) = G
        n = -((-A) // C)                  # ceil(A/C)
        gp = ((C, D), (n * C - A, n * D - B))
        if not (0 <= n * C - A < C):
            bad.append("0 <= nC - A < C")
        if mul(mul(Tn(n), Sg), gp) != G:
            bad.append("g = T^n S g'")
        ns.append(n)
        if n * C - A == 0:
            if gp != ((1, D), (0, 1)):
                bad.append("slope 0 => T^D")
            ns.append(D)
            break
        G = gp
        if len(ns) > 1000:
            bad.append("termination")
            break
    return ns, bad


def pos_on_ray(al, be, x0):
    """al x + be > 0 for all real x > x0 (x0 rational)."""
    if al < 0:
        return False
    v = al * x0 + be
    return v > 0 or (v == 0 and al > 0)


def part_a():
    print("(a) Lemma W2 exactly: 0 < C <= %d, D in [-2C, 2C] coprime, three (A, B) each" % CMAX)
    nmat = nbad = nS = 0
    maxk = 0
    inner_bad = pos_bad = rep_bad = 0
    for C in range(1, CMAX + 1):
        for D in range(-2 * C, 2 * C + 1):
            if gcd(C, D) != 1:
                continue
            A0 = pow(D, -1, C) if C > 1 else 1
            B0 = (A0 * D - 1) // C
            for k in (-2, 0, 3):
                A, B = A0 + k * C, B0 + k * D
                g = ((A, B), (C, D))
                ns, bad = word(g)
                nmat += 1
                if bad:
                    nbad += 1
                kk = len(ns) - 1            # number of S
                nS += kk
                maxk = max(maxk, kk)
                # reproduce
                W = Tn(ns[0])
                for n in ns[1:]:
                    W = mul(mul(W, Sg), Tn(n))
                if W != g:
                    rep_bad += 1
                # n_j >= 1 for 1 <= j <= k-1: ns = [n_k, ..., n_0]
                inner = ns[1:-1]
                if any(n < 1 for n in inner):
                    inner_bad += 1
                # partial products g_j = T^{n_{j-1}} S ... S T^{n_0}, j = 1..k
                x0 = Fr(-D, C)
                rev = list(reversed(ns))       # [n_0, n_1, ..., n_k]
                gj = Tn(rev[0])
                for j in range(1, kk + 1):
                    (a_, b_), (c_, d_) = gj
                    if not (pos_on_ray(a_, b_, x0) and pos_on_ray(c_, d_, x0)):
                        pos_bad += 1
                        break
                    if j < kk:
                        gj = mul(mul(Tn(rev[j]), Sg), gj)
    print("   %d matrices, %d applications of S (longest word %d): failed steps %d, reproduction %d, n_j < 1 inside %d,"
          " a partial form not positive on x > -D/C %d" % (nmat, nS, maxk, nbad, rep_bad, inner_bad, pos_bad))
    for g in (((1, 0), (2, 1)), ((17, 5), (44, 13)), ((2, 1), (3, 2))):
        print("   word of %s: %s" % (g, word(g)[0]))


def apply_word(ns, P):
    """points P_j (at which S acts), the end point, and Lambda, Omega pieces."""
    rev = list(reversed(ns))
    pts = []
    Q = P.Tm(rev[0]) if rev[0] != 0 else P
    for j in range(1, len(rev)):
        pts.append(Q)
        Q = Q.S()
        n = rev[j]
        if n != 0:
            Q = Q.Tm(n)
    return pts, Q


def CTpow(n):
    M = c.CT()
    return M ** n if n >= 0 else c.inv(M) ** (-n)


def cocycle(ns, P):
    rev = list(reversed(ns))
    pts, end = apply_word(ns, P)
    L = CTpow(rev[0])
    Om = mp.eye(3)
    for j, Pj in enumerate(pts):
        LS = c.inv(c.Kmat(Pj)) * c.Dy(Pj)
        L = CTpow(rev[j + 1]) * LS * L
        Om = Om * c.inv(c.Wmat(Pj))
    return L, Om, pts, end


def part_b():
    print("\n(b) Theorem 29 (i) along long words, generic kappa (20 digits)")
    mp.mp.dps = 20
    cands = []
    for C in range(2, 14):
        for D in range(-C, 2 * C):
            if gcd(C, D) != 1:
                continue
            A0 = pow(D, -1, C)
            B0 = (A0 * D - 1) // C
            g = ((A0, B0), (C, D))
            ns, _ = word(g)
            if len(ns) - 1 >= 4:
                cands.append((g, ns))
    random.shuffle(cands)
    done = 0
    for g, ns in cands:
        if done >= 5:
            break
        # find x with all moduli at distance >= 0.08 from the real axis and Im(g x) >= 0.02
        best = None
        for xr in [-mp.mpf(g[1][1]) / g[1][0] + d for d in (0.1, 0.2, 0.3, 0.5, 0.8)]:
            for xi in (0.1, 0.2, 0.4, 0.7):
                x = mp.mpc(xr, xi)
                P = c.Pt(0.3, mp.mpc(0.11, 0.07) - x / 2, x)
                pts, end = apply_word(ns, P)
                m = min([abs(mp.im(Q.x)) for Q in pts] + [mp.im(end.x) * 4])
                if best is None or m > best[0]:
                    best = (m, x)
        if best[0] < 0.08:
            continue
        x = best[1]
        a = mp.mpc(0.3, 0.05)
        kap = mp.mpc(0.11, 0.07)
        P = c.Pt(a, kap - x / 2, x)
        t = time.time()
        L, Om, pts, end = cocycle(ns, P)
        lhs = c.frame(end)
        rhs = L * c.frame(P) * Om
        e = c.mnorm(lhs - rhs) / c.mnorm(lhs)
        print("   g = %-18s %d S, x = %-14s min Im of the moduli %.2f: %.1e  [%.0f s]" %
              (str(g), len(ns) - 1, mp.nstr(x, 3), float(best[0]), float(e), time.time() - t))
        done += 1
    # one word nearer the axis, 30 digits
    mp.mp.dps = 30
    g = ((2, 1), (3, 2))
    ns, _ = word(g)
    x = mp.mpc(-0.5, 0.06)
    P = c.Pt(mp.mpc(0.3, 0.05), mp.mpc(0.11, 0.07) - x / 2, x)
    pts, end = apply_word(ns, P)
    t = time.time()
    L, Om, pts, end = cocycle(ns, P)
    e = c.mnorm(c.frame(end) - L * c.frame(P) * Om) / c.mnorm(c.frame(end))
    print("   g = %s at x = %s (moduli %s), 30 digits: %.1e  [%.0f s]" %
          (g, mp.nstr(x, 3), ", ".join(mp.nstr(Q.x, 3) for Q in pts), float(e), time.time() - t))


def part_c():
    print("\n(c) y = -q, g = (1 0; 2 1): Omega_g^ = Omega_gamma M; det Omega_g^ near x = -1/4 (20 digits)")
    mp.mp.dps = 20
    ns, _ = word(((1, 0), (2, 1)))
    w = 0
    for a, x in [(0.3, mp.mpc(0.2, 0.3)), (mp.mpc(0.1, 0.1), mp.mpc(-0.3, 0.4))]:
        a = mp.mpc(a)
        P = c.Pt(a, 0, x)
        L, Om, pts, end = cocycle(ns, P)
        xp = x / (1 + 2 * x)
        ap = a / (1 + 2 * x)
        qp = c.qpow(xp, 1)
        zp = mp.exp(2 * PI * I * ap)
        yp = -qp

        def Ay(zz, yy):
            return mp.matrix([[1, 0, 1 / (zz * qp * yy)], [0, 0, -1 / (zz * qp * yy)], [0, 1, 1 / yy]])

        def Al(zz, yy):
            qy = qp / yy
            r = qy - 1
            return mp.matrix([[1, qy, qy ** 2], [0, -r, -r * qy], [0, r * zz * qp, r * (zz * qp ** 2 / yy - 1)]])
        M = c.inv(Ay(zp / qp, yp)) * Al(zp / qp, yp) * Al(zp, yp / qp)
        Og = c.c3.Omega_series(a, x)
        w = max(w, c.mnorm(Om - Og * M) / c.mnorm(Om))
        # the end point: (z, y) = (z' q', -1/q') at x'
        w = max(w, abs(end.z - zp * qp) + abs(end.y + 1 / qp) + abs(end.x - xp))
    print("   two points: |Omega_g^ - Omega_gamma M| / |Omega_g^| and the end point (z' q', -1/q', x'): %.1e" % float(w))
    # det near -1/4
    def detOm(x):
        P = c.Pt(mp.mpf(0.3), 0, x)
        pts, end = apply_word(ns, P)
        d = mp.mpf(1)
        for Q in pts:
            d /= mp.det(c.Wmat(Q))
        return d
    vals = []
    for eps in (0.04, 0.02, 0.01, 0.005):
        vals.append((eps, abs(detOm(mp.mpc(-0.25 + eps, 0.002)))))
    print("   |det Omega| at x = -1/4 + eps + 0.002i: " + ", ".join("eps=%.3f: %.3e" % (e, float(v)) for e, v in vals) +
          "  (ratios %.2f, %.2f, %.2f; 4 for a double zero)" % tuple(float(vals[i][1] / vals[i + 1][1]) for i in range(3)))
    # winding number around -1/4 on |x + 1/4| = 0.02 (points above and below the axis)
    Npt = 24
    ph = []
    for j in range(Npt + 1):
        x = -0.25 + 0.02 * mp.exp(2 * PI * I * (j + 0.5) / Npt)
        ph.append(mp.arg(detOm(x)))
    wind = 0
    for j in range(Npt):
        dph = ph[j + 1] - ph[j]
        while dph > PI:
            dph -= 2 * PI
        while dph < -PI:
            dph += 2 * PI
        wind += dph
    print("   winding number of det Omega on |x + 1/4| = 0.02 (24 points, both half-planes): %.3f" % float(wind / (2 * PI)))


if __name__ == "__main__":
    part_a()
    print("   [%.0f s]" % (time.time() - T0))
    part_b()
    part_c()
    print("\nrun time %.0f s" % (time.time() - T0))
