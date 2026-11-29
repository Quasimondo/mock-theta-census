"""Block Y': v35 Lemma L, Theorem Y', Proposition M (meromorphic continuation, the poles y = q^{m+1}).

 (a) the sector: for a grid of kappa around Sigma(x), 'no admissible line for k = 0 at any angle' (scan of 4000
     angles) against the cone condition kappa in Sigma(x); points within 1e-6 of the boundary on both sides;
     the identity h(s_k) - h(-c_b) = Re(e^{i(d - beta)} u)/|b|;
 (b) Theorem Y', k = 0, outside the sector, approaching the boundary along the outward normal (distance 0.3 .. 0.003),
     for several x (Re x < 0, |x| small and large);
 (c) the tails k = 1, 2, 3 and k = -1, -2, inside and outside the sector;
 (d) Proposition M: near the poles y = q^{m+1} (kappa -> (m + 1/2) x + n + 1/2), (kappa - kappa0) * (first row of S_y)
     against the residue predicted from the dual series, and the lower rows against Res nu * I.
"""
import time
import random
import mpmath as mp
import core4 as c

random.seed(35)
T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi


def rhs_Y(P, k):
    b, p, T, wt = P.b, P.p, P.T, P.wt
    Ia = c.kfree_integral(P.a1 / b, P.x)
    Im1 = c.kfree_integral((P.a1 - 1) / b, P.x)
    Jk = c.kernel_integral(P.a1 / b, wt, P.kappa, P.x, k)
    return P.nu() * (Jk - wt * Im1 * c.F2(-T, wt * p, p * p) + wt * p * T * Ia * c.F2(-p * p * T, wt * p, p * p))


def boundary_rays(x):
    """apex and the two extreme generators of the cone (i b, -1, -x)."""
    b = c.sqrtp(x)
    apex = -(x + 1) / 2
    gens = [I * b, mp.mpc(-1), -x]
    # extreme pair: the pair whose cone contains the third generator
    for i, j, kk in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        g1, g2, g3 = gens[i], gens[j], gens[kk]
        M = mp.matrix([[mp.re(g1), mp.re(g2)], [mp.im(g1), mp.im(g2)]])
        sol = mp.lu_solve(M, mp.matrix([mp.re(g3), mp.im(g3)]))
        if sol[0] >= 0 and sol[1] >= 0:
            return apex, g1, g2
    raise RuntimeError


def part_a():
    print("(a) the sector: line search (4000 angles, plus angles 1e-4 .. 1e-15 from both ends) against the cone condition")
    mp.mp.dps = 30
    xs = [mp.mpc(0.5, 0.4), mp.mpc(-0.6, 0.3), mp.mpc(0.05, 0.02), mp.mpc(4, 7), mp.mpc(-3, 0.5), mp.mpc(0.9, 0.05)]
    tot = bad = 0
    nearb = 0
    for x in xs:
        apex, g1, g2 = boundary_rays(x)
        b = c.sqrtp(x)
        beta = mp.arg(b)
        dmax = PI / 2 - abs(beta)
        samples = []
        for _ in range(60):
            samples.append(apex + mp.mpc(random.uniform(-3, 3), random.uniform(-3, 3)) * (1 + abs(x)))
        # near the boundary: on each ray, +- 1e-6 along the normal
        for g in (g1, g2):
            nrm = g * I / abs(g)
            for tpar in (0.1, 1.0, 5.0):
                for sgn in (1, -1):
                    for dd in (1e-3, 1e-6):
                        samples.append(apex + tpar * g + sgn * dd * nrm)
                        nearb += 1
        for kap in samples:
            insec = c.sector_contains(kap, x, 0)
            found = False
            angles = [dmax * j / 4000 for j in range(1, 4000)]
            angles += [dmax * mp.mpf(10) ** (-e) for e in range(4, 16)] + [dmax * (1 - mp.mpf(10) ** (-e)) for e in range(4, 16)]
            for d in angles:
                lo, hi = c.window(kap, x, 0, d)
                if hi > lo:
                    found = True
                    break
            tot += 1
            if found == insec:
                bad += 1
                if bad <= 5:
                    print("   mismatch: x = %s, kappa = %s, in sector %s, line found %s" % (mp.nstr(x, 3), mp.nstr(kap, 8), insec, found))
    print("   %d kappa (%d within 1e-3 or 1e-6 of the boundary) at 6 moduli: mismatches %d" % (tot, nearb, bad))
    # the identity of the proof of Lemma L (i)
    w = 0
    for _ in range(200):
        x = mp.mpc(random.uniform(-2, 2), random.uniform(0.05, 2))
        kap = mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2))
        k = random.randint(-3, 3)
        b = c.sqrtp(x)
        beta = mp.arg(b)
        d = (PI / 2 - abs(beta)) * random.random()
        cb = I * (b + 1 / b) / 2
        lhs = c.height(I * (kap + k * x) / b, d) - c.height(-cb, d)
        u = kap + k * x + (x + 1) / 2
        w = max(w, abs(lhs - mp.re(mp.exp(I * (d - beta)) * u) / abs(b)))
    print("   h(s_k) - h(-c_b) = Re(e^{i(d-beta)} u)/|b| at 200 random points: %.1e" % float(w))
    # monotonicity in k (Lemma L (ii)): admissible for k at angle d => for k + 1
    viol = 0
    for _ in range(300):
        x = mp.mpc(random.uniform(-2, 2), random.uniform(0.05, 2))
        kap = mp.mpc(random.uniform(-3, 3), random.uniform(-3, 3))
        b = c.sqrtp(x)
        d = (PI / 2 - abs(mp.arg(b))) * random.random()
        for k in range(-3, 3):
            lo, hi = c.window(kap, x, k, d)
            lo2, hi2 = c.window(kap, x, k + 1, d)
            if hi > lo and not hi2 > lo2:
                viol += 1
    print("   Lemma L (ii): 1800 (x, kappa, d, k): admissible for k but not k + 1: %d" % viol)


def part_b():
    print("\n(b) Theorem Y', k = 0, outside the sector, along the outward normal of each boundary ray (20 digits)")
    mp.mp.dps = 20
    for a, x in [(0.3, mp.mpc(0.5, 0.4)), (0.2 + 0.1j, mp.mpc(-0.6, 0.3)), (0.4, mp.mpc(0.08, 0.06)), (0.1, mp.mpc(3, 4))]:
        apex, g1, g2 = boundary_rays(x)
        line = "   x = %-14s" % mp.nstr(x, 3)
        worst = 0
        for g, other in ((g1, g2), (g2, g1)):
            nrm = g * I / abs(g)
            if mp.re(nrm * mp.conj(other)) > 0:      # make the normal point away from the cone
                nrm = -nrm
            for dd in (0.3, 0.1, 0.03, 0.01, 0.003):
                kap = apex + 0.7 * g + dd * nrm
                if c.sector_contains(kap, x, 0):
                    line += " [in!]"
                    continue
                P = c.Pt(a, kap - x / 2, x)
                t = time.time()
                try:
                    lhs = c.F2(P.z, P.y, P.q)
                    e = abs(lhs - rhs_Y(P, 0)) / max(abs(lhs), 1)
                    worst = max(worst, e)
                    line += " %.0e" % float(e)
                except Exception as ex:
                    line += " (%s)" % type(ex).__name__
        print(line + "   (distance 0.3 .. 0.003 on both rays; max %.1e)" % float(worst))
    # generic kappa outside the sector, random
    worst = 0
    n = 0
    for _ in range(12):
        x = mp.mpc(random.uniform(-1.5, 1.5), random.uniform(0.1, 1.5))
        kap = mp.mpc(random.uniform(-1.5, 1.5), random.uniform(-1.5, 1.5))
        if c.sector_contains(kap, x, 0):
            continue
        a = mp.mpc(random.uniform(-1, 1), random.uniform(-0.3, 0.3))
        P = c.Pt(a, kap - x / 2, x)
        lhs = c.F2(P.z, P.y, P.q)
        worst = max(worst, abs(lhs - rhs_Y(P, 0)) / max(abs(lhs), 1))
        n += 1
    print("   %d random (a, kappa, x) outside the sector: max %.1e" % (n, float(worst)))


def part_c():
    print("\n(c) the tails k = 1, 2, 3, -1, -2 (20 digits)")
    mp.mp.dps = 20
    cases = [(0.3, mp.mpc(0.5, 0.4), mp.mpc(-1.2, 0.3)), (0.2, mp.mpc(0.5, 0.4), mp.mpc(0.2, 0.12)),
             (0.1 + 0.1j, mp.mpc(-0.5, 0.5), mp.mpc(0.6, -0.4)), (0.35, mp.mpc(0.3, 0.6), mp.mpc(-0.9, -0.5))]
    for a, x, kap in cases:
        P = c.Pt(a, kap - x / 2, x)
        line = "   x = %-12s kappa = %-14s in sector: %-5s" % (mp.nstr(x, 3), mp.nstr(kap, 3), c.sector_contains(kap, x, 0))
        for k in (0, 1, 2, 3, -1, -2):
            if c.sector_contains(kap, x, k) or c.choose_line(kap, x, k) is None:
                line += " k=%d: -" % k
                continue
            lhs = c.tail(P.z, P.y, P.q, k)
            e = abs(lhs - rhs_Y(P, k)) / max(abs(lhs), 1)
            line += " k=%d: %.0e" % (k, float(e))
        print(line)


def part_d():
    print("\n(d) Proposition M: the poles y = q^{m+1}, kappa0 = (m + 1/2) x + n + 1/2 (20 digits)")
    mp.mp.dps = 20
    x = mp.mpc(0.4, 0.5)
    a = mp.mpc(0.3, 0.1)
    for m, n in ((0, 0), (0, 1), (1, 0)):
        k0 = (m + mp.mpf(1) / 2) * x + n + mp.mpf(1) / 2
        line = "   (m, n) = (%d, %d):" % (m, n)
        for eps in (1e-3, 1e-5, 1e-7):
            kap = k0 + eps * mp.exp(I * 0.7)
            P = c.Pt(a, kap - x / 2, x)
            S = c.Sy(P)
            # predicted residue of nu: from (p wt; p^2)_inf, by the limit (kappa - kappa0) nu
            # predicted residue of the first row: Res nu * [wt I((a1-1)/b) F1 - wt p T I(a1/b) F2]  (Theorem Y': nu J = F + ...)
            b, p, T, wt = P.b, P.p, P.T, P.wt
            Ia = c.kfree_integral(P.a1 / b, x)
            Im1 = c.kfree_integral((P.a1 - 1) / b, x)
            br = wt * Im1 * c.F2(-T, wt * p, p * p) - wt * p * T * Ia * c.F2(-p * p * T, wt * p, p * p)
            res_pred = eps * P.nu() * br          # (kappa - kappa0) * (pole part predicted by the dual series)
            res_quad = eps * S[0, 1]              # (kappa - kappa0) * (first row from the kernel integral)
            res_low = eps * S[1, 1] / (eps * P.nu() * Ia)
            line += "  eps=%.0e: |res| %.2e, quad/series - 1 = %.0e, lower %.0e;" % (eps, float(abs(res_quad)), float(abs(res_quad / res_pred - 1)),
                                                                              float(abs(res_low - 1)))
        print(line)
    print("   (the residue tends to a constant: a simple pole, and its value is the one of the dual series)")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    print("\nrun time %.0f s" % (time.time() - T0))
