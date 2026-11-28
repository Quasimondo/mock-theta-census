"""Block T23: v32 Theorem 23, Omega_gamma = S(a, x+1)^{-1} S^c(a', x'-1).

 (a) the word gamma = T S T^2 S T (sign included) and its points, exactly (sympy);
 (b) J~(-a'; x'-1) = E J~(a; x+1) by series, densely including near the axis and |x| large;
 (c) the branch identity sqrt(x'-1)/sqrt(x+1) = i (1+2x)^{-1/2}, principal roots, on a dense grid of the
     upper half-plane (near the negative axis, near -1/2 and -1, |x| up to 1e4), and where it fails off it;
     the exponent identities and C_T diag(1,d,-d) C_T = diag(1, i d, -i d) (sympy); i d = lambda numerically;
 (d) the domain: x+1 in (-inf, 0] iff x <= -1, x'-1 in [0, inf) iff -1 <= x < -1/2 (sympy and sampling);
 (e) Omega3 against the series above the axis, against Omega1 / Omega2 where they are accurate, near the
     boundary from both sides (first row by quadrature at moderate distance, the 2x2 block by series down
     to distance 1e-3), near -1, near -1/2, |x| large;
 (f) holomorphy at 0: mean values over |x| = r for several r, against Omega(0) computed independently from
     S(a, 1) as a mean of S over a circle around x = 1; negative Fourier modes; Taylor coefficients at 0 and
     their growth (radius of convergence).
Run:  python3 t23.py
"""
import time
import random
import sympy as sp
import mpmath as mp
import core3 as c

random.seed(23)
T0 = time.time()
I = mp.mpc(0, 1)
Tm = sp.Matrix([[1, 1], [0, 1]])
Sm = sp.Matrix([[0, -1], [1, 0]])


def act(g, a, x):
    A, B, C, D = g[0, 0], g[0, 1], g[1, 0], g[1, 1]
    return a / (C * x + D), (A * x + B) / (C * x + D)


def part_a():
    print("(a) the word")
    W = Tm * Sm * Tm ** 2 * Sm * Tm
    print("   T S T^2 S T =", W.tolist(), "(gamma = [[1,0],[2,1]]: equal with sign: %s)" % (W == sp.Matrix([[1, 0], [2, 1]])))
    a, x = sp.symbols('a x')
    P = (a, x)
    seq = []
    for g, nm in [(Tm, 'T'), (Sm, 'S'), (Tm ** 2, 'T^2'), (Sm, 'S'), (Tm, 'T')]:
        P = tuple(sp.simplify(v) for v in act(g, *P))
        seq.append((nm, P))
    xp, ap = x / (1 + 2 * x), a / (1 + 2 * x)
    print("   points:", "; ".join("%s -> (%s, %s)" % (nm, sp.simplify(p[0]), sp.simplify(p[1])) for nm, p in seq))
    print("   final point == (a', x'):", sp.simplify(seq[-1][1][0] - ap) == 0 and sp.simplify(seq[-1][1][1] - xp) == 0)
    # S^{-1} (a', x'-1) = (T^2 S)(a, x+1): the second S is the (S_-) move at (a', x'-1)
    Sinv = Sm.inv()
    lhs = act(Sinv, ap, xp - 1)
    rhs = act(Tm ** 2 * Sm, a, x + 1)
    print("   S^{-1}(a', x'-1) == T^2 S (a, x+1):", all(sp.simplify(l - r) == 0 for l, r in zip(lhs, rhs)))
    print("   x'-1 + (x+1)/(2x+1) =", sp.simplify(xp - 1 + (x + 1) / (2 * x + 1)), "; Im(x'-1) = Im x / |1+2x|^2 > 0 for Im x > 0"
          " (x'-1 is a real Moebius image of x)")


def part_b():
    print("\n(b) J~(-a'; x'-1) = E J~(a; x+1) by series (30 digits)")
    mp.mp.dps = 30
    worst = 0
    pts = [(0.3, 0.2 + 0.3j), (0.1 + 0.4j, -0.45 + 0.05j), (0.7, -0.9 + 0.02j), (0.25, -0.55 + 0.01j), (0.4, 3 + 2j),
           (-0.2 + 0.1j, -1.05 + 0.03j), (0.5, 0.01j + 0.02)]
    for a, x in pts:
        a, x = mp.mpc(a), mp.mpc(x)
        xp, ap = x / (1 + 2 * x), a / (1 + 2 * x)
        L = c.Jdual(-ap, xp - 1)
        R = c.Emat * c.Jdual(a, x + 1)
        e = c.mnorm(L - R) / c.mnorm(R)
        worst = max(worst, e)
    print("   %d points (incl. x near -0.55, -0.9, -1.05, 0 and |x| = 3.6): max relative %.1e" % (len(pts), float(worst)))


def part_c():
    print("\n(c) the branch identity sqrt(x'-1)/sqrt(x+1) = i (1+2x)^{-1/2} (principal roots)")
    mp.mp.dps = 30
    worst = 0
    n = 0
    fails_lower = 0
    lower = 0
    re_list = [-1e4, -100, -10, -3, -1.5] + [-1 + k * 0.05 for k in range(0, 41)] + [1.5, 3, 10, 100, 1e4]
    re_list += [-1 + 1e-9, -1 - 1e-9, -0.5 + 1e-9, -0.5 - 1e-9]
    im_list = [10 ** e for e in range(-12, 5)]
    for xr in re_list:
        for xi in im_list:
            for sgn in (1, -1):
                x = mp.mpc(xr, sgn * xi)
                xp = x / (1 + 2 * x)
                lhs = mp.sqrt(xp - 1) / mp.sqrt(x + 1)
                rhs = I * mp.power(1 + 2 * x, -mp.mpf(1) / 2)
                e = abs(lhs - rhs) / abs(rhs)
                if sgn == 1:
                    worst = max(worst, e)
                    n += 1
                else:
                    lower += 1
                    if e > 1e-20:
                        fails_lower += 1
    print("   upper half-plane, %d points (Re x from -1e4 to 1e4 incl. -1 +- 1e-9, -1/2 +- 1e-9; Im x from 1e-12 to 1e4):"
          " max relative error %.1e" % (n, float(worst)))
    print("   lower half-plane (not needed by the proof): the identity fails at %d of %d points (sign flips to -i)" % (fails_lower, lower))
    x, a = sp.symbols('x a')
    xp, ap = x / (1 + 2 * x), a / (1 + 2 * x)
    X1, X2 = x + 1, xp - 1
    print("   sympy: X1 - X2 - (2 x x' + 2) =", sp.simplify(X1 - X2 - 2 * x * xp - 2), "; 1/X1 - 1/X2 - 2 =", sp.simplify(1 / X1 - 1 / X2 - 2),
          "; a^2/X1 - a'^2/X2 - 2 a a' =", sp.simplify(a ** 2 / X1 - ap ** 2 / X2 - 2 * a * ap), "; -a'/X2 - a/X1 =",
          sp.simplify(-ap / X2 - a / X1), "; -1/X2 - (-1/X1 + 2) =", sp.simplify(-1 / X2 - (-1 / X1 + 2)))
    d = sp.Symbol('d')
    al, be = (1 + sp.I) / 2, (1 - sp.I) / 2
    CTm = sp.Matrix([[1, 0, 0], [0, al, be], [0, be, al]])
    M = sp.simplify(CTm * sp.diag(1, d, -d) * CTm)
    print("   C_T diag(1,d,-d) C_T =", M.tolist())
    worst = 0
    for _ in range(200):
        xx = mp.mpc(random.uniform(-3, 3), 10 ** random.uniform(-6, 1))
        aa = mp.mpc(random.uniform(-2, 2), random.uniform(-1, 1))
        xp_, ap_ = xx / (1 + 2 * xx), aa / (1 + 2 * xx)
        dd = c.delta(aa, xx + 1) / c.delta(ap_, xp_ - 1)
        worst = max(worst, abs(I * dd / c.lam_formula(aa, xx) - 1))
    print("   i d / lambda - 1 at 200 random points (Im x from 1e-6 to 10, |Re a| <= 2): max %.1e" % float(worst))


def part_d():
    print("\n(d) the domain")
    x = sp.Symbol('x', real=True)
    s1 = sp.solveset(x + 1 <= 0, x, sp.S.Reals)
    s2 = sp.solveset(-(x + 1) / (2 * x + 1) >= 0, x, sp.S.Reals)
    print("   {x real: x+1 <= 0} =", s1, "; {x real: x'-1 >= 0} =", s2, "; union =", sp.Union(s1, s2))
    bad = 0
    for _ in range(20000):
        xr = random.uniform(-5, 3)
        X1 = xr + 1
        X2 = -(xr + 1) / (2 * xr + 1)
        excluded = X1 <= 0 or X2 >= 0
        if excluded != (xr <= -0.5):
            bad += 1
    print("   20000 random real x in [-5, 3]: excluded by the two cuts iff x <= -1/2: %d exceptions" % bad)


def part_e():
    print("\n(e) Omega3 against the other formulas (22 digits; first row by quadrature, block also by series)")
    mp.mp.dps = 22
    a = mp.mpc(0.3, 0.05)
    rows = []
    # above the axis: series
    for x in [0.3 + 0.2j, -0.15 + 0.1j, 0.05 + 0.05j, -0.05 + 0.03j, -0.4 + 0.05j, -0.55 + 0.05j, -0.7 + 0.1j,
              -1.0 + 0.1j, -1.2 + 0.1j, -2.5 + 0.3j, 4 + 3j, -0.45 + 0.01j, -0.6 + 0.02j]:
        x = mp.mpc(x)
        t = time.time()
        O3 = c.Omega3(a, x)
        Os = c.Omega_series(a, x)
        rows.append(("series", x, c.mnorm(O3 - Os) / max(1, c.mnorm(Os)), c.mnorm(Os), time.time() - t))
    for nm, x, e, sz, tt in rows:
        print("   x = %-22s |Omega3 - %s| / max(1,|Omega|) = %.1e  (|Omega| = %.1e, %.0f s)" % (mp.nstr(x, 4), nm, float(e), float(sz), tt))
    # below: Omega1 (and Omega2 where Re x < 0 and away from both axes)
    print("   below the axis:")
    for x in [0.3 - 0.2j, 0.5 - 0.3j, -0.2 - 0.3j, -0.4 - 0.15j, -0.6 - 0.2j, -0.8 - 0.3j, -1.0 - 0.2j, -1.5 - 0.4j, 0.05 - 0.05j]:
        x = mp.mpc(x)
        t = time.time()
        O3 = c.Omega3(a, x)
        O1 = c.Omega1(a, x)
        line = "   x = %-22s |Omega3 - Omega1| = %.1e" % (mp.nstr(x, 4), float(c.mnorm(O3 - O1) / max(1, c.mnorm(O1))))
        if mp.re(x) < 0 and mp.re(x) > -0.5:
            O2 = c.Omega2(a, x)
            line += ", |Omega3 - Omega2| = %.1e" % float(c.mnorm(O3 - O2) / max(1, c.mnorm(O2)))
        print(line + "  (|Omega| = %.1e, %.0f s)" % (float(c.mnorm(O3)), time.time() - t))
    # on the interval (-1/2, 0) and the positive axis, approached from both sides: Omega3 is continuous
    print("   continuity across (-1/2, 0) and (0, inf) (Omega3 at x0 +- i eps, eps = 0.02, 0.01, 0.005):")
    for x0 in [-0.4, -0.25, -0.1, 0.3, 1.0]:
        line = "   x0 = %5.2f:" % x0
        for eps in [0.02, 0.01, 0.005]:
            Ou = c.Omega3(a, mp.mpc(x0, eps))
            Od = c.Omega3(a, mp.mpc(x0, -eps))
            line += " %.2e" % float(c.mnorm(Ou - Od))
        print(line + "  (should fall like eps)")
    # the block by series both sides of the cut (-inf, -1/2] and of (-1/2, 0)
    print("   2x2 block of Omega3 by series, jump |Omega(x0 + i eps) - Omega(x0 - i eps)| (25 digits after cancellation):")
    mp.mp.dps = 30
    for x0 in [-0.3, -0.45, -0.55, -0.7, -0.97, -1.3, -2.2]:
        line = "   x0 = %5.2f:" % x0
        for eps in [0.01, 0.003, 0.001]:
            o3u = c.auto_prec(lambda: c.Omega3_block_series(a, mp.mpc(x0, eps)), target=25)
            o3d = c.auto_prec(lambda: c.Omega3_block_series(a, mp.mpc(x0, -eps)), target=25)
            line += " %.2e" % float(c.mnorm(o3u - o3d))
        print(line)
    # series block vs quadrature block and vs J-frame block above, near the cut
    w = 0
    for x in [-0.6 + 0.01j, -0.9 + 0.003j, -1.2 + 0.001j]:
        x = mp.mpc(x)
        o3 = c.Omega3_block_series(a, x)
        os_ = c.Omega_series_block(a, x)
        w = max(w, c.mnorm(o3 - os_) / c.mnorm(os_))
    print("   block of Omega3 (series form) against J^{-1} Lam^{-1} J' near the cut (Im x = 0.01 .. 0.001): %.1e" % float(w))


def circle_vals(a, r, N, x0=0, f=None):
    f = f or (lambda xx: c.Omega3(a, xx))
    vals = []
    for j in range(N):
        th = 2 * mp.pi * (j + mp.mpf(1) / 2) / N
        vals.append(f(x0 + r * mp.exp(I * th)))
    return vals


def fourier(vals, r, k, i, j):
    N = len(vals)
    s = 0
    for jj, v in enumerate(vals):
        th = 2 * mp.pi * (jj + mp.mpf(1) / 2) / N
        s += v[i, j] * mp.exp(-I * k * th)
    return s / N / r ** k


def part_f():
    print("\n(f) holomorphy at x = 0")
    mp.mp.dps = 22
    a = mp.mpc(0.3)
    # Omega(0) independently: S(a, 1) and S(-a, 1) as means over |x - 1| = 0.2 (S is holomorphic at 1)
    t = time.time()
    S1 = [c.Smat(a, xx) for xx in [1 + 0.2 * mp.exp(I * 2 * mp.pi * (j + 0.5) / 24) for j in range(24)]]
    S1m = sum(S1, mp.zeros(3, 3)) / 24
    Sm1 = [c.Smat(-mp.conj(a), xx) for xx in [1 + 0.2 * mp.exp(I * 2 * mp.pi * (j + 0.5) / 24) for j in range(24)]]
    Sm1m = (sum(Sm1, mp.zeros(3, 3)) / 24).apply(mp.conj)
    O0 = c.inv(S1m) * Sm1m
    print("   Omega(0.3, 0) = S(a,1)^{-1} conj S(-a,1) with S(.,1) from 24-point means over |x-1| = 0.2: first row (1, %s, %s)  [%.0f s]"
          % (mp.nstr(O0[0, 1], 12), mp.nstr(O0[0, 2], 12), time.time() - t))
    print("   v32 table: (1, 0.4612731569 - 0.3395605587i, 0.0197242516 + 0.4838433601i)")
    for r, N in [(0.1, 24), (0.25, 32), (0.4, 48), (0.4, 128)]:
        t = time.time()
        vals = circle_vals(a, r, N)
        mean = sum(vals, mp.zeros(3, 3)) / N
        neg = max(abs(fourier(vals, r, -k, i, j)) * r ** k for k in range(1, 6) for i in range(3) for j in range(3))
        pos = max(abs(fourier(vals, r, 1, i, j)) * r for i in range(3) for j in range(3))
        print("   |x| = %.2f, %d points: |mean - Omega(0)| = %.1e; max |negative modes k = 1..5| (times r^k) = %.1e"
              " (mode 1 times r: %.1e)  [%.0f s]" % (r, N, float(c.mnorm(mean - O0)), float(neg), float(pos), time.time() - t))
    # Taylor coefficients at 0 from |x| = 0.4 with 96 points, 25 digits
    mp.mp.dps = 25
    r, N = mp.mpf(0.4), 96
    t = time.time()
    vals = circle_vals(a, r, N)
    print("   Taylor coefficients of Omega_12, Omega_22 at 0 (from 96 points on |x| = 0.4)  [%.0f s]" % (time.time() - t))
    for (i, j) in [(0, 1), (1, 1), (2, 2)]:
        cks = [fourier(vals, r, k, i, j) for k in range(0, 61)]
        s = "   Omega_%d%d: |c_k|^{1/k} at k = 10, 20, 30, 40, 50, 60:" % (i + 1, j + 1)
        s += " ".join(" %.4f" % float(abs(cks[k]) ** (mp.mpf(1) / k)) for k in (10, 20, 30, 40, 50, 60))
        s += ";  arg(c_{k+1}/c_k)/pi at k = 50..54:" + " ".join(" %.3f" % float(mp.arg(cks[k + 1] / cks[k]) / mp.pi) for k in range(50, 55))
        print(s)
        # aliasing check: the k-th coefficient from N = 96 vs from the first 48 points (every other)
    print("   (1/R = 2 for radius 1/2; arg ratio near +-1 means the singularity sits on the negative axis)")


def part_g():
    print("\n(g) the radius of convergence at 0, from 256 points on |x| = 0.45 (20 digits), a = 0.3")
    mp.mp.dps = 20
    a = mp.mpc(0.3)
    r, N = mp.mpf(0.45), 256
    t = time.time()
    vals = circle_vals(a, r, N)
    print("   [%.0f s]" % (time.time() - t))
    import math
    for (i, j) in [(0, 1), (1, 1), (2, 2)]:
        ks = list(range(10, 161, 10))
        cks = {k: fourier(vals, r, k, i, j) for k in range(0, 162)}
        print("   Omega_%d%d: |c_k|^{1/k}, k = 10..160 step 10: %s" % (i + 1, j + 1, " ".join("%.3f" % float(abs(cks[k]) ** (mp.mpf(1) / k)) for k in ks)))
        # fit log|c_k| = k log R^{-1} + A sqrt(k) + B log k + C over k = 40..160
        import numpy as np
        kk = np.arange(40, 161)
        y = np.array([float(mp.log(abs(cks[k]))) for k in kk])
        M = np.vstack([kk, np.sqrt(kk), np.log(kk), np.ones_like(kk, dtype=float)]).T
        sol, res, *_ = np.linalg.lstsq(M, y, rcond=None)
        M2 = np.vstack([kk, np.log(kk), np.ones_like(kk, dtype=float)]).T
        sol2, res2, *_ = np.linalg.lstsq(M2, y, rcond=None)
        print("      fit log|c_k| = k s + A sqrt k + B log k + C: 1/R = e^s = %.4f (A = %.2f, rms %.2e);"
              " without sqrt k: 1/R = %.4f (rms %.2e)" % (math.exp(sol[0]), sol[1], math.sqrt(res[0] / len(kk)) if len(res) else 0,
                                                            math.exp(sol2[0]), math.sqrt(res2[0] / len(kk)) if len(res2) else 0))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    part_f()
    part_g()
    print("\nrun time %.0f s" % (time.time() - T0))
