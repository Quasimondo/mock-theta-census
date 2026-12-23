"""Round 23a, Priority 1: the volume rule with one bound (v252 Thm 279, v255 Thm 284, v262 Cor 129, v263 Cor 130, 131,
v255 Cor 116, v256 Cor 117), from the exact sums (vr.py). No state integral.
 a  r = |Y/Pi - 1| against B = 1/X + |W| e^{-2 kappa} + X^{-1/2} e^{-kappa}: the ratio r/B on a in {0.01 ... 0.99}, X = 50 ... 801
 b  K(a): X (Y - triv)/Pi - X, Richardson on X = 400, 800 (same parity), against -pi i (W+1)(20W^2+9W+2)/(6(2W+1)^3),
    where the decaying term is below 1e-8 of 1/X
 c  the layers a = c/X and a = 1 - c/X, c = 0.05, 0.5, 2, 5, both parities, X = 100 ... 1601: r against phi^{1-2c},
    phi^{-1-2c}; the limit by a fit r = r_inf + d X^{-1/2}, then the exponent from the fitted r_inf
"""
import sys, time
import mpmath as mp
from mpmath import mpf
from vr import Y, Pi, saddle, bound_terms, trivial, PHI, Vol

mp.mp.dps = 30
T0 = time.time()
pr = lambda *a: print(*a, flush=True)


def K_formula(a):
    z, W = saddle(a)
    return -mp.pi * 1j * (W + 1) * (20 * W ** 2 + 9 * W + 2) / (6 * (2 * W + 1) ** 3)


def block_a():
    pr("-- a: r/B, B = 1/X + |W|e^{-2k} + X^{-1/2}e^{-k} --")
    AS = ["0.002", "0.01", "0.05", "0.1", "0.3", "0.5", "0.7", "0.9", "0.95", "0.99", "0.998"]
    XS = [50, 51, 100, 101, 200, 201, 400, 401, 800, 801]
    worst = 0
    for a in AS:
        row = []
        for X in XS:
            y = Y(a, X); p = Pi(a, X)
            r = abs(y / p - 1)
            t1, t2, t3, k = bound_terms(a, X)
            q = r / (t1 + t2 + t3)
            row.append(float(q)); worst = max(worst, q)
        pr("  a = %-6s ratios X = %s: %s" % (a, XS, " ".join("%.2f" % v for v in row)))
    pr("  max ratio over the grid: %.3f   [%.0f s]" % (float(worst), time.time() - T0))


def block_b():
    pr("-- b: K(a) by Richardson from the exact sums --")
    for a in ["0.15", "0.2", "0.3", "0.441", "0.5", "0.6", "0.7", "0.85", "0.9"]:
        out = []
        for par in (0, 1):
            vals = []
            for X in (400 + par, 800 + par):
                y = Y(a, X); p = Pi(a, X)
                vals.append(X * ((y - trivial(a, X)) / p - 1))
            out.append(2 * vals[1] - vals[0])
        Kf = K_formula(a)
        t1, t2, t3, k = bound_terms(a, 400)
        pr("  a = %-5s K formula %s; Richardson even %s (diff %.1e), odd %s (diff %.1e); 400|W|e^{-2k} = %.0e" % (
            a, mp.nstr(Kf, 8), mp.nstr(out[0], 8), float(abs(out[0] - Kf)), mp.nstr(out[1], 8), float(abs(out[1] - Kf)),
            float(400 * t2)))
    pr("  K(0+) = -11 pi i/30 = %s; K at a = 1e-6: %s, at 1 - 1e-6: %s; max |K| on a grid of 2000: %s   [%.0f s]" % (
        mp.nstr(-11 * mp.pi * 1j / 30, 8), mp.nstr(K_formula("1e-6"), 8), mp.nstr(K_formula(1 - mpf("1e-6")), 8),
        mp.nstr(max(abs(K_formula(mpf(i) / 2000)) for i in range(1, 2000)), 6), time.time() - T0))


def block_c():
    pr("-- c: the layers --")
    XS = [100, 200, 400, 800, 1600]
    for side in ("0", "1"):
        for c in ["0.05", "0.5", "2", "5"]:
            c_ = mpf(c)
            claim = PHI ** (1 - 2 * c_) if side == "0" else PHI ** (-1 - 2 * c_)
            for par in (0, 1):
                rs = []
                for X0 in XS:
                    X = X0 + par
                    a = c_ / X if side == "0" else 1 - c_ / X
                    rs.append(abs(Y(a, X, dps=40 + X // 8) / Pi(a, X) - 1))
                # fit r = r_inf + d/sqrt(X) on the last three
                A = mp.matrix([[1, 1 / mp.sqrt(X0 + par)] for X0 in XS[-3:]])
                sol = mp.lu_solve(A, mp.matrix(rs[-3:])) if False else mp.qr_solve(A, mp.matrix(rs[-3:]))[0]
                pr("  a = %s%s/X, %s X: r = %s; fit r_inf = %s, claim %s (ratio %.4f)   [%.0f s]" % (
                    "" if side == "0" else "1 - ", c, "even" if par == 0 else "odd",
                    " ".join("%.5f" % float(v) for v in rs), mp.nstr(sol[0], 6), mp.nstr(claim, 6), float(sol[0] / claim),
                    time.time() - T0))


def block_c2():
    """the layers with the trivial value subtracted: r' = |(Y - triv)/Pi - 1| (Theorems 294-296 say the kernel term is
    triv + O(1/X) uniformly up to a = c/X and a = 1 - c/X); r' should tend to phi^{1-2c} (resp. phi^{-1-2c}) like 1/X"""
    pr("-- c2: the layers, trivial value subtracted; X (r' - claim) should stay bounded --")
    XS = [100, 200, 400, 800, 1600, 3200]
    for side in ("0", "1"):
        for c in ["0.05", "0.5", "2", "5"]:
            c_ = mpf(c)
            claim = PHI ** (1 - 2 * c_) if side == "0" else PHI ** (-1 - 2 * c_)
            for par in (0, 1):
                rs = []; ds = []
                for X0 in XS:
                    X = X0 + par
                    a = c_ / X if side == "0" else 1 - c_ / X
                    r = abs((Y(a, X, dps=40 + X // 8) - trivial(a, X)) / Pi(a, X) - 1)
                    rs.append(r); ds.append(X * (r - claim))
                pr("  a = %s%s/X, %s: r' = %s; claim %s; X (r' - claim) = %s   [%.0f s]" % (
                    "" if side == "0" else "1 - ", c, "even" if par == 0 else "odd", " ".join("%.6f" % float(v) for v in rs),
                    mp.nstr(claim, 6), " ".join("%.3f" % float(v) for v in ds), time.time() - T0))


def block_scan():
    """sup over a of r/B on a fine grid, X = 20 ... 801, including a = 1e-4 ... and 1 - 1e-4"""
    pr("-- scan: sup_a r/B on a fine grid --")
    grid = [mpf(i) / 500 for i in range(1, 500)] + [mpf(10) ** -k for k in (3, 4, 5)] + [1 - mpf(10) ** -k for k in (3, 4, 5)]
    for X in (10, 11, 20, 21, 50, 51, 100, 101, 200, 201, 400, 401, 801):
        best = (0, None)
        for a in grid:
            t1, t2, t3, k = bound_terms(a, X)
            q = abs(Y(a, X) / Pi(a, X) - 1) / (t1 + t2 + t3)
            if q > best[0]:
                best = (q, a)
        pr("  X = %4d: sup r/B = %.3f at a = %s   [%.0f s]" % (X, float(best[0]), mp.nstr(best[1], 5), time.time() - T0))


if __name__ == "__main__":
    sel = sys.argv[1:] or ["a", "b", "c"]
    pr("== 23a.1 the volume rule from the exact sums ==")
    for s in sel:
        dict(a=block_a, b=block_b, c=block_c, scan=block_scan, c2=block_c2)[s]()
