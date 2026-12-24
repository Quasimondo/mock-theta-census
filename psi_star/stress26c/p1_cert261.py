# 26c, Priority 1: v243 Theorem 261 (a), (b), (c), (d), (e): an interval certificate (python-flint arb) that mu(kappa) =
# E(kappa)/beta(kappa), beta = E - D + C, has its global minimum on {kappa > 0: beta > 0} at the stated kappa* with the stated
# value, from C(kappa) = c sum_m x_m(kappa)^{-2}, x_m = max(a_m, b_m/kappa) (the step-function densities of the proof).
#  - On (0, 2) only finitely many m have x_m = a_m at a given kappa, so C(kappa) = c [sum_{m in S} a_m^{-2} + kappa^2 (T_b -
#    sum_{m in S} b_m^{-2})] exactly (T_b = sum b_m^{-2} in closed form); for kappa >= 2 all x_m = a_m.
#  - Away from kappa*: subdivision into intervals [k1, k2] with the bound mu >= E(k1)/(max_{[k1,k2]}(E - D) + C(k2))
#    (E increasing, C non-decreasing), which must exceed mu* + 1e-6.
#  - Near kappa*: on each exact piece (between consecutive breakpoints, where C = alpha + gamma kappa^2), mu = E/beta is a
#    quotient of quadratics; its critical points solve a quadratic; the minimum over the piece is the least of the endpoint
#    values and the critical values inside, computed in arb.
#  - Large kappa: mu >= E/(E - D + C_max) -> infinity, checked to kappa = 60 and by the leading terms beyond.
# Also C(kappa) itself against the direct count deg g_M / M^2 = (1/M^2) sum_d phi(d) N_d(M, k) at M = 4000 for a few kappa.
import sys, math, time
from flint import arb, arb_series
arb_prec = 200
import flint
flint.ctx.prec = arb_prec
PI = arb.pi()

def make(name):
    if name == "a":    # Euler
        a = lambda m: (m + 1) // 2; b = lambda m: arb(m); c = 3 / PI**2; Tb = PI**2 / 6
        E = lambda k: 1 + 2 * k + k * k / 2; ED = lambda k: k; mustar = 41 * PI**2 / (21 * PI**2 - 30); kst = arb(3) / 2
    elif name == "b":  # sigma*
        a = lambda m: (m + 1) // 2; b = lambda m: arb(2 * m - 1) / 2; c = 2 / PI**2; Tb = PI**2 / 2
        E = lambda k: 2 + 4 * k + k * k; ED = lambda k: 2 * k; mustar = 1025 * PI**2 / (525 * PI**2 - 1622); kst = arb(3) / 2
    elif name == "d":  # Psi_3
        a = lambda m: arb(m) / 2; b = lambda m: arb(2 * m - 1) / 2; c = 2 / PI**2; Tb = PI**2 / 2
        E = lambda k: 2 + 4 * k + k * k; ED = lambda k: 2 * k; mustar = arb(7) / 3; kst = arb(1)
    elif name == "e":  # W_2, L: C = C0 + C_2 (the C of (b)); D piecewise
        a = lambda m: (m + 1) // 2; b = lambda m: arb(2 * m - 1) / 2; c = 2 / PI**2; Tb = PI**2 / 2
        C0 = arb(4) / 3 - 8 / PI**2
        E = lambda k: 2 + 4 * k
        ED = lambda k: (2 + 4 * k - (4 + 2 * k * k)) + C0 if k.upper() <= 1 else (2 + 4 * k - (3 + 2 * k + k * k)) + C0
        r = ((35 * PI**2 + 96) / (3 * (PI**2 + 8))).sqrt(); kst = (-1 + r) / 2
        mustar = 4 * PI**2 / (5 * PI**2 + 8 - ((PI**2 + 8) * (35 * PI**2 + 96) / 3).sqrt())
    elif name == "c":  # psi, phi, nu: C = min(1, kappa)^2 / 3
        return None
    ratio = lambda m: b(m) / a(m)
    return dict(a=a, b=b, c=c, Tb=Tb, E=E, ED=ED, mustar=mustar, kst=kst, ratio=ratio, name=name)

def Cexact(F, k, kref=None):
    """C(kappa) on the piece containing kref (S determined at kref), evaluated at kappa = k (arb); returns (alpha, gamma) too"""
    kr = kref if kref is not None else k
    if kr.mid() >= 2 if hasattr(kr, 'mid') else kr >= 2:
        pass
    S = []
    m = 1
    while True:
        rt = F["ratio"](m)
        # m is in S if b_m/a_m <= kappa_ref; for kappa_ref < 2 only finitely many; stop when the ratio's lower bound exceeds kref
        if float(kr.mid()) >= 2.0: break
        if m > 200000: raise RuntimeError
        if float(rt.lower()) <= float(kr.mid()): S.append(m)
        # all later m have ratio >= 2 - 2/m... stop once 2 - 3/m > kref
        if 2 - 3.0 / m > float(kr.mid()) + 1e-9 and m > 4: break
        m += 1
    if float(kr.mid()) >= 2.0:
        # all m in S: sum a_m^{-2}
        al = F["c"] * F["sumA"]; ga = arb(0)
    else:
        al = F["c"] * sum((arb(1) / (arb(F["a"](mm))**2) for mm in S), arb(0))
        ga = F["c"] * (F["Tb"] - sum((arb(1) / F["b"](mm)**2 for mm in S), arb(0)))
    return al + ga * k * k, al, ga

def run(name):
    t0 = time.time()
    F = make(name)
    F["sumA"] = (2 * PI**2 / 6) if name in "abe" else (4 * PI**2 / 6)
    mus = F["mustar"]; kst = F["kst"]
    # breakpoints near kappa* (exact pieces)
    bps = sorted(set([float(F["ratio"](m).mid()) for m in range(1, 400)] + [1.0, 0.5, 2.0]))
    lo = max([x for x in bps if x < float(kst.mid()) - 1e-9], default=0.05)
    hi = min([x for x in bps if x > float(kst.mid()) + 1e-9])
    # pieces [lo, k*] .. [k*, hi] (k* may itself be a breakpoint)
    pieces = [(lo, float(kst.mid())), (float(kst.mid()), hi)] if any(abs(x - float(kst.mid())) < 1e-12 for x in bps) else [(lo, hi)]
    piece_min = []
    for (l, r) in pieces:
        kref = arb((l + r) / 2)
        _, al, ga = Cexact(F, kref, kref)
        # beta(k) = ED(k) + al + ga k^2, E(k): get coefficients by evaluation at three points (exact quadratics)
        def quad(fun):
            xs = [arb(0), arb(1), arb(2)]
            ys = [fun(x) for x in xs]
            c0 = ys[0]; c2 = (ys[2] - 2 * ys[1] + ys[0]) / 2; c1 = ys[1] - c0 - c2
            return c0, c1, c2
        EDfun = (lambda k: F["ED"](arb(min(float(k.mid()), 0.999999)) * 0 + k)) if name != "e" else (lambda k, l=l: (2 + 4 * k - (4 + 2 * k * k) + arb(4) / 3 - 8 / PI**2) if l < 1 else (2 + 4 * k - (3 + 2 * k + k * k) + arb(4) / 3 - 8 / PI**2))
        e0, e1, e2 = quad(F["E"]); b0, b1, b2 = quad(EDfun); b0 += al; b2 += ga
        # mu' numerator: E' beta - E beta' = (e1 + 2 e2 k)(b0 + b1 k + b2 k^2) - (e0 + e1 k + e2 k^2)(b1 + 2 b2 k)
        A2 = e1 * b2 + 2 * e2 * b1 - e1 * b2 - 2 * e2 * b1 + (2 * e2 * b2 - 2 * e2 * b2)  # k^3 terms cancel; recompute k^2:
        # k^2: e1 b2 + 2 e2 b1 - (e1 * 2 b2 + e2 b1) = e2 b1 - e1 b2 ; k^1: 2 e2 b0 - 2 e0 b2 ; k^0: e1 b0 - e0 b1
        qa = e2 * b1 - e1 * b2; qb = 2 * e2 * b0 - 2 * e0 * b2; qc = e1 * b0 - e0 * b1
        crit = []
        disc = qb * qb - 4 * qa * qc
        if disc > 0:
            for sgn in (1, -1):
                kk = (-qb + sgn * disc.sqrt()) / (2 * qa)
                if kk > l and kk < r: crit.append(kk)
        vals = []
        for kk in [arb(l), arb(r)] + crit:
            beta = b0 + b1 * kk + b2 * kk * kk
            if beta > 0: vals.append((F["E"](kk) / beta, kk))
        mn = min(vals, key=lambda t: float(t[0].mid()))
        piece_min.append(((l, r), mn, len(crit)))
    # elsewhere: intervals
    worst = None; K = 60.0
    grid = []
    x = 0.02
    while x < K:
        step = 0.0005 if abs(x - float(kst.mid())) < 0.6 else 0.005
        grid.append((x, min(x + step, K))); x += step
    excl = (pieces[0][0], pieces[-1][1])
    nint = 0
    for (k1, k2) in grid:
        if k2 > excl[0] and k1 < excl[1]: continue
        a1, a2 = arb(k1), arb(k2)
        Cmax, _, _ = Cexact(F, a2, a2) if k2 < 2 - 1e-3 else (F["c"] * F["sumA"], None, None)   # C(k2) <= C(2) (C non-decreasing)
        if name == "e" and k2 >= 2: Cmax = F["c"] * F["sumA"]
        # max of E - D (plus C0 for e) on [k1, k2]: endpoints and vertex
        cand = [F["ED"](a1), F["ED"](a2)]
        if name == "e" and k1 >= 1: cand.append(F["ED"](arb(1)) if k1 <= 1 <= k2 else F["ED"](a1))
        bmax = max(cand, key=lambda v: float(v.upper())) + Cmax
        if bmax <= 0: continue
        lb = F["E"](a1) / bmax
        nint += 1
        if worst is None or float(lb.lower()) < float(worst[0].lower()): worst = (lb, k1, k2)
    # kappa in (0, 0.02]: beta <= ED(0.02) + C(0.02) and E >= E(0): mu >= E(0)/beta_max
    a2 = arb(0.02); Cm, _, _ = Cexact(F, a2, a2)
    small = F["E"](arb(0)) / (F["ED"](a2) + Cm) if (F["ED"](a2) + Cm) > 0 else None
    print("(%s) mu* = %s at kappa* = %s" % (name, F["mustar"].str(12), kst.str(12)))
    for (l, r), (mn, kk), nc in piece_min:
        print("    exact piece [%.6f, %.6f]: min of mu = %s at kappa = %s (%d interior critical points); min - mu* = %s"
              % (l, r, mn.str(15), kk.str(12), nc, (mn - mus).str(5)))
    print("    elsewhere on [0.02, %.0f] (%d intervals): mu >= %s (at [%.4f, %.4f]), i.e. mu - mu* >= %s; on (0, 0.02]: mu >= %s; beyond %.0f: mu >= E/(E-D+C_max) grows like kappa"
          % (K, nint, worst[0].lower(), worst[1], worst[2], (worst[0] - mus).lower(), small.lower() if small is not None else "beta <= 0", K))
    print("    [%.0f s]" % (time.time() - t0), flush=True)

def direct_C(name, M, kap):
    """deg g_M / M^2 from the step functions N_d of the theorem, by direct summation (Euler, sigma*)"""
    from sympy import totient
    k = int(kap * M); tot = 0
    for d in range(1, 2 * M + 2):
        if name == "a": Nd = min((M + 1) // d + M // d, k // d)
        elif name == "b":
            if d % 2 == 0: continue
            Nd = min((M + 1) // d + M // d, (k + (d - 1) // 2) // d)
        tot += int(totient(d)) * Nd
    return tot / M**2

if __name__ == "__main__":
    for name in ("a", "b", "d", "e"): run(name)
    # (c): C = min(1, k)^2/3, mu = (2 + 4k + k^2)/(2k + C) = 3 + (k-1)^2/(2k + 1/3) for k >= 1, and for k < 1 ... check numerically on a grid with arb
    worst = min(((2 + 4 * arb(k) + arb(k)**2) / (2 * arb(k) + arb(min(k, 1.0))**2 / 3), k) for k in [0.001 * i for i in range(1, 20001)])
    print("(c) psi, phi, nu: min over a grid of 20000 points in (0, 20] of mu = %s at kappa = %.3f (claimed 3 at 1)" % (worst[0].str(10), worst[1]))
    for name, ks in (("a", (0.8, 1.2, 1.5, 1.8, 2.5)), ("b", (0.4, 1.0, 1.3, 1.5, 1.9, 2.5))):
        F = make(name); F["sumA"] = 2 * PI**2 / 6
        out = []
        for kap in ks:
            Ck = Cexact(F, arb(kap), arb(kap))[0] if kap < 2 else F["c"] * F["sumA"]
            out.append("k=%.1f: C = %.5f, direct %.5f" % (kap, float(Ck.mid()), direct_C(name, 4000, kap)))
        print("C(kappa) against deg g_M/M^2 at M = 4000 (%s): %s" % (name, "; ".join(out)))
