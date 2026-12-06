"""Round 16b, block 1: Theorem 121 (v110) at small angles, route (b) of the brief: quadrature on Gamma(d1, d2) itself.

Own code. F and G_k in 128-bit flint arithmetic (fsol.py, checked against the mpmath versions sol.py and my round 14a
core14a.Setup.F to 10^-29). Gamma(d1, d2): the rays y0 + r e^{i theta}, theta = pi/2 + beta (sign -) and pi/2 - beta
(sign +), y0 = c_b - i(d1 b + d2/b), beta = arg b; their directions are exactly ib and i/b, so the cone is
y0 + {s ib + t i/b : s, t >= 0}, and a pole c_b + w_k + i(mb + n/b) lies inside iff m + d1 + a_k >= 0 and n + d2 + c_k >= 0.
Quadrature: Gauss-Legendre with 20 and 30 nodes on every piece. Along the right ray (direction i/b) z(y) is periodic,
along the left ray (direction ib) z -> z/Q per period |b|; the pole rows are periodic along both. So the pieces are one
period's pattern repeated: length at most min(0.1, period/8), graded (d, 2d, 4d, ... 0.1) around every row at
distance d < 0.1; G is evaluated on one period (right ray) or two (left ray, then by L_{-1}G = 1, which is contracting
in that direction). The distance of every
pole within 1 of the contour is reported (the minimum). R(u): Theorem 120's closed form with E, O replaced by the rule sums
(lattice values u_{-m}: u_0, u_1 from the double sums of Theorem 94 (b), the others by the three-term relation).
C_k: 2 pi i sum F(p) Res G_k over c_b + w_k + Lambda_+; Res G_k depends on m only (G_k has the period i/b), one circle
per m (radius 0.3 x the distance to the next pole of G_k, 40 nodes; 30 nodes on the first six as a check).
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress14a"))
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, omega_EO, e as ee
from fsol import FastF, FastG, to_acb, to_mp
from flint import acb
from lat import lattice

mp.mp.dps = 32
I = mpc(0, 1); PI = mp.pi
T0 = time.time()
GL = {}


def gl_nodes(n):
    if n not in GL:
        xs, ws = [], []
        for i in range(1, n + 1):
            # Newton on P_n
            x0 = mp.cos(PI * (i - mpf(1) / 4) / (n + mpf(1) / 2))
            for _ in range(100):
                p0, p1 = mpf(1), x0
                for k in range(2, n + 1):
                    p0, p1 = p1, ((2 * k - 1) * x0 * p1 - (k - 1) * p0) / k
                dp = n * (x0 * p1 - p0) / (x0 * x0 - 1)
                dx = p1 / dp
                x0 -= dx
                if abs(dx) < mpf(10) ** -40:
                    break
            xs.append(x0); ws.append(2 / ((1 - x0 * x0) * dp * dp))
        GL[n] = [(to_acb(a), to_acb(w)) for a, w in zip(xs, ws)]
    return GL[n]


def R_rule(x, u):
    S = Setup(x)
    Q = ee(S.x); b, cb = S.b, S.cb
    lq = -mp.log(abs(Q))
    # m-range
    M = int(2 * mp.sqrt((80 + 3 * mp.log(10) * 10) / lq) + 10 / lq) + 20
    with mp.workdps(60):
        u0 = lattice(Q, 0, 70)[0]; u1 = lattice(Q, 1, 70)[0]
    with mp.workdps(60 + M):
        Qh = mpc(Q)
        us = {0: mpc(u0), 1: mpc(u1)}
        for j in range(-1, -M - 1, -1):
            us[j] = Qh ** (-j) * (us[j + 2] - 1 + Qh ** (j + 1) * us[j + 1])
    Y = I * ee(S.x / 4) * mp.exp(-2 * PI * u * b)
    Yt = -I * ee(S.xt / 4) * mp.exp(-2 * PI * u / b)
    Et, Ot = omega_EO(Yt, S.xt)
    Er = Or = mpc(0); p = mpc(1); big = mpf(0)
    for m in range(0, M):
        if m:
            p *= 1 - Q ** m
        t = ee(S.x * m * m / 4) * Y ** m * us[-m] / p
        big = max(big, abs(t))
        if m % 2 == 0:
            Er += t
        else:
            Or += t
    pref = -I * b * mp.exp(-PI * I * cb ** 2 / 2 + 2 * PI * I * u * cb) * S.eta_ratio
    check = abs(us[-3] - lattice(Q, -3, 60)[0]) / abs(us[-3])
    return pref * (Er * Et + Er * Ot + Or * Et - Or * Ot), M, abs(t) / big, check


def ray_pattern(x, y0, th, P, R, rows):
    """breakpoints on [0, R] for a ray of direction e^{i th} whose pole rows repeat with period P along the ray:
    rows = list of (offset of the projection mod P, perpendicular distance). Pieces are at most min(0.1, P/8) long,
    and graded (d, 2d, 4d, ... up to 0.1) around every projection with distance d < 0.1."""
    pat = set([mpf(0)])
    h = min(mpf("0.1"), P / 8)
    k = 1
    while k * h < P:
        pat.add(k * h); k += 1
    for off, d in rows:
        off = off % P
        pat.add(off)
        if d < mpf("0.1"):
            g = max(d, mpf("1e-4"))
            while g < mpf("0.1"):
                pat.add((off + g) % P); pat.add((off - g) % P)
                g *= 2
    pat = sorted(pat)
    pts = []
    kmax = int(R / P) + 1
    for kk in range(0, kmax + 1):
        for v in pat:
            r = v + kk * P
            if r <= R:
                pts.append((r, kk, v))
    pts.append((R, None, None))
    return pts


def ray_integral(FF, GG, x, y0, th, P, R, rows, kind, nodes_list=(20, 30)):
    """integral of F G along y0 + r e^{i th}, r in [0, R]. kind 'per': z(y + P e^{i th}) = z(y) (G periodic);
    kind 'rec': z(y + P e^{i th}) = z(y)/Q, G from two periods by the equation L_{-1} G = 1 (stable in this direction)."""
    e = mp.exp(I * th)
    pts = ray_pattern(x, y0, th, P, R, rows)
    ea = to_acb(e); y0a = to_acb(y0)
    Qa = to_acb(ee(mpc(x)))
    out = {}
    for nn in nodes_list:
        nodes = gl_nodes(nn)
        cacheG = {}
        tot = acb(0)
        for (a_, ka, va), (b_, kb, vb) in zip(pts[:-1], pts[1:]):
            if b_ - a_ < mpf("1e-7"):
                continue
            # local position within the period of the left end
            h = (b_ - a_) / 2; c = (a_ + b_) / 2
            for j, (xn, wn) in enumerate(nodes):
                r = c + h * mp.re(to_mp(xn))
                y = y0a + to_acb(r) * ea
                kk = int(mp.floor(r / P)); rloc = r - kk * P
                key = (mp.nstr(rloc, 25))
                if kind == "per":
                    if key not in cacheG:
                        cacheG[key] = GG.Gy(y0a + to_acb(rloc) * ea)
                    g = cacheG[key]
                else:
                    if key not in cacheG:
                        z0 = -(-2 * GG.pi * GG.bb * (y0a + to_acb(rloc) * ea - GG.cb)).exp()
                        cacheG[key] = [(z0, GG.G(z0)), (z0 / Qa, GG.G(z0 / Qa))]
                    lst = cacheG[key]
                    while len(lst) <= kk:
                        (zn, gn), (zn1, gn1) = lst[-2], lst[-1]
                        lst.append((zn1 / Qa, (Qa * Qa / zn) * (1 - gn) + Qa * gn1))
                    g = lst[kk][1]
                tot += wn * to_acb(h) * FF.F(y) * g
        out[nn] = to_mp(tot * ea)
    return out, len(pts)


def run(x, u, d1, d2, ks=(1, 2, 3)):
    x = mpc(x); u = mpc(u)
    S = Setup(x)
    b, cb = S.b, S.cb
    beta = mp.arg(b)
    y0 = cb - I * (d1 * b + d2 / b)
    Rr, M, tail, chk = R_rule(x, u)
    print("x = %s (arg %.2f deg), u = %s, d = (%s, %s): |Q| = %.4f, |Qt| = %.4f; R = %s (rule sum to m = %d, last term %.0e;"
          " u_-3 recursion vs double sum %.0e)   [%.0f s]" % (
              mp.nstr(x, 4), float(mp.degrees(mp.arg(x))), mp.nstr(u, 3), mp.nstr(d1, 2), mp.nstr(d2, 2),
              float(abs(ee(x))), float(abs(ee(-1 / x))), mp.nstr(Rr, 10), M, float(tail), float(chk), time.time() - T0))
    sys.stdout.flush()
    FF = FastF(x, u)
    om = {1: (mpf(1) / 2, mpf(1) / 2), 2: (mpf(1) / 2, 0), 3: (0, mpf(1) / 2)}
    # the rays: left, direction ib (period |b|, z -> z/Q); right, direction i/b (period 1/|b|, z periodic)
    rays = [(PI / 2 + beta, -1, abs(b), "rec"), (PI / 2 - beta, +1, 1 / abs(b), "per")]
    Rmax = {}
    for th, sg, P, kind in rays:
        r = mpf(2)
        while abs(to_mp(FF.F(to_acb(y0 + r * mp.exp(I * th))))) > mpf(10) ** -36 * abs(Rr):
            r += 1
        Rmax[th] = r + 3
    zmax = max(abs(mp.exp(-2 * PI * b * (y0 + Rmax[th] * mp.exp(I * th) - cb))) for th, _, _, _ in rays)
    zmax = max(zmax, 1 / min(abs(mp.exp(-2 * PI * b * (y0 + r * mp.exp(I * th) - cb))) for th, _, _, _ in rays for r in (0, 1, 2)))
    out = {}
    for k in ks:
        ak, ck = om[k]
        t1 = time.time()
        GG = FastG(x, k, zmax=10)
        val = {20: mpc(0), 30: mpc(0)}
        mind = mpf(10); npts = 0
        for th, sg, P, kind in rays:
            e = mp.exp(I * th)
            # pole rows parallel to the ray: for the left ray (direction ib) the rows are n = const, for the right ray m = const
            rows = []
            for (A, C, lab) in ((0, 0, "F"), (ak, ck, "G")):
                for t in range(-60, 61):
                    if lab == "F" and t < 0:
                        continue
                    if kind == "rec":
                        p = cb + I * (A * b + (t + C) / b)     # row n = t, all m
                    else:
                        p = cb + I * ((t + A) * b + C / b)     # row m = t, all n
                    w = (p - y0) / e
                    d = abs(mp.im(w))
                    if d < 1:
                        mind = min(mind, d)
                    if d < mpf("0.5"):
                        rows.append((mp.re(w), d))
            vv, npt = ray_integral(FF, GG, x, y0, th, P, Rmax[th], rows, kind)
            npts += npt
            for nn in val:
                val[nn] += sg * vv[nn]
        # C_k: the residue of G_k depends on m only
        dmin = min(abs(I * (dm * b + dn / b)) for dm in range(-12, 13) for dn in range(-12, 13) if (dm, dn) != (0, 0))
        rho = min(mpf("0.3") * dmin, mpf("0.05"))
        Ck = mpc(0); nres = 0; rescheck = mpf(0)
        for m in range(0, 400):
            p0 = cb + I * ((m + ak) * b + ck / b)
            sF = mpc(0); n = 0; nF = 0
            while True:
                Fp = to_mp(FF.F(to_acb(p0 + I * n / b)))
                sF += Fp
                if n > 3 and abs(Fp) < mpf(10) ** -38 * abs(Rr):
                    break
                n += 1
            if m > 3 and abs(sF) < mpf(10) ** -36 * abs(Rr):
                break
            def circ(Mn):
                s = acb(0)
                for j in range(Mn):
                    ph = to_acb(rho * mp.exp(2 * PI * I * (j + mpf(1) / 2) / Mn))
                    s += GG.Gy(to_acb(p0) + ph) * ph
                return to_mp(s) / Mn
            res = circ(40)
            if m < 6:
                rescheck = max(rescheck, abs(res - circ(30)) / abs(res))
            Ck += 2 * PI * I * res * sF
            nres += n
        rel = abs(val[30] - Rr - Ck) / abs(val[30])
        print("  k=%d: integral %s (20 vs 30 nodes: %.1e); |C_k|/|R| = %.3f; residual |int - R - C_k|/|int| = %.1e"
              " (%d poles in C_k, residues per row by circles of radius %.3g, 40 vs 30 nodes %.0e); R_max %s; %d pieces;"
              " min distance of a pole to the contour %.4f   [%.0f s]" % (
                  k, mp.nstr(val[30], 10), abs(val[30] - val[20]) / abs(val[30]), abs(Ck) / abs(Rr), rel, nres, rho,
                  rescheck, [int(v) for v in Rmax.values()], npts, mind, time.time() - t1))
        sys.stdout.flush()
        out[k] = rel
    return out


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("val", "all"):
        print("-- validation at 30 deg against round 15b (x = 0.5 e^{30i}, u = -0.2 + 0.15i, d = (0.3, 0.2)) --")
        run(0.5 * mp.exp(I * mp.radians(30)), mpc("-0.2", "0.15"), mpf("0.3"), mpf("0.2"))
    if which in ("1.7", "all"):
        run(0.6 * mp.exp(I * mp.radians(mpf("1.7"))), mpc("0.3", "-0.1"), mpf("0.25"), mpf("0.25"))
    if which in ("1", "all"):
        run(0.6 * mp.exp(I * mp.radians(1)), mpc("0.3", "-0.1"), mpf("0.25"), mpf("0.25"))
