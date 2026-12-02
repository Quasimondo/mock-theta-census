"""Round 12a, Priority 1: Theorem Y' of v35 (with Lemma L) and Proposition M (iii), own code.

New this round: the kernel integral on round 4's line (choose_line) by mpmath's adaptive tanh-sinh, on pieces graded
geometrically towards the projections of the nearby poles. Round 4's uniform trapezoid needs more than 1.5e5 nodes when the
line is flat or the window narrow (next to the sector); the graded quadrature does not.
 a: Theorem Y' (k = 0) approaching Sigma(x) from outside along the normal of each boundary ray, distances 1e-1, 1e-2, 1e-3;
    three x (one with |x| > 2, one with Re x < 0); round 4 straight line (uniform trapezoid) where it can be computed, the graded adaptive quadrature on the same line always
 b: inside Sigma(x): the full series against the formula with a line one pole higher (control: must fail by t_0),
    the tail sum_{n>=1} against it (must hold); and whether a line for the strip 0 exists
 c: c0 = 1/2 (the case of Theorem 100): kappa = (x+1)/2 outside Sigma(x) for the x tested, distance to Sigma; the formula at
    c0 = 1/2 + delta, delta = 1e-1 ... 1e-4 (both sides finite; nu has a pole at c0 = 1/2)
 d: Proposition M (iii): nu*J0 as a function of x for fixed (a, c0); contour integrals over small circles in x around a pole
    of nu (residue predicted from nu and the bracket) and around a point without pole (must vanish), one circle crossing the
    positive real axis (continuation through the axis)"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress4", "stress10"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
import mpmath as mp           # noqa: E402
import core4 as c4            # noqa: E402

I = mp.mpc(0, 1)
PI = mp.pi
T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def sqb(x):
    return c4.sqrtp(x)


def inv_phib(s, x):
    """1/Phi_b(s) by the product formula on the left, by Phi_b(s) Phi_b(-s) = e^{pi i (x + 1/x)/12} e^{pi i s^2} on the right"""
    b = sqb(x)
    if mp.re(s * (b if mp.im(x) > 0 else 1 / b)) <= 0:
        return 1 / c4.phib(s, x)
    return mp.exp(-PI * I * s * s) * c4.phib(-s, x) / mp.exp(PI * I * (x + 1 / x) / 12)


def integrand(s, v, wt, x):
    b = sqb(x)
    k = 1 / (1 + mp.exp(2 * PI * s / b) / wt) if wt is not None else 1
    return mp.exp(-PI * I * s * s + 2 * PI * v * s) * inv_phib(s, x) * k


# ------------------------------------------------------------------ the straight line of round 4, adaptive quadrature
def J_adapt(v, wt, kappa, x, k=0, line=None):
    """J_k on the line s = e^{-i d}(t + i h0) chosen by round 4's choose_line, integrated with mpmath's tanh-sinh on pieces
    that are graded geometrically towards the projections of the nearby poles (kernel and 1/Phi_b); returns (J, d, dist)"""
    ch = line or c4.choose_line(kappa, x, k)
    if ch is None:
        raise ValueError("no admissible line")
    d, h0, dist = ch
    em = mp.exp(-I * d)
    b = sqb(x)
    ker = [I * (kappa + n * x) / b for n in range(-8, 9)]
    cb = I * (b + 1 / b) / 2
    phi = [-cb - I * m * b - I * n / b for m in range(6) for n in range(6)]
    brk = set()
    for s in ker + phi:
        tp = mp.re(s * mp.exp(I * d))
        dp = abs(mp.im(s * mp.exp(I * d)) - h0)
        if dp < 1:
            w = dp
            while w < 2:
                brk.add(tp - w)
                brk.add(tp + w)
                w *= 2
            brk.add(tp)
    f = lambda t: integrand(em * (t + I * h0), v, wt, x)      # noqa: E731
    # the Gaussian decay e^{-pi sin(2d) t^2}: extend until negligible
    sg = mp.sin(2 * d)
    R = mp.sqrt((mp.mp.dps + 10) * mp.log(10) / (PI * sg)) + 4 * abs(v) + 6
    pts = sorted([t for t in brk if -R < t < R] + [-R, R])
    full = []
    for u0, u1 in zip(pts[:-1], pts[1:]):
        n = max(1, int(mp.ceil((u1 - u0) / 1)))
        full += [u0 + (u1 - u0) * j / n for j in range(n)]
    full.append(pts[-1])
    tot = mp.mpc(0)
    with mp.workdps(mp.mp.dps + 12):
        for u0, u1 in zip(full[:-1], full[1:]):
            tot += mp.quad(f, [u0, u1])
    # the ends
    tail_ = abs(f(R)) + abs(f(-R))
    if tail_ > mp.mpf(10) ** (-mp.mp.dps):
        raise RuntimeError("tails not negligible (%s)" % mp.nstr(tail_, 2))
    return tot * em, d, dist


# ------------------------------------------------------------------ Theorem Y'
def poch(a, q):
    return c4.qpoch(a, q)


def setup(x, a, c0):
    b = sqb(x)
    q, p = mp.exp(2 * PI * I * x), mp.exp(-PI * I / x)
    z = mp.exp(2 * PI * I * a)
    y = -q * mp.exp(2 * PI * I * c0)
    wt = mp.exp(2 * PI * I * c0 / x)
    Tv = mp.exp(PI * I * (2 * a - 1) / x)
    a1 = a - c0
    kappa = c0 + x / 2
    Phi = c4.phib(I * kappa / b, x)
    nu = I * Phi * mp.exp(-PI * I * a) * mp.exp(PI * I * c0 ** 2 / x - 2 * PI * I * a * c0 / x) / (b * mp.exp(PI * I * x / 4))
    I1 = c4.kfree_integral((a1 - 1) / b, x)
    I0 = c4.kfree_integral(a1 / b, x)
    dual = - wt * I1 * c4.F2(-Tv, wt * p, p * p) + wt * p * Tv * I0 * c4.F2(-p * p * Tv, wt * p, p * p)
    return dict(b=b, q=q, p=p, z=z, y=y, wt=wt, a1=a1, kappa=kappa, nu=nu, dual=dual)


def sector_dist(kappa, x, k=0):
    """signed distance of kappa + k x to Sigma(x) (positive outside), and the nearest boundary ray"""
    b = sqb(x)
    apex = -(x + 1) / 2
    u = kappa + k * x - apex
    gens = [I * b, mp.mpc(-1), -x]
    args = sorted([mp.arg(gg) % (2 * PI) for gg in gens])
    lo, hi = args[0], args[-1]          # the sector of directions [lo, hi] (opening < pi)
    phi = mp.arg(u) % (2 * PI)
    inside = lo <= phi <= hi
    d = min(abs(u - max(mp.mpf(0), mp.re(u * mp.exp(-I * t))) * mp.exp(I * t)) for t in (lo, hi))
    return (-d if inside else d), (lo, hi)


def normal_points(x, dists, which):
    """points kappa at distance d outside Sigma(x) along the outward normal of boundary ray `which` (0: lo, 1: hi), from the
    point at distance 1 from the apex along the ray"""
    _, (lo, hi) = sector_dist(mp.mpc(0), x)
    apex = -(x + 1) / 2
    t = lo if which == 0 else hi
    foot = apex + mp.exp(I * t)
    nrm = mp.exp(I * (t - PI / 2)) if which == 0 else mp.exp(I * (t + PI / 2))
    return [foot + d * nrm for d in dists]


def part_a():
    mp.mp.dps = 20
    print("(a) Theorem Y' (k = 0) next to Sigma(x), outside: |F(z,y;q) - nu[J0 + dual]|/|F| with J0 by round 4's straight line (S) and by")
    print("    adaptive tanh-sinh on the same line (A); a = 0.31 + 0.12i; kappa at distance d from boundary ray lo / hi along the outward normal; 20 digits")
    a = mp.mpc(0.31, 0.12)
    for x in (mp.mpc(0.5, 0.4), mp.mpc(-0.6, 0.5), mp.mpc(1.8, 1.6)):
        for which in (0, 1):
            for d, kappa in zip(("1e-1", "1e-2", "1e-3"), normal_points(x, [mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.001")], which)):
                c0 = kappa - x / 2
                S = setup(x, a, c0)
                F = c4.F2(S["z"], S["y"], S["q"])
                v = S["a1"] / S["b"]
                sd, _ = sector_dist(kappa, x)
                try:
                    Js = c4.kernel_integral(v, S["wt"], kappa, x, 0)
                    rs = mp.nstr(abs(F - S["nu"] * (Js + S["dual"])) / abs(F), 3)
                except Exception as ex:         # noqa: BLE001
                    rs = "n/a (%s)" % str(ex)[:40]
                try:
                    Jb, dd, dist = J_adapt(v, S["wt"], kappa, x, 0)
                    rb = "%s (angle %s, half-window %s)" % (mp.nstr(abs(F - S["nu"] * (Jb + S["dual"])) / abs(F), 3), mp.nstr(dd, 2), mp.nstr(dist, 2))
                except Exception as ex:         # noqa: BLE001
                    rb = "n/a (%s)" % str(ex)[:50]
                print("   x = %-11s ray %s, d = %s (signed distance %s): S %s; A %s %s" % (mp.nstr(x, 3), "lo" if which == 0 else "hi", d,
                      mp.nstr(sd, 2), rs, rb, el()))
                sys.stdout.flush()


def part_b():
    mp.mp.dps = 20
    print("\n(b) inside Sigma(x): F against nu[J1 + dual] (control, must fail), the tail sum_{n>=1} against it (must hold), and F against")
    print("    the tail with the adaptive quadrature of (a); and whether round 4's line search finds a line for k = 0; a = 0.31 + 0.12i")
    a = mp.mpc(0.31, 0.12)
    for x in (mp.mpc(0.5, 0.4), mp.mpc(-0.6, 0.5), mp.mpc(1.8, 1.6)):
        apex = -(x + 1) / 2
        _, (lo, hi) = sector_dist(mp.mpc(0), x)
        for r in (mp.mpf("0.3"), mp.mpf("1.2")):
            kappa = apex + r * mp.exp(I * (lo + hi) / 2)
            c0 = kappa - x / 2
            S = setup(x, a, c0)
            F = c4.F2(S["z"], S["y"], S["q"])
            v = S["a1"] / S["b"]
            k = 1
            while c4.choose_line(kappa, x, k) is None:
                k += 1
            tail = c4.tail(S["z"], S["y"], S["q"], k)
            J1 = c4.kernel_integral(v, S["wt"], kappa, x, k)
            R1 = S["nu"] * (J1 + S["dual"])
            Jt = J_adapt(v, S["wt"], kappa, x, k)[0]
            scl = max(abs(tail), abs(S["nu"] * J1))
            rb = "%s" % mp.nstr(abs(tail - S["nu"] * (Jt + S["dual"])) / scl, 3)
            ln0 = c4.choose_line(kappa, x, 0)
            print("   x = %-11s kappa = %-14s (signed distance %s): first k with a line: %d; |F - formula_k| = %s (= |sum_{n<k} t_n| = %s); |tail_k - formula_k|/max(|tail_k|, |nu J_k|) %s (round 4), %s (adaptive); line for k=0: %s %s" %
                  (mp.nstr(x, 3), mp.nstr(kappa, 3), mp.nstr(sector_dist(kappa, x)[0], 2), k, mp.nstr(abs(F - R1), 3), mp.nstr(abs(F - tail), 3),
                   mp.nstr(abs(tail - R1) / scl, 3), rb, "none" if ln0 is None else "exists", el()))
            sys.stdout.flush()


def part_c():
    mp.mp.dps = 20
    print("\n(c) c0 = 1/2: kappa = (x+1)/2 against Sigma(x), and Theorem Y' at c0 = 1/2 + delta (straight line), a = 0.31 + 0.12i")
    a = mp.mpc(0.31, 0.12)
    for x in (mp.mpc(0.5, 0.4), mp.mpc(-0.6, 0.5), mp.mpc(1.8, 1.6), mp.mpc(-1.5, 0.15), mp.mpc(0.05, 0.03)):
        sd, _ = sector_dist((x + 1) / 2, x)
        out = []
        if abs(x) > 0.1:
            for dl in ("1e-1", "1e-2", "1e-3", "1e-4"):
                c0 = mp.mpf(1) / 2 + mp.mpf(dl) * mp.mpc(1, 0.5)
                S = setup(x, a, c0)
                F = c4.F2(S["z"], S["y"], S["q"])
                Js = c4.kernel_integral(S["a1"] / S["b"], S["wt"], S["kappa"], x, 0)
                out.append("%s: %s (|nu| %s)" % (dl, mp.nstr(abs(F - S["nu"] * (Js + S["dual"])) / abs(F), 3), mp.nstr(abs(S["nu"]), 2)))
        print("   x = %-12s distance of (x+1)/2 to Sigma(x) = %s (= |x + 1| > 0); %s %s" % (mp.nstr(x, 3), mp.nstr(sd, 4), "; ".join(out), el()))
        sys.stdout.flush()


def part_d():
    mp.mp.dps = 20
    print("\n(d) Proposition M (iii): G(x) = nu(x) J0(x) for fixed a, c0 (J0 by round 4's straight line, which works on both sides of")
    print("    the axis); (1/2 pi i) closed integral of G over circles in x (Gauss-Legendre in the angle, 40 and 64 nodes)")
    a, c0 = mp.mpc(0.31, 0.12), mp.mpc(0.85, 0.1)
    # nu has poles where y = q^{m+1}: c0 = m x + n + 1/2; with m = 1, n = 0: x* = c0 - 1/2
    xs = c0 - mp.mpf(1) / 2
    print("   a = %s, c0 = %s; predicted pole of nu at x* = c0 - 1/2 = %s (y = q^2)" % (mp.nstr(a, 3), mp.nstr(c0, 3), mp.nstr(xs, 4)))

    def G(x):
        b = sqb(x)
        kappa = c0 + x / 2
        Phi = c4.phib(I * kappa / b, x)
        nu = I * Phi * mp.exp(-PI * I * a) * mp.exp(PI * I * c0 ** 2 / x - 2 * PI * I * a * c0 / x) / (b * mp.exp(PI * I * x / 4))
        J = c4.kernel_integral((a - c0) / b, mp.exp(2 * PI * I * c0 / x), kappa, x, 0)
        return nu * J, nu, J

    def circ(ctr, rad, n):
        s = mp.mpc(0)
        xs_, ws_ = mp.mpf(0), None
        nodes = [(2 * PI * (j + mp.mpf(1) / 2) / n) for j in range(n)]
        for t in nodes:
            xx = ctr + rad * mp.exp(I * t)
            s += G(xx)[0] * I * rad * mp.exp(I * t) * (2 * PI / n)
        return s / (2 * PI * I)
    for ctr, rad, what in ((xs, mp.mpf("0.05"), "around x*"), (xs + mp.mpc(0.15, 0.1), mp.mpf("0.05"), "no pole inside"),
                           (mp.mpc(1.2, 0), mp.mpf("0.3"), "crossing the positive real axis, no pole inside")):
        r1, r2 = circ(ctr, rad, 40), circ(ctr, rad, 64)
        print("   circle |x - %s| = %s (%s): (1/2 pi i) oint G dx = %s (40 nodes), %s (64 nodes) %s" %
              (mp.nstr(ctr, 3), mp.nstr(rad, 2), what, mp.nstr(r1, 10), mp.nstr(r2, 10), el()))
        sys.stdout.flush()
    # predicted residue: near x*, G = nu J0 with J0 finite; Res nu * J0(x*)
    for e in ("1e-3", "1e-5"):
        h = mp.mpf(e)
        vals = [G(xs + h * mp.exp(I * t)) for t in (0, PI / 2)]
        print("   at |x - x*| = %s: |J0| = %s, %s (finite); (x - x*) nu = %s, %s" % (e, mp.nstr(abs(vals[0][2]), 6), mp.nstr(abs(vals[1][2]), 6),
              mp.nstr(h * vals[0][1], 8), mp.nstr(I * h * vals[1][1], 8)))
    h = mp.mpf(10) ** -10
    g = G(xs + h)
    print("   J0(x*) by the straight line next to x*: %s; predicted residue lim (x - x*) nu J0 = %s (compare the first circle) %s" %
          (mp.nstr(g[2], 10), mp.nstr(h * g[0], 10), el()))


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d}[sys.argv[1]]()
