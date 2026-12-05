"""Round 14a, block 1: Theorem 120 (v110) at six new points (x, u), and the contours Gamma(d1, d2).

 a  the inversion relation Phi_b(y) Phi_b(-y) = Phi_b(0)^2 e^{pi i y^2} at four y per point
 b  the integral over C(y0; th1, th2) (rays) against the closed form; control: Y -> -Y
    (the bracket with the other parity of the first factor); distance of the contour from the nearest pole
 c  the integral over Gamma(d1, d2) (boundary of the cone of poles) at two points, with the distance
"""
import sys, time
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, I, PI

mp.mp.dps = 30

POINTS = [  # (x, u, label)
    (0.5 * mp.exp(I * mp.radians(1.0)), mpc(0.3, -0.2), "arg x = 1.0 deg"),
    (0.8 * mp.exp(I * mp.radians(1.7)), mpc(1.1, 0.4), "arg x = 1.7 deg"),
    (mpc(0.3, 0.4), mpc(3.5, -2.0), "|u| = 4.0"),
    (0.2 * mp.exp(I * mp.radians(80)), mpc(-0.7, 0), "arg x = 80 deg"),
    (1.2 * mp.exp(I * mp.radians(30)), mpc(0, 0.2), "|x| = 1.2"),
    (0.05 * mp.exp(I * mp.radians(20)), mpc(1.0, 0), "|x| = 0.05"),
]


def dist_to_poles_from_segment(S, P0, dirn, rmax, poles):
    """min distance from the ray P0 + r dirn (0 <= r <= rmax) to the given poles."""
    best = mpf(10) ** 9
    for (_, _, p) in poles:
        v = p - P0
        r = mp.re(v * mp.conj(dirn))
        r = min(max(r, 0), rmax)
        best = min(best, abs(p - (P0 + r * dirn)))
    return best


def ray_integral(S, u, P0, ang, R, nsub=8):
    d = mp.exp(I * ang)
    f = lambda r: S.F(P0 + r * d, u) * d
    pts = [0] + [R * k / nsub for k in range(1, nsub + 1)]
    return mp.quad(f, pts)


def contour_C(S, u, y0, th1, th2, R=None):
    # Gaussian decay rate (pi/2)|sin 2 theta|; integrate until e^{-rate R^2 + growth} < 10^-40
    rate = min(abs(mp.sin(2 * th1)), abs(mp.sin(2 * th2))) * PI / 2
    grow = 2 * PI * abs(u) + 2 * PI * (abs(S.b) + 1 / abs(S.b))
    if R is None:
        R = (grow + mp.sqrt(grow ** 2 + 4 * rate * 100)) / (2 * rate) + 2
    return -ray_integral(S, u, y0, th1, R) + ray_integral(S, u, y0, th2, R), R


def block_a():
    print("== 14a.1a inversion relation of Phi_b ==")
    worst = mpf(0)
    for x, u, lab in POINTS:
        S = Setup(x)
        p0 = S.phib(0)
        for y in (mpc(0.3, 0.1), mpc(-0.7, 0.4), mpc(1.1, -0.6), mpc(0.05, 1.3)):
            lhs = S.phib(y) * S.phib(-y)
            rhs = p0 ** 2 * mp.exp(PI * I * y * y)
            worst = max(worst, abs(lhs / rhs - 1))
    print("  max |Phi(y)Phi(-y)/(Phi(0)^2 e^{pi i y^2}) - 1| over 24 cases:", mp.nstr(worst, 3))
    return worst < mpf(10) ** -25


def block_b():
    print("== 14a.1b Theorem 120 on C(y0; th1, th2) at six new points ==")
    ok = True
    for x, u, lab in POINTS:
        t0 = time.time()
        S = Setup(x)
        beta = mp.arg(S.b)
        th2 = (PI / 2 - beta) / 2
        th1 = PI - th2
        h = mpf("0.4") * min(abs(S.b), 1 / abs(S.b))
        y0 = S.cb - I * h
        val, R = contour_C(S, u, y0, th1, th2)
        cf = S.closed(u)
        ctl = S.closed(u, flipY=True)
        poles = S.poles(30, 30)
        d1 = dist_to_poles_from_segment(S, y0, mp.exp(I * th1), R, poles)
        d2 = dist_to_poles_from_segment(S, y0, mp.exp(I * th2), R, poles)
        rel = abs(val - cf) / abs(cf)
        rc = abs(ctl - cf) / abs(cf)
        print(f"  x = {mp.nstr(x, 5)} ({lab}), u = {mp.nstr(u, 3)}: |Z| = {mp.nstr(abs(cf), 5)},"
              f" rel. diff {mp.nstr(rel, 3)}; control (Y -> -Y) differs by {mp.nstr(rc, 3)};"
              f" contour-pole distance {mp.nstr(min(d1, d2), 3)} [{time.time() - t0:.0f}s]")
        ok &= rel < mpf(10) ** -20 and rc > mpf(10) ** -10
    return ok


def block_c():
    print("== 14a.1c Theorem 120 on Gamma(d1, d2) (the boundary of the cone of poles) ==")
    ok = True
    for (x, u, d1, d2) in ((mpc(0.3, 0.4), mpc(0.4, 0.1), mpf("0.5"), mpf("0.5")),
                           (0.6 * mp.exp(I * mp.radians(40)), mpc(-0.5, 0.3), mpf("0.1"), mpf("0.25")),
                           (0.5 * mp.exp(I * mp.radians(1.0)), mpc(0.3, -0.2), mpf("0.25"), mpf("0.25"))):
        t0 = time.time()
        S = Setup(x)
        beta = mp.arg(S.b)
        y0 = S.cb - I * (d1 * S.b + d2 / S.b)
        th1 = PI / 2 + beta
        th2 = PI / 2 - beta
        rate = (PI / 2) * min(mp.tan(beta), mp.sin(2 * beta))
        grow = 2 * PI * abs(u) + PI / abs(S.b) + 2 * PI
        R = (grow + mp.sqrt(grow ** 2 + 4 * rate * 100)) / (2 * rate) + 2
        poles = S.poles(40, 40)
        dA = dist_to_poles_from_segment(S, y0, mp.exp(I * th1), R, poles)
        dB = dist_to_poles_from_segment(S, y0, mp.exp(I * th2), R, poles)
        if R > 400:
            print(f"  x = {mp.nstr(x, 5)}, d = ({d1}, {d2}): decay rate {mp.nstr(rate, 3)} needs R = {mp.nstr(R, 4)};"
                  f" contour-pole distance {mp.nstr(min(dA, dB), 3)}; not integrated (could not test at this angle)")
            continue
        val = -ray_integral(S, u, y0, th1, R, 64) + ray_integral(S, u, y0, th2, R, 64)
        cf = S.closed(u)
        rel = abs(val - cf) / abs(cf)
        print(f"  x = {mp.nstr(x, 5)}, u = {mp.nstr(u, 3)}, d = ({d1}, {d2}): rel. diff {mp.nstr(rel, 3)},"
              f" R = {mp.nstr(R, 3)}, contour-pole distance {mp.nstr(min(dA, dB), 3)} [{time.time() - t0:.0f}s]")
        ok &= rel < mpf(10) ** -15
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "abc"
    r = {}
    t0 = time.time()
    if "a" in which: r["a"] = block_a()
    if "b" in which: r["b"] = block_b()
    if "c" in which: r["c"] = block_c()
    print("14a.1 results:", r, f"({time.time() - t0:.0f}s)")
