"""Round 24a, Priority 1: v223 Lemma P283. Re Phi_i(u) - s Im Phi_i(u) <= 0.0265 (1 + s^2) for real u, s >= 0.
Own code. The grid part by adaptive bisection of boxes in (y, s), with a centred (mean-value) form in y and
the upper end in s (N is increasing in s); not the 8500 x 1569 tangent grid of the text."""
import math, time
from flint import arb, acb
from ivlib import PI, V, iv

T0 = time.time()
C = arb("0.0265")


def cl2(Y):
    return acb.polylog(acb(Y.cos(), Y.sin()), 2).imag


def dcl2(Y):
    return -(2 * (Y / 2).sin()).log()


def N(j, Y, S):
    if j == 0:
        return -PI ** 2 / 24 - arb(3) / 8 * Y * Y - 3 * PI / 4 * Y + S / 2 * cl2(Y)
    return -arb(3) / 8 * (5 * PI / 3 - Y) ** 2 + S / 2 * cl2(Y)


def dN(j, Y, S):
    if j == 0:
        return -arb(3) / 4 * Y - 3 * PI / 4 + S / 2 * dcl2(Y)
    return arb(3) / 4 * (5 * PI / 3 - Y) + S / 2 * dcl2(Y)


def bound(j, ya, yb, sa, sb):
    Y = iv(ya, yb); ym = arb((ya + yb) / 2); S1 = arb(sb)
    val = N(j, ym, S1) + dN(j, Y, S1) * (Y - ym)
    val = val.intersection(N(j, Y, S1)) if True else val
    return val / (1 + arb(sa) ** 2)


stats = {}


def cert(j, ya, yb, sa, sb, d=0):
    b = bound(j, ya, yb, sa, sb)
    up = float(b.upper())
    if up < 0.0265:
        stats[j] = max(stats.get(j, -9), up)
        return 1
    if d > 40:
        raise SystemExit("P283 FAILED j=%d at y=[%g,%g], s=[%g,%g]" % (j, ya, yb, sa, sb))
    if (yb - ya) * 8 > (sb - sa):
        m = (ya + yb) / 2
        return cert(j, ya, m, sa, sb, d + 1) + cert(j, m, yb, sa, sb, d + 1)
    m = (sa + sb) / 2
    return cert(j, ya, yb, sa, m, d + 1) + cert(j, ya, yb, m, sb, d + 1)


def main():
    print("== 24a.1 Lemma P283 (v223) ==")
    # pieces outside the grid
    disc = (V / 2) ** 2 - 4 * C * (arb("20.1265"))
    print("  j != 0, 1: discriminant of 0.0265 s^2 - (V/2) s + 20.1265 = %s (< 0: %s)" % (disc.str(5), bool(disc < 0)))
    s = arb(3)
    a = -PI ** 2 / 24 + PI / 6 * s * (-3 * PI / (2 * s)).exp()
    print("  N0 <= -pi^2/24 + (pi/6) s e^{-3pi/(2s)} at s = 3: %s (< 0: %s); (pi/6)/20 = %.5f < 0.0265" % (a.str(5), bool(a < 0), float((PI / 6 / 20).mid())))
    b = 3 * V / 2 - PI ** 2 / 6
    print("  N1 <= sV/2 - pi^2/6 at s = 3: %s (< 0: %s); V/40 = %.5f < 0.0265" % (b.str(5), bool(b < 0), float((V / 40).mid())))
    c5 = 10 * cl2(arb("0.005"))
    print("  y <= 0.005, s <= 20: 10 Cl2(0.005) = %s < 0.315: %s; -pi^2/24 + 0.315 = %.4f < 0" % (c5.str(5), bool(c5 < arb("0.315")), float((-PI ** 2 / 24 + arb("0.315")).mid())))
    # the monotonicity claim used for s <= 3 (N0 bound increasing) is in v217; check that s e^{-3pi/(2s)} increases: derivative (1 + 3pi/(2s)) e^{..} > 0
    # grid part
    for j in (0, 1):
        n = 0
        K = 64; L = 34
        for k in range(K):
            ya = 0.005 + (math.pi - 0.005) * k / K; yb = 0.005 + (math.pi - 0.005) * (k + 1) / K
            if k == K - 1:
                yb = float(PI.upper()) + 1e-15
            for l in range(L):
                sa = 3 + 17 * l / L; sb = 3 + 17 * (l + 1) / L
                n += cert(j, ya, yb, sa, sb)
        print("  grid 3 <= s <= 20, 0.005 <= y <= pi, N%d/(1 + s^2) < 0.0265: CERTIFIED (%d boxes; largest box bound %.6f)   [%.0f s]" % (j, n, stats[j], time.time() - T0))
    # sampled direct from Phi_i: max over u, s of (Re Phi - s Im Phi)/(1 + s^2)
    import cmath, mpmath
    def Phi(u):
        return -u * u / 2 + complex(mpmath.polylog(2, 1j * cmath.exp(1j * u))) / 2
    best = (-9, 0, 0)
    for i in range(0, 2001):
        xp = -math.pi + i * math.pi / 2000      # x' = u + pi/2 in (-pi, 0]: j = 0 (y = -x')
        P = Phi(xp - math.pi / 2)
        for k in range(0, 801):
            s = 0.1 * k
            v = (P.real - s * P.imag) / (1 + s * s)
            if v > best[0]:
                best = (v, s, xp)
    s0, x0 = best[1], best[2]
    for i in range(-50, 51):
        for k in range(-50, 51):
            xp = x0 + i * 2e-4; s = s0 + k * 2e-3
            P = Phi(xp - math.pi / 2)
            v = (P.real - s * P.imag) / (1 + s * s)
            if v > best[0]:
                best = (v, s, xp)
    print("  sampled from Phi_i directly (x' in [-pi, 0], s in [0, 80], refined): max %.6f at s = %.3f, x' = %.4f (text 0.026324 at s = 8.165, x' = -0.5165)" % best)
    best = (-9, 0, 0)
    for i in range(0, 1001):
        xp = math.pi + i * math.pi / 1000      # j = 1: x' = 2 pi - y in [pi, 2 pi]
        P = Phi(xp - math.pi / 2)
        for k in range(0, 801):
            s = 0.1 * k
            v = (P.real - s * P.imag) / (1 + s * s)
            if v > best[0]:
                best = (v, s, xp)
    print("  sampled j = 1 (x' in [pi, 2pi]): max %.6f at s = %.1f, y = %.4f (text 0.010580 at s = 22.9, y = 1.397)   [%.0f s]" % (best[0], best[1], 2 * math.pi - best[2], time.time() - T0))


if __name__ == "__main__":
    main()
