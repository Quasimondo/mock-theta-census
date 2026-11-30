"""Priority 1 (Theorems 49, 51 at the edges) and Priority 2 ((L), (L1), (L3) at many alpha; Corollary H on both sides of
the positive/negative real axis; the homogeneous solution h of v58 §2 and h + Y in the free law). Own code."""
import sys
import time
from core import *


def B2a(q):
    """McIntosh B(q) = sum q^n (-q;q^2)_n/(q;q^2)_{n+1}  (from memory; checked against the second form below)"""
    s, n = mp.mpc(0), 0
    while True:
        t = q ** n * poch(-q, q * q, n) / poch(q, q * q, n + 1)
        s += t
        if n > 6 and abs(t) < tol():
            return s
        n += 1


def B2b(q):
    """second form: sum q^{n^2+n} (-q^2;q^2)_n/(q;q^2)_{n+1}^2"""
    s, n = mp.mpc(0), 0
    while True:
        t = q ** (n * n + n) * poch(-q * q, q * q, n) / poch(q, q * q, n + 1) ** 2
        s += t
        if n > 6 and abs(t) < tol():
            return s
        n += 1


def A2b(q):
    """second form of A: sum q^{n+1} (-q^2;q^2)_n/(q;q^2)_{n+1}"""
    s, n = mp.mpc(0), 0
    while True:
        t = q ** (n + 1) * poch(-q * q, q * q, n) / poch(q, q * q, n + 1)
        s += t
        if n > 6 and abs(t) < tol():
            return s
        n += 1


def N2_period(u):
    """k2 int_0^{i inf} g2(w)(w + u)^{-1/2} dw, Im u > 0"""
    f = lambda y: g2(I * y) * mp.power(I * y + u, -mp.mpf(1) / 2) * I
    return k2() * mp.quad(f, [0, 0.25, 1, 4, 16, mp.inf])


def N2_ray(u):
    """Lemma P11 (i) sqrt2 int_0^inf e^{pi i u w^2/2} cosh(pi w/2)/cosh(pi w) dw on a ray w = t e^{i th}, th chosen with
    Re(i u e^{2 i th}) < 0 and |th| < pi/2 (continuation from the upper half plane across the positive real axis)"""
    phi = mp.arg(u)
    th = (mp.pi / 2 - phi) / 2 if phi > 0 else (-phi / 2 + mp.pi / 2) / 2   # midpoint of the admissible interval
    if phi < 0:
        th = min(th, mp.pi / 2 - mp.mpf(0.02))
    d = mp.exp(I * th)
    f = lambda t: mp.exp(PI * I * u * (t * d) ** 2 / 2) * mp.cosh(PI * t * d / 2) / mp.cosh(PI * t * d) * d
    pts = [0, 0.2, 0.5, 0.8, 1, 1.5, 2, 3, 5, 8, 12, 20, 40, mp.inf]
    with mp.workdps(mp.mp.dps + 10):
        return +mp.sqrt(2) * mp.quad(f, pts), th


def N2_any(u):
    """N2 continued from the upper half plane across the positive real axis, as a period integral: the imaginary axis with
    the root continued from the principal root of u at w = 0 (sign change where iy + u crosses the negative real axis),
    plus twice the cut from -u (termwise: k2 * 2 * e^{i pi/4} sqrt8 F(u) = 2 F(u)) when Re u < 0 < -Im u"""
    y0 = -mp.im(u)
    flip = mp.im(u) < 0 and mp.re(u) < 0

    def f(y):
        r = mp.power(I * y + u, -mp.mpf(1) / 2)
        if flip and y > y0:
            r = -r
        return g2(I * y) * r * I
    pts = [mp.mpf(0), mp.mpf(0.25), mp.mpf(1), mp.mpf(4), mp.mpf(16)]
    if y0 > 0:
        pts = sorted(set(pts + [y0, y0 / 2, 2 * y0]))
    A = k2() * mp.quad(f, pts + [mp.inf])
    if flip:
        A += 2 * k2() * mp.exp(PI * I / 4) * mp.sqrt(8) * sum(chi8(m) * mp.exp(-PI * I * m * m * u / 8) / 1 for m in range(1, 600, 2))
    return A


def rel(a, b):
    return mp.nstr(abs(a - b) / abs(b), 3)


def part_a():
    mp.mp.dps = 25
    print("(a) Theorem 51: R^{-1/8} m(-R) + c(u) P^{-1/8} m(-P) = N2(u), Im u > 0, R = e^{pi i u}, P = e^{-pi i/u}; N2 by the")
    print("    period integral (own) and by Lemma P11 (i) (own); m = m(1, q, -1) by its Lambert series.  dps = 25")
    for u in [0.2 + 0.9j, 0.5 + 0.05j, -0.5 + 0.05j, 2 + 0.03j, -1.7 + 0.04j, 0.03 + 0.02j, -0.02 + 0.05j, 6 + 8j, -9 + 2j,
              1.3 + 0.2j, -2.6 + 0.5j, 0.001 + 0.03j]:
        u = mp.mpc(u)
        t0 = time.time()
        R, P = mp.exp(PI * I * u), mp.exp(-PI * I / u)
        lhs = mp.exp(-PI * I * u / 8) * frakm(-R) + ctau(u) * mp.exp(PI * I / (8 * u)) * frakm(-P)
        n1 = N2_period(u)
        n2, _ = N2_ray(u)
        print("   u = %-14s |R| = %.3f |P| = %.3f  |N2| = %-9s vs period %-9s vs P11(i) %-9s periods agree %s  [%.0f s]" %
              (mp.nstr(u, 3), float(abs(R)), float(abs(P)), mp.nstr(abs(n1), 4), rel(lhs, n1), rel(lhs, n2), rel(n2, n1), time.time() - t0))
        sys.stdout.flush()


def part_b():
    mp.mp.dps = 25
    print("\n(b) Theorem 49: mu(1/2;tau) = R^{-1/4} m(R^2) - i c P^{-1/4} m(P^2) - R^{-1/4} phi(R)^4/(4 (R^2;R^2)^3), Im tau < 0,")
    print("    mu(1/2;tau) = int_0^inf e^{-pi i tau s^2}/cosh(pi s) ds by quadrature; R^a = e^{-pi i a tau}, P^a = e^{pi i a/tau}")
    for tau in [0.3 - 0.8j, 0.5 - 0.04j, -0.5 - 0.04j, 2 - 0.05j, -1.7 - 0.03j, 0.03 - 0.02j, -0.02 - 0.05j, 6 - 8j, -9 - 2j,
                -1.1 - 0.5j, 3.3 - 0.4j]:
        tau = mp.mpc(tau)
        t0 = time.time()
        R, P = mp.exp(-PI * I * tau), mp.exp(PI * I / tau)
        phi = mp.jtheta(3, 0, R)
        rhs = (mp.exp(PI * I * tau / 4) * frakm(R * R) - I * ctau(tau) * mp.exp(-PI * I / (4 * tau)) * frakm(P * P)
               - mp.exp(PI * I * tau / 4) * phi ** 4 / (4 * poch(R * R, R * R) ** 3))
        with mp.workdps(mp.mp.dps + 10):
            lhs = mp.quad(lambda s: mp.exp(-PI * I * tau * s * s) / mp.cosh(PI * s), [0, 0.5, 1, 2, 4, 8, 16, mp.inf])
        rhsp = (mp.power(R, -0.25) * frakm(R * R) - I * ctau(tau) * mp.power(P, -0.25) * frakm(P * P)
                - mp.power(R, -0.25) * phi ** 4 / (4 * poch(R * R, R * R) ** 3))
        print("   tau = %-14s |mu| = %-9s Thm 49 %-9s (principal powers: %s)  [%.0f s]" %
              (mp.nstr(tau, 3), mp.nstr(abs(lhs), 4), rel(rhs, lhs), rel(rhsp, lhs), time.time() - t0))
        sys.stdout.flush()


def Kint(al):
    """K(alpha) = int_0^inf e^{-alpha x^2/2} cosh(alpha x/2)/cosh(alpha x) dx on the ray x = t e^{-i arg(alpha)/2}"""
    d = mp.exp(-I * mp.arg(al) / 2)
    f = lambda t: mp.exp(-al * (t * d) ** 2 / 2) * mp.cosh(al * t * d / 2) / mp.cosh(al * t * d) * d
    s = 1 / mp.sqrt(abs(al))
    with mp.workdps(mp.mp.dps + 10):
        return +mp.quad(f, [0] + [s * k for k in (0.25, 0.5, 1, 2, 4, 8, 16)] + [mp.inf])


def Jint(al):
    d = mp.exp(-I * mp.arg(al) / 2)
    f = lambda t: mp.exp(-al * (t * d) ** 2) / mp.cosh(al * t * d) * d
    s = 1 / mp.sqrt(abs(al))
    with mp.workdps(mp.mp.dps + 10):
        return +mp.quad(f, [0] + [s * k for k in (0.25, 0.5, 1, 2, 4, 8, 16)] + [mp.inf])


def part_c():
    mp.mp.dps = 25
    print("\n(c) (L), (L1), (L3) of McIntosh/Andrews at many alpha (q = e^{-alpha}, q1 = e^{-beta}, alpha beta = pi^2); K, J by")
    print("    quadrature on the ray where alpha x^2 is real; B from memory, checked against its second form")
    q = mp.mpc(0.3, 0.4)
    print("   B forms agree: %s; A forms agree: %s" % (rel(B2a(q), B2b(q)), rel(A2b(q), A2(q))))
    for al in [1, 2.5, 0.6, 0.05, 0.15, 12, 40, mp.mpc(1.3, 0.8), mp.mpc(0.9, -1.1), 2 * mp.exp(1.45j), 2 * mp.exp(-1.45j),
               0.5 * mp.exp(1.5j), 8 * mp.exp(-1.5j), mp.mpc(0.02, 0.3)]:
        al = mp.mpc(al)
        t0 = time.time()
        be = PI ** 2 / al
        q, q1 = mp.exp(-al), mp.exp(-be)
        try:
            L = mp.exp(al / 8) * A2(q) - (mp.sqrt(PI / (16 * al)) * mp.exp(be / 8) * mu2(-q1) - mp.sqrt(al / (2 * PI)) * Kint(al))
            L1 = mp.exp(al / 8) * mu2(q) - (mp.sqrt(8 * PI / al) * mp.exp(-be / 2) * B2a(q1) + mp.sqrt(2 * al / PI) * Jint(al / 2))
            L3 = mp.exp(al / 8) * A2(-q) - (mp.sqrt(PI / (2 * al)) * mp.exp(-be / 2) * B2a(-q1) - mp.sqrt(al / (8 * PI)) * Jint(al / 2))
            sc = abs(mp.exp(al / 8) * A2(q)) + abs(mp.sqrt(al / (2 * PI)) * Kint(al))
            sc1 = abs(mp.exp(al / 8) * mu2(q)) + abs(mp.sqrt(2 * al / PI) * Jint(al / 2))
            print("   alpha = %-22s |q| = %.3f |q1| = %.3f  (L) %-9s (L1) %-9s (L3) %-9s [%.0f s]" %
                  (mp.nstr(al, 4), float(abs(q)), float(abs(q1)), mp.nstr(abs(L) / sc, 3), mp.nstr(abs(L1) / sc1, 3),
                   mp.nstr(abs(L3) / sc1, 3), time.time() - t0))
        except Exception as ex:  # noqa: BLE001
            print("   alpha = %-22s %s" % (mp.nstr(al, 4), str(ex)[:60]))
        sys.stdout.flush()


def part_d():
    mp.mp.dps = 25
    print("\n(d) Corollary H below the axis: F(u) + c(u) F(-1/u) = N2(u), F = sum (-2/m) e^{-pi i m^2 u/8}, Im u < 0; c principal")
    print("    (= continuation across the positive real axis); N2 by Lemma P11 (i) on a turned ray (continued across the positive")
    print("    real axis), and as a period integral with the root continued by hand plus twice the cut (own).")
    F = lambda u: sum(chi8(m) * mp.exp(-PI * I * m * m * u / 8) for m in range(1, 400, 2))
    for u in [0.4 - 0.7j, 1.5 - 0.05j, 0.3 - 0.02j, 4 - 3j, -0.4 - 0.7j, -1.5 - 0.05j, -0.3 - 0.02j, -4 - 3j, 0.02 - 0.03j,
              -0.02 - 0.03j, -1 - 0.2j]:
        u = mp.mpc(u)
        t0 = time.time()
        lhs = F(u) + ctau(u) * F(-1 / u)
        n3 = N2_any(u)
        phi = mp.arg(u)
        if phi > -mp.pi / 2 - 1.3:          # the turned ray is usable (angle below pi/2 - 0.02 is admissible)
            n2, th = N2_ray(u)
            ray = "ray (angle %s) %-9s" % (mp.nstr(th, 3), rel(lhs, n2))
        else:
            ray = "ray: angle would exceed pi/2 - 0.02"
        print("   u = %-14s |N2| = %-9s Cor H vs period integral %-9s vs %s [%.0f s]" % (mp.nstr(u, 3), mp.nstr(abs(n3), 4),
              rel(lhs, n3), ray, time.time() - t0))
        sys.stdout.flush()


def part_f():
    print("\n(f) the worst points of (a), (b) again at 40 digits (precision of the Lambert series of m near |q| = 1)")
    mp.mp.dps = 40
    for u in [2 + 0.03j, 0.03 + 0.02j, 0.001 + 0.03j]:
        u = mp.mpc(u)
        R, P = mp.exp(PI * I * u), mp.exp(-PI * I / u)
        lhs = mp.exp(-PI * I * u / 8) * frakm(-R) + ctau(u) * mp.exp(PI * I / (8 * u)) * frakm(-P)
        print("   Thm 51 u = %-14s %s" % (mp.nstr(u, 3), rel(lhs, N2_period(u))))
    for tau in [2 - 0.05j, 0.03 - 0.02j, -0.02 - 0.05j]:
        tau = mp.mpc(tau)
        R, P = mp.exp(-PI * I * tau), mp.exp(PI * I / tau)
        phi = mp.jtheta(3, 0, R)
        rhs = (mp.exp(PI * I * tau / 4) * frakm(R * R) - I * ctau(tau) * mp.exp(-PI * I / (4 * tau)) * frakm(P * P)
               - mp.exp(PI * I * tau / 4) * phi ** 4 / (4 * poch(R * R, R * R) ** 3))
        with mp.workdps(mp.mp.dps + 10):
            lhs = mp.quad(lambda s: mp.exp(-PI * I * tau * s * s) / mp.cosh(PI * s), [0, 0.5, 1, 2, 4, 8, 16, mp.inf])
        print("   Thm 49 tau = %-14s %s" % (mp.nstr(tau, 3), rel(rhs, lhs)))


def part_e():
    mp.mp.dps = 25
    print("\n(e) the homogeneous solution h of v58 §2: h + c(u) h(-1/u) = 0 (Im u > 0); and G with Y replaced by Y + h in the")
    print("    sign-twist law N = G(R) - M G(P) (own N, M): it must hold again (S2 says Y is free up to such h)")

    def h(u):
        R = mp.exp(PI * I * u)
        th = poch(-R, R * R) ** 5 * poch(R * R, R * R)
        return mp.exp(-PI * I * u / 8) * th * (poch(R, R * R) ** 8 - 16 * R * poch(-R * R, R * R) ** 8) / poch(-R, R * R) ** 8
    for u in [0.2 + 0.9j, -0.6 + 0.4j, 1.7 + 0.3j, 0.05 + 0.1j]:
        u = mp.mpc(u)
        print("   u = %-12s |h| = %-9s |h + c h'|/|h| = %s" % (mp.nstr(u, 3), mp.nstr(abs(h(u)), 4), mp.nstr(abs(h(u) + ctau(u) * h(-1 / u)) / abs(h(u)), 3)))
    mp.mp.dps = 20
    for tau in [0.3 - 0.6j, -1.6 - 0.5j, 1.7 - 0.4j]:
        tau = mp.mpc(tau)
        N, M = NM(tau)
        R, P = mp.exp(-PI * I * tau), mp.exp(PI * I / tau)
        u = -tau

        def G(Rv, uu, add):
            y = frakm(-Rv) + (mp.exp(PI * I * uu / 8) * h(uu) if add else 0)   # R^{1/8} Y = y; Y += h  ->  y += R^{1/8} h
            return tR(Rv) * Vm(Rv) / 2 + (s0R(Rv) + poch(-Rv, Rv * Rv) * y) * Vp(Rv) / 2
        for add in (False, True):
            e = mnorm(G(R, u, add) - M * G(P, -1 / u, add) - N) / mnorm(N)
            print("   tau = %-12s Y %-8s law residual %s" % (mp.nstr(tau, 3), "+ h" if add else "", mp.nstr(e, 3)))
        # a non-solution as a control: Y + 1
        G2 = lambda Rv, uu: tR(Rv) * Vm(Rv) / 2 + (s0R(Rv) + poch(-Rv, Rv * Rv) * (frakm(-Rv) + mp.exp(PI * I * uu / 8))) * Vp(Rv) / 2
        print("   tau = %-12s Y + 1 (control)  law residual %s" % (mp.nstr(tau, 3), mp.nstr(mnorm(G2(R, u) - M * G2(P, -1 / u) - N) / mnorm(N), 3)))


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e, "f": part_f}[sys.argv[1]]()
