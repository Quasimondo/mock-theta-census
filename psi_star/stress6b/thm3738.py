"""Priority 3: Theorems 37, 38 and Corollaries E, F (v55, v56) at the edges. Right sides typed in from the text (own code);
left sides by direct quadrature along b(L* + i eta) with 1/Phi_b as the product of v55 §1 (round-4 phib), and, for J at
strip 0, also my round-4 kernel_integral (its own line). Im x < 0, Q = e^{-2 pi i x}, P = e^{pi i/x}, Q^a = e^{-2 pi i a x},
P^a = e^{pi i a/x}, b = sqrt(x) principal, sigma = -i/(2x)."""
import sys
import time
from core import *

PH = c4.phib


def Qp(x, a): return mp.exp(-2 * PI * I * a * x)
def Pp(x, a): return mp.exp(PI * I * a / x)


def gam(c, x):
    return mp.power(I * x, -mp.mpf(1) / 2) * mp.exp(-PI * I * c * c / x)


def mu(c, x):
    """Mordell integral over the line through 0 at the angle th = (-pi/2 - arg x)/2, where e^{-pi i x s^2} is a real
    Gaussian (same value as over R: the sector between them contains no pole, the poles being on the imaginary axis, and
    the Gaussian decays throughout it). Guard digits against the e^{2 pi c s} growth.
    (A first version used L* itself; for x near the negative real axis L* runs within 0.02 of the poles +-i/2 and the
    Gaussian there is mostly oscillation; that cost 10 digits in sign.py d.)"""
    d = mp.exp(I * (-PI / 2 - mp.arg(x)) / 2)
    with mp.workdps(mp.mp.dps + 30 + int(abs(c) * 3)):
        dec = abs(mp.re(PI * I * x * d * d))
        w = 1 / mp.sqrt(dec)
        cen = mp.re(2 * PI * c * d) / (2 * dec)
        pts = sorted(set([k * w for k in range(-9, 10)] + [cen + k * w for k in range(-9, 10)]))
        f = lambda t: mp.exp(-PI * I * x * (t * d) ** 2 + 2 * PI * c * t * d) / (1 + mp.exp(2 * PI * t * d)) * d
        return +mp.quad(f, [-mp.inf] + pts + [mp.inf])


def NQ(v, x):
    s, j, den = mp.mpc(0), 0, mp.mpc(1)
    Q = Qp(x, 1)
    while True:
        t = Qp(x, j * j) * v ** j / den
        s += t
        if j > 6 and abs(t) < tol():
            return s
        j += 1
        den *= 1 - Q ** j


def cj(j, x):
    return Qp(x, mp.mpf(j * j) / 2) / poch(Qp(x, 1), Qp(x, 1), j)


def Qsum(a, x, kind, c0=0):
    """Q0^{c0}(a) (kind 0) and Q1(a) (kind 1): sums over j > m >= 0"""
    z = mp.exp(2 * PI * I * a)
    pref = (I if kind == 0 else -1) * Qp(x, mp.mpf(3) / 8) * mp.exp(-PI * I * a)
    s = mp.mpc(0)
    j = 1
    while True:
        cjj = cj(j, x)
        row = mp.mpc(0)
        for m in range(j):
            e = mp.mpf(2 * j * m + j - 1 - m - m * m) / 2
            if kind == 0:
                row += cjj * mp.exp(2 * PI * I * j * c0) * z ** (-m) * Qp(x, e)
            else:
                row += (-1) ** j * cjj * (-z) ** (-m) * Qp(x, e)
        s += row
        if j > 6 and abs(row) < tol():
            return pref * s
        j += 1


def rho_k(k, x, wt):
    P2 = Pp(x, 2)
    return (-1) ** (k + 1) * wt * Pp(x, k * k + 3 * k + 1) / (poch(P2, P2) * poch(P2, P2, k) * (1 - wt * Pp(x, 2 * k + 1)))


def rho2_k(k, x):
    P2 = Pp(x, 2)
    return (-1) ** k * Pp(x, k * k + k) / (poch(P2, P2) * poch(P2, P2, k))


def CE(a1, x, rk):
    """C[r](a1), E[r](a1)"""
    C = E = mp.mpc(0)
    k = 0
    while True:
        base = rk(k) * Pp(x, (k + mp.mpf(1) / 2) ** 2) * mp.exp(-2 * PI * I * a1 * (k + mp.mpf(1) / 2) / x)
        C += (-1) ** k * base
        if k >= 1:
            E += base * sum((-1) ** (k - i) * gam(a1 - mp.mpf(1) / 2 - i, x) for i in range(1, k + 1))
        if k > 4 and abs(base) * (k + 1) * max(1, abs(gam(a1 - k - 1, x))) < tol():
            return C, E
        k += 1
        if k > 400:
            return C, E


def thm37(x, a):
    b = c4.sqrtp(x)
    z = mp.exp(2 * PI * I * a)
    r0 = 1 / poch(Pp(x, 1), Pp(x, 2))
    C, E = CE(a, x, lambda k: rho_k(k, x, 1))
    C2, E2 = CE(a, x, lambda k: rho2_k(k, x))
    nq = NQ(1 / z, x)
    q1 = Qsum(a, x, 1)
    J = b * (nq * (r0 * mu(a, x) + C * mu(a - 0.5, x) + E) + r0 * Qsum(a, x, 0) + C * q1)
    Iv = b * (nq * (C2 * mu(a - 0.5, x) + E2) + C2 * q1)
    return J, Iv


def thm38(x, a, c0):
    """J(a1/b; wt) with a1 = a - c0, wt = e^{2 pi i c0/x}"""
    b = c4.sqrtp(x)
    a1 = a - c0
    wt = mp.exp(2 * PI * I * c0 / x)
    z1 = mp.exp(2 * PI * I * a1)
    r0h = mp.exp(PI * I * c0 ** 2 / x + 2 * PI * I * a1 * c0 / x) / poch(Pp(x, 1) * wt, Pp(x, 2))
    C, E = CE(a1, x, lambda k: rho_k(k, x, wt))
    return b * (NQ(1 / z1, x) * (r0h * mu(a, x) + C * mu(a1 - 0.5, x) + E) + r0h * Qsum(a, x, 0, c0) + C * Qsum(a1, x, 1))


def quad_line(u, x, wt=None, eta=0):
    """int over y = b(t sigma + i eta) of e^{-pi i y^2 + 2 pi u y}/Phi_b(y) [/(1 + e^{2 pi y/b}/wt)] dy"""
    b = c4.sqrtp(x)
    sg = -I / (2 * x)

    def f(t):
        s = t * sg + I * eta
        y = b * s
        v = mp.exp(-PI * I * y * y + 2 * PI * u * y) / PH(y, x) * b * sg
        if wt is not None:
            v = v / (1 + mp.exp(2 * PI * s) / wt)
        return v
    dec = PI * abs(mp.re(I / (4 * x)))
    T = mp.sqrt((mp.mp.dps + 15) * mp.log(10) / dec) + abs(u) * 3 / mp.sqrt(dec)
    with mp.workdps(mp.mp.dps + 15):
        return +mp.quad(f, mp.linspace(-T, T, 41))


def rel(a, b):
    return mp.nstr(abs(a - b) / abs(b), 3)


def part37():
    mp.mp.dps = 25
    print("(a) Theorem 37 (J, I) and Corollary F against quadrature along b L*.  dps = 25")
    pts = [(0.3 - 0.8j, 0.37), (0.3 - 0.8j, 1 + (0.3 - 0.8j) + 1e-7), (0.3 - 0.8j, 0.5 + (0.3 - 0.8j) + 1e-7),
           (0.3 - 0.8j, 2), (0.3 - 0.8j, 0.5), (-0.5 - 0.6j, -2.3 + 0.4j), (0.3 - 0.8j, 3.1 + 1.2j),
           (0.05 - 0.08j, 0.37), (4 - 3j, 0.37), (2 - 0.25j, 0.6), (-1.5 - 0.25j, 0.2 + 0.1j), (0.8 - 0.15j, 1.3)]
    for x, a in pts:
        x, a = mp.mpc(x), mp.mpc(a)
        t0 = time.time()
        b = c4.sqrtp(x)
        try:
            J, Iv = thm37(x, a)
            Jq = quad_line(a / b, x, wt=mp.mpf(1))
            Iq = quad_line(a / b, x)
            # Corollary F
            z = mp.exp(2 * PI * I * a)
            C2a, E2a = CE(a, x, lambda k: rho2_k(k, x))
            C2b, E2b = CE(a - 1, x, lambda k: rho2_k(k, x))
            Iam1 = quad_line((a - 1) / b, x)
            lhs = C2a * Iam1 + C2b * Iq
            rhs = b * NQ(1 / z, x) * (C2a * C2b * gam(a - 1.5, x) + C2a * E2b + C2b * E2a)
            print("   x = %-14s a = %-22s |J| %-9s J %-9s |I| %-9s I %-9s  Cor F %-9s [%.0f s]" %
                  (mp.nstr(x, 3), mp.nstr(a, 6), mp.nstr(abs(Jq), 3), rel(J, Jq), mp.nstr(abs(Iq), 3), rel(Iv, Iq),
                   mp.nstr(abs(lhs - rhs) / max(abs(lhs), abs(C2a * Iam1)), 3), time.time() - t0))
        except Exception as ex:  # noqa: BLE001
            print("   x = %-14s a = %-22s %s" % (mp.nstr(x, 3), mp.nstr(a, 6), str(ex)[:70]))
        sys.stdout.flush()


def part38():
    mp.mp.dps = 25
    print("\n(b) Theorem 38 and Corollary E at kappa-hat = Im kappa/Im x near -1/2 and 3/2, kappa = c0 + x/2; quadrature along")
    print("    b(L* + i eta) with max(kh - 1, -1/2) < eta < min(kh, 1/2) (midpoint).  dps = 25")
    for x, kh, a, re_k in [(0.3 - 0.8j, 0.0, 0.37, 0.0), (0.3 - 0.8j, -0.45, 0.37, 0.1), (0.3 - 0.8j, -0.49, 0.2 + 0.1j, 0.3),
                           (0.3 - 0.8j, 1.45, 0.37, 0.1), (0.3 - 0.8j, 1.49, 0.6, -0.2), (-0.5 - 0.6j, 1.3, 0.1 + 0.2j, 0.25),
                           (2 - 0.25j, 0.5, 0.4, 0.1), (0.05 - 0.08j, 0.3, 0.37, 0.02), (4 - 3j, -0.3, 0.37, 0.5)]:
        x, a = mp.mpc(x), mp.mpc(a)
        t0 = time.time()
        kappa = re_k + I * kh * mp.im(x)
        c0 = kappa - x / 2
        a1 = a - c0
        wt = mp.exp(2 * PI * I * c0 / x)
        b = c4.sqrtp(x)
        eta = (max(kh - 1, -0.5) + min(kh, 0.5)) / 2
        try:
            J = thm38(x, a, c0)
            Jq = quad_line(a1 / b, x, wt=wt, eta=eta)
            # Corollary E
            z, z1 = mp.exp(2 * PI * I * a), mp.exp(2 * PI * I * a1)
            Cw, Ew = CE(a1, x, lambda k: rho_k(k, x, wt))
            C2a1, E2a1 = CE(a1, x, lambda k: rho2_k(k, x))
            C2h, E2h = CE(a + 0.5, x, lambda k: rho2_k(k, x))
            r0h = mp.exp(PI * I * c0 ** 2 / x + 2 * PI * I * a1 * c0 / x) / poch(Pp(x, 1) * wt, Pp(x, 2))
            nq1, nqm = NQ(1 / z1, x), NQ(-1 / z, x)
            S = nq1 * (Ew - Cw * E2a1 / C2a1 - r0h * E2h / C2h) + r0h * (Qsum(a, x, 0, c0) - nq1 * Qsum(a + 0.5, x, 1) / nqm)
            JE = Cw / C2a1 * quad_line(a1 / b, x) + r0h * nq1 / (nqm * C2h) * quad_line((a + 0.5) / b, x) + b * S
            print("   x = %-12s kh = %-6s eta = %-7s a = %-12s |J| %-9s Thm 38 %-9s Cor E %-9s [%.0f s]" %
                  (mp.nstr(x, 3), kh, mp.nstr(eta, 3), mp.nstr(a, 3), mp.nstr(abs(Jq), 3), rel(J, Jq), rel(JE, Jq), time.time() - t0))
        except Exception as ex:  # noqa: BLE001
            print("   x = %-12s kh = %-6s %s" % (mp.nstr(x, 3), kh, str(ex)[:70]))
        sys.stdout.flush()


if __name__ == "__main__":
    if sys.argv[1] in ("37", "38"):
        {"37": part37, "38": part38}[sys.argv[1]]()


def part38b():
    """the two points of (b) next to the ends of the kappa-hat range: the line passes 0.005 from a kernel pole and from a
    pole of 1/Phi_b, so refine the quadrature (more pieces) and see whether the difference moves"""
    mp.mp.dps = 25
    print("\n(b2) refinement at kappa-hat = -0.49, 1.49 (line 0.005 from poles on both sides)")
    global quad_line
    base = quad_line
    for x, kh, a, re_k in [(0.3 - 0.8j, -0.49, 0.2 + 0.1j, 0.3), (0.3 - 0.8j, 1.49, 0.6, -0.2)]:
        x, a = mp.mpc(x), mp.mpc(a)
        kappa = re_k + I * kh * mp.im(x)
        c0 = kappa - x / 2
        a1 = a - c0
        wt = mp.exp(2 * PI * I * c0 / x)
        b = c4.sqrtp(x)
        eta = (max(kh - 1, -0.5) + min(kh, 0.5)) / 2
        J = thm38(x, a, c0)
        for npieces in (41, 401, 2001):
            sg = -I / (2 * x)

            def f(t):
                s = t * sg + I * eta
                y = b * s
                return mp.exp(-PI * I * y * y + 2 * PI * a1 / b * y) / PH(y, x) * b * sg / (1 + mp.exp(2 * PI * s) / wt)
            dec = PI * abs(mp.re(I / (4 * x)))
            T = mp.sqrt((mp.mp.dps + 15) * mp.log(10) / dec) + abs(a1 / b) * 3 / mp.sqrt(dec)
            with mp.workdps(mp.mp.dps + 15):
                Jq = +mp.quad(f, mp.linspace(-T, T, npieces))
            print("   kh = %-6s %5d pieces: Thm 38 vs quadrature %s" % (kh, npieces, rel(J, Jq)))
            sys.stdout.flush()


if __name__ == "__main__" and sys.argv[1] == "38b":
    part38b()


def part37b():
    print("\n(a2) the point a = 3.1 + 1.2i of (a) again at 40 digits (|I| ~ 1e8: cancellation in the formula?)")
    mp.mp.dps = 40
    x, a = mp.mpc(0.3, -0.8), mp.mpc(3.1, 1.2)
    b = c4.sqrtp(x)
    J, Iv = thm37(x, a)
    print("   J %s  I %s" % (rel(J, quad_line(a / b, x, wt=mp.mpf(1))), rel(Iv, quad_line(a / b, x))))


if __name__ == "__main__" and sys.argv[1] == "37b":
    part37b()
