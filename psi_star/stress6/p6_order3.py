"""Priority 6, v54: order 3. (W3) from the q-series of f, omega against own period integrals of h3 at the edges; Lemma P8;
Theorem 36 below the axis; f*(1/q) = 2 psi(q). Own code (characters/theta functions typed in from v54 §1)."""
import sys
import time
from core6 import I, PI, mp, mnorm

RHO3 = mp.matrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]])


def k3():
    return -2 * mp.sqrt(3) * mp.exp(-PI * I / 4)


def _terms(nmax):
    out = []
    for n in range(-nmax, nmax + 1):
        out.append((0, -1, mp.mpf(n) + mp.mpf(1) / 6))          # g1
        out.append((1, (-1) ** (n % 2), mp.mpf(n) + mp.mpf(1) / 3))   # g0
        out.append((2, -1, mp.mpf(n) + mp.mpf(1) / 3))          # -g2
    return out


def h3_series(z):
    v = [mp.mpc(0)] * 3
    nmax = int(mp.sqrt((mp.mp.dps + 10) * 2.31 / (3 * PI * mp.im(z)))) + 3
    for comp, c, a in _terms(nmax):
        v[comp] += c * a * mp.exp(3 * PI * I * a * a * z)
    return mp.matrix(v)


def h3(z):
    z = mp.mpc(z)
    if abs(z) >= 1:
        return h3_series(z)
    return -mp.power(-I * z, -mp.mpf(3) / 2) * RHO3 * h3_series(-1 / z)


def cut3(tau):
    """int_{-tau}^{-tau+i inf} h3(z)(z+tau)^{-1/2}dz termwise: c a e^{3 pi i a^2 z} -> c sgn(a) e^{-3 pi i a^2 tau} e^{i pi/4}/sqrt 3"""
    v = [mp.mpc(0)] * 3
    nmax = int(mp.sqrt((mp.mp.dps + 10) * 2.31 / (3 * PI * -mp.im(tau)))) + 3
    for comp, c, a in _terms(nmax):
        v[comp] += c * mp.sign(a) * mp.exp(-3 * PI * I * a * a * tau)
    return mp.exp(PI * I / 4) / mp.sqrt(3) * mp.matrix(v)


def N3(tau):
    y0 = -mp.im(tau)
    flip = mp.im(tau) < 0 and mp.re(tau) < 0

    def f(y):
        r = mp.power(I * y + tau, -mp.mpf(1) / 2)
        if flip and y > y0:
            r = -r
        return h3(I * y) * r * I
    pts = [mp.mpf(0), mp.mpf(0.25), mp.mpf(1), mp.mpf(4), mp.mpf(16)]
    if y0 > 0:
        pts = sorted(set(pts + [y0, y0 / 2, 2 * y0]))
    pts += [mp.inf]
    A = mp.matrix([mp.quad(lambda y: f(y)[k], pts) for k in range(3)])
    if flip:
        A = A + 2 * cut3(tau)
    return k3() * A


def fser(q):
    s, n, poch = mp.mpc(0), 0, mp.mpc(1)
    while True:
        t = q ** (n * n) / poch ** 2
        s += t
        if abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5) and n > 3:
            return s
        n += 1
        poch *= 1 + q ** n


def omser(q):
    s, n, poch = mp.mpc(0), 0, 1 - q
    while True:
        t = q ** (2 * n * (n + 1)) / poch ** 2
        s += t
        if abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5) and n > 3:
            return s
        n += 1
        poch *= (1 - q ** (2 * n + 1))


def F3(tau):
    q = mp.exp(2 * PI * I * tau)
    r = mp.exp(PI * I * tau)
    q13 = mp.exp(2 * PI * I * tau / 3)
    return mp.matrix([mp.exp(-2 * PI * I * tau / 24) * fser(q), 2 * q13 * omser(r), 2 * q13 * omser(-r)])


def psi_rogers(Q):
    s, n = mp.mpc(0), 0
    while True:
        t = Q ** (n * (3 * n + 1) // 2) * (1 - Q ** (2 * n + 1))
        s += t
        if abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5) and n > 3:
            return s
        n += 1


def G36(tau):
    Q = lambda e: mp.exp(-2 * PI * I * tau * e)
    s2 = s3 = mp.mpc(0)
    nmax = int(mp.sqrt((mp.mp.dps + 10) * 2.31 * 6 / (2 * PI * -mp.im(tau))) / 3) + 3
    for n in range(-nmax, nmax + 1):
        sg = mp.sign(3 * n + 1)
        e = mp.mpf((3 * n + 1) ** 2) / 6
        s2 += (-1) ** (n % 2) * sg * Q(e)
        s3 += sg * Q(e)
    return mp.matrix([2 * Q(mp.mpf(1) / 24) * psi_rogers(mp.exp(-2 * PI * I * tau)), -2 * s2, 2 * s3])


def rel(a, b):
    return mp.nstr(mnorm(a - b) / mnorm(b), 3)


def main():
    print("(e) order 3, v54.  dps = %d" % mp.mp.dps)
    for z in [mp.mpc(0.3, 1.2), mp.mpc(-1.1, 1.6)]:
        print("   Lemma P8 at z = %-10s %s" % (mp.nstr(z, 3), rel(-mp.power(-I * z, 1.5) * RHO3 * h3_series(z), h3_series(-1 / z))))
    print("   (W3) above the axis: F3 - (-i tau)^{-1/2} rho3 F3(-1/tau) vs k3 int h3 (own quadrature)")
    for tau in [mp.mpc(0, 1), mp.mpc(0.3, 0.9), mp.mpc(0.45, 0.7), mp.mpc(-0.4, 0.1), mp.mpc(0.2, 0.05), mp.mpc(2.5, 0.2),
                mp.mpc(-6, 0.3), mp.mpc(0.05, 0.05)]:
        t = time.time()
        try:
            lhs = F3(tau) - mp.power(-I * tau, -mp.mpf(1) / 2) * RHO3 * F3(-1 / tau)
            print("   tau = %-12s |N3| = %-9s %s [%.0f s]" % (mp.nstr(tau, 3), mp.nstr(mnorm(lhs), 5), rel(lhs, N3(tau)), time.time() - t))
        except Exception as ex:  # noqa: BLE001
            print("   tau = %-12s %s" % (mp.nstr(tau, 3), str(ex)[:60]))
        sys.stdout.flush()
    print("   Theorem 36 below the axis: G - c rho3 G(-1/tau) vs N3 (continued, own)")
    for tau in [mp.mpc(0.4, -0.7), mp.mpc(-0.3, -0.9), mp.mpc(0.5, -0.02), mp.mpc(-0.5, -0.02), mp.mpc(3, -0.1),
                mp.mpc(-3, -0.1), mp.mpc(0.02, -0.02), mp.mpc(-0.02, -0.02), mp.mpc(4, -6)]:
        t = time.time()
        G = G36(tau)
        c = mp.exp(PI * I / 4) * mp.power(tau, -mp.mpf(1) / 2)
        lhs = G - c * RHO3 * G36(-1 / tau)
        print("   tau = %-14s %s [%.0f s]" % (mp.nstr(tau, 3), rel(lhs, N3(tau)), time.time() - t))
        sys.stdout.flush()
    print("   f*(1/q) = 2 psi(q), f*(X) = 1 + sum (-1)^{n+1} X^n/(-X;X)_n summed directly at |X| > 1; and f* = f inside")
    for X in [mp.mpc(1.3, 0.6), mp.mpc(-0.9, 1.1), mp.mpc(1.01, 0.03)]:
        s, poch, n = mp.mpc(1), mp.mpc(1), 1
        while True:
            poch *= 1 + X ** n
            t = (-1) ** (n + 1) * X ** n / poch
            s += t
            if abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5) and n > 5:
                break
            n += 1
        print("   X = %-12s |f*(X) - 2 psi(1/X)| = %s" % (mp.nstr(X, 3), mp.nstr(abs(s - 2 * psi_rogers(1 / X)), 3)))
    for q in [mp.mpc(0.5, 0.3), mp.mpc(-0.7, 0.2)]:
        s, poch, n = mp.mpc(1), mp.mpc(1), 1
        while True:
            poch *= 1 + q ** n
            t = (-1) ** (n + 1) * q ** n / poch
            s += t
            if abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5) and n > 5:
                break
            n += 1
        print("   q = %-12s |f*(q) - f(q)| = %s" % (mp.nstr(q, 3), mp.nstr(abs(s - fser(q)), 3)))


if __name__ == "__main__":
    mp.mp.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    main()
