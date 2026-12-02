"""Priority 1 (g): v54's third-order law (W3) against a printed source.
Printed: Zwegers 2001 (Contemp. Math. 291), Theorem 3.6, as quoted with all definitions in arXiv:1003.4433 §4.1 (Theorem 4.1 there):
  F = (q^{-1/24} f(q), 2 q^{1/3} w(q^{1/2}), 2 q^{1/3} w(-q^{1/2})),  G_1 = -sum (n + 1/6) e^{3 pi i (n+1/6)^2 z},
  G_2 = sum (-1)^n (n + 1/3) e^{3 pi i (n+1/3)^2 z},  G_3 = sum (n + 1/3) e^{3 pi i (n+1/3)^2 z},
  G(tau) = 2 i sqrt3 int_{-taubar}^{i inf} (G_1, G_2, G_3)^T / sqrt(-i(tau + z)) dz,  H = F - G:
  H(tau + 1) = [z24^-1, 0, 0; 0, 0, z3; 0, z3, 0] H(tau),  H(-1/tau)/sqrt(-i tau) = [0, 1, 0; 1, 0, 0; 0, 0, -1] H(tau).
v54: F3(tau) = (-i tau)^{-1/2} rho3 F3(-1/tau) + N3(tau), N3 = k3 int_0^{i inf} h3(z) (z + tau)^{-1/2} dz, h3 = (g1, g0, -g2),
  k3 = -2 sqrt3 e^{-pi i/4}, with g0 = G_2, g1 = G_1, g2 = G_3 (v54 §1)."""
import sys
import mpmath as mp

I = mp.mpc(0, 1)
PI = mp.pi


def tol():
    return mp.mpf(10) ** (-mp.mp.dps - 5)


def f3(q):
    s, n, d = mp.mpc(0), 0, mp.mpc(1)
    while True:
        t = q ** (n * n) / d ** 2
        s += t
        if n > 5 and abs(t) < tol():
            return s
        n += 1
        d *= 1 + q ** n


def om3(q):
    s, n, d = mp.mpc(0), 0, mp.mpc(1) - q
    while True:
        t = q ** (2 * n * (n + 1)) / d ** 2
        s += t
        if n > 5 and abs(t) < tol():
            return s
        n += 1
        d *= 1 - q ** (2 * n + 1)


def Fvec(tau):
    q = mp.exp(2 * PI * I * tau)
    h = mp.exp(PI * I * tau)
    e = lambda a: mp.exp(2 * PI * I * a * tau)
    return mp.matrix([e(-mp.mpf(1) / 24) * f3(q), 2 * e(mp.mpf(1) / 3) * om3(h), 2 * e(mp.mpf(1) / 3) * om3(-h)])


def coeffs():
    """the three theta series as lists of (coefficient, lambda): term c e^{pi i lambda z}, lambda = 3 (n + a)^2"""
    out = []
    for a, sgn, alt in ((mp.mpf(1) / 6, -1, False), (mp.mpf(1) / 3, 1, True), (mp.mpf(1) / 3, 1, False)):
        L = []
        for n in range(-60, 61):
            c = sgn * (n + a) * ((-1) ** (n % 2) if alt else 1)
            L.append((c, 3 * (n + a) ** 2))
        out.append(L)
    return out


CO = None


def G_printed(tau, s3=1):
    """2 i sqrt3 int_{-taubar}^{i inf} G(z) (-i(tau+z))^{-1/2} dz termwise: z = -taubar + i t, -i(tau + z) = 2y + t;
    int_0^inf e^{pi i lam (-taubar + i t)} (2y + t)^{-1/2} i dt = i e^{-pi i lam taubar} e^{2 pi lam y} lam^{-1/2} erfc(sqrt(2 pi lam y))"""
    global CO
    if CO is None:
        CO = coeffs()
    y = mp.im(tau)
    res = []
    for L in CO:
        s = mp.mpc(0)
        for c, lam in L:
            s += c * I * mp.exp(-PI * I * lam * mp.conj(tau)) * mp.exp(2 * PI * lam * y) * mp.erfc(mp.sqrt(2 * PI * lam * y)) / mp.sqrt(lam)
        res.append(s)
    res[2] *= s3
    return 2 * I * mp.sqrt(3) * mp.matrix(res)


def N3_v54(tau):
    sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "stress6"))
    import p6_order3
    return p6_order3.N3(tau)


def N3_termwise(tau):
    """k3 int_0^{i inf} h3(z) (z + tau)^{-1/2} dz termwise: z = i t, (z + tau) = i u, u = t - i tau (Re u > 0):
    int = i e^{-pi i lam tau} e^{-i pi/4} int_{-i tau}^{inf} e^{-pi lam u} u^{-1/2} du = i e^{-i pi/4} e^{-pi i lam tau} (pi lam)^{-1/2} Gamma(1/2, -pi i lam tau)"""
    global CO
    if CO is None:
        CO = coeffs()
    k3 = -2 * mp.sqrt(3) * mp.exp(-PI * I / 4)
    res = []
    for idx, L in enumerate(CO):
        s = mp.mpc(0)
        for c, lam in L:
            s += c * I * mp.exp(-I * PI / 4) * mp.exp(-PI * I * lam * tau) * mp.gammainc(mp.mpf(1) / 2, -PI * I * lam * tau) / mp.sqrt(PI * lam)
        res.append(s)
    h = [res[0], res[1], -res[2]]          # h3 = (g1, g0, -g2) = (G1, G2, -G3)
    return k3 * mp.matrix(h)


def mn(v):
    return max(abs(x) for x in v)


def main():
    mp.mp.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 25
    rho = mp.matrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]])
    z24, z3 = mp.exp(2 * PI * I / 24), mp.exp(2 * PI * I / 3)
    Tm = mp.matrix([[1 / z24, 0, 0], [0, 0, z3], [0, z3, 0]])
    print("(W3) against Zwegers 2001, Theorem 3.6 (as printed in arXiv:1003.4433, Theorem 4.1, with its definitions of G_1, G_2, G_3); %d digits" % mp.mp.dps)
    print("   (1) S-law |H(-1/tau)/sqrt(-i tau) - rho3 H(tau)|/|H| and (2) T-law |H(tau+1) - T H(tau)|/|H|, H = F - G, with G as printed,")
    print("       and (1'), (2') with the sign of G_3 reversed; (3) v54's N3 (round 6's quadrature) against G(tau) - (-i tau)^{-1/2} rho3 G(-1/tau)")
    print("       for both signs; (4) v54's (W3) from the q-series")
    for tau in (mp.mpc(0.3, 0.9), mp.mpc(-0.2, 1.1), mp.mpc(0, 1), mp.mpc(0.45, 0.7), mp.mpc(0.1, 0.45), mp.mpc(-0.6, 0.5)):
        F, Fm, Fp = Fvec(tau), Fvec(-1 / tau), Fvec(tau + 1)
        sq = mp.sqrt(-I * tau)
        N3 = N3_v54(tau)
        cells = []
        for s3 in (1, -1):
            G, Gm, Gp = G_printed(tau, s3), G_printed(-1 / tau, s3), G_printed(tau + 1, s3)
            H, Hm, Hp = F - G, Fm - Gm, Fp - Gp
            c1 = mn(Hm / sq - rho * H) / mn(H)
            c2 = mn(Hp - Tm * H) / mn(H)
            c3 = mn(N3 - (G - rho * Gm / sq)) / mn(N3)
            cells.append("%s %s %s" % (mp.nstr(c1, 3), mp.nstr(c2, 3), mp.nstr(c3, 3)))
        c4 = mn(F - rho * Fm / sq - N3) / mn(F)
        print("   tau = %-12s G as printed: (1) (2) (3) = %s;  G_3 reversed: (1') (2') (3') = %s;  (4) %s" %
              (mp.nstr(tau, 3), cells[0], cells[1], mp.nstr(c4, 3)))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
