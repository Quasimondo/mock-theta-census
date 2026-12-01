"""Priority 1 of round 9: the steps through the integrals (v80-v84), with my own J, I below the axis (Theorem 37 of
round 6b; direct quadrature along b L* as a second method) and my own q-Borel sums (borel9.py).
 a: Theorem 82 for the three pairs and the mean form, 12 x, a off the lattice and next to the poles
 b: Theorem 83 at generic and near-singular directions; the wrong pairing of v81 as control
 c: Lemma P49 (a), (b), (c); Proposition Q (i) on its own
 d: Lemma P50 (K[n_P] = kappa n_Q), also next to the poles z = -Q^k
 e: Theorem 81 / Lemma P52: eps(nu) kappa+ = (Q;Q^2)^2 delta(mu)/2 for corresponding directions; S-forms; cusp limit
 f: Observation L1, k = -6 .. 6, at the 12 points
 g: Theorem 80 (D1) in full with my own G (W, t, V+-): eps from the Borel sums; eps(-1) + eps(R) = 0; eps(-R) = -s^h/8
 h: Theorem 84: the law of the pair for the Borel sums with my own N, M (round 4); Theorem 85 (b)"""
import sys
import time
from borel9 import *

sys.path.insert(0, os.path.join(HERE, "..", "stress7"))
import core7     # noqa: E402

GRID = [complex(r, i) for i in (-0.1, -0.5, -2.0) for r in (-2.3, -0.4, 0.3, 1.7)]


def rel(a, b):
    return mp.nstr(abs(a - b) / max(abs(a), abs(b)), 3)


def pairs(x):
    R = -Pp(x, 1)
    return [("(Q^1/2,-1)", -x / 2, Qp(x, mp.mpf(1) / 2), mp.mpf(-1)), ("(-Q^1/2,R)", mp.mpf(1) / 2 - x / 2, -Qp(x, mp.mpf(1) / 2), R),
            ("(-1,-R)", mp.mpf(1) / 2, mp.mpf(-1), -R)]


def dist_lat(al, x):
    """distance of alpha from the lattice Z + xZ (in the alpha-plane)"""
    best = mp.inf
    for m in range(-3, 4):
        for n in range(-3, 4):
            best = min(best, abs(al - m - n * x))
    return best


def part_a(points=GRID, dps=22):
    mp.mp.dps = dps
    print("(a) Theorem 82: f_mu(e^{2 pi i a}) = Phi[g_nu](a) for the three pairs; and F° = Phi[U°]. %d digits." % dps)
    print("    a off the lattice (0.45 - 0.1i, 0.62 + 0.08i, 0.21 + 0.37i) and next to the poles of f_{Q^1/2}: a = 1/2 + x/2 + 1e-6,")
    print("    a = 1/2 + x/2 - x + 1e-6 (z next to -mu^{-1} Q^k, k = 0, 1). Distances of alpha from Z + xZ: x/2, 1/2 + x/2, 1/2 -> |x|/2 etc.")
    for x in points:
        x = mp.mpc(x)
        t0 = time.time()
        al = [mp.mpc(0.45, -0.1), mp.mpc(0.62, 0.08), mp.mpc(0.21, 0.37), mp.mpf(1) / 2 + x / 2 + mp.mpf(10) ** -6,
              mp.mpf(1) / 2 - x / 2 + mp.mpf(10) ** -6]
        out = []
        for a in al:
            z = mp.exp(2 * PI * I * a)
            vals = []
            Fo, Uo = mp.mpc(0), {}
            for name, alpha, mu, nu in pairs(x):
                L = fF(z, x, mu)
                Rr = Phi(x, a, lambda w, nu=nu: gP(w, x, nu))
                vals.append(rel(L, Rr))
            Fm = (fF(z, x, Qp(x, mp.mpf(1) / 2)) + fF(z, x, -Qp(x, mp.mpf(1) / 2))) / 2
            R = -Pp(x, 1)
            Um = lambda w: (gP(w, x, mp.mpf(-1)) + gP(w, x, R)) / 2
            vals.append("mean " + rel(Fm, Phi(x, a, Um)))
            out.append("a=%s: %s (|F°|=%s)" % (mp.nstr(a, 4), ", ".join(vals), mp.nstr(abs(Fm), 3)))
        print("   x = %-12s %s  [%.0f s]" % (mp.nstr(x, 3), "  ".join(out), time.time() - t0))
        sys.stdout.flush()


def part_a2():
    print("\n(a2) the same with J, I by direct quadrature along b L* (second method), x = 0.3 - 0.6i and -2.3 - 0.5i, 22 digits")
    mp.mp.dps = 22
    for x in [mp.mpc(0.3, -0.6), mp.mpc(-2.3, -0.5)]:
        out = []
        for a in [mp.mpc(0.45, -0.1), mp.mpc(0.21, 0.37)]:
            z = mp.exp(2 * PI * I * a)
            for name, alpha, mu, nu in pairs(x):
                out.append("%s %s" % (name, rel(fF(z, x, mu), Phi(x, a, lambda w, nu=nu: gP(w, x, nu), method="quad"))))
        print("   x = %-12s %s" % (mp.nstr(x, 3), "  ".join(out)))
        sys.stdout.flush()


def part_b():
    mp.mp.dps = 22
    print("\n(b) Theorem 83: mu = e^{2 pi i alpha}, nu = e^{2 pi i alpha/x}; control: nu = e^{-2 pi i alpha/x} (v81's pairing)")
    print("    columns per alpha: dist(alpha, Z + xZ), dist(alpha/x, Z + Z/x); max rel. difference over a in {0.45 - 0.1i, 0.62 + 0.08i,")
    print("    0.21 + 0.37i}; the same with the control")
    for x in [mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7), mp.mpc(-2.3, -0.5), mp.mpc(1.7, -0.1), mp.mpc(0.3, -2)]:
        out = []
        for alpha in [mp.mpc(0.2, 0.1), mp.mpc(-0.33, 0.27), mp.mpc(0.71, -0.05), mp.mpc(0.01, 0.003), x * mp.mpc(0.004, 0.002)]:
            mu = mp.exp(2 * PI * I * alpha)
            nu = mp.exp(2 * PI * I * alpha / x)
            nuw = mp.exp(-2 * PI * I * alpha / x)
            d1 = dist_lat(alpha, x)
            d2 = dist_lat(alpha / x, 1 / x)
            good = bad = mp.mpf(0)
            for a in [mp.mpc(0.45, -0.1), mp.mpc(0.62, 0.08), mp.mpc(0.21, 0.37)]:
                z = mp.exp(2 * PI * I * a)
                L = fF(z, x, mu)
                good = max(good, abs(L - Phi(x, a, lambda w: gP(w, x, nu))) / abs(L))
                bad = max(bad, abs(L - Phi(x, a, lambda w: gP(w, x, nuw))) / abs(L))
            out.append("alpha=%s (d %s, %s): %s / control %s" % (mp.nstr(alpha, 3), mp.nstr(d1, 2), mp.nstr(d2, 2), mp.nstr(good, 3), mp.nstr(bad, 2)))
        print("   x = %-12s %s" % (mp.nstr(x, 3), "  ".join(out)))
        sys.stdout.flush()


def part_c():
    mp.mp.dps = 24
    print("\n(c) Lemma P49 and Proposition Q (i): L y = y(a) - zq y(a+x) - zq^2 y(a+2x) (q = 1/Q); L j0 = 1, L i0 = L i1 = 0;")
    print("    (b): j0(a+1) + i0(a+1) = j0(a), -T i0(a+1) + i1(a+1) = i0(a), (T/P) i0(a+1) = i1(a);")
    print("    (c): Phi[g] for g = g_{-1} + 0.7 n_P and g = g_nu (generic nu): period 1 and (E_{Q,1}) in z.  24 digits")
    for x in [mp.mpc(0.3, -0.6), mp.mpc(-2.3, -0.5), mp.mpc(1.7, -0.1), mp.mpc(-0.4, -2)]:
        out = []
        q = Qp(x, -1)
        for a in [mp.mpc(0.45, -0.1), mp.mpc(0.21, 0.37)]:
            z = mp.exp(2 * PI * I * a)
            r0, r1, r2 = rows(x, a), rows(x, a + x), rows(x, a + 2 * x)
            Lj = r0[0] - z * q * r1[0] - z * q * q * r2[0]
            Li0 = (r0[1] - z * q * r1[1] - z * q * q * r2[1]) / abs(r0[1])
            Li1 = (r0[2] - z * q * r1[2] - z * q * q * r2[2]) / abs(r0[2])
            s1 = rows(x, a + 1)
            T = Tval(x, a)
            b1 = rel(s1[0] + s1[1], r0[0])
            b2 = rel(-T * s1[1] + s1[2], r0[1])
            b3 = rel(T / Pp(x, 1) * s1[1], r0[2])
            R = -Pp(x, 1)
            gs = [lambda w: gP(w, x, mp.mpf(-1)) + mp.mpf(0.7) * nP(w, x), lambda w: gP(w, x, mp.exp(2 * PI * I * mp.mpc(0.23, 0.11)))]
            cs = []
            for g in gs:
                p0, p1, p2, pp = Phi(x, a, g), Phi(x, a + x, g), Phi(x, a + 2 * x, g), Phi(x, a + 1, g)
                cs.append("per %s E_Q %s" % (rel(pp, p0), rel(p0, 1 + z * q * p1 + z * q * q * p2)))
            out.append("a=%s: Lj0-1 %s Li0 %s Li1 %s | (b) %s %s %s | (c) %s" % (mp.nstr(a, 3), mp.nstr(abs(Lj - 1), 2), mp.nstr(abs(Li0), 2),
                       mp.nstr(abs(Li1), 2), b1, b2, b3, "; ".join(cs)))
        print("   x = %-12s %s" % (mp.nstr(x, 3), "  ".join(out)))
        sys.stdout.flush()


def kappa50(x):
    Q, R = Qp(x, 1), -Pp(x, 1)
    B = R * R
    kp, _ = kappas(x)
    return x * kp * poch(-Q, Q) * poch(Q, Q) ** 3 / (poch(-R, B) * poch(B, B) ** 3)


def Kn(x, a, method="thm37"):
    r = rows(x, a, method)
    T = Tval(x, a)
    return r[1] * nP(-T, x) + r[2] * nP(-T * Pp(x, -2), x)


def part_d():
    mp.mp.dps = 24
    print("\n(d) Lemma P50: K[n_P](a) = kappa n_Q(z), kappa = x kappa+ (-Q;Q) J_Q^3/(Pi J_B^3); generic a, and next to the poles")
    print("    z = -Q^k (a = 1/2 - kx + 1e-7, k = 0, 1, -1, 2): there both sides ~1e7 and the quotient is the ratio of residues")
    for x in [mp.mpc(0.3, -0.6), mp.mpc(-2.3, -0.5), mp.mpc(1.7, -0.1), mp.mpc(-0.4, -2), mp.mpc(-0.4, -0.1)]:
        k = kappa50(x)
        out = []
        for a in [mp.mpc(0.45, -0.1), mp.mpc(0.62, 0.08), mp.mpf(0.3)] + [mp.mpf(1) / 2 - kk * x + mp.mpf(10) ** -7 for kk in (0, 1, -1, 2)]:
            z = mp.exp(2 * PI * I * a)
            L, Rr = Kn(x, a), k * nQ(z, x)
            out.append("%s (|.| %s)" % (rel(L, Rr), mp.nstr(abs(L), 2)))
        print("   x = %-12s |kappa| = %-9s %s" % (mp.nstr(x, 3), mp.nstr(abs(k), 4), "  ".join(out)))
        sys.stdout.flush()


def consts(x):
    Q = Qp(x, 1)
    JQ = poch(Q, Q)
    psi = sum(Q ** (n * (n + 1) // 2) for n in range(0, 400) if abs(Q) ** (n * (n + 1) // 2) > tol() * 1e-6)
    cQ = JQ ** 3 / (4 * psi ** 2)
    TQ = lambda zz: jf(zz, Q) / jf(-zz, Q)
    aQ, bQ = poch(Qp(x, mp.mpf(1) / 2), Q), poch(-Qp(x, mp.mpf(1) / 2), Q)
    chat = JQ * (aQ ** 8 + bQ ** 8) / 8
    return chat, cQ, TQ


def eps_borel(x, nu, R=None):
    """eps(nu) from the Borel sums of the pair at the nome R (default -P) and my own G: (g(-1), g(-1/R^2)) - G = eps V+ + e2 V-"""
    if R is None:
        R = -Pp(x, 1)
    B = R * R
    g = lambda w: gsum(w, B, R, nu)
    vec = mp.matrix([g(mp.mpf(-1)), g(-1 / B)])
    d = vec - Gvec(R)
    Vpv, Vmv = Vp(R), Vm(R)
    e1, e2 = resolve(d, Vpv, Vmv)
    return e1, e2


def part_e():
    mp.mp.dps = 24
    print("\n(e) Theorem 81 / Lemma P52 (b)-(e): eps(nu) kappa+ = (Q;Q^2)^2 [chat - c_Q T_Q(-mu)^2]/2 for nu = e^{2 pi i alpha/x},")
    print("    mu = e^{2 pi i alpha}; eps from the Borel sums and my G; the S-forms; and towards the cusp (Im x -> -inf)")
    for x in [mp.mpc(0.3, -0.6), mp.mpc(-2.3, -0.5), mp.mpc(1.7, -0.1), mp.mpc(-0.4, -2), mp.mpc(0.3, -3), mp.mpc(0.1, -4.5)]:
        Q, R = Qp(x, 1), -Pp(x, 1)
        B = R * R
        kp, _ = kappas(x)
        chat, cQ, TQ = consts(x)
        Pi, JB, JQ = poch(-R, B), poch(B, B), poch(Q, Q)
        out = []
        for name, alpha in [("Q^1/2", -x / 2), ("-Q^1/2", mp.mpf(1) / 2 - x / 2), ("-1", mp.mpf(1) / 2), ("gen", mp.mpc(0.2, 0.1))]:
            mu, nu = mp.exp(2 * PI * I * alpha), mp.exp(2 * PI * I * alpha / x)
            e1, e2 = eps_borel(x, nu)
            rhs = poch(Q, Q * Q) ** 2 * (chat - cQ * TQ(-mu) ** 2) / 2
            Sform = (SB(mp.mpf(-1), B) / 2 + SB(R, B) / 2 - SB(nu, B)) / (Pi ** 2 * JB ** 3)
            dS = (SB(Qp(x, mp.mpf(1) / 2), Q) / 2 + SB(-Qp(x, mp.mpf(1) / 2), Q) / 2 - SB(mu, Q)) / JQ ** 3
            out.append("%s: id %s P52b %s P52c %s V- %s" % (name, rel(e1 * kp, rhs), rel(e1, Sform), rel(chat - cQ * TQ(-mu) ** 2, dS),
                                                         mp.nstr(abs(e2) / abs(e1), 2)))
        p52e = rel(kp * x ** 2 / (Pi ** 2 * JB ** 3), poch(Q, Q * Q) ** 2 / (2 * JQ ** 3))
        print("   x = %-12s |Q| = %-8s P52e %s  %s" % (mp.nstr(x, 3), mp.nstr(abs(Q), 3), p52e, "  ".join(out)))
        sys.stdout.flush()


def part_f():
    mp.mp.dps = 22
    print("\n(f) Observation L1: Phi[G](1/2 + kx) (T = 1, G at -P) = F°(-q^k), k = -6 .. 6, at the 12 points (22 digits)")
    for x in GRID:
        x = mp.mpc(x)
        t0 = time.time()
        R = -Pp(x, 1)
        Gv = Gvec(R)
        out = []
        for k in range(-6, 7):
            a = mp.mpf(1) / 2 + k * x
            r = rows(x, a)
            lhs = r[0] + r[1] * Gv[0] + r[2] * Gv[1]
            z = -Qp(x, -k)
            Fm = (fF(z, x, Qp(x, mp.mpf(1) / 2)) + fF(z, x, -Qp(x, mp.mpf(1) / 2))) / 2
            out.append("%d:%s" % (k, mp.nstr(abs(lhs - Fm) / abs(Fm), 2)))
        print("   x = %-12s %s  [%.0f s]" % (mp.nstr(x, 3), " ".join(out), time.time() - t0))
        sys.stdout.flush()


def part_g():
    mp.mp.dps = 24
    print("\n(g) Theorem 80 (D1) completely, my own G: (g_nu(-1), g_nu(-1/R^2)) = G + eps(nu) V+ (V- component), eps(-1) + eps(R),")
    print("    eps(-R) + s^h/8 (s^h at u = 1 + 1/x, round 7), eps(-1) = Pi^6 J_B/8, Theorem 85 (b); nome R = -P")
    for x in [mp.mpc(0.3, -0.6), mp.mpc(-2.3, -0.5), mp.mpc(1.7, -0.1), mp.mpc(-0.4, -2), mp.mpc(-0.4, -0.1)]:
        R = -Pp(x, 1)
        B = R * R
        em1, v1 = eps_borel(x, mp.mpf(-1))
        eR, v2 = eps_borel(x, R)
        emR, v3 = eps_borel(x, -R)
        eg, v4 = eps_borel(x, mp.exp(2 * PI * I * mp.mpc(0.23, 0.11)))
        shv = core7.sh(1 + 1 / x)
        Pi, JB = poch(-R, B), poch(B, B)
        print("   x = %-12s |R| = %.3f V- comps %s; eps(-1)+eps(R) %s; eps(-R)+s^h/8 %s; eps(-1) vs Pi^6 J_B/8 %s" %
              (mp.nstr(x, 3), float(abs(R)), ", ".join(mp.nstr(abs(v) / max(abs(e), 1e-30), 2) for v, e in ((v1, em1), (v2, eR), (v3, emR), (v4, eg))),
               mp.nstr(abs(em1 + eR) / abs(em1), 2), rel(emR, -shv / 8), rel(em1, Pi ** 6 * JB / 8)))
        sys.stdout.flush()


def part_h():
    mp.mp.dps = 20
    print("\n(h) Theorem 84 with my own N, M of the pair (round 4, tau = -u below the axis): N = g_nu(R) - M g_nu~(R~),")
    print("    nu = e^{2 pi i beta} at R = e^{pi i u}, nu~ = e^{2 pi i beta/u} at R~ = e^{-pi i/u}; the wrong pairing nu~ = e^{-2 pi i beta/u}")
    print("    as control; 20 digits")
    for u in [mp.mpc(0.3, 0.8), mp.mpc(-0.6, 0.9), mp.mpc(1.6, 0.5), mp.mpc(-0.2, 0.5)]:
        tau = -u
        N, M = NM(tau)
        R, Rt = mp.exp(PI * I * u), mp.exp(-PI * I / u)
        out = []
        for beta in [mp.mpf(1) / 2, u / 2, mp.mpf(1) / 2 + u / 2, mp.mpc(0.23, 0.11), mp.mpc(-0.4, 0.3)]:
            g = lambda RR, nn: mp.matrix([gsum(mp.mpf(-1), RR * RR, RR, nn), gsum(-1 / RR ** 2, RR * RR, RR, nn)])
            lhs = g(R, mp.exp(2 * PI * I * beta)) - M * g(Rt, mp.exp(2 * PI * I * beta / u))
            ctl = g(R, mp.exp(2 * PI * I * beta)) - M * g(Rt, mp.exp(-2 * PI * I * beta / u))
            out.append("beta=%s: %s (ctl %s)" % (mp.nstr(beta, 3), mp.nstr(mnorm(lhs - N) / mnorm(N), 3), mp.nstr(mnorm(ctl - N) / mnorm(N), 2)))
        print("   u = %-12s %s" % (mp.nstr(u, 3), "  ".join(out)))
        sys.stdout.flush()


if __name__ == "__main__":
    if sys.argv[1] not in ("e2", "e3", "f2", "f3", "d2"):
        {"a": part_a, "a3": lambda: part_a([complex(-0.4, -0.5), complex(1.7, -2.0)], 32), "a2": part_a2, "b": part_b, "c": part_c, "d": part_d, "e": part_e, "f": part_f, "g": part_g, "h": part_h}[sys.argv[1]]()


def part_e2():
    """x = 1.7 - 0.1i again at 34 digits: the direction -R (= P, |P| = 0.90) lost 15 digits at 24"""
    mp.mp.dps = 34
    x = mp.mpc(1.7, -0.1)
    Q, R = Qp(x, 1), -Pp(x, 1)
    kp, _ = kappas(x)
    chat, cQ, TQ = consts(x)
    e1, e2 = eps_borel(x, -R)
    shv = core7.sh(1 + 1 / x)
    print("\n(e2) x = 1.7 - 0.1i at 34 digits, direction nu = -R (mu = -1): identity %s; eps(-R) + s^h/8: %s; V- component %s" %
          (rel(e1 * kp, poch(Q, Q * Q) ** 2 * (chat - cQ * TQ(mp.mpf(1)) ** 2) / 2), rel(e1, -shv / 8), mp.nstr(abs(e2) / abs(e1), 2)))


if __name__ == "__main__" and sys.argv[1] == "e2":
    part_e2()


def part_f2():
    """the losses of part f at k = -6 .. -4 again: Theorem 37 at 22 and 34 digits, and direct quadrature"""
    print("\n(f2) Observation L1 at k = -6 .. -4 again (the cells that lost digits in f): Theorem 37 at 22 / 34 digits, quadrature at 22")
    for x in [mp.mpc(-0.4, -0.1), mp.mpc(0.3, -0.1), mp.mpc(-2.3, -0.5)]:
        out = []
        for k in (-6, -5, -4):
            res = []
            for dps, meth in ((22, "thm37"), (34, "thm37"), (22, "quad")):
                mp.mp.dps = dps
                xx = mp.mpc(x)
                R = -Pp(xx, 1)
                Gv = Gvec(R)
                a = mp.mpf(1) / 2 + k * xx
                r = rows(xx, a, meth)
                lhs = r[0] + r[1] * Gv[0] + r[2] * Gv[1]
                z = -Qp(xx, -k)
                Fm = (fF(z, xx, Qp(xx, mp.mpf(1) / 2)) + fF(z, xx, -Qp(xx, mp.mpf(1) / 2))) / 2
                res.append(mp.nstr(abs(lhs - Fm) / abs(Fm), 2))
            out.append("k=%d: %s" % (k, " / ".join(res)))
        print("   x = %-12s %s" % (mp.nstr(x, 3), "   ".join(out)))
        sys.stdout.flush()


if __name__ == "__main__" and sys.argv[1] == "f2":
    part_f2()


def part_f3():
    """L1 at k = -6 .. -3 by direct quadrature where my Theorem 37 series broke down (Im x = -0.5, -2)"""
    print("\n(f3) Observation L1 at k = -6 .. -3 with J, I by direct quadrature only, 22 / 32 digits (Im a = -k Im x up to 12)")
    for x in [mp.mpc(-0.4, -0.5), mp.mpc(1.7, -0.5), mp.mpc(0.3, -2), mp.mpc(-2.3, -2)]:
        out = []
        for k in (-6, -5, -4, -3):
            res = []
            for dps in (22, 32):
                mp.mp.dps = dps
                xx = mp.mpc(x)
                R = -Pp(xx, 1)
                Gv = Gvec(R)
                a = mp.mpf(1) / 2 + k * xx
                try:
                    r = rows(xx, a, "quad")
                    lhs = r[0] + r[1] * Gv[0] + r[2] * Gv[1]
                    z = -Qp(xx, -k)
                    Fm = (fF(z, xx, Qp(xx, mp.mpf(1) / 2)) + fF(z, xx, -Qp(xx, mp.mpf(1) / 2))) / 2
                    res.append(mp.nstr(abs(lhs - Fm) / abs(Fm), 2))
                except Exception as ex:
                    res.append("err %s" % str(ex)[:40])
            out.append("k=%d: %s" % (k, " / ".join(res)))
        print("   x = %-12s %s" % (mp.nstr(x, 3), "   ".join(out)))
        sys.stdout.flush()


if __name__ == "__main__" and sys.argv[1] == "f3":
    part_f3()


def part_d2():
    """Lemma P50 at the cells with Im a = 2 (x = -0.4 - 2i, a next to z = -Q^k, k = 1, 2) by quadrature and at 34 digits"""
    print("\n(d2) Lemma P50 at x = -0.4 - 2i next to z = -Q^k, k = 1, 2 (Im a = 2, 4): Theorem 37 at 24 / 34 digits, quadrature at 24")
    x0 = mp.mpc(-0.4, -2)
    out = []
    for kk in (1, 2):
        res = []
        for dps, meth in ((24, "thm37"), (34, "thm37"), (24, "quad")):
            mp.mp.dps = dps
            x = mp.mpc(x0)
            a = mp.mpf(1) / 2 - kk * x + mp.mpf(10) ** -7
            z = mp.exp(2 * PI * I * a)
            res.append(rel(Kn(x, a, meth), kappa50(x) * nQ(z, x)))
        out.append("k=%d: %s" % (kk, " / ".join(res)))
    print("   " + "   ".join(out))


if __name__ == "__main__" and sys.argv[1] == "d2":
    part_d2()


def part_e3():
    """x = 1.7 - 0.1i, direction -R: eps(-R) itself is 6e-16, so the relative errors of e, g, e2 are absolute errors / 6e-16"""
    print("\n(e3) x = 1.7 - 0.1i, direction -R: eps(-R) against -s^h/8 at 24, 34, 50 digits (|eps(-R)| = 6e-16, a small number)")
    for dps in (24, 34, 50):
        mp.mp.dps = dps
        x = mp.mpc(1.7, -0.1)
        R = -Pp(x, 1)
        e1, e2 = eps_borel(x, -R)
        shv = core7.sh(1 + 1 / x)
        print("   %d digits: eps(-R) = %s, -s^h/8 = %s, relative difference %s, absolute %s; V- component %s" %
              (dps, mp.nstr(e1, 12), mp.nstr(-shv / 8, 12), rel(e1, -shv / 8), mp.nstr(abs(e1 + shv / 8), 2), mp.nstr(abs(e2), 2)))
        sys.stdout.flush()


if __name__ == "__main__" and sys.argv[1] == "e3":
    part_e3()
