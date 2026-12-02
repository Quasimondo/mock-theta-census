"""Round 12a, Priority 1: Theorem 89 of v88 at new members, and its inputs (Theorem 78 of v81, Lemma P51 (ii) of v84,
Lemmas P56, P57, P58, P59 of v88 with the closed form of kappa_y of v91), own code.
Below the axis (Im x < 0): q = e^{2 pi i x}, Q = 1/q, P = e^{pi i/x}, b = sqrt(x), y = -q e^{2 pi i c0}, E = e^{2 pi i c0},
wt = e^{2 pi i c0/x}, kappa = c0 + x/2, khat = Im kappa/Im x, a1 = a - c0, z = e^{2 pi i a}, T = e^{pi i (2a-1)/x}.
J0(a1/b; wt) by my Theorem 38 (round 6, series route), I by my Theorem 37; second routes: round 6's line quadrature along
b(L* + i eta) and round 4's tilted straight line (v35's lines, below the axis). q-Borel sums by round 9's gsum (v79, v81).
 a: Theorem 89 at four new members (khat = -0.45, -0.48; y within 1e-2 of q and of q^2), two x, two directions alpha, two a;
    control: the wrong pairing nu -> 1/nu
 b: the inputs at the same members: Theorem 78 (the sums solve (E_{B,s})), Lemma P51 (ii) (f_mu - f_mu' = e_Q n_Q with e_Q
    invariant under z -> Q z), Lemma P56 (L_E j0 = 1), Lemma P57 (b), Lemma P59 with kappa_y = (wt P;P^2)/(x (-E;Q)) (v91)
 c: Lemma P58 at a new x: J0 and I by Theorem 37/38 (series), along b(L* + i eta) for two eta, and on round 4's tilted line"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress4", "stress6b", "stress9"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
import mpmath as mp           # noqa: E402
import borel9 as B9           # noqa: E402
import thm3738 as T           # noqa: E402
import core4 as c4            # noqa: E402

I = mp.mpc(0, 1)
PI = mp.pi
T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def poch(a, q):
    return c4.qpoch(a, q)


class Pt:
    def __init__(self, x, c0):
        self.x, self.c0 = x, c0
        self.b = c4.sqrtp(x)
        self.q = mp.exp(2 * PI * I * x)
        self.Q = 1 / self.q
        self.P = mp.exp(PI * I / x)
        self.E = mp.exp(2 * PI * I * c0)
        self.y = -self.q * self.E
        self.wt = mp.exp(2 * PI * I * c0 / x)
        self.kappa = c0 + x / 2
        self.khat = mp.im(self.kappa) / mp.im(x)
        self.Phi = poch(self.P * self.wt, self.P ** 2) / poch(-self.E, self.Q)

    def nu(self, a):
        x, c0 = self.x, self.c0
        return I * self.Phi * mp.exp(-PI * I * a + PI * I * c0 ** 2 / x - 2 * PI * I * a * c0 / x) / (self.b * mp.exp(PI * I * x / 4))

    def Tv(self, a):
        return mp.exp(PI * I * (2 * a - 1) / self.x)

    def rows(self, a):
        """(j0, i0, i1)(a)"""
        x, c0 = self.x, self.c0
        n = self.nu(a)
        J = T.thm38(x, a, c0)
        I1 = T.thm37(x, a - c0 - 1)[1]
        I0 = T.thm37(x, a - c0)[1]
        return n * J, -n * self.wt * I1, n * self.wt * self.Tv(a) * I0 / self.P

    def f(self, z, mu):
        return B9.gsum(z, self.Q, self.E, mu)

    def g(self, w, nu):
        return B9.gsum(w, self.P ** 2, -self.wt * self.P, nu)

    def Phi_y(self, a, g, rows=None):
        j0, i0, i1 = rows or self.rows(a)
        Tv = self.Tv(a)
        return j0 + i0 * g(-Tv) + i1 * g(-Tv / self.P ** 2)


def rho(s, B, yv):
    tot, j, den = mp.mpc(0), 0, mp.mpc(1)
    while True:
        t = s ** j * B ** (j * j) * yv ** j / den
        tot += t
        if j > 4 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 2) * max(1, abs(tot)):
            return tot
        j += 1
        den *= 1 - B ** j


def nQ(pt, z):
    return rho(pt.E, pt.Q, 1 / z) / B9.jf(-z, pt.Q)


def nP(pt, w):
    return rho(-pt.wt * pt.P, pt.P ** 2, 1 / w) / B9.jf(-w, pt.P ** 2)


def members(x):
    """the four new members: (label, c0)"""
    ix = mp.im(x)
    return [("khat = -0.45", mp.mpf("0.2") + I * (mp.mpf("-0.45") - mp.mpf("0.5")) * ix),
            ("khat = -0.48", mp.mpf("-0.35") + I * (mp.mpf("-0.48") - mp.mpf("0.5")) * ix),
            ("y near q", mp.mpf("0.5") + mp.mpc("0.001", "0.0005")),
            ("y near q^2", mp.mpf("0.5") + x + mp.mpc("0.001", "0.0005")),
            ("edge khat", mp.mpf("0.1") + I * (mp.mpf("-0.499") - mp.mpf("0.5")) * ix),
            ("edge y ~ q", mp.mpf("0.5") + mp.mpc("0.00001", "0.000005"))]


def describe(pt):
    q = pt.q
    return "khat = %s, |y/q - 1| = %s, |y/q^2 - 1| = %s" % (mp.nstr(pt.khat, 4), mp.nstr(abs(pt.y / q - 1), 3), mp.nstr(abs(pt.y / q ** 2 - 1), 3))


XS = (mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7))
ALPHAS = (mp.mpc(0.2, 0.1), mp.mpc(-0.33, 0.27))
AS = (mp.mpc(0.45, -0.1), mp.mpc(0.21, 0.37))


def part_a():
    mp.mp.dps = 30
    print("(a) Theorem 89: |f_mu(z) - Phi_y[g_nu](a)|/|f_mu(z)|, mu = e^{2 pi i alpha}, nu = e^{2 pi i alpha/x}; control nu -> 1/nu; max over")
    print("    a in {0.45 - 0.1i, 0.21 + 0.37i}; 30 digits")
    which = sys.argv[2:] and [int(sys.argv[2])] or range(len(XS))
    for ix in which:
        x = XS[ix]
        for lab, c0 in members(x):
            pt = Pt(x, c0)
            rws = {}
            for a in AS:
                rws[mp.nstr(a, 10)] = pt.rows(a)
            out = []
            for alpha in ALPHAS:
                mu, nu = mp.exp(2 * PI * I * alpha), mp.exp(2 * PI * I * alpha / x)
                good = bad = mp.mpf(0)
                for a in AS:
                    z = mp.exp(2 * PI * I * a)
                    L = pt.f(z, mu)
                    good = max(good, abs(L - pt.Phi_y(a, lambda w: pt.g(w, nu), rws[mp.nstr(a, 10)])) / abs(L))
                    bad = max(bad, abs(L - pt.Phi_y(a, lambda w: pt.g(w, 1 / nu), rws[mp.nstr(a, 10)])) / abs(L))
                out.append("alpha = %s: %s / control %s" % (mp.nstr(alpha, 3), mp.nstr(good, 3), mp.nstr(bad, 3)))
            print("   x = %-11s %-13s c0 = %-22s (%s): %s %s" % (mp.nstr(x, 3), lab, mp.nstr(c0, 5), describe(pt), "; ".join(out), el()))
            sys.stdout.flush()


def part_b():
    mp.mp.dps = 30
    print("\n(b) the inputs at the new members (x = 0.3 - 0.6i unless stated), a = 0.45 - 0.1i, alpha = 0.2 + 0.1i, alpha' = -0.33 + 0.27i:")
    print("    T78f, T78g: residual of (E_{Q,E}) for f_mu and of (E_{P^2,-wt P}) for g_nu at z = e^{2 pi i a};")
    print("    P51: |e(Qz) - e(z)|/|e(z)| with e = (f_mu - f_mu')/n_Q; P56: |L_E j0 - 1|; P57b: the three relations of (b) (relative);")
    print("    P59: |K_y[n_P](a) - kappa_y n_Q(z)|/|kappa_y n_Q(z)| with kappa_y = (wt P;P^2)_inf/(x (-E;Q)_inf) (v91); 30 digits")
    a = AS[0]
    al, al2 = ALPHAS
    for x in (XS[0], XS[1]):
        for lab, c0 in members(x):
            pt = Pt(x, c0)
            z = mp.exp(2 * PI * I * a)
            Q, E = pt.Q, pt.E
            mu, mu2, nu = mp.exp(2 * PI * I * al), mp.exp(2 * PI * I * al2), mp.exp(2 * PI * I * al / x)
            f = lambda zz: pt.f(zz, mu)       # noqa: E731
            t78f = abs(f(z) - 1 - (z / Q) * f(z / Q) - E * (z / Q ** 2) * f(z / Q ** 2)) / abs(f(z))
            B2, s2 = pt.P ** 2, -pt.wt * pt.P
            w = -pt.Tv(a)
            g = lambda ww: pt.g(ww, nu)       # noqa: E731
            t78g = abs(g(w) - 1 - (w / B2) * g(w / B2) - s2 * (w / B2 ** 2) * g(w / B2 ** 2)) / abs(g(w))
            e = lambda zz: (pt.f(zz, mu) - pt.f(zz, mu2)) / nQ(pt, zz)     # noqa: E731
            p51 = abs(e(Q * z) - e(z)) / abs(e(z))
            r0, r1, r2 = pt.rows(a), pt.rows(a + x), pt.rows(a + 2 * x)
            Lj = r0[0] - (z / Q) * r1[0] - E * (z / Q ** 2) * r2[0]
            s1 = pt.rows(a + 1)
            Tv = pt.Tv(a)
            b1 = abs(s1[0] + s1[1] - r0[0]) / abs(r0[0])
            b2 = abs(-Tv * s1[1] + s1[2] - r0[1]) / abs(r0[1])
            b3 = abs((pt.wt * Tv / pt.P) * s1[1] - r0[2]) / abs(r0[2])
            K = r0[1] * nP(pt, -Tv) + r0[2] * nP(pt, -Tv / pt.P ** 2)
            ky = poch(pt.wt * pt.P, pt.P ** 2) / (x * poch(-E, Q))
            p59 = abs(K - ky * nQ(pt, z)) / abs(ky * nQ(pt, z))
            print("   x = %-11s %-13s (%s): T78f %s, T78g %s, P51 %s, P56 %s, P57b %s %s %s, P59 %s (|kappa_y| %s) %s" %
                  (mp.nstr(x, 3), lab, describe(pt), mp.nstr(t78f, 2), mp.nstr(t78g, 2), mp.nstr(p51, 2), mp.nstr(abs(Lj - 1), 2),
                   mp.nstr(b1, 2), mp.nstr(b2, 2), mp.nstr(b3, 2), mp.nstr(p59, 2), mp.nstr(abs(ky), 3), el()))
            sys.stdout.flush()


def part_c():
    mp.mp.dps = 25
    print("\n(c) Lemma P58 at a new x: J0(a1/b; wt) and I(a1/b) by my Theorems 38, 37 (series), along b(L* + i eta) (round 6 line quadrature),")
    print("    and on round 4's tilted straight line of v35 below the axis; relative differences to the series; 25 digits")
    for x, c0, a in ((mp.mpc(1.1, -0.35), mp.mpc(0.23, -0.05), mp.mpc(0.4, 0.15)), (mp.mpc(-0.7, -0.45), mp.mpc(0.6, 0.3), mp.mpc(0.15, -0.2)),
                     (mp.mpc(0.2, -1.6), mp.mpc(0.3, 1.0), mp.mpc(0.31, 0.05))):
        pt = Pt(x, c0)
        b = pt.b
        v = (a - c0) / b
        Js = T.thm38(x, a, c0)
        Is = T.thm37(x, a - c0)[1]
        kh = pt.khat
        lo = max(kh - 1, mp.mpf(-0.5))
        etas = (lo + (kh - lo) / 3, lo + 2 * (kh - lo) / 3)
        Jl = [T.quad_line(v, x, wt=pt.wt, eta=e) for e in etas]
        Il = [T.quad_line(v, x, eta=e) for e in (mp.mpf(-0.25), mp.mpf(0.6))]
        try:
            Jt = c4.kernel_integral(v, pt.wt, pt.kappa, x, 0)
            jt = mp.nstr(abs(Jt - Js) / abs(Js), 3)
        except Exception as ex:         # noqa: BLE001
            jt = "n/a (%s)" % str(ex)[:30]
        It = c4.kfree_integral(v, x)
        print("   x = %-12s c0 = %-12s khat = %s: J0 along b(L*+i eta), eta = %s, %s: %s, %s; tilted line %s;  I along eta = -0.25, 0.6: %s, %s; "
              "tilted line %s %s" % (mp.nstr(x, 3), mp.nstr(c0, 3), mp.nstr(kh, 3), mp.nstr(etas[0], 3), mp.nstr(etas[1], 3),
                                     mp.nstr(abs(Jl[0] - Js) / abs(Js), 3), mp.nstr(abs(Jl[1] - Js) / abs(Js), 3), jt,
                                     mp.nstr(abs(Il[0] - Is) / abs(Is), 3), mp.nstr(abs(Il[1] - Is) / abs(Is), 3), mp.nstr(abs(It - Is) / abs(Is), 3), el()))
        sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c}[sys.argv[1]]()
