"""Round 16a, block 3: Theorem 93 (v91) at two points (a, c0, x), and the conditions of Lemma P67 for D.

Own code. Notation of v88: Im x < 0, q = e(x), Q = 1/q, P = e^{pi i/x}, b = sqrt(x); E = e(c0), wt = e^{2 pi i c0/x},
kappa = c0 + x/2, a1 = a - c0, z = e(a), T = e^{pi i(2a-1)/x}. Member (Q, E): f_mu = K(z; mu, E)/(-E;Q) (k1.py);
dual member (P^2, s), s = -wt P: g_nu = K(w; nu, s)/(-s;P^2). Flat solutions n_Q(z) = rho_E(1/z)/j(-z;Q),
n_P(w) = rho_s(1/w)/j(-w;P^2), rho_s(y) = sum s^j B^{j^2} y^j/(B;B)_j.
nu_y(a) = i Phi_b(i kappa/b) e^{-pi i a + pi i c0^2/x - 2 pi i a c0/x}/(b e^{pi i x/4}), Phi_b(i kappa/b) = (P wt;P^2)/(-E;Q);
j0 = nu_y J0(a1/b; wt), i0 = -nu_y wt I((a1-1)/b), i1 = nu_y wt P^{-1} T I(a1/b);
Phi_y[g] = j0 + i0 g(-T) + i1 g(-T/P^2), K_y[n] = i0 n(-T) + i1 n(-T/P^2).
The line of the integrals: y0 + e^{-i d0} R, y0 = i c0/b (between the kernel poles s_{-1}, s_0), d0 = (pi/2 - |arg b|)/2.
Tests, at two points:
 1  D(alpha, a) = f_mu(z) - Phi_y[g_nu](a) at three alpha (Theorem 89; Theorem 93 says D = 0 iff the residue vanishes)
 2  the residues at alpha = 0 by a circle |alpha| = 1e-3 (trapezoid, 16 nodes), side by side:
    Res f_mu = n_Q/(2 pi i (-E;Q)),  Res Phi_y[g_nu] = x K_y[n_P]/(2 pi i (wt P;P^2))
 3  K_y[n_P] = kappa_y n_Q with kappa_y = (wt P;P^2)/(x (-E;Q))
 4  the conditions of Lemma P67 for D: L_E Phi_y[g] = 1 (so L_E D = 0); D(alpha + 1) = D(alpha + x) = D(alpha) is
    by construction (f_mu depends on mu, g_nu on nu, both invariant under the base), checked once numerically
 ctrl  in 3, the constant with (-E;Q) replaced by (E;Q)
"""
import sys, time
import mpmath as mp
from mpmath import mpf, mpc
from k1 import Base
from t91 import qpi, phib, e

mp.mp.dps = 20
I = mpc(0, 1); PI = mp.pi
T0 = time.time()


class Point:
    def __init__(self, x, c0):
        self.x = x = mpc(x); self.c0 = c0 = mpc(c0)
        self.b = b = mp.sqrt(x)
        self.Q = e(-x); self.P = P = mp.exp(PI * I / x)
        self.E = e(c0); self.wt = mp.exp(2 * PI * I * c0 / x); self.s = -self.wt * P
        self.kappa = c0 + x / 2
        self.khat = mp.im(self.kappa) / mp.im(x)
        self.FQ = Base(self.Q); self.FP = Base(P ** 2)
        self.d0 = (PI / 2 - abs(mp.arg(b))) / 2
        self.dir = mp.exp(-I * self.d0)
        self.y0 = I * c0 / b
        self.tmax = mp.sqrt(80 / (PI * mp.sin(2 * self.d0))) + 2
        h = lambda p: mp.im((p - self.y0) / self.dir)
        cb = I * (b + 1 / b) / 2
        s0 = I * self.kappa / b
        self.heights = (h(s0), h(s0 - I * b), max(h(-cb - I * (m * b + n / b)) for m in range(4) for n in range(4)))
        self.mEQ = qpi(-self.E, self.Q); self.wPP = qpi(self.wt * P, P ** 2)

    def quad(self, f):
        x, b = self.x, self.b
        g = lambda t: (lambda y: mp.exp(-PI * I * y * y) * f(y) / phib(y, x, b))(self.y0 + t * self.dir) * self.dir
        return mp.quad(g, mp.linspace(-self.tmax, self.tmax, 13))

    def setup_a(self, a):
        x, b, P, c0, wt = self.x, self.b, self.P, self.c0, self.wt
        a = mpc(a); a1 = a - c0
        T = mp.exp(PI * I * (2 * a - 1) / x)
        nuy = I * (self.wPP / self.mEQ) * mp.exp(-PI * I * a + PI * I * c0 ** 2 / x - 2 * PI * I * a * c0 / x) / (b * mp.exp(PI * I * x / 4))
        J0 = self.quad(lambda y: mp.exp(2 * PI * a1 / b * y) / (1 + mp.exp(2 * PI * y / b) / wt))
        I1 = self.quad(lambda y: mp.exp(2 * PI * (a1 - 1) / b * y))
        I2 = self.quad(lambda y: mp.exp(2 * PI * a1 / b * y))
        return dict(a=a, z=e(a), T=T, j0=nuy * J0, i0=-nuy * wt * I1, i1=nuy * wt * T / P * I2)

    def f(self, z, mu):
        return self.FQ.K(z, mu, self.E) / self.mEQ

    def g(self, w, nu):
        return self.FP.K(w, nu, self.s) / qpi(-self.s, self.P ** 2)

    def rho(self, F, s, y):
        B = F.B; r = mpc(0); p = mpc(1); j = 0
        while True:
            if j:
                p *= 1 - B ** j
            t = s ** j * B ** (j * j) * y ** j / p
            r += t
            if j > 8 and abs(t) < mpf(10) ** (-mp.mp.dps - 5):
                return r
            j += 1

    def nQ(self, z):
        return self.rho(self.FQ, self.E, 1 / z) / self.FQ.j(-z)

    def nP(self, w):
        return self.rho(self.FP, self.s, 1 / w) / self.FP.j(-w)

    def Phi(self, S, gfun):
        P, T = self.P, S['T']
        return S['j0'] + S['i0'] * gfun(-T) + S['i1'] * gfun(-T / P ** 2)

    def Ky(self, S, n):
        P, T = self.P, S['T']
        return S['i0'] * n(-T) + S['i1'] * n(-T / P ** 2)


POINTS = [(mpc("0.3", "-0.6"), mpc("0.2", "0"), mpc("0.13", "0.05")),
          (mpc("1.0", "-0.15"), mpc("-0.3", "0.1"), mpc("-0.31", "-0.08"))]
ALPHAS = [mpc("0.2", "0.1"), mpc("-0.35", "0.27"), mpc("0.05", "-0.4")]


def rel(a, b):
    return abs(a - b) / abs(b)


def main():
    print("== 16a.3 Theorem 93 (v91) ==")
    for x, c0, a in POINTS:
        p = Point(x, c0)
        print("x = %s, c0 = %s, a = %s: khat = %s; heights s0 %.3f, s_-1 %.3f, highest zero %.3f" % (
            mp.nstr(x, 3), mp.nstr(c0, 3), mp.nstr(a, 3), mp.nstr(p.khat, 4), *p.heights))
        S = p.setup_a(a); z = S['z']
        for al in ALPHAS:
            mu = e(al); nu = mp.exp(2 * PI * I * al / x)
            lhs = p.f(z, mu); rhs = p.Phi(S, lambda w: p.g(w, nu))
            print("  1  alpha = %s: |D|/|f| = %.1e" % (mp.nstr(al, 3), rel(rhs, lhs)))
        M = 16; rr = mpf("1e-3")
        rf = rg = mpc(0)
        for m in range(M):
            al = rr * mp.exp(2 * PI * I * (m + mpf(1) / 2) / M)
            mu = e(al); nu = mp.exp(2 * PI * I * al / x)
            rf += al * p.f(z, mu) / M
            rg += al * p.Phi(S, lambda w: p.g(w, nu)) / M
        Rf = p.nQ(z) / (2 * PI * I * p.mEQ)
        KnP = p.Ky(S, p.nP)
        Rg = x * KnP / (2 * PI * I * p.wPP)
        print("  2  Res f_mu: circle %s, formula %s, rel %.1e;  Res Phi[g_nu]: rel %.1e;  Res D (circle) / Res f = %.1e" % (
            mp.nstr(rf, 8), mp.nstr(Rf, 8), rel(rf, Rf), rel(rg, Rg), abs(rf - rg) / abs(rf)))
        kap = p.wPP / (x * p.mEQ)
        print("  3  K_y[n_P] vs kappa_y n_Q: rel %.1e   [control (E;Q): %.2e]" % (
            rel(KnP, kap * p.nQ(z)), rel(KnP, p.wPP / (x * qpi(p.E, p.Q)) * p.nQ(z))))
        # 4: L_E Phi_y[g] = 1 in a (a -> a + x, a + 2x leave T fixed)
        nu = mp.exp(2 * PI * I * ALPHAS[0] / x)
        vals = [p.Phi(p.setup_a(a + k * x), lambda w: p.g(w, nu)) for k in range(3)]
        LE = vals[0] - (z / p.Q) * vals[1] - p.E * (z / p.Q ** 2) * vals[2]
        al = ALPHAS[0]
        D = lambda al: p.f(z, e(al)) - p.Phi(S, lambda w: p.g(w, mp.exp(2 * PI * I * al / x)))
        d0 = D(al)
        print("  4  |L_E Phi_y[g] - 1| = %.1e;  D(alpha+1), D(alpha+x) - D(alpha): %.1e, %.1e (|D| itself %.1e)   [%.0f s]" % (
            abs(LE - 1), abs(D(al + 1) - d0), abs(D(al + x) - d0), abs(d0), time.time() - T0))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
