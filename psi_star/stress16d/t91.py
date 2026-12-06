"""Round 16a, block 2: Theorem 91 (v89), the law of the member y = q in every direction, below the axis.

Own code (k1.py for both bases; Phi_b below the axis by the product formula at 1/b, as in my round 15e):
  Im x < 0, b = sqrt(x), q = e(x), Q = 1/q, P = e^{pi i/x}; z = e(a), T = e^{pi i(2a-1)/x}, a1 = a - 1/2;
  I(u) = int_L e^{-pi i y^2 + 2 pi u y}/Phi_b(y) dy, J0(v; w) = int_L e^{-pi i y^2 + 2 pi v y}/(Phi_b(y)(1 + e^{2 pi y/b}/w)) dy,
  L = y0 + e^{-i d0} R with d0 = (pi/2 - |arg b|)/2 and y0 = i/(2b): the midpoint between the kernel poles s_{-1}, s_0 at
  c0 = 1/2 (s_n = i(c0 + x/2)/b + n i b); all zeros of Phi_b (-c_b - i m b - i n/b) lie below (checked by heights);
  B0(c0) = J0((a-c0)/b; wt) - wt I((a-c0-1)/b) + wt P^{-1} T I((a-c0)/b), wt = e^{2 pi i c0/x};
  B0'(1/2) by differentiating under the integral (one quadrature with the combined integrand);
  N(a) = -(1/(2 pi b)) (P^2;P^2) e^{-pi i a + pi i/(4x) - pi i a/x}/(e^{pi i x/4} (Q;Q)),
  K#[u](a) = P^{-1} T I((a1-1)/b) u(-T/P^2) - P^{-4} T^2 I(a1/b) u(-T/P^4),
  L[g] = N {B0'(1/2) - (2 pi i/x) K#[g]},  L_h[g] = -(2 pi i/x) N K#[g].
 a  Lemma P63 B0(1/2) = 0 (a check of the integrals), and Theorem 91 (a) R^Q_mu(z) = x L_h[R^P_nu](a)
 b  Theorem 91 (b) U^Q_mu = L[U^P_nu], Gt^Q_mu = L[Gt^P_nu]
 c  Theorem 91 (c) L_h[n^P] = J_{P^2} n^Q/(x^2 J_Q), and G0_Q = L[G0_P] + (i/(2 pi x J_Q)) n^Q
 ctrl  the wrong pairing nu' = e^{-2 pi i alpha/x} in (a) and (b)
At four x below the axis (one near the axis, one with |P^2| = 0.67), two alpha, two a.
"""
import sys, time
import mpmath as mp
from mpmath import mpf, mpc
from k1 import Base

mp.mp.dps = 20
I = mpc(0, 1); PI = mp.pi
T0 = time.time()


def e(z):
    return mp.exp(2 * PI * I * z)


def qpi(a, q):
    """(a; q)_inf, |q| < 1, for any a (own product: runs until |a q^k| is negligible)"""
    r = mpc(1); t = mpc(a); tol = mpf(10) ** (-mp.mp.dps - 5); k = 0
    while True:
        r *= 1 - t
        if abs(t) < tol and k > 2:
            return r
        t *= q; k += 1


def phib(y, x, b):
    q = e(x)
    return qpi(-mp.exp(PI * I / x) * mp.exp(2 * PI * y / b), mp.exp(2 * PI * I / x)) / qpi(-e(-x / 2) * mp.exp(2 * PI * b * y), 1 / q)


class Side:
    def __init__(self, x):
        self.x = x = mpc(x)
        self.b = b = mp.sqrt(x)
        self.Q = e(-x)
        self.P = mp.exp(PI * I / x)
        self.d0 = (PI / 2 - abs(mp.arg(b))) / 2
        self.dir = mp.exp(-I * self.d0)
        self.y0 = I / (2 * b)
        self.FQ = Base(self.Q)
        self.FP = Base(self.P ** 2)
        # heights: Im((p - y0) * e^{i d0}) > 0 means above the line
        h = lambda p: mp.im((p - self.y0) / self.dir)
        cb = I * (b + 1 / b) / 2
        s0 = I * (mpf(1) / 2 + x / 2) / b
        self.heights = dict(s0=h(s0), sm1=h(s0 - I * b),
                            zero_max=max(h(-cb - I * (m * b + n / b)) for m in range(4) for n in range(4)))
        self._phi = {}
        # cut-off: |e^{-pi i y^2}| = e^{-pi t^2 sin(2 d0) + ...}; the integrand is below 1e-30 relative beyond tmax
        self.tmax = mp.sqrt(80 / (PI * mp.sin(2 * self.d0))) + 2

    def quad(self, f):
        """int over L of e^{-pi i y^2} f(y)/Phi_b(y) dy"""
        x, b = self.x, self.b
        g = lambda t: (lambda y: mp.exp(-PI * I * y * y) * f(y) / phib(y, x, b))(self.y0 + t * self.dir) * self.dir
        return mp.quad(g, mp.linspace(-self.tmax, self.tmax, 13))

    def setup_a(self, a):
        x, b, P = self.x, self.b, self.P
        a = mpc(a)
        a1 = a - mpf(1) / 2
        T = mp.exp(PI * I * (2 * a - 1) / x)
        wt = P
        u1, u2 = (a1 - 1) / b, a1 / b
        I1 = self.quad(lambda y: mp.exp(2 * PI * u1 * y))
        I2 = self.quad(lambda y: mp.exp(2 * PI * u2 * y))

        def B0int(y, deriv):
            K = 1 / (1 + mp.exp(2 * PI * y / b) / wt)
            v = a1 / b
            if not deriv:
                return mp.exp(2 * PI * v * y) * K - wt * mp.exp(2 * PI * u1 * y) + wt * T / P * mp.exp(2 * PI * u2 * y)
            # d/dc0: v, u1, u2 each shift by -1/b; wt' = (2 pi i/x) wt
            dK = (2 * PI * I / x) * (mp.exp(2 * PI * y / b) / wt) * K ** 2
            return (mp.exp(2 * PI * v * y) * (-(2 * PI * y / b) * K + dK)
                    - wt * mp.exp(2 * PI * u1 * y) * ((2 * PI * I / x) - 2 * PI * y / b)
                    + wt * T / P * mp.exp(2 * PI * u2 * y) * ((2 * PI * I / x) - 2 * PI * y / b))
        B0 = self.quad(lambda y: B0int(y, False))
        B0p = self.quad(lambda y: B0int(y, True))
        N = -(1 / (2 * PI * b)) * mp.qp(P ** 2, P ** 2) * mp.exp(-PI * I * a + PI * I / (4 * x) - PI * I * a / x) / (
            mp.exp(PI * I * x / 4) * mp.qp(self.Q, self.Q))
        return dict(a=a, z=e(a), T=T, I1=I1, I2=I2, B0=B0, B0p=B0p, N=N, scaleB=abs(I1) + abs(I2))

    def Ksharp(self, S, u):
        P, T = self.P, S['T']
        return P ** -1 * T * S['I1'] * u(-T / P ** 2) - P ** -4 * T ** 2 * S['I2'] * u(-T / P ** 4)

    def Lh(self, S, u):
        return -(2 * PI * I / self.x) * S['N'] * self.Ksharp(S, u)

    def Lfull(self, S, u):
        return S['N'] * (S['B0p'] - (2 * PI * I / self.x) * self.Ksharp(S, u))


XS = [mpc("0.3", "-0.6"), mpc("1.0", "-0.15"), mpc("-0.8", "-0.3"), mpc("2.5", "-0.4")]
ALPHAS = [mpc("0.2", "0.1"), mpc("-0.35", "0.27")]
AS = [mpc("0.13", "0.05"), mpc("-0.31", "-0.08")]


def rel(a, b):
    return abs(a - b) / abs(b)


def main(xs):
    print("== 16a.2 Theorem 91 (v89) ==")
    for x in xs:
        s = Side(x)
        print("x = %s: |Q| = %.3f, |P^2| = %.3f, d0 = %.1f deg; heights s0 %.3f, s_-1 %.3f, highest zero %.3f" % (
            mp.nstr(x, 4), abs(s.Q), abs(s.P ** 2), float(mp.degrees(s.d0)),
            s.heights['s0'], s.heights['sm1'], s.heights['zero_max']))
        for a in AS:
            S = s.setup_a(a)
            z = S['z']
            print("  a = %s: |B0(1/2)|/(|I1|+|I2|) = %.1e  (Lemma P63)   [%.0f s]" % (
                mp.nstr(a, 3), abs(S['B0']) / S['scaleB'], time.time() - T0))
            FQ, FP = s.FQ, s.FP
            for al in ALPHAS:
                mu = e(al); nu = mp.exp(2 * PI * I * al / x); nuw = mp.exp(-2 * PI * I * al / x)
                Rq = FQ.R(z, mu)
                ra = rel(x * s.Lh(S, lambda w: FP.R(w, nu)), Rq)
                rac = rel(x * s.Lh(S, lambda w: FP.R(w, nuw)), Rq)
                Uq = FQ.U(z, mu)
                rb = rel(s.Lfull(S, lambda w: FP.U(w, nu)), Uq)
                rbc = rel(s.Lfull(S, lambda w: FP.U(w, nuw)), Uq)
                Gq = FQ.Gt(z, mu)
                rg = rel(s.Lfull(S, lambda w: FP.Gt(w, nu)), Gq)
                rgc = rel(s.Lfull(S, lambda w: FP.Gt(w, nuw)), Gq)
                print("    alpha = %s: (a) %.1e [wrong pairing %.2e]  (b) U %.1e [wrong %.2e]  Gt %.1e [wrong %.1e]" % (
                    mp.nstr(al, 3), ra, rac, rb, rbc, rg, rgc))
            nQ = FQ.nflat(z)
            rc1 = rel(s.Lh(S, FP.nflat), FP.J * nQ / (x ** 2 * FQ.J))
            mu0 = e(ALPHAS[0]); nu0 = mp.exp(2 * PI * I * ALPHAS[0] / x)
            G0Q = FQ.Gt(z, mu0) + FQ.S(mu0) * nQ / FQ.J
            G0P = lambda w: FP.Gt(w, nu0) + FP.S(nu0) * FP.nflat(w) / FP.J
            rc2 = rel(s.Lfull(S, G0P) + I / (2 * PI * x * FQ.J) * nQ, G0Q)
            print("    (c) L_h[n^P] %.1e   G0 law %.1e   [%.0f s]" % (rc1, rc2, time.time() - T0))
            sys.stdout.flush()


if __name__ == "__main__":
    idx = [int(c) for c in sys.argv[1:]] or range(len(XS))
    main([XS[i] for i in idx])
