"""Round 16b core, fast version (own code). The flint balls are used as plain 128-bit floating point: radii are dropped
in the long loops (they inflate geometrically for rectangular complex balls), so nothing here is a rigorous enclosure;
accuracy is checked by comparison with the mpmath versions and by two quadrature orders.: the same objects as sol.py and my round 14a core14a.Setup.F, evaluated with
python-flint ball arithmetic (acb, 128 bits) in the hot loops. Set up in mpmath, evaluated in flint; results are
converted back to mpmath (midpoints). Used for the integrals at small angles, where 10^5 evaluations are needed.
  Phi_b(y) = (-e(x/2) e^{2 pi b y}; Q)/(-e(-1/(2x)) e^{2 pi y/b}; Qt),  F(y) = Phi_b(y) exp(-pi i y^2/2 + 2 pi i u y)  (Im x > 0)
  G_k(y) = G^(k)(z(y)), z(y) = -exp(-2 pi b (y - c_b))."""
import math
import flint
from flint import acb, arb
import mpmath as mp
from mpmath import mpf, mpc
from sol import Sol

flint.ctx.prec = 128
DIG = 38


def to_acb(z):
    z = mpc(z)
    return acb(arb(mp.nstr(z.real, DIG + 4)), arb(mp.nstr(z.imag, DIG + 4)))


def to_mp(a):
    return mpc(mpf(a.real.mid().str(DIG + 2, radius=False)), mpf(a.imag.mid().str(DIG + 2, radius=False)))


def nterms(absa, absq, dig=DIG + 3):
    # number of factors until |a q^k| < 10^-dig
    if absa == 0:
        return 1
    return max(4, int(math.ceil((math.log(max(absa, 1e-300)) + dig * math.log(10)) / -math.log(absq))) + 2)


def qpi(a, q, absq):
    absa = abs(complex(a.real.mid().__float__(), a.imag.mid().__float__())) if True else 1
    n = nterms(absa, absq)
    r = acb(1); t = a
    for _ in range(n):
        r = (r * (1 - t)).mid()      # radii dropped: rectangular complex balls inflate geometrically in long products
        t = (t * q).mid()
    return r


class FastF:
    def __init__(self, x, u):
        x = mpc(x); u = mpc(u)
        self.x = x
        b = mp.sqrt(x)
        self.b = to_acb(b)
        self.Q = to_acb(mp.exp(2j * mp.pi * x)); self.absQ = float(abs(mp.exp(2j * mp.pi * x)))
        self.Qt = to_acb(mp.exp(-2j * mp.pi / x)); self.absQt = float(abs(mp.exp(-2j * mp.pi / x)))
        self.c1 = to_acb(-mp.exp(1j * mp.pi * x))          # -e(x/2)
        self.c2 = to_acb(-mp.exp(-1j * mp.pi / x))         # -e(-1/(2x))
        self.u = to_acb(u)
        self.pi = acb.pi()
        self.I = acb(0, 1)

    def F(self, y):
        b = self.b
        N = qpi(self.c1 * (2 * self.pi * b * y).exp(), self.Q, self.absQ)
        D = qpi(self.c2 * (2 * self.pi * y / b).exp(), self.Qt, self.absQt)
        return N / D * (-self.pi * self.I * y * y / 2 + 2 * self.pi * self.I * self.u * y).exp()


class FastG:
    def __init__(self, x, k, zmax=1):
        S = Sol(x, k, zmax=zmax)
        self.S = S
        self.N = S.N
        self.b = [to_acb(S.b[n]) for n in range(-S.N, S.N + 1)]
        self.bp = [to_acb(S.bp[n]) for n in range(-S.N, S.N + 1)]
        self.Q = to_acb(S.Q); self.absQ = float(abs(S.Q))
        self.Qp = [to_acb(v) for v in S.Qp]
        self.J = to_acb(S.J)
        self.mu = to_acb(S.mu)
        self.lam_mu = to_acb(S.lam_mu)
        b = mp.sqrt(mpc(x))
        self.bb = to_acb(b)
        self.cb = to_acb(1j * (b + 1 / b) / 2)
        self.pi = acb.pi()

    def lam(self, t):
        Q = self.Q
        absa = abs(complex(float(t.real.mid()), float(t.imag.mid())))
        n = max(nterms(absa, self.absQ), nterms(self.absQ / max(absa, 1e-300), self.absQ))
        s = acb(0); a = t; c = Q / t
        for _ in range(n):
            s = (s - a / (1 - a) + c / (1 - c)).mid()
            a = (a * Q).mid(); c = (c * Q).mid()
        return s

    def theta1(self, x):
        return qpi(-x, self.Q, self.absQ) * qpi(-self.Q / x, self.Q, self.absQ) * self.J

    def G(self, z):
        mz = self.mu * z
        th = self.theta1(mz)
        S0 = acb(0); S1 = acb(0); Sd = acb(0)
        N = self.N
        w = acb(1)
        for n in range(0, N + 1):
            bn = self.b[n + N]
            S0 += bn * w; S1 += self.bp[n + N] * w; Sd -= n * bn * w
            w = (w * self.Qp[n + 1] / mz).mid()
        w = mz
        for n in range(-1, -N - 1, -1):
            bn = self.b[n + N]
            S0 += bn * w; S1 += self.bp[n + N] * w; Sd -= n * bn * w
            w = (w * mz * self.Qp[-n]).mid()
        R = S0 / (z * th * self.J)
        K1 = S1 / (z * th * self.J)
        lm = self.lam(-mz)
        zdR = R * (Sd / S0 - 1 - lm)
        return K1 - (zdR + (lm - self.lam_mu + acb(1) / 2) * R)

    def Gy(self, y):
        z = -(-2 * self.pi * self.bb * (y - self.cb)).exp()
        return self.G(z)
