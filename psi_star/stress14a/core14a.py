"""Round 14a core (own code): Phi_b by its product formula, the integrand F of Theorem 120,
the series omega, W, E, O, the closed form of Theorem 120, the blocks M_c, N_c.

Conventions of v110, v118, v120: Im x > 0, b = sqrt(x) (principal), Q = e(x), Qt = e(-1/x),
c_b = i(b + 1/b)/2, t = -2 pi i x.  e(z) = exp(2 pi i z).  All powers of Q, Qt are taken as
e(x * exponent), e(-exponent / x) to avoid branch ambiguity.
"""
import mpmath as mp
from mpmath import mpf, mpc

I = mpc(0, 1)
PI = mp.pi


def e(z):
    return mp.exp(2 * PI * I * z)


def qpoch_e(a, x, tol=None):
    """(a; q)_inf with q = e(x), Im x > 0."""
    q = e(x)
    aq = abs(q)
    tol = tol or mpf(10) ** (-mp.mp.dps - 3)
    r = mpc(1)
    term = mpc(a)
    n = 0
    while True:
        r *= 1 - term
        n += 1
        if abs(term) < tol and n > 3:
            break
        term *= q
        if n > 2000000:
            raise RuntimeError("qpoch did not converge")
    return r


class Setup:
    def __init__(self, x):
        self.x = mpc(x)
        self.b = mp.sqrt(self.x)
        self.xt = -1 / self.x
        self.cb = I * (self.b + 1 / self.b) / 2
        self.t = -2 * PI * I * self.x
        self.eta_ratio = qpoch_e(e(self.x), self.x) / qpoch_e(e(self.xt), self.xt)

    # Phi_b = N/D
    def N(self, y):
        return qpoch_e(-e(self.x / 2) * mp.exp(2 * PI * self.b * y), self.x)

    def D(self, y):
        return qpoch_e(-e(self.xt / 2) * mp.exp(2 * PI * y / self.b), self.xt)

    def phib(self, y):
        return self.N(y) / self.D(y)

    def F(self, y, u):
        return self.phib(y) * mp.exp(-PI * I * y * y / 2 + 2 * PI * I * u * y)

    def poles(self, mmax=40, nmax=40):
        return [(m, n, self.cb + I * (m * self.b + n / self.b)) for m in range(mmax) for n in range(nmax)]

    def closed(self, u, flipY=False):
        x, xt = self.x, self.xt
        Y = I * e(x / 4) * mp.exp(-2 * PI * u * self.b)
        Yt = -I * e(xt / 4) * mp.exp(-2 * PI * u / self.b)
        if flipY:
            Y = -Y   # control: the other parity of the first factor (E <-> E, O -> -O)
        E, O = omega_EO(Y, x)
        Et, Ot = omega_EO(Yt, xt)
        pref = -I * self.b * mp.exp(-PI * I * self.cb ** 2 / 2 + 2 * PI * I * u * self.cb) * self.eta_ratio
        return pref * (E * Et + E * Ot + O * Et - O * Ot)


def omega_EO(Y, x, tol=None):
    """even and odd parts of omega(Y; q) = sum_s q^{s^2/4} Y^s/(q)_s, q = e(x)."""
    tol = tol or mpf(10) ** (-mp.mp.dps - 5)
    q = e(x)
    E = mpc(0); O = mpc(0)
    poch = mpc(1)
    s = 0
    small = 0
    biggest = mpf(0)
    while True:
        term = e(x * s * s / 4) * Y ** s / poch
        if s % 2 == 0:
            E += term
        else:
            O += term
        a = abs(term)
        biggest = max(biggest, a)
        if a < tol * max(biggest, 1):
            small += 1
            if small >= 3:
                break
        else:
            small = 0
        s += 1
        poch *= 1 - q ** s
        if s > 400000:
            raise RuntimeError("omega did not converge")
    return E, O


def omega(Y, x):
    E, O = omega_EO(Y, x)
    return E + O


def blocks(x, c):
    """A_c, B_c, Et(Yc), Ot(Yc), Et(Qt^{1/2} Yc), Ot(Qt^{1/2} Yc); M_c, N_c (v118, v120)."""
    x = mpc(x)
    xt = -1 / x
    A = omega(I * e(x * c) * e(x / 4), x)        # W(i Q^c) = omega(i Q^{c+1/4}; Q)
    B = omega(-I * e(x * c) * e(x / 4), x)
    Yc = -I * e(c) * e(xt / 4)
    Et, Ot = omega_EO(Yc, xt)
    Et2, Ot2 = omega_EO(e(xt / 2) * Yc, xt)
    M = A * Et + B * Ot
    N = B * Et2 + A * Ot2
    return dict(A=A, B=B, Et=Et, Ot=Ot, Et2=Et2, Ot2=Ot2, M=M, N=N)


KAPPA = mp.sqrt(2) * mpf(3) ** (-mpf(1) / 4)


def CL2():
    return mp.clsin(2, PI / 3)


def x_from(abs_t, eps_deg):
    """x with arg x = eps and |t| = abs_t (t = -2 pi i x)."""
    eps = mp.radians(eps_deg)
    return abs_t / (2 * PI) * mp.exp(I * eps)
