"""Round 16a core (own code): the objects of v89 at one base B (|B| < 1), mpmath.

  j(t) = (t;B)(B/t;B)(B;B), theta1(x) = j(-x), J = (B;B), lambda(t) = t d/dt log j(t) (series),
  phihat_E(xi) = -sum_j B^{j(j+1)/2} E^j/((B;B)_j (1 - xi B^{j-1})),
  K(z; mu, E) = z^{-1} sum_n phihat_E(mu B^{-n})/theta1(mu B^{-n} z)
             = (z theta1(mu z))^{-1} sum_n phihat_E(mu B^{-n}) (mu z)^{-n} B^{n(n+1)/2}   (quasi-periodicity),
  R_mu = K(z; mu, -1)/J, K1 = d/dE K|_{E=-1}/J,
  Gt_mu = K1 - (z d_z - mu d_mu + lambda(-z)) R_mu,  U_mu = K1 - (z d_z + lambda(-mu z) - lambda(mu) + 1/2) R_mu,
  n(z) = rho(1/z)/j(-z), rho(u) = sum_j (-1)^j B^{j^2} u^j/(B;B)_j, S_B(nu) = sum_n nu B^n/(1 - nu B^n)^2,
  L_E u = u - (z/B) u(z/B) - E (z/B^2) u(z/B^2).
Derivatives in z and mu: z d_z by the analytic sum (n-weights) or by mp.diff (second method).
"""
import mpmath as mp
from mpmath import mpf, mpc


class Base:
    def __init__(self, B, N=40, JN=90):
        self.B = mpc(B)
        self.J = mp.qp(self.B, self.B)
        self.N = N
        self.JN = JN
        self._phc = {}

    def j(self, t):
        B = self.B
        return mp.qp(t, B) * mp.qp(B / t, B) * self.J

    def theta1(self, x):
        return self.j(-x)

    def lam(self, t):
        B = self.B
        s = mpc(0)
        tol = mpf(10) ** (-mp.mp.dps - 5)
        k = 0
        while True:
            a = t * B ** k
            s += -a / (1 - a)
            if k:
                c = B ** k / t
                s += c / (1 - c)
            if k > 5 and abs(B ** k) * max(1, abs(t), abs(1 / t)) < tol:
                break
            k += 1
        return s

    def phihat(self, xi, E, deriv=0):
        """phihat_E(xi) or its E-derivative (deriv=1) as polynomial in E (entire)."""
        B = self.B
        s = mpc(0); p = mpc(1)
        for jj in range(0, self.JN):
            if jj:
                p *= 1 - B ** jj
            num = B ** (jj * (jj + 1) // 2) / (p * (1 - xi * B ** (jj - 1)))
            if deriv == 0:
                s += E ** jj * num
            elif jj:
                s += jj * E ** (jj - 1) * num
        return -s

    def K(self, z, mu, E, deriv=0):
        """via quasi-periodicity"""
        B = self.B
        S = mpc(0)
        for n in range(-self.N, self.N + 1):
            S += self.phihat(mu * B ** (-n), E, deriv) * (mu * z) ** (-n) * B ** (n * (n + 1) // 2)
        return S / (z * self.theta1(mu * z))

    def K_direct(self, z, mu, E):
        """second method: the defining sum with each theta1 as a product"""
        B = self.B
        S = mpc(0)
        for n in range(-self.N, self.N + 1):
            S += self.phihat(mu * B ** (-n), E) / self.theta1(mu * B ** (-n) * z)
        return S / z

    def R(self, z, mu):
        return self.K(z, mu, -1) / self.J

    def K1(self, z, mu):
        return self.K(z, mu, -1, 1) / self.J

    def zdR(self, z, mu):
        return z * mp.diff(lambda w: self.R(w, mu), z)

    def mudR(self, z, mu):
        return mu * mp.diff(lambda m: self.R(z, m), mu)

    def Gt(self, z, mu):
        return self.K1(z, mu) - (self.zdR(z, mu) - self.mudR(z, mu) + self.lam(-z) * self.R(z, mu))

    def U(self, z, mu):
        return self.K1(z, mu) - (self.zdR(z, mu) + (self.lam(-mu * z) - self.lam(mu) + mpf(1) / 2) * self.R(z, mu))

    def rho(self, u):
        B = self.B
        s = mpc(0); p = mpc(1); jj = 0
        while True:
            if jj:
                p *= 1 - B ** jj
            t = (-1) ** jj * B ** (jj * jj) * u ** jj / p
            s += t
            if jj > 8 and abs(t) < mpf(10) ** (-mp.mp.dps - 5):
                break
            jj += 1
        return s

    def nflat(self, z):
        return self.rho(1 / z) / self.j(-z)

    def S(self, nu):
        B = self.B
        s = mpc(0)
        for n in range(-200, 201):
            a = nu * B ** n
            s += a / (1 - a) ** 2
        return s

    def L(self, u, z, E=-1):
        B = self.B
        return u(z) - (z / B) * u(z / B) - E * (z / B ** 2) * u(z / B ** 2)


def _phihat_xi(self, xi, E):
    """xi d/dxi phihat_E(xi)"""
    B = self.B
    s = mpc(0); p = mpc(1)
    for jj in range(0, self.JN):
        if jj:
            p *= 1 - B ** jj
        a = xi * B ** (jj - 1)
        s += E ** jj * B ** (jj * (jj + 1) // 2) * a / (p * (1 - a) ** 2)
    return -s


def _R_analytic(self, z, mu):
    """R_mu, z d_z R_mu, mu d_mu R_mu by the sums (no numerical differentiation)"""
    B = self.B
    S0 = Sd = Sm = mpc(0)
    for n in range(-self.N, self.N + 1):
        xi = mu * B ** (-n)
        w = (mu * z) ** (-n) * B ** (n * (n + 1) // 2)
        ph = self.phihat(xi, -1)
        S0 += ph * w
        Sd += ph * w * (-n)
        Sm += self._phihat_xi(xi, -1) * w + ph * w * (-n)
    th = self.theta1(mu * z)
    R = S0 / (z * th * self.J)
    lm = self.lam(-mu * z)
    return R, R * (Sd / S0 - 1 - lm), R * (Sm / S0 - lm)


def _Gt_analytic(self, z, mu):
    R, zd, md = self.R_analytic(z, mu)
    return self.K1(z, mu) - (zd - md + self.lam(-z) * R)


def _U_analytic(self, z, mu):
    R, zd, md = self.R_analytic(z, mu)
    return self.K1(z, mu) - (zd + (self.lam(-mu * z) - self.lam(mu) + mpf(1) / 2) * R)


Base._phihat_xi = _phihat_xi
Base.R_analytic = _R_analytic
Base.Gt_analytic = _Gt_analytic
Base.U_analytic = _U_analytic
