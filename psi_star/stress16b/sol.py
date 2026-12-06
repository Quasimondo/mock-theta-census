"""Round 16b core (own code, from my round 15b t121.Sol, with the truncations as parameters):
the three solutions of k = 1 off the lattice, G^(k) = U_{mu_k}, mu_1 = -Q^{1/2}, mu_2 = Q^{1/2}, mu_3 = -1 (Theorem 92 of v90),
U_mu = K1 - (z d_z + lambda(-mu z) - lambda(mu) + 1/2) R_mu, through the quasi-periodicity
  K(z; mu, E) = (z theta1(mu z))^{-1} sum_n phihat_E(mu Q^{-n}) (mu z)^{-n} Q^{n(n+1)/2}.
N (range of n) and JN (terms of phihat) are chosen from |Q| and the range of |z| needed."""
import mpmath as mp
from mpmath import mpf, mpc

I = mpc(0, 1); PI = mp.pi


def ee(z):
    return mp.exp(2 * PI * I * z)


class Sol:
    def __init__(self, x, k, zmax=1, extra=0, mu=None):
        self.x = mpc(x)
        self.Q = ee(self.x)
        self.r = ee(self.x / 2)
        self.J = mp.qp(self.Q, self.Q)
        self.mu = mpc(mu) if mu is not None else {1: -self.r, 2: self.r, 3: mpc(-1)}[k]
        Q, mu = self.Q, self.mu
        lq = -mp.log(abs(Q))
        D = mp.mp.dps * mp.log(10) + 10
        # n-range: Q^{n^2/2} |mu z|^{-n} below 10^-dps of the largest term
        L = mp.log(max(zmax, 1 / zmax) * 2 + 2)
        self.N = int(2 * (mp.sqrt(2 * D / lq) + L / lq)) + 5 + extra
        self.JN = int(mp.sqrt(2 * (D + PI ** 2 / (6 * lq)) / lq)) + 10
        self.b = {}; self.bp = {}
        for n in range(-self.N, self.N + 1):
            xi = mu * Q ** (-n)
            s0 = mpc(0); s1 = mpc(0); p = mpc(1); E = -1
            for j in range(0, self.JN):
                if j:
                    p *= 1 - Q ** j
                num = Q ** (j * (j + 1) // 2) / (p * (1 - xi * Q ** (j - 1)))
                s0 += E ** j * num
                if j:
                    s1 += j * E ** (j - 1) * num
            self.b[n] = -s0; self.bp[n] = -s1
        self.lam_mu = self.lam(mu)
        self.Qp = [Q ** i for i in range(self.N + 2)]

    def lam(self, t):
        """lambda(t) = t d/dt log j(t; Q), incremental products"""
        Q = self.Q
        s = mpc(0)
        a = mpc(t); c = Q / t
        tol = mpf(10) ** (-mp.mp.dps - 3)
        k = 0
        while True:
            s += -a / (1 - a) + c / (1 - c)
            if k > 5 and abs(a) < tol and abs(c) < tol:
                break
            a *= Q; c *= Q; k += 1
        return s

    def qpi(self, a):
        Q = self.Q
        r = mpc(1); t = mpc(a)
        tol = mpf(10) ** (-mp.mp.dps - 3)
        k = 0
        while True:
            r *= 1 - t
            if k > 3 and abs(t) < tol:
                return r
            t *= Q; k += 1

    def theta1(self, x):
        return self.qpi(-x) * self.qpi(-self.Q / x) * self.J

    def __call__(self, z):
        Q, mu = self.Q, self.mu
        th = self.theta1(mu * z)
        S0 = S1 = Sd = mpc(0)
        mz = mu * z
        # w_n = (mu z)^{-n} Q^{n(n+1)/2} by the ratios w_{n+1}/w_n = Q^{n+1}/(mu z)
        w = mpc(1)
        for n in range(0, self.N + 1):
            S0 += self.b[n] * w; S1 += self.bp[n] * w; Sd -= n * self.b[n] * w
            w = w * self.Qp[n + 1] / mz
        w = mz / self.Qp[0]
        for n in range(-1, -self.N - 1, -1):
            S0 += self.b[n] * w; S1 += self.bp[n] * w; Sd -= n * self.b[n] * w
            w = w * mz * self.Qp[-n]
        R = S0 / (z * th * self.J)
        K1 = S1 / (z * th * self.J)
        lm = self.lam(-mu * z)
        zdR = R * (Sd / S0 - 1 - lm)
        return K1 - (zdR + (lm - self.lam_mu + mpf(1) / 2) * R)
