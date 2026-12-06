"""Round 15b, block 1: Theorem 121 and Lemma P91 (v110), with the three solutions of k = 1 off the lattice.

Own code. The solutions: G^(k) = U_{mu_k} (Theorem 92 of v90, tested in round 15a), mu_1 = -Q^{1/2},
mu_2 = Q^{1/2}, mu_3 = -1, U_mu = K1 - (z d/dz + lambda(-mu z) - lambda(mu) + 1/2) R_mu, with K, R_mu, K1 of v89
evaluated through the quasi-periodicity theta1(mu Q^{-n} z) = (mu z)^n Q^{-n(n+1)/2} theta1(mu z) (proof of Lemma P64):
  K(z; mu, E) = (z theta1(mu z))^{-1} sum_n phihat_E(mu Q^{-n}) (mu z)^{-n} Q^{n(n+1)/2}.
The lattice values u_j from the double sums of Theorem 94 (b) (tested exactly in round 15a), independently.
Phi_b and F from my round 14a (core14a.py).
 a  Lemma P91 (i) the equation, (iii) the lattice values, at two x
 b  Theorem 121 on Gamma(d1, d2) at two x (arg x = 30 deg, 53 deg) for k = 1, 2, 3: integral against R(u) + C_k(u),
    C_k by residues on small circles; for k = 2 the residues against the formula of v110 §0 item 5
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress14a"))
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, omega_EO, e as ee

mp.mp.dps = 20
I = mpc(0, 1); PI = mp.pi
T0 = time.time()


class Sol:
    def __init__(self, x, k):
        self.x = mpc(x)
        self.Q = ee(self.x)
        self.r = ee(self.x / 2)
        self.J = mp.qp(self.Q, self.Q)
        self.mu = {1: -self.r, 2: self.r, 3: mpc(-1)}[k]
        Q, mu = self.Q, self.mu
        self.N = 30
        self.b = {}; self.bp = {}
        for n in range(-self.N, self.N + 1):
            xi = mu * Q ** (-n)
            s0 = mpc(0); s1 = mpc(0); p = mpc(1); E = -1
            for j in range(0, 60):
                if j:
                    p *= 1 - Q ** j
                num = Q ** (j * (j + 1) // 2) / (p * (1 - xi * Q ** (j - 1)))
                s0 += E ** j * num
                if j:
                    s1 += j * E ** (j - 1) * num
            self.b[n] = -s0; self.bp[n] = -s1
        self.lam_mu = self.lam(mu)

    def lam(self, t):
        Q = self.Q
        s = mpc(0)
        for k in range(0, 400):
            a = t * Q ** k
            s += -a / (1 - a)
            if k:
                c = Q ** k / t
                s += c / (1 - c)
            if abs(Q ** k) < mpf(10) ** (-mp.mp.dps - 3):
                break
        return s

    def theta1(self, x):
        return mp.qp(-x, self.Q) * mp.qp(-self.Q / x, self.Q) * self.J

    def __call__(self, z):
        Q, mu = self.Q, self.mu
        th = self.theta1(mu * z)
        S0 = S1 = Sd = mpc(0)
        for n in range(-self.N, self.N + 1):
            w = (mu * z) ** (-n) * Q ** (n * (n + 1) // 2)
            S0 += self.b[n] * w
            S1 += self.bp[n] * w
            Sd += self.b[n] * w * (-n)
        R = S0 / (z * th * self.J)
        K1 = S1 / (z * th * self.J)
        lm = self.lam(-mu * z)
        zdR = R * (Sd / S0 - 1 - lm)
        return K1 - (zdR + (lm - self.lam_mu + mpf(1) / 2) * R)


def u_lattice(x, j):
    """u_j = G^(-Q^j) from Theorem 94 (b) (double sums), numerically."""
    Q = ee(mpc(x)); Qi = mp.qp(Q, Q)
    invp = {}
    def ip(n):
        if n < 0:
            return mpc(0)
        if n not in invp:
            invp[n] = 1 / mp.qp(Q, Q, n)
        return invp[n]
    K = j
    tot = mpc(0)
    if K >= 0:
        for a in range(1, 80):
            for bb in range(min(a, a + 1 - 2 * K), 200):
                if a + bb - 1 < 0:
                    continue
                w = (1 if bb >= a else 0) + (1 if bb >= a + 1 - 2 * K else 0)
                t = Q ** (K * (a - 1) + a * bb) * ip(a + bb - 1)
                tot += w * t
                if abs(t) < mpf(10) ** -30 and bb > a + 3:
                    break
        return Qi * tot / 2
    for a in range(1, 80):
        for bb in range(a, 200):
            t = Q ** (K * (a - 1) + a * bb) * ip(a + bb - 1)
            tot += t
            if abs(t) < mpf(10) ** -30 and bb > a + 3:
                break
    for a in range(-80, 80):
        for bb in range(a, a - 2 * K + 1):
            if a + bb - 1 < 0:
                continue
            tot -= Q ** (K * (a - 1) + a * bb) * ip(a + bb - 1) / 2
    return Qi * tot


def block_a():
    print("== 15b.1a Lemma P91 (i), (iii) ==")
    ok = True
    for x in (mpc("0.3", "0.45"), 0.6 * mp.exp(I * mp.radians(40))):
        Q = ee(mpc(x))
        u = {j: u_lattice(x, j) for j in range(-4, 4)}
        for k in (1, 2, 3):
            G = Sol(x, k)
            z = mpc("0.37", "-0.81")
            eq = abs(G(z) - 1 - (z / Q) * G(z / Q) + (z / Q ** 2) * G(z / Q ** 2))
            lat = max(abs(G(-Q ** j) - u[j]) / max(abs(u[j]), 1) for j in range(-3, 4))
            print(f"  x={mp.nstr(x, 3)} k={k}: equation residual {mp.nstr(eq, 3)}; lattice values max rel. diff {mp.nstr(lat, 3)}")
            ok &= eq < mpf(10) ** -15 and lat < mpf(10) ** -15
    return ok


def block_b():
    print("== 15b.1b Theorem 121 on Gamma(d1, d2) ==")
    ok = True
    for x, u, d1, d2 in ((0.6 * mp.exp(I * mp.radians(53)), mpc("0.3", "-0.1"), mpf("0.25"), mpf("0.25")),
                         (0.5 * mp.exp(I * mp.radians(30)), mpc("-0.2", "0.15"), mpf("0.3"), mpf("0.2"))):
        S = Setup(x)
        Q = ee(S.x)
        b, cb = S.b, S.cb
        beta = mp.arg(b)
        y0 = cb - I * (d1 * b + d2 / b)
        um = {m: u_lattice(x, -m) for m in range(0, 40)}
        # R(u): Theorem 120's closed form with E, O replaced by the rule sums
        Y = I * ee(S.x / 4) * mp.exp(-2 * PI * u * b)
        Yt = -I * ee(S.xt / 4) * mp.exp(-2 * PI * u / b)
        Et, Ot = omega_EO(Yt, S.xt)
        Er = mpc(0); Or = mpc(0)
        p = mpc(1)
        for m in range(0, 40):
            if m:
                p *= 1 - Q ** m
            t = ee(S.x * m * m / 4) * Y ** m * um[m] / p
            if m % 2 == 0:
                Er += t
            else:
                Or += t
        pref = -I * b * mp.exp(-PI * I * cb ** 2 / 2 + 2 * PI * I * u * cb) * S.eta_ratio
        Rr = pref * (Er * Et + Er * Ot + Or * Et - Or * Ot)
        rate = (PI / 2) * min(mp.tan(beta), mp.sin(2 * beta))
        Rmax = (2 * PI * abs(u) + PI / abs(b) + 2 * PI + 3 + mp.sqrt((2 * PI * abs(u) + PI / abs(b) + 5) ** 2 + 4 * rate * 60)) / (2 * rate) + 2
        for k in (1, 2, 3):
            t1 = time.time()
            G = Sol(x, k)
            zf = lambda y: -mp.exp(-2 * PI * b * (y - cb))
            f = lambda y: S.F(y, u) * G(zf(y))
            ray = lambda th: mp.quad(lambda rr: f(y0 + rr * mp.exp(I * th)) * mp.exp(I * th), [0, 1, 3, 6, 10, Rmax])
            val = -ray(PI / 2 + beta) + ray(PI / 2 - beta)
            # C_k by residues: poles p = cb + omega_k + i(m b + n/b), m, n >= 0 (inside the cone)
            om = {1: I * (b + 1 / b) / 2, 2: I * b / 2, 3: I / (2 * b)}[k]
            Ck = mpc(0); nres = 0
            for m in range(0, 30):
                for n in range(0, 30):
                    pp = cb + om + I * (m * b + n / b)
                    Fp = S.F(pp, u)
                    if abs(Fp) < mpf(10) ** -25 * abs(Rr):
                        continue
                    rad = mpf("0.02") * min(abs(b), 1 / abs(b))
                    res = mp.quad(lambda th: G(zf(pp + rad * mp.exp(I * th))) * rad * mp.exp(I * th), [0, 2 * PI]) / (2 * PI)
                    Ck += 2 * PI * I * Fp * res
                    nres += 1
            rel = abs(val - Rr - Ck) / abs(val)
            print(f"  x={mp.nstr(S.x, 3)} k={k}: |int| = {mp.nstr(abs(val), 4)}, |C_k|/|R| = {mp.nstr(abs(Ck) / abs(Rr), 3)},"
                  f" rel. residual {mp.nstr(rel, 3)} ({nres} residues) [{time.time() - t1:.0f}s]")
            ok &= rel < mpf(10) ** -12
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "ab"
    r = {}
    if "a" in which: r["a"] = block_a()
    if "b" in which: r["b"] = block_b()
    print("15b.1 results:", r, f"({time.time() - T0:.0f}s)")
