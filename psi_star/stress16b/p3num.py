"""Round 16b, block 7 (Priority 3): the functional equations of v117 (Lemma P98) at four points, Lemma P100 (i)-(ii),
and Observation M20 (v111) at a new point, numerically (mpmath, 30 digits; own code).
q = p^2, omega0(Y) = sum_s p^{s(s+1)/2} Y^s/(q;q)_s, f(z) = sum_n (p;q)_n z^n,
F(T, Y) = sum_n (-T)^n p^n (p;q)_n omega0(Y p^n) (|Tp| < 1), and for all T by form (G) of Lemma P98 (iii).
"""
import sys, time
import mpmath as mp
from mpmath import mpf, mpc
from sol import Sol, ee
from lat import lattice

mp.mp.dps = 30
I = mpc(0, 1); PI = mp.pi
T0 = time.time()


class Fam:
    def __init__(self, p):
        self.p = p = mpc(p); self.q = p * p
        self.qq = [mpc(1)]
        for i in range(1, 400):
            self.qq.append(self.qq[-1] * (1 - self.q ** i))
        self.pq = [mpc(1)]
        for i in range(1, 400):
            self.pq.append(self.pq[-1] * (1 - p * self.q ** (i - 1)))
        self.pqinf = mp.qp(p, self.q)

    def omega0(self, Y, parity=None):
        p = self.p; s_ = mpc(0); s = 0
        while True:
            t = p ** (s * (s + 1) // 2) * Y ** s / self.qq[s]
            if parity is None or s % 2 == parity:
                s_ += t
            if s > 10 and abs(t) < mpf(10) ** -40:
                return s_
            s += 1

    def F_series(self, T, Y):
        p = self.p; s_ = mpc(0); n = 0
        while True:
            t = (-T) ** n * p ** n * self.pq[n] * self.omega0(Y * p ** n)
            s_ += t
            if n > 10 and abs(t) < mpf(10) ** -38:
                return s_
            n += 1

    def F_G(self, T, Y, parity=None):
        """form (G): (p;q) sum_{s,j} p^{s(s+1)/2 + j} Y^s/((q;q)_s (q;q)_j (1 + T p^{s+2j+1}))"""
        p = self.p; tot = mpc(0)
        for s in range(0, 200):
            if parity is not None and s % 2 != parity:
                continue
            a = p ** (s * (s + 1) // 2) * Y ** s / self.qq[s]
            if abs(a) < mpf(10) ** -40 and s > 10:
                break
            inner = mpc(0)
            for j in range(0, 300):
                t = p ** j / (self.qq[j] * (1 + T * p ** (s + 2 * j + 1)))
                inner += t
                if abs(t) < mpf(10) ** -40 and j > 5:
                    break
            tot += a * inner
        return self.pqinf * tot

    def F_s(self, T, Y):
        """second form of (i): sum_s p^{s(s+1)/2} Y^s/(q;q)_s f(-T p^{s+1})"""
        p = self.p; tot = mpc(0)
        for s in range(0, 200):
            a = p ** (s * (s + 1) // 2) * Y ** s / self.qq[s]
            if abs(a) < mpf(10) ** -40 and s > 10:
                break
            z = -T * p ** (s + 1); fz = mpc(0); n = 0
            while True:
                t = self.pq[n] * z ** n; fz += t
                if n > 5 and abs(t) < mpf(10) ** -40:
                    break
                n += 1
            tot += a * fz
        return tot


def H(Fm, T, Y):
    return mp.qp(-T * Fm.p, Fm.p) * Fm.F_G(T, Y)


def block_v117():
    print("-- v117 (Lemma P98): (i) the two forms, G'; (A), (B); (F); (iii) (G), (H)/(I), (J), (K), Taylor coefficients; (iv) parity --")
    for p, T, Y in ((mpc("0.45", "0.2"), mpc("0.6", "-0.9"), mpc("1.3", "0.4")), (mpc("-0.5", "0.1"), mpc("-0.3", "0.2"), mpc("-0.7", "1.1")),
                    (mpc("0.2", "-0.55"), mpc("1.1", "0.3"), mpc("0.4", "-0.9")), (mpc("0.6", "0"), mpc("0.9", "0.1"), mpc("2.0", "0"))):
        Fm = Fam(p); q = p * p
        r = []
        # (i) at |Tp| < 1
        r.append(abs(Fm.F_series(T, Y) - Fm.F_s(T, Y)) / abs(Fm.F_series(T, Y)))
        r.append(abs(Fm.F_series(T, Y) - Fm.F_G(T, Y)) / abs(Fm.F_series(T, Y)))
        F = Fm.F_G
        r.append(abs(F(T, Y) - F(T, q * Y) - p * Y * F(p * T, p * Y)) / abs(F(T, Y)))                           # (A)
        r.append(abs(F(T, Y) - Fm.omega0(Y) + p * T * F(T, p * Y) - p * p * T * F(p * p * T, p * Y)) / abs(F(T, Y)))   # (B)
        F1 = lambda t: F(t, p)
        Om0, Om1 = Fm.omega0(1), Fm.omega0(p)
        lhs = (1 - p ** 2 * T ** 2) * F1(T) - p ** 2 * T * F1(p * T) + p ** 3 * (1 + p ** 2) * T ** 2 * F1(p * p * T) + p ** 3 * T * F1(p ** 3 * T) - p ** 6 * T ** 2 * F1(p ** 4 * T)
        r.append(abs(lhs - Om1 - (p ** 2 - p) * T * Om0) / abs(Om1))                                             # (F)
        # (I) at u with |u| < |p|^{-1/2}: sum_r C_r u^{r-1}
        u = mpc("0.7", "0.3") * abs(p) ** -0.25
        C = {}
        for s in range(0, 120):
            for j in range(0, 200):
                rr = s + 2 * j + 1
                if rr > 300:
                    break
                C[rr] = C.get(rr, 0) + p ** (s * (s + 1) // 2 + j) * Y ** s / (Fm.qq[s] * Fm.qq[j])
        lhsI = Fm.pqinf * sum(c * u ** (rr - 1) for rr, c in C.items())
        r.append(abs(lhsI - Fm.pqinf * Fm.omega0(Y * u) / mp.qp(p * u * u, q)) / abs(lhsI))
        Hh = lambda t, y: H(Fm, t, y)
        r.append(abs(Hh(T, Y) - Hh(T, q * Y) - p * Y * (1 + T * p) * Hh(p * T, p * Y)) / abs(Hh(T, Y)))       # (J)
        r.append(abs(Hh(T, Y) - mp.qp(-T * p, p) * Fm.omega0(Y) + p * T * Hh(T, p * Y)
                     - p * p * T * (1 + T * p) * (1 + T * p * p) * Hh(p * p * T, p * Y)) / abs(Hh(T, Y)))       # (K)
        # Taylor coefficients of H in T: h_N by the formula vs by a circle |T| = 0.5
        hN = []
        for Nn in (0, 1, 3):
            formula = p ** (Nn * (Nn + 1) // 2) / mp.qp(p, p, Nn) * sum(
                mp.qp(p ** (-Nn), p, n) * Fm.pq[n] * p ** n * Fm.omega0(Y * p ** n) for n in range(0, Nn + 1))
            M = 32; R = mpf("0.5")
            circ = sum(Hh(R * mp.exp(2 * PI * I * k / M), Y) * (R * mp.exp(2 * PI * I * k / M)) ** (-Nn) for k in range(M)) / M
            hN.append(abs(formula - circ) / abs(formula))
        r.append(max(hN))
        # (iv) parity
        He = lambda t, y: mp.qp(-p * t, q) * Fm.F_G(t, y, 0)
        Ho = lambda t, y: mp.qp(-q * t, q) * Fm.F_G(t, y, 1)
        r.append(abs(He(T, Y) - He(T, q * Y) - p * Y * (1 + p * T) * Ho(p * T, p * Y)) / abs(He(T, Y)))
        r.append(abs(Ho(T, Y) - Ho(T, q * Y) - p * Y * He(p * T, p * Y)) / abs(Ho(T, Y)))
        r.append(abs(Hh(T, Y) - mp.qp(-q * T, q) * He(T, Y) - mp.qp(-p * T, q) * Ho(T, Y)) / abs(Hh(T, Y)))
        print("p = %s, T = %s, Y = %s: (i) two forms %.0e, %.0e; (A) %.0e; (B) %.0e; (F) %.0e; (I) %.0e; (J) %.0e; (K) %.0e;"
              " h_N %.0e; parity system %.0e, %.0e, %.0e   [%.0f s]" % ((mp.nstr(p, 3), mp.nstr(T, 3), mp.nstr(Y, 3)) + tuple(float(v) for v in r)
                                                                   + (time.time() - T0,)))
        sys.stdout.flush()


def block_p100():
    print("-- Lemma P100 (i), (ii) --")
    import sympy as sp
    P = sp.symbols('p')
    qq = P ** 2

    def gb(n, k):
        if k < 0 or k > n:
            return 0
        num = 1; den = 1
        for i in range(k):
            num *= 1 - qq ** (n - i); den *= 1 - qq ** (i + 1)
        return sp.cancel(num / den)
    X = {-1: 0, 0: 1}; Yv = {-1: 1, 0: 0}
    for n in range(-1, 24):
        X[n + 2] = sp.expand(X[n] - P ** (n + 2) * X[n + 1]); Yv[n + 2] = sp.expand(Yv[n] - P ** (n + 2) * Yv[n + 1])
    okX = all(sp.expand(X[n] - (-1) ** n * sum(P ** ((n - 2 * m) * (n - 2 * m + 1) // 2) * gb(n - m, m) for m in range(n // 2 + 1))) == 0
              for n in range(0, 25))
    okY = all(sp.expand(Yv[n] - (-1) ** (n - 1) * sum(P ** ((n - 2 * m) * (n - 2 * m + 1) // 2 - 1) * gb(n - 1 - m, m)
                                                       for m in range((n - 1) // 2 + 1))) == 0 for n in range(1, 25))
    # (i) numerically: U, V from F(T, p), F(-T, -p) against the series sum (-T)^n p^n (p;q)_n X_n
    for p, T in ((mpc("0.4", "0.3"), mpc("0.5", "-0.2")), (mpc("-0.3", "0.5"), mpc("-0.4", "0.6"))):
        Fm = Fam(p)
        U = (Fm.omega0(-1) * Fm.F_G(T, p) + Fm.omega0(1) * Fm.F_G(-T, -p)) / 2
        V = (Fm.omega0(-p) * Fm.F_G(T, p) - Fm.omega0(p) * Fm.F_G(-T, -p)) / 2
        Us = mpc(0); Vs = mpc(0)
        Xn = {-1: mpc(0), 0: mpc(1)}; Yn = {-1: mpc(1), 0: mpc(0)}
        for n in range(-1, 150):
            Xn[n + 2] = Xn[n] - p ** (n + 2) * Xn[n + 1]; Yn[n + 2] = Yn[n] - p ** (n + 2) * Yn[n + 1]
        for n in range(0, 150):
            Us += (-T) ** n * p ** n * Fm.pq[n] * Xn[n]
            Vs += (-T) ** n * p ** n * Fm.pq[n] * Yn[n]
        print("p = %s, T = %s: (i) U %.0e, V %.0e (series to T^149, X_n, Y_n by the recurrence)" % (mp.nstr(p, 3), mp.nstr(T, 3), abs(U - Us) / abs(U), abs(V - Vs) / abs(V)))
    print("(ii) X_n (n <= 24), Y_n (1 <= n <= 24) closed forms with Gaussian binomials in q = p^2: %s, %s   [%.0f s]" % (okX, okY, time.time() - T0))


def block_m20():
    print("-- Observation M20 at a new point: U_mu(-Q^j) + U_{Q/mu}(-Q^j) = 2 u_j; control U_mu(-Q^j) - u_j --")
    for x in (mpc("0.35", "0.4"), mpc("-0.2", "0.55")):
        Q = ee(x)
        for mu in (mp.exp(2 * PI * I * mpc("0.17", "0.05")), mpc("1.7", "-0.6")):
            A = Sol(x, None, zmax=5, mu=mu); B = Sol(x, None, zmax=5, mu=Q / mu)
            rows = []
            for j in (-1, 0, 1, 2):
                uj = lattice(Q, j, 50)[0]
                z = -Q ** j
                a, b = A(z), B(z)
                rows.append("j=%d: %.0e (ctrl %.1e)" % (j, float(abs(a + b - 2 * uj) / abs(uj)), float(abs(a - uj) / abs(uj))))
            print("x = %s, mu = %s: %s   [%.0f s]" % (mp.nstr(x, 3), mp.nstr(mu, 3), "; ".join(rows), time.time() - T0))


if __name__ == "__main__":
    sel = sys.argv[1:] or ["v117", "p100", "m20"]
    print("== 16b.7 Priority 3 numerics ==")
    for s in sel:
        dict(v117=block_v117, p100=block_p100, m20=block_m20)[s]()
