"""Checks for Sections 2 to 5 of Part II (the matrix of state integrals; the translation and gamma), with mpmath (30 digits).

All objects are computed from their definitions as in Part I: Phi_b from the products, I(u) and J(u) by quadrature
along L, the series by summation. Two points x of the upper half-plane and two complex a.
 1. The frames: det J = -2 mu, det J~ = 1/(zeta~ p^(1/2)); the two forms of delta.
 2. Theorem 3.1 and Corollary 3.2: J~ S = Delta J (nine entries), det S, and the converse (the first row of J~ from F and S).
 3. The shift (Remark 3.3): S(a + x, x) = S(a, x) A(z), with the three relations for J, J~ and delta behind it.
 4. Theorem 5.1: J(a; x + 1) = Theta J(a; x); for gamma = (1 0; 2 1): J(a'; x') = Lambda J(a; x) Omega with
    Omega = S(a, x)^(-1) S(a', x'), and the closed form of lambda.
Usage: python3 verify_matrix.py        (about 2 minutes)
"""
import mpmath as mp
mp.mp.dps = 30
pi, I1 = mp.pi, mp.mpc(0, 1)
fails = 0
def report(name, err, tol=mp.mpf(10) ** -20):
    global fails
    ok = err < tol; fails += (not ok)
    print(("PASS  " if ok else "FAIL  ") + name + "  (largest error %s)" % mp.nstr(err, 3), flush=True)
class Setting:
    def __init__(self, x, delta):
        self.x = mp.mpc(x); self.b = mp.sqrt(self.x); self.delta = mp.mpf(delta)
        self.q = mp.exp(2 * pi * I1 * self.x); self.p = mp.exp(-pi * I1 / self.x); self.t = -2 * pi * I1 * self.x
        self.cb = I1 * (self.b + 1 / self.b) / 2
        self.P = mp.qp(-self.q, self.q) / (self.b * self.qpow(mp.mpf(1) / 8) * mp.qp(self.p, self.p ** 2))
        self.c = mp.exp(-pi * I1 / 4) / mp.sqrt(2) * self.qpow(-mp.mpf(1) / 24) * self.ppow(mp.mpf(1) / 12)
        assert 0 < self.delta < pi / 2 - mp.arg(self.b)
    def qpow(self, al): return mp.exp(2 * pi * I1 * self.x * al)
    def ppow(self, al): return mp.exp(-pi * I1 * al / self.x)
    def Phi(self, y):
        return mp.qp(-self.qpow(0.5) * mp.exp(2 * pi * self.b * y), self.q) / mp.qp(-self.p * mp.exp(2 * pi * y / self.b), self.p ** 2)
    def line(self, f, R=14):
        d = mp.exp(-I1 * self.delta)
        return d * mp.quad(lambda r: f(d * r), mp.linspace(-R, R, 29))
    def I(self, u): return self.line(lambda y: mp.exp(-pi * I1 * y * y + 2 * pi * u * y) / self.Phi(y))
    def J(self, u): return self.line(lambda y: mp.exp(-pi * I1 * y * y + 2 * pi * u * y) / (self.Phi(y) * (1 + mp.exp(2 * pi * y / self.b))))
    def D(self, u):
        tot = mp.mpc(0)
        for k in range(0, 60):
            tk = mp.exp(pi * I1 * u * self.b * k) * self.qpow(mp.mpf(k * k) / 4) / mp.qp(self.q, self.q, k)
            if abs(tk) < mp.mpf(10) ** -45 and k > 5: break
            for n in range(0, 60):
                tn = mp.exp(pi * I1 * u * n / self.b) * self.ppow(mp.mpf(n * n) / 2 + n) / mp.qp(self.p ** 2, self.p ** 2, n)
                tot += (-1) ** (k * n + n) * tk * tn
                if abs(tn) < mp.mpf(10) ** -45 and n > 5: break
        return tot
    def Iser(self, u): return self.c * mp.exp(-pi * I1 * u * u / 2) * self.D(u)
    def F(self, z): return mp.nsum(lambda n: z ** n * self.q ** (n * (n + 1) / 2) * mp.qp(-self.q, self.q, int(n)), [0, mp.inf])
    def Fc(self, v): return mp.nsum(lambda n: v ** n * self.q ** (n * n + n) / mp.qp(-self.q, self.q, int(n)), [0, mp.inf])
    def W(self, T): return mp.nsum(lambda k: (-T) ** k * self.p ** (k * k + k) * mp.qp(self.p, self.p ** 2, int(k)), [0, mp.inf])
    def G0(self, T): return mp.nsum(lambda k: T ** (-k) * self.p ** (2 * k * k + k) / mp.qp(self.p, self.p ** 2, int(k)), [0, mp.inf])
    def G1(self, T): return mp.nsum(lambda k: T ** (-k) * self.p ** (2 * k * k + 3 * k) / mp.qp(self.p, self.p ** 2, int(k) + 1), [0, mp.inf])
    def H(self, y, nome, quarter):                           # sum y^m nome^(m^2/4)/(nome; nome)_m, quarter = nome^(1/4)
        return mp.nsum(lambda m: y ** m * quarter ** (m * m) / mp.qp(nome, nome, int(m)), [0, mp.inf])
def Hq(S, y): return S.H(y, S.q, S.qpow(mp.mpf(1) / 4))                           # H(y; q), q^(1/4) = e^(pi i x/2)
def Hp(S, y): return S.H(y, S.p ** 2, S.ppow(mp.mpf(1) / 2))                      # H(y; p^2), (p^2)^(1/4) = p^(1/2)
def ev(f, y): return (f(y) + f(-y)) / 2
def od(f, y): return (f(y) - f(-y)) / 2
def frames(S, a):
    x, q, p = S.x, S.q, S.p
    ze = mp.exp(pi * I1 * a); z = ze ** 2; zt = mp.exp(pi * I1 * a / x); T = p * zt ** 2
    mu = S.qpow(-mp.mpf(3) / 4) / ze; qh = S.qpow(mp.mpf(1) / 2); ph = S.ppow(mp.mpf(1) / 2)
    J = mp.matrix([[1, S.F(z), S.F(z * q)], [0, Hq(S, ze), mu * Hq(S, ze * qh)], [0, Hq(S, -ze), -mu * Hq(S, -ze * qh)]])
    hp = lambda y: Hp(S, y)
    Jt = mp.matrix([[1, p * T * S.W(p * p * T), -S.W(T)],
                    [0, ev(hp, zt * p * p), od(hp, zt * p) / (zt * ph)],
                    [0, od(hp, zt * p * p), ev(hp, zt * p) / (zt * ph)]])
    delta = I1 * S.P * S.c * mp.exp(-pi * I1 * a - pi * I1 * a * a / (2 * x))
    return J, Jt, delta, mu, zt, ph
def Smat(S, a):
    x, b = S.x, S.b
    def col(aa):
        pre = I1 * S.P * mp.exp(-pi * I1 * aa)
        return pre * S.J(aa / b), pre * S.I(aa / b), pre * S.I((aa - 1) / b)
    c1 = col(a); c2 = col(a + x)
    return mp.matrix([[1, c1[0], c2[0]], [0, c1[1], c2[1]], [0, c1[2], c2[2]]])
def mdiff(A, B): return max(abs(A[i, j] - B[i, j]) for i in range(3) for j in range(3))
PTS = ((mp.mpc("0.2", "0.6"), "0.35", mp.mpc("0.3", "0.1")), (mp.mpc("-0.15", "0.45"), "0.2", mp.mpc("0.7", "-0.05")))
e1 = e2 = e3 = e4 = mp.mpf(0)
for x, dl, a in PTS:
    S = Setting(x, dl); q, p = S.q, S.p; z = mp.exp(2 * pi * I1 * a)
    J, Jt, delta, mu, zt, ph = frames(S, a); SS = Smat(S, a); Delta = mp.diag([1, delta, delta])
    e1 = max(e1, abs(mp.det(J) + 2 * mu), abs(mp.det(Jt) - 1 / (zt * ph)))
    e1 = max(e1, abs(delta - mp.exp(pi * I1 / 4) / (2 * S.b) * S.qpow(-mp.mpf(5) / 24) * S.ppow(mp.mpf(1) / 24) * mp.exp(-pi * I1 * a - pi * I1 * a * a / (2 * x))))
    e2 = max(e2, mdiff(Jt * SS, Delta * J))
    dS = -(I1 / (2 * x)) * S.qpow(-mp.mpf(7) / 6) * S.ppow(mp.mpf(7) / 12) * mp.exp(-3 * pi * I1 * a + pi * I1 * a / x - pi * I1 * a * a / x)
    e2 = max(e2, abs(mp.det(SS) / dS - 1))
    row = mp.matrix([[1, S.F(z), S.F(z * q)]]) * SS ** -1
    e2 = max(e2, abs(row[0, 1] - Jt[0, 1]), abs(row[0, 2] - Jt[0, 2]), abs(row[0, 0] - 1))
    A = mp.matrix([[1, 0, -1 / (z * q * q)], [0, 0, 1 / (z * q * q)], [0, 1, -1 / q]])
    e3 = max(e3, mdiff(Smat(S, a + x), SS * A))
    Jx, Jtx, deltax = frames(S, a + x)[:3]
    e3 = max(e3, mdiff(Jx, mp.diag([1, 1 / mu, -1 / mu]) * J * A), mdiff(Jtx, mp.diag([1, 1, -1]) * Jt), abs(deltax / (mu * delta) - 1))
    # T
    S1 = Setting(x + 1, dl); J1 = frames(S1, a)[0]
    CT = mp.matrix([[1, 0, 0], [0, (1 + I1) / 2, (1 - I1) / 2], [0, (1 - I1) / 2, (1 + I1) / 2]])
    e4 = max(e4, mdiff(J1, CT * J))
    # gamma
    xp = x / (1 + 2 * x); ap = a / (1 + 2 * x); Sp = Setting(xp, mp.mpf("0.2")); Jp, Jtp, deltap = frames(Sp, ap)[:3]
    Om = SS ** -1 * Smat(Sp, ap); lam = delta / deltap
    lam2 = (1 + 2 * x) ** (-mp.mpf(1) / 2) * mp.exp(pi * I1 / 12) * mp.exp(-5 * pi * I1 * x * xp / 6) * mp.exp(-pi * I1 * (a - ap)) * mp.exp(-pi * I1 * a * ap)
    e4 = max(e4, mdiff(Jp, mp.diag([1, lam, -lam]) * J * Om), abs(lam / lam2 - 1), mdiff(Jtp, mp.diag([1, 1, -1]) * Jt))
report("1. The frames: det J, det J~, the two forms of delta", e1)
report("2. Theorem 3.1: J~ S = Delta J, det S, the converse", e2)
report("3. The shift S(a + x, x) = S(a, x) A(z) and the relations for J, J~, delta", e3)
report("4. Theorem 5.1: the translation, and gamma with Omega = S^(-1) S', lambda", e4)
print("failures:", fails)
