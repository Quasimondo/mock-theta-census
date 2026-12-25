"""Checks for the point x = 0 (Corollary 6.3 (ii), Proposition 8.4 of Part II), with mpmath (30 digits).

At x = 1 (b = 1) Faddeev's function is elementary in the dilogarithm:
    Phi_1(y) = exp( (i/2 pi) (Li_2(e^(2 pi y)) + 2 pi y log(1 - e^(2 pi y))) )      for Re y <= 0, |Im y| <= 1/2,
continued by Phi_1(y + i) = Phi_1(y)/(1 - e^(2 pi y)) and Phi_1(y) Phi_1(-y) = e^(pi i/6) e^(pi i y^2) (Lemma 5.1 of
Part I at b = 1). The program first tests this against Faddeev's integral, and does not use it otherwise unchecked.
 1. Phi_1 from the dilogarithm against Faddeev's integral (5.1) of Part I at four points of the strip.
 2. The matrix S(a, 1) at the real point x = 1 (Proposition 4.2): det S by (3.2); and, since the two shifts coincide
    there, C(a, 1) S(a, 1) = S(a + 1, 1) = S(a, 1) A(z) with q = 1.
 3. Proposition 8.4 at order 0, with Omega_gamma(a, 0) = S(a, 1)^(-1) conj S(-conj a, 1) (Corollary 6.3 (ii)):
    (1 - 2z) Omega_12 = 1 - Omega_22 - Omega_32, and the same in the third column.
Not tested here: Omega_gamma(a, 0) against values of Omega_gamma(a, x) at small non-real x (the products converge
slowly there; a mean over four points of radius 0.1 was tried and takes more than 20 minutes).
Usage: python3 verify_zero.py        (under 1 minute)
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

class SettingAny(Setting):
    """x in the cut plane, Im x != 0."""
    def __init__(self, x, delta):
        self.x = mp.mpc(x); self.b = mp.sqrt(self.x); self.delta = mp.mpf(delta)
        self.q = mp.exp(2 * pi * I1 * self.x); self.p = mp.exp(-pi * I1 / self.x)
        self.P = self.qpow(-mp.mpf(1) / 6) * self.ppow(-mp.mpf(1) / 24) / (mp.sqrt(2) * self.b)
        self.c = mp.exp(-pi * I1 / 4) / mp.sqrt(2) * self.qpow(-mp.mpf(1) / 24) * self.ppow(mp.mpf(1) / 12)
        assert 0 < self.delta < pi / 2 - abs(mp.arg(self.b)) and self.x.imag != 0
    def Phi(self, y):
        if self.x.imag > 0: return Setting.Phi(self, y)
        return mp.qp(-mp.exp(pi * I1 / self.x) * mp.exp(2 * pi * y / self.b), mp.exp(2 * pi * I1 / self.x)) / mp.qp(-mp.exp(-pi * I1 * self.x) * mp.exp(2 * pi * self.b * y), mp.exp(-2 * pi * I1 * self.x))

DL = mp.mpf("0.3")
class Setting1(Setting):
    """x = 1, b = 1."""
    def __init__(self, delta):
        self.x = mp.mpf(1); self.b = mp.mpf(1); self.delta = mp.mpf(delta)
        self.q = mp.mpf(1); self.p = mp.mpf(-1)
        self.P = self.qpow(-mp.mpf(1) / 6) * self.ppow(-mp.mpf(1) / 24) / mp.sqrt(2)
        self.c = mp.exp(-pi * I1 / 4) / mp.sqrt(2) * self.qpow(-mp.mpf(1) / 24) * self.ppow(mp.mpf(1) / 12)
    def Phi0(self, y):                                   # Re y <= 0, |Im y| <= 1/2
        w = mp.exp(2 * pi * y)
        return mp.exp(I1 / (2 * pi) * (mp.polylog(2, w) + 2 * pi * y * mp.log(1 - w)))
    def Phi(self, y):
        N = int(mp.nint(y.imag)); y0 = y - I1 * N
        v = self.Phi0(y0) if y0.real <= 0 else mp.exp(pi * I1 / 6) * mp.exp(pi * I1 * y0 * y0) / self.Phi0(-y0)
        return v / (1 - mp.exp(2 * pi * y0)) ** N
def Phi_int(y):                                          # Faddeev's integral at b = 1, contour Im xi = 1/2
    f = lambda r: mp.exp(-2 * I1 * y * (r + I1 / 2)) / (4 * (r + I1 / 2) * mp.sinh(r + I1 / 2) ** 2)
    return mp.exp(mp.quad(f, mp.linspace(-40, 40, 41)))
S1 = Setting1(DL)
e = mp.mpf(0)
for y in (mp.mpc("-0.4", "0.3"), mp.mpc("0.5", "-0.2"), mp.mpc("0.1", "0.45"), mp.mpc("-1.2", "-0.35")):
    e = max(e, abs(S1.Phi(y) / Phi_int(y) - 1))
report("1. Phi_1 from the dilogarithm against Faddeev's integral", e, mp.mpf(10) ** -18)

a = mp.mpc("0.3", "0.1"); z = mp.exp(2 * pi * I1 * a)
SS = Smat(S1, a)
dS = -(I1 / 2) * S1.qpow(-mp.mpf(7) / 6) * S1.ppow(mp.mpf(7) / 12) * mp.exp(-3 * pi * I1 * a + pi * I1 * a - pi * I1 * a * a)
p1 = mp.mpf(-1); T1 = p1 * mp.exp(2 * pi * I1 * a)
Cm = mp.matrix([[1, -1, 0], [0, p1, -p1 / T1], [0, -1, 0]]); Am = mp.matrix([[1, 0, -1 / z], [0, 0, 1 / z], [0, 1, -1]])
SSp = Smat(S1, a + 1)
report("2. S(a, 1): det S, and C S(a, 1) = S(a + 1, 1) = S(a, 1) A(z)", max(abs(mp.det(SS) / dS - 1), mdiff(Cm * SS, SSp), mdiff(SS * Am, SSp)))
Om0 = SS ** -1 * Smat(S1, -mp.conj(a)).apply(mp.conj)
e3 = max(abs((1 - 2 * z) * Om0[0, 1] - (1 - Om0[1, 1] - Om0[2, 1])), abs((1 - 2 * z) * Om0[0, 2] - (1 - Om0[1, 2] - Om0[2, 2])))
report("3. Proposition 8.4 at order 0, both columns", e3)
print("failures:", fails)
