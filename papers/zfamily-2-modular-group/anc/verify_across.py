"""Checks for Section 6 of Part II (across the interval (-1/2, 0); the lower half-plane), with mpmath (30 digits).

All objects are computed from their definitions. For Im x > 0 Faddeev's function is the product of Part I; for
Im x < 0 it is the same product at 1/b (Phi_b = Phi_{1/b}), and P, c, delta are given by their exponential formulas.
S^c(a, x) is the complex conjugate of S(-conj a, -conj x). gamma = (1 0; 2 1), x' = x/(1 + 2x), a' = a/(1 + 2x).
 1. The reflected matrix (Proposition 6.1 of the draft of 25 Dec): J~(-a; x) S^c(a, x) = Delta(a, x) J(a; x), Im x > 0.
 2. Theorem 6.2: S(a, x)^(-1) S(a', x') = S(a, x + 1)^(-1) S^c(a', x' - 1) = S^c(a, x)^(-1) S^c(a', x'), Im x > 0.
 3. The dual shift (Lemma 6.5): S(a + 1, x) = C S(a, x) and S^c(a + 1, x) = C^c S^c(a, x), C^c = C(p, p^4/T)^(-1).
    Remark 6.10 (a): the bilateral function F(z) + F^(1/z)/(2z) solves the homogeneous shift equation.
 4. Im x < 0: det S; S(a + x, x) = S(a, x) A(z); the three formulas of 2 agree; R(a', x') = R(a, x) with
    R = S^c S^(-1) (Proposition 6.8); the bilinear form of I(a/b) in series in q^(-1) and p^(-2) (Remark 6.10 (b)).
Usage: python3 verify_across.py        (about 5 minutes)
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
def S_(a, x): return Smat(SettingAny(x, DL), a)
def Sc_(a, x): return S_(-mp.conj(a), -mp.conj(x)).apply(mp.conj)
def Amat(a, x):
    z = mp.exp(2 * pi * I1 * a); q = mp.exp(2 * pi * I1 * x)
    return mp.matrix([[1, 0, -1 / (z * q * q)], [0, 0, 1 / (z * q * q)], [0, 1, -1 / q]])
def Cmat(p, T): return mp.matrix([[1, -1, 0], [0, p, -p / T], [0, -1, 0]])
def gam(a, x): return a / (1 + 2 * x), x / (1 + 2 * x)

# ---- the upper half-plane
x = mp.mpc("-0.2", "0.5"); a = mp.mpc("0.3", "0.1"); ap, xp = gam(a, x)
S = SettingAny(x, DL); J, Jt, delta = frames(S, a)[:3]; Jtm = frames(S, -a)[1]
SS = S_(a, x); SSc = Sc_(a, x)
report("1. The reflected matrix: J~(-a; x) S^c(a, x) = Delta J", mdiff(Jtm * SSc, mp.diag([1, delta, delta]) * J))
O1 = SS ** -1 * S_(ap, xp); O2 = SSc ** -1 * Sc_(ap, xp); O3 = S_(a, x + 1) ** -1 * Sc_(ap, xp - 1)
report("2. Theorem 6.2 at Im x > 0: the three formulas for Omega_gamma agree", max(mdiff(O1, O3), mdiff(O2, O3)))
p = S.p; T = p * mp.exp(2 * pi * I1 * a / x)
report("3. The dual shift for S and for S^c", max(mdiff(S_(a + 1, x), Cmat(p, T) * SS), mdiff(Sc_(a + 1, x), Cmat(p, p ** 4 / T) ** -1 * SSc)))
q = S.q; z = mp.exp(2 * pi * I1 * a)
Bz = lambda zz: S.F(zz) + S.Fc(1 / zz) / (2 * zz)
report("3b. The bilateral function: L y = 0 for y = F(z) + F^(1/z)/(2z), Im x > 0", abs(Bz(z) - z * q * Bz(z * q) - z * q * q * Bz(z * q * q)))

# ---- the lower half-plane
x = mp.mpc("-0.2", "-0.5"); a = mp.mpc("0.3", "0.1"); ap, xp = gam(a, x)
S = SettingAny(x, DL); SS = S_(a, x); SSc = Sc_(a, x); SSp = S_(ap, xp); SScp = Sc_(ap, xp)
dS = -(I1 / (2 * x)) * S.qpow(-mp.mpf(7) / 6) * S.ppow(mp.mpf(7) / 12) * mp.exp(-3 * pi * I1 * a + pi * I1 * a / x - pi * I1 * a * a / x)
e = max(abs(mp.det(SS) / dS - 1), mdiff(S_(a + x, x), SS * Amat(a, x)))
report("4a. Im x < 0: det S and the shift S(a + x, x) = S(a, x) A(z)", e)
O1 = SS ** -1 * SSp; O2 = SSc ** -1 * SScp; O3 = S_(a, x + 1) ** -1 * Sc_(ap, xp - 1)
report("4b. Im x < 0: the three formulas for Omega_gamma agree", max(mdiff(O1, O3), mdiff(O2, O3)))
report("4c. Im x < 0: R(a', x') = R(a, x), R = S^c S^(-1)", mdiff(SScp * SSp ** -1, SSc * SS ** -1))
ze = mp.exp(pi * I1 * a); zt = mp.exp(pi * I1 * a / x)
Hd = lambda y: S.H(y, mp.exp(2 * pi * I1 / x), mp.exp(pi * I1 / (2 * x)))        # H(y; p^(-2)), fourth root p^(-1/2)
Hi = lambda y: S.H(y, mp.exp(-2 * pi * I1 * x), mp.exp(-pi * I1 * x / 2))          # H(y; q^(-1)), fourth root q^(-1/4)
Y = ze * mp.exp(-pi * I1 * x)
rhs = S.c * mp.exp(-pi * I1 * a * a / (2 * x)) * (ev(Hd, zt) * Hi(-Y) + od(Hd, zt) * Hi(Y))
report("4d. Im x < 0: I(a/b) as a bilinear form in series in q^(-1) and p^(-2)", abs(S.I(a / S.b) / rhs - 1))
print("failures:", fails)
