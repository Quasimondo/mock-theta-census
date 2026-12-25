"""Checks for Section 10.3 of Part II (lattice shifts, the inverse of W, the cocycle), with mpmath (30 digits).

Points are P = (a, c0, x); sigma_1, sigma_x shift a by 1, x; tau_1, tau_x shift c0 by 1, x; rho_0 P =
(1 - conj a, -conj c0, -conj x). M_{n,s}(P) is built from A_y, B_y by its composition rule.
 1. Lemma 10.5: the frame under the four shifts, and A_y(P) B_y(sigma_x P) = B_y(P) A_y(tau_x P).
 2. Lemma 10.6: the four shift laws of W.
 3. Theorem 10.8 (i): W(P)^(-1) = conj W(rho_0 S P).
 4. Proof of Theorem 10.8, the relation S^4 = 1: the product of the four Lambda_S is 1, and so is the product of
    the four matrices W^(-1) along P, S P, S^2 P, S^3 P.
 5. Proof of Theorem 10.8, the braid relation: W(T P)^(-1) W(T S T P)^(-1) = W(P)^(-1) M_{0,-1}(S P).
 6. Corollary 10.9 for gamma = (1 0; 2 1): Omega of the word T S T^2 S T at c0 = 0 equals Omega_gamma(a, x) of
    Theorem 6.2 times M_{1, s_g}(P_gamma), with the integers r_g, s_g read off from the end point of the word.
Usage: python3 verify_shifts.py        (about 5 minutes)
"""
import random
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

def Fy(z, y, q): return mp.nsum(lambda n: z ** n * q ** (n * (n + 1) / 2) * mp.qp(y, q, int(n)), [0, mp.inf])
def poch(y, q, n):
    if n >= 0: return mp.qp(y, q, n)
    return 1 / mp.fprod(1 - y * q ** j for j in range(n, 0))
class Point:
    def __init__(self, a, c0, x):
        self.a = mp.mpc(a); self.c0 = mp.mpc(c0); self.x = mp.mpc(x); x = self.x
        self.S = SettingAny(x, mp.mpf("0.3")) if abs(mp.arg(mp.sqrt(x))) < pi / 2 - mp.mpf("0.35") else SettingAny(x, mp.mpf("0.6") * (pi / 2 - abs(mp.arg(mp.sqrt(x)))))
        S = self.S; self.b = S.b; self.kappa = self.c0 + x / 2; self.a1 = self.a - self.c0
        self.q = S.q; self.p = S.p; self.z = mp.exp(2 * pi * I1 * self.a); self.y = -self.q * mp.exp(2 * pi * I1 * self.c0)
        self.wt = mp.exp(2 * pi * I1 * self.c0 / x); self.T = mp.exp(pi * I1 * (2 * self.a - 1) / x)
        self.nu = I1 * S.Phi(I1 * self.kappa / self.b) / (self.b * S.qpow(mp.mpf(1) / 8)) * mp.exp(-pi * I1 * self.a) * mp.exp(pi * I1 * self.c0 ** 2 / x - 2 * pi * I1 * self.a * self.c0 / x)
    def t(self, n): return self.z ** n * self.q ** (mp.mpf(n * (n + 1)) / 2) * poch(self.y, self.q, n)
def window(kappa, x, k, delta):
    b = mp.sqrt(x); h = lambda s: (s * mp.exp(I1 * delta)).imag
    cb = I1 * (b + 1 / b) / 2
    lo = max(h(I1 * (kappa + (k - 1) * x) / b), h(-cb)); hi = h(I1 * (kappa + k * x) / b)
    return lo, hi
def best_line(kappa, x, k, n=60):
    """(width, delta, h0) of a line admissible for the strip k, or None. Among the directions whose window of
    heights is at least half as wide as the widest one, the direction with the largest sin(2 delta) is taken:
    the integrand decays like exp(-pi sin(2 delta) r^2) along the line, and a very small delta makes the
    quadrature lose all digits."""
    beta = abs(mp.arg(mp.sqrt(x))); cand = []
    for i in range(1, n):
        delta = (pi / 2 - beta) * i / n
        lo, hi = window(kappa, x, k, delta)
        if hi > lo: cand.append((hi - lo, delta, (lo + hi) / 2))
    if not cand: return None
    wmax = max(c[0] for c in cand)
    return max((c for c in cand if c[0] >= wmax / 2), key=lambda c: mp.sin(2 * c[1]))
def Jk(Pt, k, v):
    S = Pt.S; width, delta, h0 = best_line(Pt.kappa, Pt.x, k)
    assert width > mp.mpf("0.05"), "window of heights too narrow"
    d = mp.exp(-I1 * delta); s0 = I1 * d * h0
    R = 14 * mp.sqrt(mp.sin(mp.mpf("0.6")) / mp.sin(2 * delta)) + abs(s0); n = int(2 * R) + 1
    f = lambda s: mp.exp(-pi * I1 * s * s + 2 * pi * v * s) / (S.Phi(s) * (1 + mp.exp(2 * pi * s / S.b) / Pt.wt))
    return d * mp.quad(lambda r: f(s0 + d * r), mp.linspace(-R, R, n + 1))
def rhs(Pt, k):
    S = Pt.S; b = Pt.b; p = Pt.p
    F1 = Fy(-Pt.T, Pt.wt * p, p * p); F2 = Fy(-p * p * Pt.T, Pt.wt * p, p * p)
    return Pt.nu * (Jk(Pt, k, Pt.a1 / b) - Pt.wt * S.I((Pt.a1 - 1) / b) * F1 + Pt.wt * p * Pt.T * S.I(Pt.a1 / b) * F2)
def lhs(Pt, k):
    full = Fy(Pt.z, Pt.y, Pt.q)
    if k >= 0: return full - sum(Pt.t(n) for n in range(0, k))
    return full + sum(Pt.t(n) for n in range(k, 0))


def frameY(Pt):
    S = Pt.S; q = Pt.q; ze1 = mp.exp(pi * I1 * Pt.a1); mu = mp.exp(-2 * pi * I1 * Pt.c0) * S.qpow(-mp.mpf(3) / 4) / ze1; qh = S.qpow(mp.mpf(1) / 2)
    return mp.matrix([[1, Fy(Pt.z, Pt.y, q), Fy(Pt.z * q, Pt.y, q)], [0, Hq(S, ze1), mu * Hq(S, ze1 * qh)], [0, Hq(S, -ze1), -mu * Hq(S, -ze1 * qh)]])
def Jcal(Pt):
    k = 0
    while best_line(Pt.kappa, Pt.x, k) is None or best_line(Pt.kappa, Pt.x, k)[0] < mp.mpf("0.1"): k += 1
    return Pt.nu * Jk(Pt, k, Pt.a1 / Pt.b) + sum(Pt.t(n) for n in range(k))
def Wmat(Pt):
    S = Pt.S; b = Pt.b; Px = Point(Pt.a + Pt.x, Pt.c0, Pt.x)
    def col(Q): return Jcal(Q), Q.nu * S.I(Q.a1 / b), Q.nu * S.I((Q.a1 - 1) / b)
    c1 = col(Pt); c2 = col(Px)
    Sy = mp.matrix([[1, c1[0], c2[0]], [0, c1[1], c2[1]], [0, c1[2], c2[2]]])
    R = mp.matrix([[1, 0, 0], [0, 0, -Pt.wt], [0, Pt.wt * Pt.p * Pt.T, 0]])
    return R * Sy
def LamS(Pt):
    S = Pt.S; x = Pt.x
    k = -1 / (2 * Pt.wt * S.ppow(mp.mpf(1) / 2) * mp.exp(pi * I1 * Pt.a1 / x))
    rho = Pt.nu * S.c * mp.exp(-pi * I1 * Pt.a1 ** 2 / (2 * x)) / (2 * k)
    return mp.matrix([[1, 0, 0], [0, rho, rho], [0, -rho, rho]])
def Sact(Pt): return Point((Pt.a - mp.mpf(1) / 2) / Pt.x + mp.mpf(1) / 2, (Pt.c0 + mp.mpf(1) / 2) / Pt.x + mp.mpf(1) / 2, -1 / Pt.x)
def Tact(Pt, n=1): return Point(Pt.a, Pt.c0, Pt.x + n)
CT = mp.matrix([[1, 0, 0], [0, (1 + I1) / 2, (1 - I1) / 2], [0, (1 - I1) / 2, (1 + I1) / 2]])


def Ay(Pt): z, y, q = Pt.z, Pt.y, Pt.q; return mp.matrix([[1, 0, 1 / (z * q * y)], [0, 0, -1 / (z * q * y)], [0, 1, 1 / y]])
def By(Pt): z, y, q = Pt.z, Pt.y, Pt.q; return mp.matrix([[1, 0, -1 / (z * q * (1 - y))], [0, 1 / (1 - y), 1 / (z * q * (1 - y))], [0, -y / (1 - y), 0]])
def sx(Pt, n=1): return Point(Pt.a + n * Pt.x, Pt.c0, Pt.x)
def tx(Pt, s=1): return Point(Pt.a, Pt.c0 + s * Pt.x, Pt.x)
def s1(Pt, m=1): return Point(Pt.a + m, Pt.c0, Pt.x)
def t1(Pt, r=1): return Point(Pt.a, Pt.c0 + r, Pt.x)
def rho0(Pt): return Point(1 - mp.conj(Pt.a), -mp.conj(Pt.c0), -mp.conj(Pt.x))
def Mn0(n, Pt):
    if n < 0: return Mn0(-n, sx(Pt, n)) ** -1
    M = mp.eye(3)
    for j in range(n): M = M * Ay(sx(Pt, j))
    return M
def M0s(s, Pt):
    if s < 0: return M0s(-s, tx(Pt, s)) ** -1
    M = mp.eye(3)
    for j in range(s): M = M * By(tx(Pt, j))
    return M
def Mns(n, s, Pt): return Mn0(n, Pt) * M0s(s, sx(Pt, n))
PI = mp.matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
def mu_(Pt): return mp.exp(-pi * I1 * (Pt.a + Pt.c0 + 3 * Pt.x / 2))

Pt = Point(mp.mpc("0.3", "0.1"), mp.mpc("0.4", "0.3"), mp.mpc("0.2", "0.6"))
J0 = frameY(Pt); mu = mu_(Pt); y = Pt.y
e = max(mdiff(frameY(s1(Pt)), PI * J0), mdiff(frameY(t1(Pt)), PI * J0),
        mdiff(frameY(sx(Pt)), mp.diag([1, 1 / mu, -1 / mu]) * J0 * Ay(Pt)),
        mdiff(frameY(tx(Pt)), mp.diag([1, -(1 - y) / (y * mu), (1 - y) / (y * mu)]) * J0 * By(Pt)),
        mdiff(Ay(Pt) * By(sx(Pt)), By(Pt) * Ay(tx(Pt))))
report("1. Lemma 10.5: the frame under the four shifts; A_y and B_y commute in the sense of the lemma", e)

W = Wmat(Pt); SP = Sact(Pt)
e = max(mdiff(Wmat(sx(Pt)), W * Ay(Pt)), mdiff(Wmat(tx(Pt)), W * By(Pt)),
        mdiff(Wmat(s1(Pt)), Ay(sx(SP, -1)) * W), mdiff(Wmat(t1(Pt)), By(tx(SP, -1)) * W))
report("2. Lemma 10.6: the four shift laws of W", e)

report("3. Theorem 10.8 (i): the inverse of W is the conjugate of W at rho_0 S P", mdiff(W ** -1, Wmat(rho0(SP)).apply(mp.conj)))

P2 = Sact(SP); P3 = Sact(P2); P4 = Sact(P3)
assert abs(P4.a - Pt.a) + abs(P4.c0 - Pt.c0) + abs(P4.x - Pt.x) < mp.mpf(10) ** -25
La = LamS(P3) * LamS(P2) * LamS(SP) * LamS(Pt)
Om = W ** -1 * Wmat(SP) ** -1 * Wmat(P2) ** -1 * Wmat(P3) ** -1
report("4. The relation S^4 = 1: the products of the four Lambda_S and of the four W^(-1)", max(mdiff(La, mp.eye(3)), mdiff(Om, mp.eye(3))))

TP = Tact(Pt); TSTP = Tact(Sact(TP)); end = Tact(Sact(TSTP)); ref = t1(tx(SP, -1))
assert abs(end.a - ref.a) + abs(end.c0 - ref.c0) + abs(end.x - ref.x) < mp.mpf(10) ** -25
report("5. The braid relation with the factor M_{0,-1}(S P)", mdiff(Wmat(TP) ** -1 * Wmat(TSTP) ** -1, W ** -1 * M0s(-1, SP)))

a = mp.mpc("0.3", "0.1"); x = mp.mpc("-0.2", "0.5"); Pt = Point(a, 0, x)
P1 = Tact(Pt); Pb = Tact(Sact(P1), 2); end = Tact(Sact(Pb)); xg = x / (2 * x + 1); ag = a / (2 * x + 1)
sg = end.c0.imag / xg.imag; rg = (end.c0 - sg * xg).real
assert abs(sg - mp.nint(sg)) + abs(rg - mp.nint(rg)) + abs(end.c0 - rg - sg * xg) < mp.mpf(10) ** -24 and abs(end.a - (ag + xg)) < mp.mpf(10) ** -24
sg = int(mp.nint(sg)); rg = int(mp.nint(rg)); print("    r_g = %d, s_g = %d" % (rg, sg), flush=True)
Omw = Wmat(P1) ** -1 * Wmat(Pb) ** -1
def S_(a, x): return Smat(SettingAny(x, mp.mpf("0.3")), a)
def Sc_(a, x): return S_(-mp.conj(a), -mp.conj(x)).apply(mp.conj)
Omg = S_(a, x + 1) ** -1 * Sc_(ag, xg - 1)
report("6. Corollary 10.9 for gamma: the two constructions differ by M_{1, s_g}(P_gamma)", mdiff(Omw, Omg * Mns(1, sg, Point(ag, 0, xg))))
print("failures:", fails)
