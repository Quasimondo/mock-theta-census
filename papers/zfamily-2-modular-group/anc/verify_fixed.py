"""Checks for Sections 10 and 11 of Part II (one frame; words in SL_2(Z); the fixed point), with mpmath (30 digits).

Points are P = (a, c0, x); S P = ((a - 1/2)/x + 1/2, (c0 + 1/2)/x + 1/2, -1/x), T P = (a, c0, x + 1). W(P) = R S_y(P)
is computed from kernel integrals over lines chosen as in verify_second.py.
 1. Theorem 10.1 at a point with general second variable: (i) J(S P) = Lambda_S(P) J(P) W(P)^(-1); (ii) J(T P) = Theta J(P).
 2. Theorem 10.4 (i) for g = (1 0; 2 1) with the word T S T^2 S T and c0 = 0.1 + 0.05 i.
 3. Proposition 11.1: the frame of U at kappa = 0 under x -> -1/x and under x -> x + 2.
 4. Theorem 11.2: (i) Phi~(tau) - (-i tau)^(-1/2) S Phi~(-1/tau) equals the pair N of kernel integrals;
    (ii) N equals the combination of Mordell integrals; and D_1 S D S D_1 = e^(-pi i/4) S.
Usage: python3 verify_fixed.py        (about 2 minutes)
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

# ---- 1
Pt = Point(mp.mpc("0.3", "0.1"), mp.mpc("0.4", "0.3"), mp.mpc("0.2", "0.6"))
J0 = frameY(Pt); W = Wmat(Pt)
report("1. Theorem 10.1 (i), (ii) at a general point", max(mdiff(frameY(Sact(Pt)), LamS(Pt) * J0 * W ** -1), mdiff(frameY(Tact(Pt)), CT * J0)))

# ---- 2
Pt = Point(mp.mpc("0.3", "0.1"), mp.mpc("0.1", "0.05"), mp.mpc("-0.2", "0.5")); J0 = frameY(Pt)
P1 = Tact(Pt); W1 = Wmat(P1); P2 = Tact(Sact(P1), 2); W2 = Wmat(P2); Pg = Tact(Sact(P2))
assert abs(Pg.x - Pt.x / (2 * Pt.x + 1)) < mp.mpf(10) ** -25
Om = W1 ** -1 * W2 ** -1; La = CT * LamS(P2) * CT ** 2 * LamS(P1) * CT
report("2. Theorem 10.4 (i) for (1 0; 2 1), word T S T^2 S T", mdiff(frameY(Pg), La * J0 * Om))

# ---- 3
x = mp.mpc("0.2", "0.6"); a0 = mp.mpc("0.15", "0.1")
Pt = Point(a0 + mp.mpf(1) / 2, -x / 2, x); U0 = frameY(Pt); W = Wmat(Pt)
xs = -1 / x; Ps = Point(a0 / x + mp.mpf(1) / 2, -xs / 2, xs); P2 = Point(a0 + mp.mpf(1) / 2, -(x + 2) / 2, x + 2)
report("3. Proposition 11.1: the frame of U under x -> -1/x and x -> x + 2", max(mdiff(frameY(Ps), LamS(Pt) * U0 * W ** -1), mdiff(frameY(P2), U0)))

# ---- 4
tau = mp.mpc("0.2", "0.6"); s1 = mp.sin(pi / 5); s2 = mp.sin(2 * pi / 5); SS = 2 / mp.sqrt(5) * mp.matrix([[s2, s1], [s1, -s2]])
def phi0(r): return mp.nsum(lambda n: r ** (n * n) * mp.qp(-r, r * r, int(n)), [0, mp.inf])
def phi1(r): return mp.nsum(lambda n: r ** ((n + 1) ** 2) * mp.qp(-r, r * r, int(n)), [0, mp.inf])
def Phit(tau):
    r = mp.exp(pi * I1 * tau)
    return mp.matrix([mp.exp(pi * I1 * tau * (-mp.mpf(1) / 120)) * phi0(r), mp.exp(pi * I1 * tau * (-mp.mpf(49) / 120)) * phi1(r)])
Nlaw = Phit(tau) - (-I1 * tau) ** (-mp.mpf(1) / 2) * SS * Phit(-1 / tau)
Pt = Point(1 - tau / 2, -tau / 2, tau); S = Pt.S; b = Pt.b
assert abs(Pt.kappa) < mp.mpf(10) ** -28 and abs(Pt.wt + 1) < mp.mpf(10) ** -28
pre = I1 / b * S.ppow(-mp.mpf(1) / 24)
Nint = mp.matrix([pre * S.qpow(mp.mpf(1) / 60) * Jk(Pt, 0, 1 / b), pre * S.qpow(mp.mpf(19) / 60) * Jk(Pt, 0, b + 1 / b)])
report("4a. Theorem 11.2 (i): the law of phi_0, phi_1 with the two kernel integrals", max(abs(Nlaw[0] - Nint[0]), abs(Nlaw[1] - Nint[1])))
def Lm(rr, al):
    f = lambda v: mp.exp(-3 * al * v * v / 2) * (mp.cosh((3 * rr - 2) * al * v) + mp.cosh((3 * rr - 1) * al * v)) / mp.cosh(3 * al * v / 2)
    return mp.quad(f, mp.linspace(0, 6, 61))
def Lvec(al): return mp.matrix([Lm(mp.mpf(2) / 5, al), Lm(mp.mpf(1) / 5, al)])
t = 2 * pi * I1 / (tau - 1)
D = mp.diag([mp.exp(-11 * pi * I1 / 30), mp.exp(pi * I1 / 30)]); D1 = mp.diag([mp.exp(pi * I1 / 120), mp.exp(49 * pi * I1 / 120)])
Nmor = mp.sqrt(15) * t / pi * SS * D1 * SS * (mp.exp(pi * I1 / 4) * D * Lvec(10 * t) - I1 * (-I1 * tau) ** (mp.mpf(1) / 2) * Lvec(10 * tau * t))
report("4b. Theorem 11.2 (ii): the same N from Mordell integrals", max(abs(Nlaw[0] - Nmor[0]), abs(Nlaw[1] - Nmor[1])))
E = D1 * SS * D * SS * D1 - mp.exp(-pi * I1 / 4) * SS
report("4c. D_1 S D S D_1 = e^(-pi i/4) S", max(abs(E[i, j]) for i in range(2) for j in range(2)))
print("failures:", fails)
