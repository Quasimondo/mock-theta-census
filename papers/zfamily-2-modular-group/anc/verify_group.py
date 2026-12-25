"""Checks for Sections 7 and 8 of Part II (the group Gamma_0(2); the boundary), with mpmath (30 digits).

Notation: g = (A B; C D), g (a, x) = (a/(Cx + D), (Ax + B)/(Cx + D)); T = (1 1; 0 1), Sigma_m = (-1 0; 2m -1).
 1. The Euclid word (Lemma 7.2), exact integers: for 220 elements of Gamma_0(2) with C > 0 the word multiplies to g.
 2. Theorem 7.3 (i): J(g (a, x)) = Lambda_g J(a; x) Omega_g(a, x) for g = (3 2; 4 3) = T Sigma_2 T, with Omega_g and
    Lambda_g from the word. (The point x = -0.7 + 0.25 i is chosen near -D/C, so that the image g x is not close to
    the real axis and the series converge quickly.)
 3. Theorem 7.5 for two different words of gamma = (1 0; 2 1): gamma = g1 g2 with g1 = (3 -2; 2 -1) = T^2 Sigma_1 and
    g2 = (3 2; 4 3); Omega_gamma(P) = Omega_g2(P) Omega_g1(g2 P), and Lambda_gamma(P) = Lambda_g1(g2 P) Lambda_g2(P).
 4. Lemma 7.4 for g = (3 2; 4 3): Omega_g(a + 1, x) = Omega_g(a, x) M_(-C)(z_g, q_g) and
    Omega_g(a + x, x) = A(z)^(-1) Omega_g(a, x) M_D(z_g, q_g).
 5. Lemma 8.1 at x0 = -h/k for h/k = 1/2, 2/3, 3/5, 1/1: the trace of A(z) A(z q0) ... A(z q0^(k-1)) does not depend
    on z; the trace of C_b(a - h)^(-1) ... C_b(a - 1)^(-1) is a polynomial in T with leading coefficient
    (-1)^h p^(h(h+1)).
Usage: python3 verify_group.py        (about 7 minutes)
"""
from math import gcd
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

class SettingH(SettingAny):
    """Im x != 0; the direction of the line is chosen from arg b."""
    def __init__(self, x):
        beta = abs(mp.arg(mp.sqrt(mp.mpc(x))))
        dl = min(mp.mpf("0.3"), mp.mpf("0.6") * (pi / 2 - beta))
        SettingAny.__init__(self, x, dl)
        self.R = 14 * mp.sqrt(mp.sin(mp.mpf("0.6")) / mp.sin(2 * dl))
    def line(self, f, R=None):
        d = mp.exp(-I1 * self.delta); n = int(2 * self.R) + 1
        return d * mp.quad(lambda r: f(d * r), mp.linspace(-self.R, self.R, n + 1))
def S_(P): return Smat(SettingH(P[1]), P[0])
def Sc_(P): return S_((-mp.conj(P[0]), -mp.conj(P[1]))).apply(mp.conj)
def Jf(P): return frames(SettingH(P[1]), P[0])[0]
def delta_(P):
    a, x = P
    return mp.exp(pi * I1 / 4) / (2 * mp.sqrt(x)) * mp.exp(2 * pi * I1 * x * (-mp.mpf(5) / 24)) * mp.exp(-pi * I1 / (24 * x)) * mp.exp(-pi * I1 * a - pi * I1 * a * a / (2 * x))
def act(g, P):
    A, B, C, D = g; a, x = P
    return (a / (C * x + D), (A * x + B) / (C * x + D))
def Tm(n): return (1, n, 0, 1)
def Sig(m): return (-1, 0, 2 * m, -1)
def mul(g, h): return (g[0]*h[0]+g[1]*h[2], g[0]*h[1]+g[1]*h[3], g[2]*h[0]+g[3]*h[2], g[2]*h[1]+g[3]*h[3])
def word(g):
    """the Euclid word [n_k, m_k, n_(k-1), ..., m_1, n_0] of g = (A, B, C, D), C > 0"""
    A, B, C, D = g
    assert C > 0 and C % 2 == 0 and A * D - B * C == 1
    n = A // C + 1; C1 = n * C - A; D1 = n * D - B
    m = -((-C) // (2 * C1)); C2 = 2 * m * C1 - C; D2 = 2 * m * D1 - D
    assert 0 < C1 < C and m >= 1 and 0 <= C2 < C and C2 % 2 == 0
    if C2 == 0:
        assert C1 == 1 and D2 == 1
        return [n, m, D1]
    return [n, m] + word((C1, D1, C2, D2))
def prod(w):
    g = Tm(w[0])
    for i in range(1, len(w), 2): g = mul(mul(g, Sig(w[i])), Tm(w[i + 1]))
    return g
CT = mp.matrix([[1, 0, 0], [0, (1 + I1) / 2, (1 - I1) / 2], [0, (1 - I1) / 2, (1 + I1) / 2]])
def CTpow(n): return CT ** n if n >= 0 else (CT ** -1) ** (-n)
def Om_La(w, P):
    """Omega and Lambda of the word w at P, and the end point"""
    k = (len(w) - 1) // 2
    Om = mp.eye(3); La = CTpow(w[-1]); Q = act(Tm(w[-1]), P)
    for j in range(1, k + 1):
        m = w[len(w) - 2 * j]; n = w[len(w) - 2 * j - 1]
        Qp = act(Sig(m), Q)
        Om = Om * S_(Q) ** -1 * Sc_(Qp)
        d = delta_(Q) / delta_(Qp)
        La = CTpow(n) * mp.diag([1, d, (-1) ** m * d]) * La
        Q = act(Tm(n), Qp)
    return Om, La, Q
def Amat(z, q): return mp.matrix([[1, 0, -1 / (z * q * q)], [0, 0, 1 / (z * q * q)], [0, 1, -1 / q]])
def Mmat(n, z, q):
    if n < 0: return Mmat(-n, z * q ** n, q) ** -1
    M = mp.eye(3)
    for j in range(n): M = M * Amat(z * q ** j, q)
    return M

# ---- 1
els = []
for C in range(2, 14, 2):
    for D in range(-9, 10):
        if gcd(C, D) != 1: continue
        for A in range(-9, 10):
            if (A * D - 1) % C == 0: els.append((A, (A * D - 1) // C, C, D))
bad = sum(1 for g in els if prod(word(g)) != g)
report("1. The Euclid word multiplies to g (%d elements)" % len(els), mp.mpf(bad))

# ---- 2
P = (mp.mpc("0.3", "0.1"), mp.mpc("-0.7", "0.25")); J0 = Jf(P)
res = {}
e = mp.mpf(0)
for g in ((3, 2, 4, 3),):
    Om, La, Q = Om_La(word(g), P); Pg = act(g, P)
    assert abs(Q[0] - Pg[0]) + abs(Q[1] - Pg[1]) < mp.mpf(10) ** -25
    e = max(e, mdiff(Jf(Pg), La * J0 * Om)); res[g] = (Om, La)
    print("    g =", g, " word", word(g), flush=True)
report("2. Theorem 7.3 (i) for (3 2; 4 3)", e)

# ---- 3
g1 = (3, -2, 2, -1); g2 = (3, 2, 4, 3); gam = mul(g1, g2); assert gam == (1, 0, 2, 1)
print("    words:", word(g1), word(g2), word(gam), flush=True)
Omg, Lag, _ = Om_La(word(gam), P); Om2, La2 = res[g2]; Om1, La1, _ = Om_La(word(g1), act(g2, P))
report("3. Theorem 7.5: Omega and Lambda for two words of gamma", max(mdiff(Omg, Om2 * Om1), mdiff(Lag, La1 * La2)))

# ---- 4   (the base points are chosen so that all arguments of the state integrals stay small; for large |u| the
#           integrands on the line have a large maximum and the quadrature loses digits). In 4a this loss is
#           about ten digits at 30 digits of working precision (error 1e-20); with mp.mp.dps = 42 the same
#           comparison gives 5e-33 (run of 25 Dec 2026, about 3 minutes). Hence the tolerance 1e-15 there.
x = P[1]; A_, B_, C_, D_ = g2; q = mp.exp(2 * pi * I1 * x); w2 = word(g2)
def at(a):
    ag, xg = act(g2, (a, x))
    return Om_La(w2, (a, x))[0], mp.exp(2 * pi * I1 * a), mp.exp(2 * pi * I1 * ag), mp.exp(2 * pi * I1 * xg)
a = mp.mpc("-0.7", "0.1"); Om, z, zg, qg = at(a)
report("4a. Lemma 7.4 for (3 2; 4 3), the shift a + 1 (tolerance 1e-15, see the comment)", mdiff(at(a + 1)[0], Om * Mmat(-C_, zg, qg)), mp.mpf(10) ** -15)
a = mp.mpc("0.2", "-0.2"); Om, z, zg, qg = at(a)
report("4b. Lemma 7.4 for (3 2; 4 3), the shift a + x", mdiff(at(a + x)[0], Amat(z, q) ** -1 * Om * Mmat(D_, zg, qg)))

# ---- 5
e5 = mp.mpf(0); e6 = mp.mpf(0)
for h, k in ((1, 2), (2, 3), (3, 5), (1, 1)):
    x0 = -mp.mpf(h) / k; q0 = mp.exp(2 * pi * I1 * x0); p0 = mp.exp(-pi * I1 / x0)
    def trA(z):
        M = mp.eye(2)
        for j in range(k): M = M * mp.matrix([[0, 1 / (z * q0 ** (j + 2))], [1, -1 / q0]])
        return M[0, 0] + M[1, 1]
    e5 = max(e5, abs(trA(mp.mpc("0.7", "0.4")) - trA(mp.mpc("-1.3", "0.2"))))
    def trC(T):
        M = mp.eye(2)
        for j in range(h, 0, -1): M = M * mp.matrix([[0, -1], [-T * p0 ** (2 * j - 1), -T * p0 ** (2 * j)]])
        return M[0, 0] + M[1, 1]
    Ts = [mp.mpc(1 + i, mp.mpf(i) / 3) for i in range(h + 1)]
    lead = sum(trC(Ts[i]) / mp.fprod(Ts[i] - Ts[j] for j in range(h + 1) if j != i) for i in range(h + 1))
    e6 = max(e6, abs(lead - (-1) ** h * p0 ** (h * (h + 1))))
report("5a. Lemma 8.1: the trace of the product of the A does not depend on z", e5)
report("5b. Lemma 8.1: the leading coefficient of the other trace is (-1)^h p^(h(h+1))", e6)
print("failures:", fails)
