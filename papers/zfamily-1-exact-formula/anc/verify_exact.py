"""Checks for Sections 2 to 4 of the paper (the exact formula), in floating point with mpmath (30 digits).

All objects are computed from their definitions in Section 2: Phi_b from the two products (2.1), I(u) and J(u) by
quadrature along L = e^{-i delta} R (2.2), F, F-check, W, G_0, G_1 from their series, D(u) from (2.7).
 1. Lemma 3.1: the inversion relation with Phi_b(0)^2 = q^(1/24) p^(-1/12); the two residue formulas (against a
    contour integral around the pole); the two forms of P in (2.3).
 2. Theorem 2.2: I(u) by quadrature against c e^(-pi i u^2/2) D(u); the form with H.
 3. Proposition 3.3 (the two three-term relations) and Proposition 3.4 (the dual sums), with I(u) by quadrature.
 4. Proposition 3.2: both formulas for J(u).
 5. Theorem 2.1: (2.5) and (2.6) for real and complex a; independence of delta.
 6. Lemma 4.2 (ii): the two Fourier transforms, by quadrature.
Usage: python3 verify_exact.py
"""
import mpmath as mp
mp.mp.dps = 30
pi, I1 = mp.pi, mp.mpc(0, 1)
fails = 0
def report(name, err, tol=mp.mpf(10) ** -20):
    global fails
    ok = err < tol; fails += (not ok)
    print(("PASS  " if ok else "FAIL  ") + name + "  (largest error %s)" % mp.nstr(err, 3))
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
S1 = Setting(mp.mpc("0.2", "0.6"), "0.35"); S2 = Setting(mp.mpc("-0.15", "0.45"), "0.2")
# 1 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0)
for S in (S1, S2):
    for y in (mp.mpc("0.3", "0.2"), mp.mpc("-0.7", "0.4")):
        err = max(err, abs(S.Phi(y) * S.Phi(-y) / (S.qpow(mp.mpf(1) / 24) * S.ppow(-mp.mpf(1) / 12) * mp.exp(pi * I1 * y * y)) - 1))
    err = max(err, abs(S.P / (mp.exp(pi ** 2 / (12 * S.t) + S.t / 6) / (mp.sqrt(2) * S.b)) - 1))
    for k, n in ((0, 0), (1, 0), (0, 1), (2, 1)):
        y0 = S.cb + I1 * S.b * k + I1 * n / S.b; rad = mp.mpf("0.05")
        num = mp.quad(lambda th: S.Phi(y0 + rad * mp.exp(I1 * th)) * rad * mp.exp(I1 * th), mp.linspace(0, 2 * pi, 9)) / (2 * pi)
        res = -S.b / (2 * pi) * (-1) ** n * S.p ** (n * (n + 1)) * mp.qp(S.q, S.q) / (mp.qp(S.q, S.q, k) * mp.qp(S.p ** 2, S.p ** 2, n) * mp.qp(S.p ** 2, S.p ** 2))
        err = max(err, abs(num / res - 1))
        num = mp.quad(lambda th: rad * mp.exp(I1 * th) / S.Phi(-y0 + rad * mp.exp(I1 * th)), mp.linspace(0, 2 * pi, 9)) / (2 * pi)
        res = -1 / (2 * pi * S.b) * (-1) ** k * S.q ** (k * (k + 1) / mp.mpf(2)) * mp.qp(S.p ** 2, S.p ** 2) / (mp.qp(S.q, S.q, k) * mp.qp(S.p ** 2, S.p ** 2, n) * mp.qp(S.q, S.q))
        err = max(err, abs(num / res - 1))
report("1. Lemma 3.1: inversion relation, the two forms of P, the residues of Phi_b and of 1/Phi_b", err)
# 2 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0); US = (mp.mpc("0.4", "0.1"), mp.mpc("-0.3", "0.25"), mp.mpc("1.1", "-0.2"))
for S in (S1, S2):
    for u in US: err = max(err, abs(S.I(u) / S.Iser(u) - 1))
    a = mp.mpc("0.37", "0.05"); ze = mp.exp(pi * I1 * a); zt = mp.exp(pi * I1 * a / S.x)
    He = (S.H(ze, S.q, S.qpow(0.25)) + S.H(-ze, S.q, S.qpow(0.25))) / 2; Ho = (S.H(ze, S.q, S.qpow(0.25)) - S.H(-ze, S.q, S.qpow(0.25))) / 2
    form = S.c * mp.exp(-pi * I1 * a * a / (2 * S.x)) * (He * S.H(-zt * S.p, S.p ** 2, S.ppow(0.5)) + Ho * S.H(zt * S.p, S.p ** 2, S.ppow(0.5)))
    err = max(err, abs(form / S.Iser(a / S.b) - 1))
report("2. Theorem 2.2: I(u) by quadrature against c e^(-pi i u^2/2) D(u), two x, three u; the form with H", err)
# 3 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0)
for S in (S1, S2):
    for u in US[:2]:
        i0, i1, i2 = S.I(u), S.I(u + 1 / S.b), S.I(u + 2 / S.b)
        err = max(err, abs(i0 / (mp.exp(2 * pi * I1 * u / S.b) / S.p * (i1 + i2 / S.p)) - 1))
        err = max(err, abs(i0 / (S.qpow(0.5) * mp.exp(2 * pi * I1 * u * S.b) * (S.I(u + S.b) + S.qpow(0.5) * S.I(u + 2 * S.b))) - 1))
        T = S.p * mp.exp(2 * pi * I1 * u / S.b)
        lhs = sum((-1) ** m * S.Iser(u - m / S.b) for m in range(1, 14))
        err = max(err, abs(lhs - (i0 * (S.W(T / S.p ** 2) - 1) - T / S.p * i1 * S.W(T))) / abs(lhs))
        lhs = sum((-1) ** m * S.Iser(u + m / S.b) for m in range(0, 14))
        err = max(err, abs(lhs - (i0 * S.G0(T) - i1 * S.G1(T))) / abs(lhs))
report("3. Propositions 3.3 and 3.4: the three-term relations and the two dual sums", err, mp.mpf(10) ** -18)
# 4, 5 -------------------------------------------------------------------------------------------------
err4 = mp.mpf(0); err5 = mp.mpf(0)
for S in (S1, S2):
    for a in (mp.mpf("0.5"), mp.mpf("0.3"), mp.mpc("0.8", "0.1"), mp.mpc("-0.4", "0.2"), mp.mpf("1.6")):
        u = a / S.b; z = mp.exp(2 * pi * I1 * a); T = S.p * mp.exp(2 * pi * I1 * a / S.x); Jq = S.J(u)
        up = -I1 / S.P * mp.exp(pi * I1 * a) * S.F(z) - sum((-1) ** m * S.Iser(u - m / S.b) for m in range(1, 16))
        dn = I1 / (2 * S.P) * mp.exp(-pi * I1 * a) * S.Fc(1 / z) + sum((-1) ** m * S.Iser(u + m / S.b) for m in range(0, 16))
        err4 = max(err4, abs(up / Jq - 1), abs(dn / Jq - 1))
        f1 = I1 * S.P * mp.exp(-pi * I1 * a) * (Jq - S.Iser((a - 1) / S.b) * S.W(T) + S.p * T * S.Iser(u) * S.W(S.p ** 2 * T))
        f2 = -2 * I1 * S.P * mp.exp(pi * I1 * a) * (Jq - S.Iser(u) * S.G0(T) + S.Iser((a + 1) / S.b) * S.G1(T))
        err5 = max(err5, abs(f1 / S.F(z) - 1), abs(f2 / S.Fc(1 / z) - 1))
S3 = Setting(S1.x, "0.6"); err5 = max(err5, abs(S3.J(mp.mpf("0.3") / S3.b) / S1.J(mp.mpf("0.3") / S1.b) - 1), abs(S3.I(US[0]) / S1.I(US[0]) - 1))
report("4. Proposition 3.2: both formulas for J(u), two x, five a", err4, mp.mpf(10) ** -18)
report("5. Theorem 2.1: (2.5) and (2.6), two x, five a (real and complex); independence of delta", err5, mp.mpf(10) ** -18)
# 6 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0)
for S in (S1, S2):
    d = mp.exp(-I1 * S.delta)
    for rho in (mp.mpc("0.3", "-0.8"), mp.mpc("-0.2", "-1.1")):
        assert mp.im(rho * mp.exp(-I1 * S.delta)) < 0
        g = S.line(lambda y: mp.exp(2 * pi * I1 * rho * y) / S.Phi(y), R=16)
        rhs = I1 / S.b * mp.qp(S.p ** 2, S.p ** 2) / mp.qp(S.q, S.q) * mp.exp(-2 * pi * I1 * S.cb * rho) * S.Phi(rho + S.cb)
        err = max(err, abs(g / rhs - 1))
        dl = mp.exp(I1 * (pi - S.delta)); dr = mp.exp(I1 * S.delta)
        f = -dl * mp.quad(lambda r: S.Phi(dl * r) * mp.exp(2 * pi * I1 * rho * dl * r), mp.linspace(0, 16, 17)) + dr * mp.quad(lambda r: S.Phi(dr * r) * mp.exp(2 * pi * I1 * rho * dr * r), mp.linspace(0, 16, 17))
        rhs = -I1 * S.b * mp.qp(S.q, S.q) / mp.qp(S.p ** 2, S.p ** 2) * mp.exp(2 * pi * I1 * S.cb * rho) / S.Phi(-rho - S.cb)
        err = max(err, abs(f / rhs - 1))
report("6. Lemma 4.2 (ii): the Fourier transforms of Phi_b and of 1/Phi_b, two x, two points", err, mp.mpf(10) ** -15)
print("failures:", fails)
