"""Checks for Section 11 of the paper (the classical points z = 1 and z = q), with mpmath (30 digits).

I(u), J(u) are computed by quadrature along L from the definitions (2.1), (2.2), at two points x of the upper
half-plane; the series from their definitions.
 1. The series at the special points: F(1) = psi_1, q F(q) = psi_0, F-check(1) = f_1, F-check(1/q) = f_0;
    W(1/p) = phi_0(-p), p W(p) = -phi_1(-p), G_0(p) = F_0(p), G_1(p) = F_1(p).
 2. The identities (S1) to (S6) (Slater 20, 16, 79, 94, 99, 96) and (R5), at two nomes.
 3. (Q1): the two transformation rules of the Rogers-Ramanujan pair; the matrix identity
    T S T^2 S = (2/sqrt5) [[s1, s2 zeta^-6], [s2 zeta^6, -s1]] EXACTLY in Q(zeta_60); (T1) to (T4).
 4. Theorem 2.6 (i): the four state integrals by quadrature against the closed forms; the four values of D.
 5. Theorem 2.6 (ii): the four laws with M_1, M_0 from J by quadrature.
 6. Watson's relations (2.12)R to (2.14)R, (2.17)R to (2.19)R as listed by Andrews and Garvan, and (R3), (R4).
 7. The law of chi_0, chi_1 as printed in arXiv:2604.20034, (6a), (6b), at alpha = 2t; Theorem 2.6 (iii): M_1, M_0
    against the Mordell integrals.
Usage: python3 verify_classical.py        (about 1 minute)
"""
import mpmath as mp
from fractions import Fraction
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
SS = (Setting(mp.mpc("0.2", "0.6"), "0.35"), Setting(mp.mpc("-0.15", "0.45"), "0.2"))
s1, s2 = mp.sin(pi / 5), mp.sin(2 * pi / 5); k5 = 2 / mp.sqrt(5)
def ser(f, nome):                                            # sum of f(n) until nome^(n^2) is negligible
    tot = mp.mpc(0); n = 0
    while n < 4 or abs(nome) ** (n * n) > mp.mpf(10) ** -40:
        tot += f(n); n += 1
    return tot
def RG(y): return ser(lambda n: y ** (n * n) / mp.qp(y, y, n), y)                  # Rogers-Ramanujan G, H
def RH(y): return ser(lambda n: y ** (n * n + n) / mp.qp(y, y, n), y)
def f0(q): return ser(lambda n: q ** (n * n) / mp.qp(-q, q, n), q)
def f1(q): return ser(lambda n: q ** (n * n + n) / mp.qp(-q, q, n), q)
def psi0(q): return ser(lambda n: q ** ((n + 1) * (n + 2) // 2) * mp.qp(-q, q, n), q)
def psi1(q): return ser(lambda n: q ** (n * (n + 1) // 2) * mp.qp(-q, q, n), q)
def phi0(q): return ser(lambda n: q ** (n * n) * mp.qp(-q, q * q, n), q)
def phi1(q): return ser(lambda n: q ** ((n + 1) ** 2) * mp.qp(-q, q * q, n), q)
def F0(q): return ser(lambda n: q ** (2 * n * n) / mp.qp(q, q * q, n), q)
def F1(q): return ser(lambda n: q ** (2 * n * n + 2 * n) / mp.qp(q, q * q, n + 1), q)
def chi1(q): return mp.nsum(lambda n: q ** n / mp.qp(q ** (int(n) + 1), q, int(n) + 1), [0, mp.inf])
def chi0s(q): return mp.nsum(lambda n: q ** n / mp.qp(q ** (int(n) + 1), q, int(n)), [0, mp.inf])
def Lm(r, al):                                               # the Mordell integral L(r, alpha), Re alpha > 0
    f = lambda v: mp.exp(-3 * al * v * v / 2) * (mp.cosh((3 * r - 2) * al * v) + mp.cosh((3 * r - 1) * al * v)) / mp.cosh(3 * al * v / 2)
    return mp.quad(f, mp.linspace(0, 6 / mp.sqrt(abs(al)), 13))
# 1 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0)
for S in SS:
    q, p = S.q, S.p
    err = max(err, abs(S.F(1) - psi1(q)), abs(q * S.F(q) - psi0(q)), abs(S.Fc(1) - f1(q)), abs(S.Fc(1 / q) - f0(q)))
    err = max(err, abs(S.W(1 / p) - phi0(-p)), abs(p * S.W(p) + phi1(-p)), abs(S.G0(p) - F0(p)), abs(S.G1(p) - F1(p)))
report("1. The series at z = 1, q and T = p, 1/p", err)
# 2 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0)
for y in (mp.mpc("0.3", "0.25"), mp.mpc("-0.45", "0.2")):
    e1 = ser(lambda n: y ** (n * n) / mp.qp(y ** 4, y ** 4, n), y) - RG(y) / mp.qp(-y * y, y * y)
    e2 = ser(lambda n: y ** (n * n + 2 * n) / mp.qp(y ** 4, y ** 4, n), y) - RH(y) / mp.qp(-y * y, y * y)
    o = mp.qp(y, y * y)
    e3 = ser(lambda m: y ** (m * m) / mp.qp(y, y, 2 * m), y) - RG(y ** 4) / o
    e4 = ser(lambda m: y ** (m * m + m) / mp.qp(y, y, 2 * m + 1), y) - RH(-y) / o
    e5 = ser(lambda m: y ** (m * m + m) / mp.qp(y, y, 2 * m), y) - RG(-y) / o
    e6 = ser(lambda m: y ** (m * m + 2 * m) / mp.qp(y, y, 2 * m + 1), y) - RH(y ** 4) / o
    e7 = RG(y) * RH(-y) + RG(-y) * RH(y) - 2 / mp.qp(y * y, y ** 4) ** 2
    err = max([err] + [abs(e) for e in (e1, e2, e3, e4, e5, e6, e7)])
report("2. (S1) to (S6) and (R5)", err)
# 3 ----------------------------------------------------------------------------------------------------
def gh(tau):
    y = mp.exp(2 * pi * I1 * tau)
    return mp.exp(-2 * pi * I1 * tau / 60) * RG(y), mp.exp(22 * pi * I1 * tau / 60) * RH(y)
err = mp.mpf(0); z60 = mp.exp(2 * pi * I1 / 60)
for tau in (mp.mpc("0.2", "0.7"), mp.mpc("-0.4", "0.5")):
    g, h = gh(tau); g1, h1 = gh(tau + 1); g2, h2 = gh(-1 / tau)
    err = max(err, abs(g1 - g / z60), abs(h1 - z60 ** 11 * h), abs(g2 - k5 * (s2 * g + s1 * h)), abs(h2 - k5 * (s1 * g - s2 * h)))
# exact arithmetic in Q(zeta), zeta = e^(2 pi i/60): polynomials modulo the 60th cyclotomic polynomial
PHI = [1, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1]                        # 1 + x^2 - x^6 - x^8 - x^10 + x^14 + x^16
def red(a):
    a = a[:]
    while len(a) > 16:
        c = a.pop()
        if c:
            for k in range(16): a[len(a) - 16 + k] -= c * PHI[k]
    return a + [Fraction(0)] * (16 - len(a))
def mul(a, b):
    c = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b): c[i + j] += u * v
    return red(c)
def zp(k): return red([Fraction(0)] * (k % 60) + [Fraction(1)])
def add(a, b): return [u + v for u, v in zip(a, b)]
def sc(a, c): return [u * c for u in a]
mi = zp(45)                                                  # -i = zeta^45
S1x = sc(mul(add(zp(6), sc(zp(54), -1)), mi), Fraction(1, 2))       # sin(pi/5) = (zeta^6 - zeta^-6)/(2i)
S2x = sc(mul(add(zp(12), sc(zp(48), -1)), mi), Fraction(1, 2))      # sin(2pi/5)
K = sc(mul(S1x, S2x), Fraction(8, 5))                        # 2/sqrt5 = 8 s1 s2/5, because 4 s1 s2 = sqrt5
five = mul(sc(mul(S1x, S2x), 4), sc(mul(S1x, S2x), 4))
exact = five == red([Fraction(5)])
def mmul(A, B): return [[add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])) for j in range(2)] for i in range(2)]
Z0 = [Fraction(0)] * 16
Sm = [[mul(K, S2x), mul(K, S1x)], [mul(K, S1x), sc(mul(K, S2x), -1)]]
Tm = [[zp(-1), Z0], [Z0, zp(11)]]
lhs = mmul(mmul(Tm, Sm), mmul(mmul(Tm, Tm), Sm))
rhs = [[mul(K, S1x), mul(K, mul(S2x, zp(-6)))], [mul(K, mul(S2x, zp(6))), sc(mul(K, S1x), -1)]]
exact = exact and lhs == rhs and mmul(Sm, Sm) == [[red([Fraction(1)]), Z0], [Z0, red([Fraction(1)])]]
for S in SS:
    q = S.q; r = S.ppow(mp.mpf(1) / 2); rp = lambda al: S.ppow(mp.mpf(al) / 2)
    err = max(err, abs(RG(q ** 4) - S.qpow(mp.mpf(1) / 15) * k5 * (s2 * rp(-mp.mpf(1) / 60) * RG(r) + s1 * rp(mp.mpf(11) / 60) * RH(r))))
    err = max(err, abs(RH(q ** 4) - S.qpow(-mp.mpf(11) / 15) * k5 * (s1 * rp(-mp.mpf(1) / 60) * RG(r) - s2 * rp(mp.mpf(11) / 60) * RH(r))))
    err = max(err, abs(RG(-q) - S.qpow(mp.mpf(1) / 60) * k5 * (s1 * rp(-mp.mpf(1) / 60) * RG(-r) + s2 * rp(mp.mpf(11) / 60) * RH(-r))))
    err = max(err, abs(RH(-q) - S.qpow(-mp.mpf(11) / 60) * k5 * (s2 * rp(-mp.mpf(1) / 60) * RG(-r) - s1 * rp(mp.mpf(11) / 60) * RH(-r))))
report("3. (Q1), (T1) to (T4); the matrix identity exactly in Q(zeta_60): %s" % ("holds" if exact else "FAILS"), err if exact else mp.mpf(1))
# 4 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0); e4 = mp.exp(-pi * I1 / 4)
for S in SS:
    b = S.b; sx = lambda n, d: mp.mpf(n) / d
    vals = ((0, e4 * k5 * s2 * S.qpow(sx(-1, 60)) * S.ppow(sx(1, 30)), k5 * mp.sqrt(2) * s2 * S.qpow(sx(1, 40)) * S.ppow(sx(-1, 20))),
            (1 / b, e4 * k5 * s1 * S.qpow(sx(-1, 60)) * S.ppow(sx(19, 30)), k5 * mp.sqrt(2) * s1 * S.qpow(sx(1, 40)) * S.ppow(sx(1, 20))),
            (b, e4 * k5 * s1 * S.qpow(sx(-19, 60)) * S.ppow(sx(1, 30)), k5 * mp.sqrt(2) * s1 * S.qpow(sx(-1, 40)) * S.ppow(sx(-1, 20))),
            (b + 1 / b, -e4 * k5 * s2 * S.qpow(sx(-19, 60)) * S.ppow(sx(19, 30)), k5 * mp.sqrt(2) * s2 * S.qpow(sx(-1, 40)) * S.ppow(sx(1, 20))))
    for u, Iv, Dv in vals:
        err = max(err, abs(S.I(u) / Iv - 1), abs(S.D(u) / Dv - 1))
report("4. Theorem 2.6 (i): I(0), I(1/b), I(b), I(b + 1/b) by quadrature, and the four values of D", err)
# 5, 6 -------------------------------------------------------------------------------------------------
err5 = mp.mpf(0); err6 = mp.mpf(0); errW = mp.mpf(0)
for S in SS:
    q, p, t, b = S.q, S.p, S.t, S.b; sx = lambda n, d: mp.mpf(n) / d
    cp = mp.sqrt(pi * (5 + mp.sqrt(5)) / (10 * t)); cm = mp.sqrt(pi * (5 - mp.sqrt(5)) / (10 * t))
    M1 = 2 * I1 * S.qpow(sx(11, 60)) * S.P * S.J(1 / b); M0 = 2 * I1 * S.qpow(sx(29, 60)) * S.P * S.J(b + 1 / b)
    pa, pb, pc = S.ppow(sx(-1, 120)), S.ppow(sx(71, 120)), S.ppow(sx(-49, 120))
    err5 = max(err5, abs(S.qpow(sx(11, 60)) * f1(q) - (M1 + 2 * cp * pa * (F0(p) - 1) - 2 * cm * pb * F1(p))))
    err5 = max(err5, abs(2 * S.qpow(sx(11, 60)) * psi1(q) - (-M1 + 2 * cp * pa * phi0(-p) + 2 * cm * pc * phi1(-p))))
    err5 = max(err5, abs(S.qpow(sx(-1, 60)) * f0(q) - (M0 + 2 * cm * pa * (F0(p) - 1) + 2 * cp * pb * F1(p))))
    err5 = max(err5, abs(2 * S.qpow(sx(-1, 60)) * psi0(q) - (-M0 + 2 * cm * pa * phi0(-p) - 2 * cp * pc * phi1(-p))))
    err5 = max(err5, abs(S.J(0) + S.J(1 / b) - S.I(0)), abs(cp - mp.sqrt(pi / t) * k5 * s2), abs(cm - mp.sqrt(pi / t) * k5 * s1))
    err6 = max(err6, abs(M1 / (mp.sqrt(60 * t / pi) * Lm(mp.mpf(2) / 5, 10 * t)) - 1), abs(M0 / (mp.sqrt(60 * t / pi) * Lm(mp.mpf(1) / 5, 10 * t)) - 1))
    # the law of chi_0, chi_1 as printed, at alpha = 2t: nome q^2, dual nome p
    X0 = chi0s(q * q) - 2; X1 = chi1(q * q); Y0 = chi0s(p) - 2; Y1 = chi1(p)
    err6 = max(err6, abs(S.qpow(sx(-1, 60)) * X0 - (-cm * pa * Y0 - cp * pb * Y1 - mp.sqrt(135 * t / pi) * Lm(mp.mpf(1) / 5, 10 * t))))
    err6 = max(err6, abs(S.qpow(sx(71, 60)) * X1 - (-cp * pa * Y0 + cm * pb * Y1 - mp.sqrt(135 * t / pi) * Lm(mp.mpf(2) / 5, 10 * t))))
for y in (mp.mpc("0.3", "0.25"), mp.mpc("-0.45", "0.2")):
    th4 = mp.qp(y, y) / mp.qp(-y, y); G_, H_ = RG(y), RH(y)
    errW = max(errW, abs(phi0(-y) + chi0s(y) - 2 * F0(y)), abs(f0(-y) + 2 * F0(y * y) - 2 - th4 * G_), abs(phi0(-y * y) + psi0(-y) - th4 * G_))
    errW = max(errW, abs(chi1(y) - phi1(-y) / y - 2 * F1(y)), abs(f1(-y) - 2 * y * F1(y * y) - th4 * H_), abs(phi1(-y * y) / y + psi1(-y) - th4 * H_))
    errW = max(errW, abs(psi1(y) - f1(y) - y * chi1(y * y)), abs(psi0(y) - f0(y) + 2 - chi0s(y * y)))
report("5. Theorem 2.6 (ii): the four laws with the kernel integrals; J(0) + J(1/b) = I(0); c_+, c_-", err5)
report("6. Watson's relations and (R3), (R4)", errW)
report("7. The law of chi_0, chi_1 as printed, and Theorem 2.6 (iii): M_1, M_0 against the Mordell integrals", err6)
print("failures:", fails)
