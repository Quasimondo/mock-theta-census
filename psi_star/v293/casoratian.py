#!/usr/bin/env python3
"""Checks for docs/addendum-v293.md (the trick of v292 for every a and at the fixed point y = -q^{1/2}).

Python 3 with mpmath; run without arguments (about one minute).  Self-contained.

Part A (exact, integer arithmetic):
  A1  Theorem 343:  N(u)N(uQ) + Q^{1/2}[N(u)s(uQ) + u N(uQ)s(u)] = (Q;Q)_inf,
      coefficient of u^n for n <= 8 as power series in h = Q^{1/2} to h^160
  A2  Theorem 344 (iii): (-Q;Q)_inf (Q^{1/2};Q)_inf [G H + Q^{1/2} G U1 - H U0] = L(-Q^{1/2}), to h^240
Part B (numerical, 25 digits, integrals by quadrature along L* + i eta):
  B1  Lemma P419: M(c + 2x) = Q^{1/2} M(c + x) + Q u M(c)
  B2  Theorem 343 at complex (u, Q)
  B3  Corollary 162 (a): the x-Casoratian of the state integral, three a
  B4  Corollary 162 (b): the elimination for the kernel integral, y = -q, y = -q^{1/2}, generic y
  B5  Theorem 344: the kernel series at the fixed point, the two parts of the known side, the P-side and the Q-side
"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, quad, qp, matrix, nstr

results = []


def report(name, ok, extra=''):
    results.append(bool(ok))
    print(('PASS  ' if ok else 'FAIL  ') + name + ('   [' + extra + ']' if extra else ''))
    sys.stdout.flush()


# ------------------------------------------------------------------ Part A: series in h = Q^{1/2}
def make(M):
    def mul(a, b):
        r = [0] * M
        for i, x in enumerate(a):
            if x:
                for j in range(M - i):
                    y = b[j]
                    if y:
                        r[i + j] += x * y
        return r

    def inv(a):
        r = [0] * M
        r[0] = 1
        for n in range(1, M):
            r[n] = -sum(a[k] * r[n - k] for k in range(1, n + 1))
        return r

    def mono(e, c=1):
        r = [0] * M
        if 0 <= e < M:
            r[e] = c
        return r

    def add(a, b):
        return [x + y for x, y in zip(a, b)]

    def prodf(exps, sign=-1):
        r = mono(0)
        for e in exps:
            if e < M:
                f = mono(0)
                f[e] += sign
                r = mul(r, f)
        return r
    return mul, inv, mono, add, prodf


# A1: polynomials in u (degree <= D) with coefficients series in h
M1, D, JM = 160, 8, 24
mul, inv, mono, add, prodf = make(M1)
invp = [inv(prodf([2 * i for i in range(1, j + 1)])) for j in range(JM)]
zero = [0] * M1


def Ncoef(shift):
    """coefficients in u of N(u Q^shift) = sum Q^{j^2 + shift j} u^j/(Q;Q)_j"""
    return [mul(mono(2 * (j * j + shift * j)), invp[j]) for j in range(D + 1)]


def scoef(shift):
    """coefficients in u of s(u Q^shift), s(u) = sum_{j>m>=0} (-1)^{j+m} u^m Q^{e(j,m)}/(Q;Q)_j"""
    out = []
    for m in range(D + 1):
        c = zero
        for j in range(m + 1, JM):
            e2 = j * j + 2 * j * m - m * m + j - m - 1 + 2 * shift * m
            if e2 < M1:
                c = add(c, mul(mono(e2, (-1) ** (j + m)), invp[j]))
        out.append(c)
    return out


def pmul(a, b):
    r = [zero] * (D + 1)
    for i in range(D + 1):
        for j in range(D + 1 - i):
            r[i + j] = add(r[i + j], mul(a[i], b[j]))
    return r


N0, N1, s0, s1 = Ncoef(0), Ncoef(1), scoef(0), scoef(1)
h = mono(1)
t1 = pmul(N0, N1)
t2 = [mul(h, c) for c in pmul(N0, s1)]
t3 = [zero] + [mul(h, c) for c in pmul(N1, s0)][:D]          # times u
W = [add(add(a, b), c) for a, b, c in zip(t1, t2, t3)]
euler = prodf([2 * i for i in range(1, M1)])
report('A1  Theorem 343: the coefficient of u^0 is (Q;Q)_inf and those of u^1..u^%d vanish, to h^%d' % (D, M1),
       W[0] == euler and all(c == zero for c in W[1:]))

M2 = 240
mul, inv, mono, add, prodf = make(M2)
invp = [inv(prodf([2 * i for i in range(1, j + 1)])) for j in range(28)]
G = [0] * M2
H = [0] * M2
for k in range(16):
    G = add(G, mul(mono(2 * k * k), invp[k]))
    H = add(H, mul(mono(2 * (k * k + k)), invp[k]))
U0 = [0] * M2
U1 = [0] * M2
for j in range(1, 28):
    for m in range(j):
        e0 = j * j + 2 * j * m - m * m + 2 * j - 2 * m - 1
        if e0 < M2:
            U0 = add(U0, mul(mono(e0), invp[j]))
        if e0 + 2 * m < M2:
            U1 = add(U1, mul(mono(e0 + 2 * m), invp[j]))
br = add(add(mul(G, H), mul(mono(1), mul(G, U1))), [-c for c in mul(H, U0)])
pref = mul(prodf([2 * i for i in range(1, M2)], +1), prodf([2 * i - 1 for i in range(1, M2)]))
Lm = [0] * M2
for k in range(16):
    if 2 * k * k + 2 * k < M2:
        Lm = add(Lm, mul(mul(mono(2 * k * k + 2 * k), invp[k]), inv(prodf([2 * k + 1], +1))))
report('A2  Theorem 344 (iii): (-Q;Q)(Q^{1/2};Q)[GH + Q^{1/2}G U1 - H U0] = L(-Q^{1/2}), to h^%d' % M2,
       mul(pref, br) == Lm and Lm[:8] == [1, -1, 1, -1, 2, -1, 2, -2])

# ------------------------------------------------------------------ Part B
mp.dps = 25
TOL = mpf(10) ** (-18)
half = mpf(1) / 2
s1_ = sin(pi / 5)
s2_ = sin(2 * pi / 5)
S = matrix([[s2_, s1_], [s1_, -s2_]]) * 2 / sqrt(5)


def nchk(name, err):
    report(name, err < TOL, nstr(err, 3))


def chi_A(n):
    return {1: 1, 11: 1, 19: 1, 29: 1, 31: -1, 41: -1, 49: -1, 59: -1}.get(n % 60, 0)


def chi_B(n):
    return {7: 1, 13: 1, 17: 1, 23: 1, 37: -1, 43: -1, 47: -1, 53: -1}.get(n % 60, 0)


class Pt:
    def __init__(self, x):
        self.x = x
        self.b = sqrt(x)
        self.Q = exp(-2j * pi * x)
        self.P = exp(1j * pi / x)
        self.sig = -1j / (2 * x)

    def Qp(self, al):
        return exp(-2j * pi * self.x * al)

    def Pp(self, al):
        return exp(1j * pi * al / self.x)

    def e(self, j):
        return self.Qp(mpf(j * j) / 2) / qp(self.Q, self.Q, j)

    def N(self, u):
        return sum(self.Q ** (j * j) * u ** j / qp(self.Q, self.Q, j) for j in range(60))

    def s(self, u):
        return sum((-1) ** (j + m) * u ** m * self.e(j) * self.Qp(mpf(2 * j * m + j - 1 - m - m * m) / 2)
                   for j in range(1, 60) for m in range(j))

    def mu(self, c):
        f = lambda s: exp(-1j * pi * self.x * s * s + 2 * pi * c * s) / (1 + exp(2 * pi * s))
        return quad(f, [-40, -12, -4, -1, 0, 1, 4, 12, 40])

    def phi(self, s):
        return qp(-self.Qp(half) * exp(2 * pi * self.x * s), self.Q) / qp(-self.P * exp(2 * pi * s), self.P ** 2)

    def direct(self, expo, eta=0, wt=None):
        def f(t):
            s = t * self.sig + 1j * eta
            v = exp(-1j * pi * self.x * s * s + 2 * pi * expo * s) * self.phi(s)
            if wt is not None:
                v /= (1 + exp(2 * pi * s) / wt)
            return v * self.sig
        return self.b * quad(f, [-30, -10, -4, -1, 0, 1, 4, 10, 30])

    def Q1(self, a):
        return -self.Qp(mpf(3) / 8) * exp(-1j * pi * a) * self.s(exp(-2j * pi * a))

    def Q0(self, a, c0):
        z = exp(2j * pi * a)
        return 1j * self.Qp(mpf(3) / 8) * exp(-1j * pi * a) * sum(
            self.e(j) * exp(2j * pi * j * c0) * z ** (-m) * self.Qp(mpf(2 * j * m + j - 1 - m - m * m) / 2)
            for j in range(1, 60) for m in range(j))

    def Cpp(self, a):
        P = self.P
        return self.Pp(mpf(1) / 4) * exp(-1j * pi * a / self.x) / qp(P * P, P * P) * sum(
            P ** (2 * k * k + 2 * k) * exp(-2j * pi * a * k / self.x) / qp(P * P, P * P, k) for k in range(40))

    def Cw(self, a1, wt):
        P = self.P
        return -wt * self.Pp(mpf(5) / 4) * exp(-1j * pi * a1 / self.x) / qp(P * P, P * P) * sum(
            P ** (2 * k * k + 4 * k) * exp(-2j * pi * a1 * k / self.x) / (qp(P * P, P * P, k) * (1 - wt * P ** (2 * k + 1)))
            for k in range(40))


x = mpc(mpf(3) / 10, -mpf(8) / 10)
p = Pt(x)
Q = p.Q
c = mpc(mpf(37) / 100, mpf(2) / 10)
u = -exp(-2j * pi * c)


def Mser(cc):
    return sum((-1) ** j * p.e(j) * p.mu(cc + j * x) for j in range(0, 14))


nchk('B1  Lemma P419: M(c + 2x) = Q^{1/2} M(c + x) + Q u M(c)', abs(Mser(c + 2 * x) - p.Qp(half) * Mser(c + x) - Q * u * Mser(c)))
nchk('B1  M(c) = N(u) mu(c) + i Q^{3/8} e^{-pi i c} s(u)',
     abs(Mser(c) - p.N(u) * p.mu(c) - 1j * p.Qp(mpf(3) / 8) * exp(-1j * pi * c) * p.s(u)))
err = mpf(0)
for xx, uu in [(x, mpc(mpf(7) / 10, mpf(4) / 10)), (x, mpc(-3, 2)), (mpc(-mpf(2) / 10, -mpf(6) / 10), mpc(1, 0)),
               (mpc(mpf(45) / 100, -mpf(3) / 10), mpc(mpf(1) / 2, -2))]:
    pp = Pt(xx)
    W_ = pp.N(uu) * pp.N(uu * pp.Q) + pp.Qp(half) * (pp.N(uu) * pp.s(uu * pp.Q) + uu * pp.N(uu * pp.Q) * pp.s(uu))
    err = max(err, abs(W_ - qp(pp.Q, pp.Q)))
nchk('B2  Theorem 343 at four complex (u, Q)', err)

err = mpf(0)
for a in [mpc(mpf(37) / 100, 0), mpc(mpf(2) / 10, mpf(1) / 10), mpc(1, 0)]:
    z = exp(2j * pi * a)
    lhs = (p.Qp(half) / z) * p.N(Q / z) * p.direct(a) - p.N(1 / z) * p.direct(a + x)
    rhs = -p.b * p.Cpp(a) * exp(-1j * pi * a) * p.Qp(mpf(3) / 8) * qp(Q, Q)
    err = max(err, abs(lhs - rhs))
nchk('B3  Corollary 162 (a): (Q^{1/2}/z)N(Q/z)I(a/b) - N(1/z)I((a+x)/b) = -b C\'\'(a) e^{-pi i a} Q^{3/8}(Q;Q)_inf, three a', err)

err = mpf(0)
for a, c0 in [(mpc(mpf(37) / 100, 0), mpc(0)), (mpc(mpf(37) / 100, 0), -x / 2), (mpc(mpf(1) / 10, mpf(2) / 10), mpc(mpf(21) / 100, mpf(13) / 100))]:
    a1 = a - c0
    z1 = exp(2j * pi * a1)
    wt = exp(2j * pi * c0 / x)
    eps = exp(2j * pi * c0)
    kap = ((c0 + x / 2).imag) / x.imag
    eta = (max(kap - 1, -half) + min(kap, half)) / 2
    r0h = exp(1j * pi * c0 * c0 / x + 2j * pi * a1 * c0 / x) / qp(p.P * wt, p.P ** 2)
    N0_, N1_ = p.N(1 / z1), p.N(Q / z1)
    Acal = (p.Qp(half) / z1) * N1_ * p.Q0(a, c0) - 1j * eps * p.Qp(mpf(3) / 8) * exp(-1j * pi * a) * N0_ * N1_ - eps * N0_ * p.Q0(a + x, c0)
    Bcal = -exp(-1j * pi * a1) * p.Qp(mpf(3) / 8) * qp(Q, Q)
    lhs = ((p.Qp(half) / z1) * N1_ * p.direct(a1, eta, wt) - N0_ * p.direct(a1 + x, eta, wt)) / p.b
    err = max(err, abs(lhs - r0h * Acal - p.Cw(a1, wt) * Bcal))
nchk('B4  Corollary 162 (b): the elimination for the kernel integral (y = -q, y = -q^{1/2}, generic y)', err)

# B5: the fixed point y = -q^{1/2}: a1 = 1, 1 + x; c0 = -x/2; wt = -1
for x in [mpc(mpf(3) / 10, -mpf(6) / 10), mpc(-mpf(2) / 10, -half)]:
    p = Pt(x)
    Q, P = p.Q, p.P
    Gq, Hq = p.N(1), p.N(Q)
    J1 = p.direct(1, -mpf(1) / 4, -1)
    Jx = p.direct(1 + x, -mpf(1) / 4, -1)
    lhs = (p.Qp(half) * Hq * J1 - Gq * Jx) / p.b
    L = lambda q: sum(q ** (2 * k * k + 2 * k) / (qp(q * q, q * q, k) * (1 - q ** (2 * k + 1))) for k in range(60))
    C1 = p.Cw(mpf(1), -1)
    nchk('B5  x = %s: the kernel series at the fixed point is C_{-1}(1) = P^{1/4} L(-P)/(P^2;P^2)_inf' % nstr(x, 3),
         abs(C1 - p.Pp(mpf(1) / 4) * L(-P) / qp(P * P, P * P)))
    hq = p.Qp(half)
    cx = exp(1j * pi / 4) * x ** (-half)
    Ka = p.Pp(-mpf(1) / 24) * p.Qp(mpf(1) / 3 + mpf(3) / 16) * L(-hq) / 1j
    Kb = p.Pp(mpf(1) / 3) * p.Qp(mpf(1) / 3) * cx * L(-P) / 1j
    nchk('B5  the known side: [Q^{1/2}H J0(1/b) - G J0(b+1/b)]/b = K_a + K_b (with Theorem 342 at -Q^{1/2} and -P)',
         abs(lhs - Ka - Kb))
    nchk('B5  P-side: C_{-1}(1) B = K_b', abs(C1 * p.Qp(mpf(3) / 8) * qp(Q, Q) - Kb))
    r0 = 1 / qp(-P, P * P)
    U0n = sum(p.e(j) * p.Qp(mpf(2 * j * m + 2 * j - 2 * m - 1 - m * m) / 2) for j in range(1, 60) for m in range(j))
    U1n = sum(p.e(j) * p.Qp(mpf(2 * j * m + 2 * j - 1 - m * m) / 2) for j in range(1, 60) for m in range(j))
    At = 1j * hq * (Hq * U0n - Gq * Hq - hq * Gq * U1n)
    nchk('B5  Q-side: r0 A~ = K_a, with r0 = 1/(-P;P^2)_inf', abs(r0 * At - Ka))
    nchk('B5  1/(-P;P^2)_inf = P^{-1/24} Q^{1/48} (-Q;Q)_inf (Q^{1/2};Q)_inf',
         abs(r0 - p.Pp(-mpf(1) / 24) * p.Qp(mpf(1) / 48) * qp(-Q, Q) * qp(hq, Q)))

print('%d checks, %d passed' % (len(results), sum(results)))
sys.exit(0 if all(results) else 1)
