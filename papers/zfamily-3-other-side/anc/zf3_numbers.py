#!/usr/bin/env python3
"""Numerical checks for 'A two-variable family containing the fifth-order mock
theta functions, III: the other side of the real axis'.

Python 3 with mpmath; run without arguments (about three minutes, 25 digits).

Everything is computed from the definitions of the paper: the mock theta
functions from their q-series, the theta functions and false theta functions
from the characters, the period and Eichler integrals by quadrature, the state
and kernel integrals below the axis by quadrature of the integrand with the
product (11.1) along the lines L* + i eta, the Mordell integrals by quadrature
over R.  A check passes if the difference is below 1e-17.
"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, cos, cosh, quad, qp, matrix, arg, nstr

mp.dps = 25
TOL = mpf(10) ** (-17)
results = []


def report(name, err):
    ok = err < TOL
    results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name + '   [' + nstr(err, 3) + ']')
    sys.stdout.flush()


def nrm(v):
    return max(abs(x) for x in v)


# ------------------------------------------------------------ Section 2
s1 = sin(pi / 5)
s2 = sin(2 * pi / 5)
S = matrix([[s2, s1], [s1, -s2]]) * 2 / sqrt(5)
J0 = matrix([[0, -1], [1, 0]])
K0 = exp(-1j * pi / 4) / (4 * sqrt(30))          # kappa_0
half = mpf(1) / 2


def chi_A(n):
    return {1: 1, 11: 1, 19: 1, 29: 1, 31: -1, 41: -1, 49: -1, 59: -1}.get(n % 60, 0)


def chi_B(n):
    return {7: 1, 13: 1, 17: 1, 23: 1, 37: -1, 43: -1, 47: -1, 53: -1}.get(n % 60, 0)


def chi_1(n):
    n %= 120
    if n > 60:
        return -chi_1(120 - n)
    return {1: 1, 59: 1, 11: -1, 19: -1, 29: -1, 31: -1, 41: -1, 49: -1}.get(n, 0)


def chi_7(n):
    n %= 120
    if n > 60:
        return -chi_7(120 - n)
    return {7: 1, 17: 1, 23: 1, 37: 1, 43: 1, 53: 1, 13: -1, 47: -1}.get(n, 0)


def theta32(z, c0, c1):
    """sum n (c0, c1)(n) e^{pi i n^2 z/120}, by the series (Im z not small)"""
    a = b = mpc(0)
    for n in range(1, 6000):
        e = exp(1j * pi * n * n * z / 120)
        if abs(e) < mpf(10) ** (-40):
            break
        a += n * c0(n) * e
        b += n * c1(n) * e
    return matrix([a, b])


def ghat_series(z):
    return theta32(z, chi_1, lambda n: -chi_7(n))


def gAB_series(z):
    return theta32(z, chi_A, lambda n: -chi_B(n))


def ghat(z):
    # near the cusp 0 by Lemma 4.1 (ii) (the lemma itself is checked from the series below)
    if abs(z) < 1:
        return -(-1j * z) ** (-1.5) * (S * ghat_series(-1 / z))
    return ghat_series(z)


def gAB(z):
    # near the cusp 0 by Lemma 8.1 (checked from the series below)
    if abs(z) < 2:
        return (-1j * z / 2) ** (-1.5) * (S * J0 * gAB_series(-4 / z))
    return gAB_series(z)


def false_theta(tau, c0, c1):
    """sum (c0, c1)(n) e^{-pi i n^2 tau/120}, Im tau < 0"""
    a = b = mpc(0)
    for n in range(1, 6000):
        e = exp(-1j * pi * n * n * tau / 120)
        if abs(e) < mpf(10) ** (-40):
            break
        a += c0(n) * e
        b += c1(n) * e
    return matrix([a, b])


def Thetahat(tau):
    return false_theta(tau, chi_1, lambda n: -chi_7(n))


def ThetaAB(tau):
    return false_theta(tau, chi_A, lambda n: -chi_B(n))


def c_(tau):
    return exp(1j * pi / 4) * tau ** (-half)


def c0_(x):
    return exp(1j * pi / 4) / sqrt(2 * x)


PTS = [0, mpf(3) / 10, 1, 2, 4, 12, 60]


def period(g, tp):
    """int_0^{i infty} g(z) (z + tp)^{-1/2} dz along a ray to the right of -tp"""
    th = pi / 2
    if tp.imag < 0 and tp.real <= 0:
        th = arg(-tp) / 2
    d = exp(1j * th)
    f = lambda k: (lambda s: g(d * s * s)[k] * (d * s * s + tp) ** (-half) * d * 2 * s)
    return matrix([quad(f(0), PTS), quad(f(1), PTS)])


def Pcal(tau):
    return K0 * period(ghat, tau)


def Pi(tp):
    return period(gAB, tp)


def Ysegment(tp):
    """int_0^{-tp} gAB(z) (z + tp)^{-1/2} dz along the segment, Im tp < 0"""
    m = -tp
    f = lambda k: (lambda s: gAB(m * (1 - s * s))[k] * (-s * s * m) ** (-half) * m * (-2 * s))
    return matrix([quad(f(0), [1, half, 0]), quad(f(1), [1, half, 0])])


def phis(r):
    a = b = mpc(0)
    for n in range(0, 400):
        t = qp(-r, r * r, n)
        x = r ** (n * n) * t
        a += x
        b += r ** ((n + 1) ** 2) * t
        if abs(x) < mpf(10) ** (-35):
            break
    return a, b


def Phitilde(tau):
    a, b = phis(exp(1j * pi * tau))
    return matrix([exp(-1j * pi * tau / 120) * a, exp(-49j * pi * tau / 120) * b])


def chis(q):
    a = b = mpc(0)
    for n in range(0, 600):
        t = q ** n / qp(q ** (n + 1), q, n)
        a += t
        b += q ** n / qp(q ** (n + 1), q, n + 1)
        if abs(t) < mpf(10) ** (-32):
            break
    return a, b


def Xi(u):
    a, b = chis(exp(2j * pi * u))
    return matrix([exp(2j * pi * u * 71 / 120) * b, exp(-2j * pi * u / 120) * (a - 2)])


# ------------------------------------------------------------ Sections 11, 12
def mu(c, x):
    f = lambda s: exp(-1j * pi * x * s * s + 2 * pi * c * s) / (1 + exp(2 * pi * s))
    return quad(f, [-40, -12, -4, -1, 0, 1, 4, 12, 40])


def gam(c, x):
    return (1j * x) ** (-half) * exp(-1j * pi * c * c / x)


def phi_(s, x):
    Q = exp(-2j * pi * x)
    P = exp(1j * pi / x)
    return qp(-exp(-1j * pi * x) * exp(2 * pi * x * s), Q) / qp(-P * exp(2 * pi * s), P * P)


def direct(x, expo, eta, wt=None):
    """b * int_{L* + i eta} e^{-pi i x s^2 + 2 pi expo s} phi(s) [1/(1 + w/wt)] ds"""
    b = sqrt(x)
    sig = -1j / (2 * x)

    def f(t):
        s = t * sig + 1j * eta
        v = exp(-1j * pi * x * s * s + 2 * pi * expo * s) * phi_(s, x)
        if wt is not None:
            v /= (1 + exp(2 * pi * s) / wt)
        return v * sig
    return b * quad(f, [-30, -10, -4, -1, 0, 1, 4, 10, 30])


class Below:
    """the series of Section 12.1 at (x, c0)"""

    def __init__(self, x, c0):
        self.x, self.c0 = x, c0
        self.b = sqrt(x)
        self.Q = exp(-2j * pi * x)
        self.P = exp(1j * pi / x)
        self.wt = exp(2j * pi * c0 / x)
        self.K, self.JJ = 40, 60
        self.P2inf = qp(self.P ** 2, self.P ** 2)

    # fractional powers as in the paper: Q^alpha = e^{-2 pi i x alpha}, P^alpha = e^{pi i alpha/x}
    # (not the principal powers of the numbers Q and P)
    def Qp(self, al):
        return exp(-2j * pi * self.x * al)

    def Pp(self, al):
        return exp(1j * pi * al / self.x)

    def e(self, j):
        return self.Qp(mpf(j * j) / 2) / qp(self.Q, self.Q, j)

    def NQ(self, v):
        return sum(self.Q ** (j * j) * v ** j / qp(self.Q, self.Q, j) for j in range(self.JJ))

    def r(self, k, pp):
        P = self.P
        if pp:
            return (-1) ** k * P ** (k * k + k) / (self.P2inf * qp(P * P, P * P, k))
        return (-1) ** (k + 1) * self.wt * P ** (k * k + 3 * k + 1) / (
            self.P2inf * qp(P * P, P * P, k) * (1 - self.wt * P ** (2 * k + 1)))

    def C(self, a, pp):
        return sum((-1) ** k * self.r(k, pp) * self.Pp((k + half) ** 2)
                   * exp(-2j * pi * a * (k + half) / self.x) for k in range(self.K))

    def E(self, a, pp):
        return sum(self.r(k, pp) * self.Pp((k + half) ** 2) * exp(-2j * pi * a * (k + half) / self.x)
                   * sum((-1) ** (k - i) * gam(a - half - i, self.x) for i in range(1, k + 1))
                   for k in range(1, self.K))

    def Q1(self, a):
        z = exp(2j * pi * a)
        return -self.Qp(mpf(3) / 8) * exp(-1j * pi * a) * sum(
            (-1) ** j * self.e(j) * (-z) ** (-m) * self.Qp(mpf(2 * j * m + j - 1 - m - m * m) / 2)
            for j in range(1, self.JJ) for m in range(j))

    def Q0(self, a):
        z = exp(2j * pi * a)
        return 1j * self.Qp(mpf(3) / 8) * exp(-1j * pi * a) * sum(
            self.e(j) * exp(2j * pi * j * self.c0) * z ** (-m) * self.Qp(mpf(2 * j * m + j - 1 - m - m * m) / 2)
            for j in range(1, self.JJ) for m in range(j))

    def rhat0(self, a1):
        return exp(1j * pi * self.c0 ** 2 / self.x + 2j * pi * a1 * self.c0 / self.x) / qp(self.P * self.wt, self.P ** 2)

    def I(self, a):
        z = exp(2j * pi * a)
        return self.b * (self.NQ(1 / z) * (self.C(a, True) * mu(a - half, self.x) + self.E(a, True))
                         + self.C(a, True) * self.Q1(a))

    def J(self, a):
        a1 = a - self.c0
        z1 = exp(2j * pi * a1)
        r0 = self.rhat0(a1)
        return self.b * (self.NQ(1 / z1) * (r0 * mu(a, self.x) + self.C(a1, False) * mu(a1 - half, self.x)
                                            + self.E(a1, False))
                         + r0 * self.Q0(a) + self.C(a1, False) * self.Q1(a1))

    def eta(self):
        kap = ((self.c0 + self.x / 2).imag) / self.x.imag
        return (max(kap - 1, -half) + min(kap, half)) / 2


# ============================================================ the checks
print('--- Sections 4 to 6')
z = mpc(mpf(3) / 10, mpf(12) / 10)
report('Lemma 4.1 (ii): ghat(-1/z) = -(-iz)^{3/2} S ghat(z), from the series',
       nrm(ghat_series(-1 / z) + (-1j * z) ** (1.5) * (S * ghat_series(z))))
report('Lemma 4.1 (ii): ghat(z - 2) = diag ghat(z)',
       nrm(ghat_series(z + 2 - 2) - matrix([exp(-1j * pi / 60) * ghat_series(z + 2)[0],
                                             exp(-49j * pi / 60) * ghat_series(z + 2)[1]]))
       + nrm(ghat_series(z) - matrix([exp(1j * pi / 60) * ghat_series(z - 2)[0],
                                      exp(49j * pi / 60) * ghat_series(z - 2)[1]])))


YPTS = [mpf(4) / 1000, mpf(6) / 1000, mpf(1) / 100, mpf(16) / 1000, mpf(25) / 1000, mpf(4) / 100, mpf(7) / 100,
        mpf(12) / 100, mpf(2) / 10, mpf(35) / 100, mpf(6) / 10, 1, 2, 4, 8, 20, 60, 200]


def vartheta(c, zz):
    return sum((-1) ** n * (n + half) * cos(2 * pi * c * (n + half)) * exp(1j * pi * (n + half) ** 2 * zz)
               for n in range(0, 400))


err = mpf(0)
for sg, c in [(mpc(mpf(3) / 10, mpf(7) / 10), mpf(1) / 5), (mpc(-half, mpf(12) / 10), mpf(4) / 15)]:
    lhs = quad(lambda w: exp(1j * pi * sg * w * w) * cosh(2 * pi * c * w) / cosh(pi * w), [-30, -8, -2, 0, 2, 8, 30])
    # the theta function near 0: the part y < 0.004 is below 1e-30 (Lemma 4.3, last step of the proof)
    rhs = 2 * exp(-1j * pi / 4) * quad(lambda yy: vartheta(c, 1j * yy) * (1j * yy + sg) ** (-half) * 1j,
                                       YPTS)
    err = max(err, abs(lhs - rhs))
report('Lemma 4.3 (Mordell integral = period integral) at two (sigma, c)', err)


def Lmordell(rho, al):
    f = lambda v: exp(-3 * al * v * v / 2) * (cosh((3 * rho - 2) * al * v) + cosh((3 * rho - 1) * al * v)) / cosh(3 * al * v / 2)
    return quad(f, [0, 1, 3, 8, 20, 60])


err = mpf(0)
for al in [mpf(1), mpc(mpf(7) / 10, mpf(4) / 10)]:
    Lvec = matrix([Lmordell(mpf(2) / 5, al), Lmordell(mpf(1) / 5, al)])
    rhs = pi * exp(-1j * pi / 4) / (6 * sqrt(2) * al) * (S * Pi(20j * pi / al))
    err = max(err, nrm(Lvec - rhs))
report('Corollary 6.4: the Mordell pair L(alpha) as a period integral of gAB, two alpha', err)

err = mpf(0)
Nval = None
for tau in [mpc(0, 1), mpc(mpf(3) / 10, mpf(8) / 10), mpc(-mpf(4) / 10, mpf(6) / 10)]:
    Nq = Phitilde(tau) - c_(tau) * S * Phitilde(-1 / tau)
    if Nval is None:
        Nval = Nq
    err = max(err, nrm(Nq - Pcal(tau)))
report('Theorem 5.1 above the axis: N from the q-series of phi_0, phi_1 equals P, three tau', err)
print('      N(i) = (%s, %s)' % (nstr(Nval[0].real, 12), nstr(Nval[1].real, 12)))

err = mpf(0)
for tau in [mpc(mpf(6) / 10, -mpf(7) / 10), mpc(mpf(11) / 10, -half), mpc(-half, -mpf(8) / 10)]:
    err = max(err, nrm(Thetahat(tau) - c_(tau) * S * Thetahat(-1 / tau) - 2 * Pcal(tau)))
report('Lemma 6.1 (ii): Thetahat - c S Thetahat(-1/tau) = 2 P, three tau (one in the third quadrant)', err)


def Nkernel(tau):
    """N(tau) of (2.2) below the axis, the kernel integrals by quadrature on L* - i/4"""
    b = sqrt(tau)
    q60 = exp(2j * pi * tau / 60)
    pm = exp(1j * pi / (24 * tau))                # p^{-1/24}
    j1 = direct(tau, 1, -mpf(1) / 4, wt=-1)
    j2 = direct(tau, 1 + tau, -mpf(1) / 4, wt=-1)
    return (1j / b) * pm * matrix([q60 * j1, q60 ** 19 * j2])


err = mpf(0)
NK = {}
for tau in [mpc(mpf(3) / 10, -mpf(6) / 10), mpc(-mpf(2) / 10, -half)]:
    NK[tau] = Nkernel(tau)
    err = max(err, nrm(NK[tau] - Pcal(tau)), nrm(NK[tau] - (Thetahat(tau) - c_(tau) * S * Thetahat(-1 / tau)) / 2))
report('Theorem 5.1 and Corollary 6.2 below the axis: the kernel integrals (2.2) by quadrature '
       'equal P and (1/2)[Thetahat - c S Thetahat(-1/tau)], two tau', err)

tau = mpc(mpf(3) / 10, mpf(8) / 10)


def Rcal(tt):
    # from -conj(tt) vertically up: z + tt = 2i Im(tt) + i s
    z0 = -tt.conjugate()
    f = lambda k: (lambda s: ghat(z0 + 1j * s * s)[k] * (z0 + 1j * s * s + tt) ** (-half) * 2j * s)
    return K0 * matrix([quad(f(0), [0, 1, 2, 4, 12, 60]), quad(f(1), [0, 1, 2, 4, 12, 60])])


H1 = Phitilde(tau) - Rcal(tau)
H2 = Phitilde(-1 / tau) - Rcal(-1 / tau)
report('Corollary 6.3 (i): Phitilde - R satisfies the homogeneous law', nrm(H1 - c_(tau) * S * H2))

print('--- Sections 8 to 10')
z = mpc(1, 2)
report('Lemma 8.1: gAB(z) = (-iz/2)^{-3/2} S J0 gAB(-4/z), from the series',
       nrm(gAB_series(z) - (-1j * z / 2) ** (-1.5) * (S * J0 * gAB_series(-4 / z))))
err = mpf(0)
for x in [mpc(mpf(4) / 10, half), mpc(-mpf(3) / 10, mpf(6) / 10)]:
    err = max(err, nrm(c0_(x) * S * Pi(-1 / x) - J0 * Pi(4 * x)))
report('Lemma 8.2 (i): c0 S Pi(-1/x) = J0 Pi(4x), two x', err)


def Mkernel(x):
    """M(x) = (M_1, M_0) below the axis: kernel integrals J(1/b), J(b + 1/b) by quadrature on L*"""
    b = sqrt(x)
    t = -2j * pi * x
    Pfac = exp(pi ** 2 / (12 * t) + t / 6) / (sqrt(2) * b)
    q60 = exp(2j * pi * x / 60)
    return 2j * Pfac * matrix([q60 ** 11 * direct(x, 1, 0, wt=1), q60 ** 29 * direct(x, 1 + x, 0, wt=1)])


err = err2 = mpf(0)
MK = {}
for x in [mpc(mpf(6) / 10, -half), mpc(mpf(2) / 10, -mpf(8) / 10), mpc(-mpf(3) / 10, -mpf(7) / 10)]:
    Y4 = Ysegment(4 * x)
    T4 = J0 * ThetaAB(4 * x)                      # (Theta_B, Theta_A)(4x)
    low = c0_(x) * S * ThetaAB(-1 / x)
    err = max(err, nrm(2 * K0 * Pi(4 * x) - ThetaAB(4 * x) - 2 * K0 * Y4), nrm(2 * K0 * J0 * Y4 - low))
    MK[x] = Mkernel(x)
    err2 = max(err2, nrm(MK[x] - 2 * K0 * J0 * Pi(4 * x)), nrm(MK[x] - T4 - low))
report('Lemma 8.2 (iii): Pi(4x) = E(4x) + Y(4x) and 2 kappa_0 J0 Y(4x) = c0 S ThetaAB(-1/x), three x', err)
report('Lemma 8.2 (ii), (iii) and Theorem 10.2 below the axis: M(x) from the kernel integrals by quadrature equals '
       '2 kappa_0 J0 Pi(4x) and (Theta_B, Theta_A)(4x) + c0 S ThetaAB(-1/x), three x', err2)

err = mpf(0)
for x in [mpc(mpf(4) / 10, half), mpc(-mpf(3) / 10, mpf(6) / 10)]:
    # above the axis: M = 2 c0 S Phihat - Psihat from the q-series ([I, Theorem 2.6 (ii)]) against 2 kappa_0 J0 Pi(4x)
    q = exp(2j * pi * x)
    p = exp(-1j * pi / x)
    f0, f1 = phis(-p)
    Phihat = matrix([exp(1j * pi / (120 * x)) * f0, exp(49j * pi / (120 * x)) * f1])
    psi0 = sum(q ** ((n + 1) * (n + 2) // 2) * qp(-q, q, n) for n in range(0, 300))
    psi1 = sum(q ** (n * (n + 1) // 2) * qp(-q, q, n) for n in range(0, 300))
    Psihat = matrix([2 * exp(2j * pi * x * 11 / 60) * psi1, 2 * exp(-2j * pi * x / 60) * psi0])
    err = max(err, nrm(2 * c0_(x) * S * Phihat - Psihat - 2 * K0 * J0 * Pi(4 * x)))
report('Lemma 8.2 (ii) above the axis: M from the q-series of psi, phi equals 2 kappa_0 J0 Pi(4x), two x', err)

err = mpf(0)
for u in [mpc(mpf(2) / 10, mpf(9) / 10), mpc(-mpf(3) / 10, mpf(11) / 10)]:
    err = max(err, nrm(Xi(u) - c_(u) * S * J0 * Xi(-1 / u) + 3 * K0 * J0 * Pi(2 * u)))
report('(9.1) with Theorem 9.1 (i): the law of chi_0, chi_1 from the q-series, N_chi = -3 kappa_0 J0 Pi(2u), two u', err)
err = mpf(0)
G = lambda v: -mpf(3) / 2 * J0 * ThetaAB(2 * v)
for u in [mpc(half, -mpf(6) / 10), mpc(-mpf(4) / 10, -mpf(9) / 10)]:
    err = max(err, nrm(G(u) - c_(u) * S * J0 * G(-1 / u) + 3 * K0 * J0 * Pi(2 * u)))
report('Theorem 9.1 (ii): -(3/2)(Theta_B, Theta_A)(2u) satisfies the continued law, two u', err)

print('--- Sections 11 to 13')
x = mpc(mpf(3) / 10, -mpf(8) / 10)
c = mpc(mpf(37) / 100, mpf(2) / 10)
Qp = lambda al: exp(-2j * pi * x * al)
report('Lemma 11.2 (i), (ii): the two rules of mu',
       abs(mu(c, x) + mu(c + 1, x) - gam(c, x))
       + abs(mu(c + x, x) - Qp(half) * exp(-2j * pi * c) * mu(c, x) - 1j * Qp(mpf(3) / 8) * exp(-1j * pi * c)))
cr = mpf(3) / 10
report('Lemma 11.2 (v): mu(c) as a period integral with the characteristic c - 1/2',
       abs(mu(cr, x) - exp(-1j * pi / 4) * quad(lambda yy: vartheta(cr - half, 1j * yy) * (1j * yy - x) ** (-half) * 1j,
                                                 YPTS)))

cases = [(mpc(mpf(3) / 10, -mpf(8) / 10), mpc(mpf(37) / 100, 0), 'y = -q'),
         (mpc(-half, -mpf(6) / 10), mpc(mpf(2) / 10, mpf(1) / 10), 'y = -q'),
         (mpc(mpf(3) / 10, -mpf(8) / 10), mpc(mpf(37) / 100, 0), 'y = -q^{1/2}'),
         (mpc(mpf(3) / 10, -mpf(8) / 10), mpc(mpf(1) / 10, mpf(2) / 10), 'generic y')]
errI = errJ = mpf(0)
for x, a, kind in cases:
    c0 = {'y = -q': mpc(0), 'y = -q^{1/2}': -x / 2, 'generic y': mpc(mpf(21) / 100, mpf(13) / 100)}[kind]
    B = Below(x, c0)
    errI = max(errI, abs(direct(x, a, 0) - B.I(a)))
    errJ = max(errJ, abs(direct(x, a - c0, B.eta(), wt=B.wt) - B.J(a)))
report('Theorem 12.1 (i): the state integral below the axis, four points', errI)
report('Theorem 12.1 (ii): the kernel integral below the axis (y = -q twice, y = -q^{1/2}, generic y)', errJ)

x = mpc(mpf(3) / 10, -mpf(8) / 10)
a = mpc(mpf(1) / 10, mpf(2) / 10)
c0 = mpc(mpf(21) / 100, mpf(13) / 100)
B = Below(x, c0)
a1 = a - c0
z = exp(2j * pi * a)
z1 = exp(2j * pi * a1)
I_a1 = direct(x, a1, 0)
I_ah = direct(x, a + half, 0)
Cpp = lambda t: B.C(t, True)
Epp = lambda t: B.E(t, True)
r0 = B.rhat0(a1)
V = B.NQ(1 / z1) * (B.E(a1, False) - B.C(a1, False) * Epp(a1) / Cpp(a1) - r0 * Epp(a + half) / Cpp(a + half)) \
    + r0 * (B.Q0(a) - B.NQ(1 / z1) * B.Q1(a + half) / B.NQ(-1 / z))
rhs = B.C(a1, False) / Cpp(a1) * I_a1 + r0 * B.NQ(1 / z1) / (B.NQ(-1 / z) * Cpp(a + half)) * I_ah + B.b * V
report('Corollary 12.2 (ii): the kernel integral through two state integrals',
       abs(direct(x, a1, B.eta(), wt=B.wt) - rhs))
lhs = Cpp(a) * direct(x, a - 1, 0) + Cpp(a - 1) * direct(x, a, 0)
rhs = B.b * B.NQ(1 / z) * (Cpp(a) * Cpp(a - 1) * gam(a - mpf(3) / 2, x) + Cpp(a) * Epp(a - 1) + Cpp(a - 1) * Epp(a))
report('Corollary 12.2 (iii): neighbouring state integrals', abs(lhs - rhs) / abs(lhs))

err = mpf(0)
for tau in NK:
    Bf = Below(tau, -tau / 2)
    b = sqrt(tau)
    q60 = exp(2j * pi * tau / 60)
    pm = exp(1j * pi / (24 * tau))
    Nform = (1j / b) * pm * matrix([q60 * Bf.J(1 - tau / 2), q60 ** 19 * Bf.J(1 + tau / 2)])
    err = max(err, nrm(Nform - (Thetahat(tau) - c_(tau) * S * Thetahat(-1 / tau)) / 2))
report('Remark 13.3: N(tau) by Theorem 12.1 (ii), with Mordell integrals at half-periods, '
       'equals the false theta form, two tau', err)

print('%d checks, %d passed' % (len(results), sum(results)))
sys.exit(0 if all(results) else 1)
