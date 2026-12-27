"""Checks for Sections 6 and 7 of 'The size of Cohen's function sigma(q) at roots of unity'.

Runs without arguments (Python 3 with mpmath).  Own code.  The integrals over Cohen's Maass form
take most of the time (several minutes).

A  the objects: sigma, sigma* as q-series (both forms), T(n), (C3): sigma(zeta) = -sigma*(1/zeta)
B  Lemma 6.2: the constants of the integral formula, for single Fourier modes
C  Lemma 6.3 and Proposition 6.4: f(-1/(2z)) + sqrt2 z f(-z) = H(z) at complex z, and with conj f(x) at rational x
D  Proposition 6.5 (the bound) and Remark 6.6 (ii) (the L-values)
E  Theorem 7.1, Corollary 7.2, Remark 7.3 (i): sigma(e(-h/N)) against the formula, h = 1..7, N odd and even
F  Lemma 6.1: f(z) -> f(x) along paths with |Re(z - x)| = C (Im z)^2, from both half-planes
G  the sign in the proof of Lemma 6.3: r_{Wz}(W tau) = sqrt2 z r_z(tau) for Re tau < Re z
H  Section 8: the two functional equations Lambda(s) = 2^(1/2-s) Lambda(1-s) and the values at
   negative integers in the form of Andrews, Jimenez-Urroz and Ono
"""
import sys
from fractions import Fraction as Fr
from math import gcd, factorial
from mpmath import mp, mpf, mpc, exp, pi, sqrt, besselk, quad, nstr, conj, gamma

FAIL = []
def check(name, ok, info=''):
    print(('  ok    ' if ok else '  FAIL  ') + name + ('   ' + info if info else ''))
    if not ok:
        FAIL.append(name)
def e(x):
    return exp(2j * pi * x)

# ------------------------------------------------------------------ q-series
NQ = 60
def pmul(a, b):
    c = [0] * NQ
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= NQ:
                    break
                c[i + j] += x * y
    return c
def sigma_series():
    # second form: 1 + sum (-1)^n q^{n+1} (q;q)_n
    tot = [0] * NQ; tot[0] = 1
    poch = [1] + [0] * (NQ - 1)
    for n in range(NQ):
        for i in range(NQ - n - 1):
            tot[i + n + 1] += (-1) ** n * poch[i]
        f = [0] * NQ; f[0] = 1
        if n + 1 < NQ:
            f[n + 1] = -1
        poch = pmul(poch, f)
    return tot
def sigma_series_first():
    # first form: sum q^{n(n+1)/2}/(-q;q)_n
    tot = [0] * NQ
    inv = [1] + [0] * (NQ - 1)          # 1/(-q;q)_n
    n = 0
    while n * (n + 1) // 2 < NQ:
        sh = n * (n + 1) // 2
        for i in range(NQ - sh):
            tot[i + sh] += inv[i]
        n += 1
        g = [(-1) ** (k // n) if k % n == 0 else 0 for k in range(NQ)]   # 1/(1+q^n)
        inv = pmul(inv, g)
    return tot
def sigmastar_series():
    # second form: -2 sum q^{n+1} (q^2;q^2)_n
    tot = [0] * NQ
    poch = [1] + [0] * (NQ - 1)
    for n in range(NQ):
        for i in range(NQ - n - 1):
            tot[i + n + 1] += -2 * poch[i]
        f = [0] * NQ; f[0] = 1
        if 2 * (n + 1) < NQ:
            f[2 * (n + 1)] = -1
        poch = pmul(poch, f)
    return tot
def sigmastar_series_first():
    # first form: 2 sum_{n>=1} (-1)^n q^{n^2}/(q;q^2)_n
    tot = [0] * NQ
    inv = [1] + [0] * (NQ - 1)
    n = 1
    while n * n < NQ:
        g = [1 if k % (2 * n - 1) == 0 else 0 for k in range(NQ)]   # 1/(1-q^{2n-1})
        inv = pmul(inv, g)
        for i in range(NQ - n * n):
            tot[i + n * n] += 2 * (-1) ** n * inv[i]
        n += 1
    return tot

S = sigma_series(); SS = sigmastar_series()
T = {}
for m in range(NQ):
    if S[m]:
        T[24 * m + 1] = S[m]
    if m >= 1 and SS[m]:
        T[1 - 24 * m] = SS[m]

TU = [(n, c) for n, c in sorted(T.items()) if abs(n) < 500]

def f_half(z):
    """f on the two half-planes from the Fourier series."""
    if z.imag > 0:
        return sum(c * exp(1j * pi * n * z / 12) for n, c in T.items() if n > 0)
    return -sum(c * exp(1j * pi * n * z / 12) for n, c in T.items() if n < 0)

def sigma_root(p, q):
    z = e(mpf(p) / q); tot = mpc(0); poch = mpc(1); zp = mpc(1)
    for n in range(q):
        tot += (-1) ** n * poch
        zp *= z; poch *= 1 - zp
    return 2 * tot
def sigmastar_root(p, q):
    z = e(mpf(p) / q); tot = mpc(0); poch = mpc(1)
    for n in range(q):
        tot += -2 * z ** (n + 1) * poch
        poch *= 1 - z ** (2 * (n + 1))
    return tot
def f_rat(x):
    x = Fr(x)
    return e(mpf(x.numerator) / x.denominator / 24) * sigma_root(x.numerator % x.denominator, x.denominator)

# ------------------------------------------------------------------ u on the imaginary axis
_UC = {}
def u_axis(t):
    key = (mp.prec, t)
    if key not in _UC:
        _UC[key] = _u_axis(t)
    return _UC[key]
def _u_axis(t):
    """(u(it), u_x(it)/i); for t < 1/sqrt2 through u(it) = u(i/(2t)), u_x(it) = u_x(i/(2t))/(2t^2)."""
    if t < mpf(1) / sqrt(2):
        a, b = u_axis(1 / (2 * t))
        return a, b / (2 * t * t)
    st = sqrt(t); a = mpf(0); b = mpf(0)
    for n, c in TU:
        k = besselk(0, pi * abs(n) * t / 12)
        a += c * k; b += c * (pi * n / 12) * k
    return st * a, st * b
def u_full(tau):
    x, y = tau.real, tau.imag
    return sqrt(y) * sum(c * besselk(0, pi * abs(n) * y / 12) * exp(1j * pi * n * x / 12) for n, c in T.items())
def H(z):
    z = mpc(z)
    def g(t):
        a, b = u_axis(t)
        w = sqrt(z * z + t * t)
        return sqrt(t) / w * b - 1j * z * sqrt(t) / w ** 3 * a
    # u(it) decays only like e^{-pi t/12}: the range must go far out (at t = 40 it is still 3e-5)
    return sqrt(2) * z / pi * quad(g, [0, mpf(1) / 4, mpf(1) / sqrt(2), 2, 8, 40, 120, 400])

def sigma_hat(J):
    def ser_exp(c):
        return [Fr(c) ** j / factorial(j) for j in range(J)]
    def mul(a, b):
        c = [Fr(0)] * J
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if i + j >= J:
                        break
                    c[i + j] += x * y
        return c
    tot = [Fr(0)] * J; term = [Fr(1)] + [Fr(0)] * (J - 1)
    for m in range(J + 1):
        for j in range(J):
            tot[j] += 2 * (-1) ** m * term[j]
        fct = [-x for x in ser_exp(-(m + 1))]; fct[0] += 1
        term = mul(term, fct)
    fh = mul(tot, ser_exp(Fr(-1, 24)))
    return tot, fh

def part_FGH():
    print('F. Lemma 6.1: continuity of f at rational points along curved paths')
    mp.dps = 25
    def f_up(z):
        q = e(z); tot = mpc(1); poch = mpc(1); qp = mpc(1); n = 0
        while True:
            qp *= q
            term = (-1) ** n * qp * poch
            tot += term; poch *= 1 - qp; n += 1
            if abs(qp) < mpf(10) ** -28 or abs(poch) < mpf(10) ** -32:
                break
        return e(z / 24) * tot
    def f_low(z):
        Q = e(-z); tot = mpc(0); poch = mpc(1); Qp = mpc(1); n = 0
        while True:
            Qp *= Q
            tot += -2 * Qp * poch; poch *= 1 - Qp * Qp; n += 1
            if abs(Qp) < mpf(10) ** -28 or abs(poch) < mpf(10) ** -32:
                break
        return -e(z / 24) * tot
    # the lemma is for Re s <= s_0 of the order 1/(4k^2): eta must be small against 1/k^2
    ok = True; worst = mpf(0)
    for x in (Fr(1, 3), Fr(2, 5), Fr(3, 4), Fr(1, 2)):
        fx = f_rat(x); xr = mpf(x.numerator) / x.denominator
        for C in (0, 500, -500):
            for sgn, fun in ((1, f_up), (-1, f_low)):
                errs = [abs(fun(mpc(xr + C * eta * eta, sgn * eta)) - fx) for eta in (mpf('0.0004'), mpf('0.0001'))]
                worst = max(worst, errs[1] / mpf('0.0001'))
                if not (errs[1] < errs[0] * 0.4 and errs[0] < 1):
                    ok = False
    check('|f(z) - f(x)| = O(Im z) for z = x + C eta^2 +- i eta, C = 0, 500, -500, at x = 1/3, 2/5, 3/4, 1/2 (eta = 4e-4, 1e-4)', ok,
          'largest error/eta at eta = 1e-4: %s' % nstr(worst, 4))

    print('G. The branch of r_z and the sign in the proof of Lemma 6.3')
    def r(z, tau):
        """the branch on the upper half-plane without the vertical segment below z, positive above z"""
        return sqrt(tau.imag) / (exp(1j * pi / 4) * sqrt(-1j * (tau - z)) * sqrt(conj(tau) - z))
    import random
    random.seed(11)
    W = lambda t: -1 / (2 * t)
    w1 = w2 = mpf(0); inside = outside = bad = 0
    for _ in range(600):
        z = mpc(random.uniform(0.1, 2), random.uniform(0.05, 2))
        w1 = max(w1, abs(r(z, z + 1j * random.uniform(0.1, 3)).imag))
        tau = mpc(random.uniform(-3, 1) * z.real, random.uniform(0.02, 3))
        w2 = max(w2, abs(r(W(z), W(tau)) / (sqrt(2) * z * r(z, tau)) - 1))
        # the region of the proof: Re tau > Re z inside the circle through 0, z, p = |z|^2/Re z
        pp = abs(z) ** 2 / z.real
        tau = mpc(random.uniform(z.real - 0.3 * pp, 1.3 * pp), random.uniform(0.001, 0.7 * pp))
        d1 = tau.real - z.real; d2 = pp / 2 - abs(tau - pp / 2)
        if abs(d1) < mpf(10) ** -3 or abs(d2) < mpf(10) ** -3:
            continue
        q = r(W(z), W(tau)) / (sqrt(2) * z * r(z, tau))
        if d1 > 0 and d2 > 0:
            inside += 1; bad += 0 if abs(q + 1) < mpf(10) ** -15 else 1
        else:
            outside += 1; bad += 0 if abs(q - 1) < mpf(10) ** -15 else 1
    check('r_z > 0 above z; r_{Wz}(W tau) = +sqrt2 z r_z(tau) at 600 random (z, tau) with Re tau < Re z', w1 < mpf(10) ** -20 and w2 < mpf(10) ** -18,
          'worst %s' % nstr(w2, 3))
    check('the sign is -1 exactly in the region of the proof (Re tau > Re z inside the circle through 0, z, p)', bad == 0 and inside > 50 and outside > 50,
          '%d points inside, %d outside' % (inside, outside))

    print('H. Section 8: functional equations and the values at negative integers')
    mp.dps = 22
    nodes = [0, mpf(1) / 4, mpf(1) / sqrt(2), 2, 8, 40, 120, 400]
    Lev = lambda s: quad(lambda t: u_axis(t)[0] * t ** (s - mpf(3) / 2), nodes)
    Lod = lambda s: quad(lambda t: u_axis(t)[1] * t ** (s - mpf(1) / 2), nodes)
    wv = mpf(0)
    for s in (mpc(0.3, 0.7), mpf('2.5')):
        wv = max(wv, abs(Lev(s) / (2 ** (mpf(1) / 2 - s) * Lev(1 - s)) - 1), abs(Lod(s) / (2 ** (mpf(1) / 2 - s) * Lod(1 - s)) - 1))
    check('Lambda_ev(s) = 2^(1/2-s) Lambda_ev(1-s) and the same for Lambda_odd, at s = 0.3 + 0.7i and 2.5', wv < mpf(10) ** -12, 'worst %s' % nstr(wv, 3))
    # for s > 1 the Mellin transforms are the Dirichlet series with their Gamma factors
    wv = mpf(0)
    for s in (3, 4):
        Le = sum(c / mpf(abs(n)) ** s for n, c in T.items()); Lo = sum((1 if n > 0 else -1) * c / mpf(abs(n)) ** s for n, c in T.items())
        wv = max(wv, abs(Lev(s) / (2 ** (s - 2) * (12 / pi) ** s * gamma(mpf(s) / 2) ** 2 * Le) - 1),
                 abs(Lod(s) / (2 ** (s - 1) * (12 / pi) ** s * gamma(mpf(s + 1) / 2) ** 2 * Lo) - 1))
    check('Lambda_ev(s), Lambda_odd(s) are the Dirichlet series with the Gamma factors of Section 8, s = 3, 4', wv < mpf(10) ** -7, 'worst %s (series cut at |n| < %d)' % (nstr(wv, 3), 24 * NQ))
    sh, fh = sigma_hat(6)
    fm = [mpf(x.numerator) / x.denominator for x in fh]
    wv = mpf(0)
    for k in (0, 1):
        # L_ev(-2k-1) = 2 L^-(-2k-1),  L_odd(-2k) = -2 L^-(-2k),  L^-(-m) = -24^m m! f^_m
        m = 2 * k + 1
        Lminus = -mpf(24) ** m * factorial(m) * fm[m]
        want = 2 ** (-m - 2) * (12 / pi) ** (-m) * gamma(-mpf(m) / 2) ** 2 * (2 * Lminus)
        wv = max(wv, abs(Lev(-m) / want - 1))
        m = 2 * k
        Lminus = -mpf(24) ** m * factorial(m) * fm[m]
        want = 2 ** (-m - 1) * (12 / pi) ** (-m) * gamma(mpf(1 - m) / 2) ** 2 * (-2 * Lminus)
        wv = max(wv, abs(Lod(-m) / want - 1))
    check('the values at 0, -1, -2, -3 from the Mellin integrals: f^_m = -L^-(-m)/(24^m m!), m = 0..3', wv < mpf(10) ** -12, 'worst %s' % nstr(wv, 3))

def main():
    mp.dps = 30
    print('A. The objects')
    check('the two series for sigma agree to q^%d' % (NQ - 1), S == sigma_series_first())
    check('the two series for sigma* agree to q^%d' % (NQ - 1), SS == sigmastar_series_first())
    check('T(1) = 1, T(-23) = -2, T(n) = 0 for 1 < |n| < 23; sigma = 1 + q - q^2 + 2q^3 - ...',
          T.get(1) == 1 and T.get(-23) == -2 and S[:4] == [1, 1, -1, 2])
    wv = mpf(0)
    for q in range(1, 13):
        for p in range(q):
            if gcd(p, q) == 1:
                wv = max(wv, abs(sigma_root(p, q) + sigmastar_root(-p % q, q)))
    check('sigma(zeta) = -sigma*(1/zeta) at all roots of order <= 12 (C3)', wv < mpf(10) ** -25, nstr(wv, 3))
    check('sigma(1) = 2, sigma(-1) = -2, sigma(i) = -4 - 2i', abs(sigma_root(0, 1) - 2) + abs(sigma_root(1, 2) + 2) + abs(sigma_root(1, 4) - (-4 - 2j)) < mpf(10) ** -25)

    mp.dps = 22
    print('B. Lemma 6.2: the constant of the integral formula, for one Fourier mode sqrt(y) K_0(alpha y) e^{i eps alpha x}')
    from mpmath import besselk as BK
    wv = mpf(0)
    for alpha in (mpf('0.26'), mpf(1), mpf('3.5')):
        for y0 in (mpf('0.4'), mpf(2)):
            for eps in (1, -1):
                def g(s2, alpha=alpha, y0=y0, eps=eps):
                    y = y0 + s2 * s2                      # y - y0 = s^2 removes the 1/sqrt end point
                    u = sqrt(y) * BK(0, alpha * y)
                    du = BK(0, alpha * y) / (2 * sqrt(y)) - alpha * sqrt(y) * BK(1, alpha * y)
                    br = -(eps * alpha * u - du) / 2 + (y0 - y) / (4 * y * (y + y0)) * u
                    return br * sqrt(y / (y + y0)) * 2      # sqrt(y/(y^2-y0^2)) dy = sqrt(y/(y+y0)) * 2 ds
                val = -2 / pi * quad(g, [0, 0.5, 2, 6, 20])
                want = exp(-alpha * y0) if eps == 1 else 0
                wv = max(wv, abs(val - want))
    check('-(2/pi) int_{iy0}^{i inf} [u_mode, r_{iy0}] = e^{-alpha y0} for eps = +1 and 0 for eps = -1 (12 cases)', wv < mpf(10) ** -14, 'worst %s' % nstr(wv, 3))

    print('C. Lemma 6.3 and Proposition 6.4')
    wv = mpf(0)
    # points with |Im z| and |Im(-1/(2z))| at least 0.2, so that the Fourier series of f (|n| < 1440) have converged
    for z in (mpc(0.8, 0.6), mpc(1.2, 0.9), mpc(0.4, 1.1), mpc(0.5, 0.5), mpc(0.9, -0.5), mpc(0.6, -0.8)):
        lhs = f_half(-1 / (2 * z)) + sqrt(2) * z * f_half(-z)
        wv = max(wv, abs(lhs - H(z)))
    check('Lemma 6.3 at six complex z with Re z > 0 (both half-planes)', wv < mpf(10) ** -13, 'worst %s' % nstr(wv, 3))
    wv = mpf(0); rows = []
    for x in (Fr(1), Fr(1, 2), Fr(3, 2), Fr(2), Fr(5, 3), Fr(7, 2), Fr(4, 5), Fr(11, 6), Fr(9, 2)):
        lhs = f_rat(-1 / (2 * x)) + sqrt(2) * mpf(x.numerator) / x.denominator * conj(f_rat(x))
        d = abs(lhs - H(mpf(x.numerator) / x.denominator)); wv = max(wv, d)
    check('Proposition 6.4 at nine rationals x: f(-1/(2x)) + sqrt2 x conj f(x) = H(x)', wv < mpf(10) ** -13, 'worst %s' % nstr(wv, 3))

    print('D. Proposition 6.5 and Remark 6.6 (ii)')
    J = 14
    sh, fh = sigma_hat(J)
    check('f^ = 2 - (25/12) t + (2929/576) t^2 - (769033/41472) t^3', fh[:4] == [Fr(2), Fr(-25, 12), Fr(2929, 576), Fr(-769033, 41472)])
    ok = True
    for x in (mpf(6), mpf(12), mpf(25)):
        Hx = H(x)
        for K in (1, 2, 3):
            approx = sum(mpf(fh[m].numerator) / fh[m].denominator * (1j * pi / x) ** m for m in range(2 * K))
            Lab = lambda s: sum(abs(c) / mpf(abs(n)) ** s for n, c in T.items())
            bound = sqrt(2) * factorial(2 * K) * (12 / (pi * x)) ** (2 * K) * 12 / pi ** 2 * (Lab(2 * K + 1) + 12 * (2 * K + 1) / (pi * x) * Lab(2 * K + 2))
            if not abs(Hx - approx) <= bound:
                ok = False
            last = (x, K, abs(Hx - approx), bound)
    check('Proposition 6.5: |H(x) - f^_{2K}(pi i/x)| <= the bound, x = 6, 12, 25, K = 1, 2, 3', ok,
          'e.g. x = 25, K = 3: %s <= %s' % (nstr(last[2], 3), nstr(last[3], 3)))
    wv = mpf(0)
    for k in range(1, 5):
        Lodd = sum((1 if n > 0 else -1) * c / mpf(abs(n)) ** (2 * k + 1) for n, c in T.items())
        Leven = sum(c / mpf(abs(n)) ** (2 * k + 2) for n, c in T.items())
        f2k = mpf(fh[2 * k].numerator) / fh[2 * k].denominator
        f2k1 = mpf(fh[2 * k + 1].numerator) / fh[2 * k + 1].denominator
        wv = max(wv, abs(Lodd / (pi ** (4 * k + 2) / (sqrt(2) * mpf(12) ** (2 * k + 1) * factorial(2 * k)) * f2k) - 1),
                 abs(Leven / (-pi ** (4 * k + 4) / (sqrt(2) * mpf(12) ** (2 * k + 2) * factorial(2 * k + 1)) * f2k1) - 1))
    check('Remark 6.6 (ii): L_odd(2k+1), L_ev(2k+2) from the coefficients of f^, k = 1..4 (Dirichlet series cut at |n| < %d)' % (24 * NQ),
          wv < mpf(10) ** -6, 'worst relative difference %s' % nstr(wv, 3))

    print('E. Theorem 7.1: sigma(e(-h/N)) against the formula with J terms; N^J/h^J times the error')
    sh, fh = sigma_hat(8)
    ok = True
    print('        h      N     r   |main|/N      J=0        J=2        J=4        J=6')
    for h, Ns in ((1, (41, 201, 1001, 400)), (2, (41, 201, 1001)), (3, (40, 200, 1001, 2000)), (4, (201, 1001)), (5, (42, 202, 1001)), (6, (205, 1001)), (7, (200, 1001))):
        for N in Ns:
            if gcd(h, N) != 1:
                continue
            mp.dps = int(0.08 * N) + 40
            r = N % (2 * h)
            sig = sigma_root(-h % N, N)
            main_term = -mpf(N) / (h * sqrt(2)) * conj(f_rat(Fr(r, 2 * h))) * e(-mpf(N - r) / (48 * h) + mpf(h) / (24 * N))
            tau = 2j * pi * h / N
            row = []
            for J in (0, 2, 4, 6):
                d = sig - main_term - sum(mpf(sh[j].numerator) / sh[j].denominator * tau ** j for j in range(J))
                row.append(abs(d) * (mpf(N) / h) ** J)
            lim = [abs(mpf(sh[J].numerator) / sh[J].denominator) * (2 * pi) ** J for J in (0, 2, 4, 6)]
            if N >= 300 * h and not all(abs(row[i] / lim[i] - 1) < (0.03 if i < 3 else 0.06) for i in range(4)):
                ok = False
            print('   %6d %6d %5d   %8s ' % (h, N, r, nstr(abs(main_term) / N, 6)) + ' '.join('%10s' % nstr(v, 5) for v in row))
    print('    limit                              ' + ' '.join('%10s' % nstr(v, 5) for v in lim) + '   (= |s_J| (2 pi)^J)')
    check('for N >= 300 h the scaled error is within 3 per cent of |s_J| (2 pi)^J for J = 0, 2, 4 and within 6 per cent for J = 6', ok)
    mp.dps = int(0.08 * 1001) + 40
    v1 = abs(sigma_root(-1 % 1001, 1001) - (sqrt(2) * 1001 * e(-mpf(1001) / 48 + mpf(1) / (24 * 1001)) + 2))
    check('Corollary 7.2, odd N: sigma(e(-1/N)) = +sqrt2 N e(-N/48 + 1/(24N)) + 2 + O(1/N) at N = 1001', v1 < 0.02, nstr(v1, 3))
    mp.dps = 30
    c2 = max(abs(abs(f_rat(Fr(r, 4))) / (2 * sqrt(2)) - sqrt(mpf(5) / 2)) for r in (1, 3))
    c3e = max(abs(abs(f_rat(Fr(r, 6))) / (3 * sqrt(2)) - sqrt(mpf(14)) / 3) for r in (2, 4))
    c3o = max(abs(abs(f_rat(Fr(r, 6))) / (3 * sqrt(2)) - sqrt(mpf(26)) / 3) for r in (1, 5))
    check('Remark 7.3 (i): the main term over N is sqrt(5/2) for h = 2, sqrt(14)/3 and sqrt(26)/3 for h = 3', c2 + c3e + c3o < mpf(10) ** -25)
    part_FGH()

    print()
    print('ALL CHECKS PASSED' if not FAIL else 'FAILED: ' + '; '.join(FAIL))
    return 0 if not FAIL else 1

if __name__ == '__main__':
    sys.exit(main())
