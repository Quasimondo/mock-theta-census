"""Round 24c: own implementation of the z-family objects of v231/v236/v237/v241 (from the texts only)."""
import mpmath as mp


def e(x):
    return mp.expjpi(2 * mp.mpf(x)) if not isinstance(x, mp.mpc) else mp.exp(2j * mp.pi * x)


def alpha_of(m, a):
    """alpha in (-1/2, 1/2] with alpha = m a mod 1"""
    x = m * mp.mpf(a)
    al = x - mp.floor(x)
    if al > mp.mpf(1) / 2:
        al -= 1
    return al


def saddle(al):
    """w with w^2 + w = e^{-2 pi i alpha}, |w| < 1; X* = -log w; V_alpha(X*)"""
    c = mp.exp(-2j * mp.pi * al)
    if al == mp.mpf(1) / 2:          # the limit of Lemma P302 (a): w = e^{-2 pi i/3}, X* = 2 pi i/3
        w = mp.expjpi(-mp.mpf(2) / 3); X = 2j * mp.pi / 3
        U = -X ** 2 / 2 + mp.polylog(2, -mp.exp(-X)) + mp.pi ** 2 / 12
        return w, X, 2j * mp.pi * al * X + U
    r1 = (-1 + mp.sqrt(1 + 4 * c)) / 2
    r2 = (-1 - mp.sqrt(1 + 4 * c)) / 2
    w = r1 if abs(r1) < abs(r2) else r2
    X = -mp.log(w)
    U = -X ** 2 / 2 + mp.polylog(2, -mp.exp(-X)) + mp.pi ** 2 / 12
    Vs = 2j * mp.pi * al * X + U
    return w, X, Vs


def kappa1(al):
    return mp.re(saddle(al)[2]) / (4 * mp.pi ** 2)


def amp(h, m, z, y):
    """A(h/m; z) = sum_{r<m} zeta^{r(r+1)/2} prod_{k=1}^r z y (1 + zeta^k y)"""
    zeta = e(mp.mpf(h) / m)
    tot = mp.mpc(0); p = mp.mpc(1)
    for r in range(m):
        if r > 0:
            p *= z * y * (1 + zeta ** r * y)
        tot += zeta ** (r * (r + 1) // 2) * p
    return tot


def amp_dz(h, m, z, y):
    """z dA/dz"""
    zeta = e(mp.mpf(h) / m)
    tot = mp.mpc(0); p = mp.mpc(1)
    for r in range(m):
        if r > 0:
            p *= z * y * (1 + zeta ** r * y)
        tot += r * zeta ** (r * (r + 1) // 2) * p
    return tot


def gfac(h, m, y):
    zeta = e(mp.mpf(h) / m)
    g = mp.sqrt(y)
    for rho in range(1, m + 1):
        g *= ((1 + zeta ** rho * y) / (1 + zeta ** rho)) ** (mp.mpf(rho) / m - mp.mpf(1) / 2)
    return g


def lead(h, m, a, t):
    """the leading term of Theorem 241 (a) / 247 (a) and its pieces"""
    al = alpha_of(m, a)
    w, X, Vs = saddle(al)
    y = mp.exp(-X / m)
    beta = (1 + 2 * w) / (1 + w)
    z = e(a)
    A = amp(h, m, z, y)
    g = gfac(h, m, y)
    L = (2 * mp.pi / (m ** 2 * t * beta)) ** 0.5 * mp.exp(Vs / (m ** 2 * t)) * g * A
    return dict(L=L, A=A, g=g, w=w, X=X, Vs=Vs, y=y, beta=beta, al=al)


def Fser(z, q, tol_digits):
    """F(z; q) = sum z^n q^{n(n+1)/2} (-q; q)_n; summed until the terms fall 10^-tol below the largest, past the peak"""
    tot = mp.mpc(0); t_ = mp.mpc(1); n = 0; big = mp.mpf(0); qn = mp.mpc(1)
    eps = mp.mpf(10) ** (-tol_digits)
    while True:
        tot += t_
        a = abs(t_)
        if a > big:
            big = a
        elif n > 50 and a < big * eps:
            break
        n += 1
        qn *= q                     # q^n
        t_ *= z * qn * (1 + qn)     # z q^n (1 + q^n)
    return tot, n


def f1ser(z, q, tol_digits):
    """f1(z; q) = sum z^{-n} q^{n^2+n} / (-q; q)_n"""
    tot = mp.mpc(0); t_ = mp.mpc(1); n = 0; big = mp.mpf(0); qn = mp.mpc(1)
    eps = mp.mpf(10) ** (-tol_digits)
    while True:
        tot += t_
        a = abs(t_)
        if a > big:
            big = a
        elif n > 50 and a < big * eps:
            break
        n += 1
        qn *= q
        t_ *= qn * qn / (z * (1 + qn))
    return tot, n


def Fm(z, zeta, m):
    """F_[m](z; zeta): the first m terms at q = zeta"""
    tot = mp.mpc(0); t_ = mp.mpc(1); qn = mp.mpc(1)
    for n in range(m):
        tot += t_
        qn *= zeta
        t_ *= z * qn * (1 + qn)
    return tot


def amp_dz_total(h, m, z, y, beta):
    """z dA/dz along the saddle branch: explicit z-dependence plus y = y(z) with (z/y) dy/dz = -1/beta (v237)"""
    zeta = e(mp.mpf(h) / m)
    tot = mp.mpc(0); p = mp.mpc(1); s = mp.mpc(0)
    for r in range(m):
        if r > 0:
            p *= z * y * (1 + zeta ** r * y)
            s += 1 / y + zeta ** r / (1 + zeta ** r * y)
        tot += zeta ** (r * (r + 1) // 2) * p * (r + s * (-y / beta))
    return tot
