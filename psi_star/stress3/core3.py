"""core3: own implementation for the third stress test (matrix chapter, addenda v30-v33).

Nothing here is imported from psi_star/v*/ (common.py, fad.py, frames.py, smat.py, cocy.py, words.py
are not used).  Conventions (v30): b = sqrt(x) principal, q^al = e^{2 pi i x al}, p^al = e^{-pi i al/x},
zeta = e^{pi i a}, z = zeta^2, zt = e^{pi i a/x}, T = p zt^2 = e^{pi i (2a-1)/x}.

State integrals on the line e^{-i d} R, d = (90 deg - |arg b|)/2 (v30 Lemma E), trapezoid rule on a
common grid shared by all six integrals of S (the integrand depends on u only through e^{2 pi u y}).
Phi_b by the product formula, at b for Im x > 0 and at 1/b (x -> 1/x) for Im x < 0 (Phi_b = Phi_{1/b});
for s > 0 on the line the inversion relation 1/Phi_b(y) = Phi_b(-y) e^{-pi i y^2} / Phi_b(0)^2 is used,
so that every product has factors of modulus <= 1.  Real x is not supported (the products diverge).
"""
import mpmath as mp
from mpmath import mpf, mpc

PI = mp.pi
I = mpc(0, 1)


def setdps(d):
    mp.mp.dps = d


def ex(z):
    return mp.exp(z)


def qpow(x, al):
    return mp.exp(2 * PI * I * x * al)


def ppow(x, al):
    return mp.exp(-PI * I * al / x)


def sqrtp(x):
    return mp.sqrt(mpc(x))


# ------------------------------------------------------------------ Phi_b and the line (python-flint inside)
import flint
from flint import acb, arb


def to_acb(z):
    z = mpc(z)
    n = mp.mp.dps + 10
    return acb(arb(mp.nstr(mp.re(z), n)), arb(mp.nstr(mp.im(z), n)))


def to_mpc(z):
    n = mp.mp.dps + 10
    return mpc(mp.mpf(z.real.mid().str(n, radius=False)), mp.mpf(z.imag.mid().str(n, radius=False)))


def auto_dfrac(x):
    """line angle d = dfrac (90 deg - |arg b|): the bisector (v30) unless the gap is small, then steeper."""
    gap = PI / 2 - abs(mp.arg(sqrtp(x)))
    return mpf(0.5) if gap > PI * 40 / 180 else mpf(0.85)


class Line:
    """Grid on e^{-i d} R for modulus x, with G_k = h e^{-i d} e^{-pi i y^2} / Phi_b(y_k) and the kernel.
    All arithmetic in python-flint (acb) at the current mpmath precision + 20 bits."""

    def __init__(self, x, umax=3.0, dps=None, hfac=1.0, dline=None, Rextra=0.0, dfrac=None):
        x = mpc(x)
        if mp.im(x) == 0:
            raise ValueError("real modulus not supported")
        flint.ctx.prec = mp.mp.prec + 20
        self.x = x
        b = sqrtp(x)
        self.b = b
        beta = mp.arg(b)
        if dfrac is None:
            dfrac = auto_dfrac(x)
        d = (PI / 2 - abs(beta)) * dfrac if dline is None else mpf(dline)
        self.d = d
        eps = mpf(10) ** (-(mp.mp.dps + 6))
        self.eps = eps
        if mp.im(x) > 0:
            bb, xx = b, x
        else:
            bb, xx = 1 / b, 1 / x
        self.bb, self.xx = bb, xx
        q = mp.exp(2 * PI * I * xx)
        p = mp.exp(-PI * I / xx)
        qc = []
        c = mp.exp(PI * I * xx)
        while abs(c) > eps:
            qc.append(c)
            c *= q
            if len(qc) > 200000:
                raise RuntimeError("q too close to the unit circle")
        pc = []
        c = p
        p2 = p * p
        while abs(c) > eps:
            pc.append(c)
            c *= p2
            if len(pc) > 200000:
                raise RuntimeError("p too close to the unit circle")
        self.nq, self.np_ = len(qc), len(pc)
        self.phi0sq = mp.exp(PI * I * (x + 1 / x) / 12)
        rot = mp.exp(I * d)
        dist = mpf(10)
        for m in range(4):
            for n in range(4):
                y0 = -I * ((m + mpf(1) / 2) * b + (n + mpf(1) / 2) / b)
                for yy in (y0, -y0):
                    dist = min(dist, abs(mp.im(yy * rot)))
        for n in range(-4, 4):
            yy = I * b * (n + mpf(1) / 2)
            dist = min(dist, abs(mp.im(yy * rot)))
        self.dist = dist
        L = (mp.mp.dps + 8) * mp.log(10) + 2 * PI * umax * dist
        h = 2 * PI * (mpf(0.8) * dist) / L / hfac
        sg = mp.sin(2 * d)
        lo = (mp.mp.dps + 10) * mp.log(10)
        R = (2 * PI * umax + mp.sqrt((2 * PI * umax) ** 2 + 4 * PI * sg * lo)) / (2 * PI * sg) + Rextra
        self.h, self.R = h, R
        N = int(mp.ceil(R / h))
        self.N = N
        em = mp.exp(-I * d)
        self.em = em
        y0 = -N * h * em
        dy = h * em
        self.y0, self.dy = y0, dy
        # flint arrays
        fqc = [to_acb(c) for c in qc]
        fpc = [to_acb(c) for c in pc]
        fy0, fdy = to_acb(y0), to_acb(dy)
        fpi = acb.pi()
        fI = acb(0, 1)
        fbb, fb = to_acb(bb), to_acb(b)
        ys = [fy0 + k * fdy for k in range(2 * N + 1)]
        self.fy = ys

        def prod_at(y):
            e1 = (2 * fpi * fbb * y).exp()
            e2 = (2 * fpi * y / fbb).exp()
            # midpoint arithmetic: complex balls (rectangles) overestimate by up to sqrt(2) per factor
            num = acb(1)
            for i, c in enumerate(fqc):
                num *= 1 + c * e1
                if i & 7 == 7:
                    num = num.mid()
            den = acb(1)
            for i, c in enumerate(fpc):
                den *= 1 + c * e2
                if i & 7 == 7:
                    den = den.mid()
            return num.mid() / den.mid()

        fphi0sq = to_acb(self.phi0sq)
        fh_em = to_acb(h * em)
        G, K = [], []
        for k in range(2 * N + 1):
            y = ys[k]
            g = (-fpi * fI * y * y).exp()
            if k <= N:
                val = fh_em * g / prod_at(y)
            else:
                val = fh_em * g * g * prod_at(-y) / fphi0sq
            G.append(val.mid())
            K.append((1 / (1 + (2 * fpi * y / fb).exp())).mid())
        self.G, self.K = G, K
        self.fpi = fpi

    def phib(self, y):
        """Phi_b(y) on the line, mpmath (for checks)."""
        s = mp.re(y * mp.exp(I * self.d))
        def left(y):
            e1 = mp.exp(2 * PI * self.bb * y)
            e2 = mp.exp(2 * PI * y / self.bb)
            xx = self.xx
            num = mp.qp(-mp.exp(PI * I * xx) * e1, mp.exp(2 * PI * I * xx))
            den = mp.qp(-mp.exp(-PI * I / xx) * e2, mp.exp(-2 * PI * I / xx))
            return num / den
        if s <= 0:
            return left(y)
        return self.phi0sq * mp.exp(PI * I * y * y) / left(-y)

    def _sum(self, u, kern):
        flint.ctx.prec = mp.mp.prec + 20
        fu = to_acb(u)
        tp = 2 * self.fpi * fu
        r = (tp * to_acb(self.dy)).exp()
        acc = acb(0)
        w = acb(0)
        G, K, ys = self.G, self.K, self.fy
        for k in range(len(G)):
            if k % 32 == 0:
                w = (tp * ys[k]).exp()
            if kern:
                acc += G[k] * K[k] * w
            else:
                acc += G[k] * w
            w = (w * r).mid()
        return to_mpc(acc)

    def I(self, u):
        return self._sum(u, False)

    def J(self, u):
        return self._sum(u, True)


# ------------------------------------------------------------------ elementary factors
def Pfac(x):
    b = sqrtp(x)
    return qpow(x, -mpf(1) / 6) * ppow(x, -mpf(1) / 24) / (b * mp.sqrt(2))


def cfac(x):
    return mp.exp(-PI * I / 4) * qpow(x, -mpf(1) / 24) * ppow(x, mpf(1) / 12) / mp.sqrt(2)


def delta(a, x):
    b = sqrtp(x)
    return mp.exp(PI * I / 4) / (2 * b) * qpow(x, -mpf(5) / 24) * ppow(x, mpf(1) / 24) * \
        mp.exp(-PI * I * a - PI * I * a * a / (2 * x))


def detS_formula(a, x):
    return -(I / (2 * x)) * qpow(x, -mpf(7) / 6) * ppow(x, mpf(7) / 12) * \
        mp.exp(-3 * PI * I * a + PI * I * a / x - PI * I * a * a / x)


def lam_formula(a, x):
    xp = x / (1 + 2 * x)
    ap = a / (1 + 2 * x)
    return mp.power(1 + 2 * x, -mpf(1) / 2) * mp.exp(PI * I / 12) * mp.exp(-5 * PI * I * x * xp / 6) * \
        mp.exp(-PI * I * (a - ap)) * mp.exp(-PI * I * a * ap)


def Amat(z, q):
    return mp.matrix([[1, 0, -1 / (z * q * q)], [0, 0, 1 / (z * q * q)], [0, 1, -1 / q]])


def Cmat(p, T):
    return mp.matrix([[1, -1, 0], [0, p, -p / T], [0, -1, 0]])


def CT():
    al, be = (1 + I) / 2, (1 - I) / 2
    return mp.matrix([[1, 0, 0], [0, al, be], [0, be, al]])


Emat = mp.matrix([[1, 0, 0], [0, 1, 0], [0, 0, -1]])


# ------------------------------------------------------------------ S and S^c
def S_from_line(a, x, ln):
    """the matrix of v30 (2.0) from a Line object at modulus x."""
    x = mpc(x)
    a = mpc(a)
    b = ln.b
    P = Pfac(x)
    out = mp.matrix(3, 3)
    out[0, 0] = 1
    for col, aa in ((1, a), (2, a + x)):
        f = I * P * mp.exp(-PI * I * aa)
        out[0, col] = f * ln.J(aa / b)
        out[1, col] = f * ln.I(aa / b)
        out[2, col] = f * ln.I((aa - 1) / b)
    return out


def umax_for(a, x):
    b = sqrtp(x)
    return float(max(abs((a + x) / b), abs((a - 1) / b), abs((a + x - 1) / b), abs(a / b))) + 0.2


GUARD = [True]


def guard_digits(a, x, dfrac=None):
    """digits lost to cancellation: max of e^{-pi sin(2d) s^2 + 2 pi u s} is e^{pi u^2 / sin(2d)}."""
    b = sqrtp(x)
    if dfrac is None:
        dfrac = auto_dfrac(x)
    d = (PI / 2 - abs(mp.arg(b))) * dfrac
    u = umax_for(a, x)
    return int(PI * u * u / (mp.sin(2 * d) * mp.log(10))) + 3


def Smat(a, x, **kw):
    x = mpc(x)
    a = mpc(a)
    g = (guard_digits(a, x, kw.get('dfrac', None)) + 4) if GUARD[0] else 0
    with mp.extradps(g):
        ln = Line(x, umax=umax_for(a, x), **kw)
        return S_from_line(a, x, ln)


def Sc(a, x, **kw):
    a = mpc(a)
    x = mpc(x)
    M = Smat(-mp.conj(a), -mp.conj(x), **kw)
    return M.apply(mp.conj)


def inv(M):
    return mp.inverse(M)


def mnorm(M):
    return max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))


def Omega1(a, x, **kw):
    xp = x / (1 + 2 * x)
    ap = a / (1 + 2 * x)
    return inv(Smat(a, x, **kw)) * Smat(ap, xp, **kw)


def Omega2(a, x, **kw):
    xp = x / (1 + 2 * x)
    ap = a / (1 + 2 * x)
    return inv(Sc(a, x, **kw)) * Sc(ap, xp, **kw)


def Omega3(a, x, **kw):
    xp = x / (1 + 2 * x)
    ap = a / (1 + 2 * x)
    return inv(Smat(a, x + 1, **kw)) * Sc(ap, xp - 1, **kw)


# ------------------------------------------------------------------ series
def _tol():
    return mpf(10) ** (-(mp.mp.dps + 4))


LOSS = [0]          # digits lost to cancellation in the last series evaluations (max over calls)


def _loss(mx, s):
    if s != 0:
        LOSS[0] = max(LOSS[0], float(mp.log10(mx / abs(s))))


def auto_prec(f, *args, target=None):
    """evaluate f(*args) with enough digits that the series' cancellation leaves `target` digits."""
    target = target or mp.mp.dps
    extra = 10
    for _ in range(6):
        LOSS[0] = 0
        with mp.workdps(target + extra):
            val = f(*args)
        if LOSS[0] < extra - 5:
            return val
        extra = int(LOSS[0]) + 15
    raise RuntimeError("auto_prec: no convergence")


def Hser(y, r, r14, parts=False, nmax=100000):
    """H(y; r) = sum y^m r^{m^2/4}/(r;r)_m with r^{1/4} = r14 (needs |r| < 1). Returns (He, Ho) if parts."""
    t = mpf(1)
    he, ho = mpf(1), mpf(0)
    mx = mpf(1)
    m = 0
    small = 0
    while True:
        m += 1
        t = t * y * r14 ** (2 * m - 1) / (1 - r ** m)
        if m % 2:
            ho += t
        else:
            he += t
        mx = max(mx, abs(t))
        if abs(t) < _tol() * mx:
            small += 1
            if small > 3:
                break
        else:
            small = 0
        if m > nmax:
            raise RuntimeError("H series did not converge")
    _loss(mx, he + ho)
    if parts:
        _loss(mx, he)
        _loss(mx, ho)
    return (he, ho) if parts else he + ho


def Fser(z, q, nmax=200000):
    t = mpf(1)
    s = mpf(1)
    mx = mpf(1)
    n = 0
    small = 0
    while True:
        n += 1
        qn = q ** n
        t = t * z * qn * (1 + qn)
        s += t
        mx = max(mx, abs(t))
        if abs(t) < _tol() * mx:
            small += 1
            if small > 3:
                break
        else:
            small = 0
        if n > nmax:
            raise RuntimeError("F series did not converge")
    _loss(mx, s)
    return s


def Wser(T, p, nmax=200000):
    t = mpf(1)
    s = mpf(1)
    mx = mpf(1)
    k = 0
    small = 0
    while True:
        k += 1
        t = t * (-T) * p ** (2 * k) * (1 - p ** (2 * k - 1))
        s += t
        mx = max(mx, abs(t))
        if abs(t) < _tol() * mx:
            small += 1
            if small > 3:
                break
        else:
            small = 0
        if k > nmax:
            raise RuntimeError("W series did not converge")
    _loss(mx, s)
    return s


def Jframe(a, x):
    """the q-frame (v30 2.1); Im x > 0."""
    a, x = mpc(a), mpc(x)
    q = qpow(x, 1)
    q14 = qpow(x, mpf(1) / 4)
    q12 = qpow(x, mpf(1) / 2)
    ze = mp.exp(PI * I * a)
    z = ze * ze
    mu = qpow(x, -mpf(3) / 4) / ze
    return mp.matrix([[1, Fser(z, q), Fser(z * q, q)],
                      [0, Hser(ze, q, q14), mu * Hser(ze * q12, q, q14)],
                      [0, Hser(-ze, q, q14), -mu * Hser(-ze * q12, q, q14)]])


def Jdual(a, x):
    """the dual frame (v30 2.1); Im x > 0."""
    a, x = mpc(a), mpc(x)
    p = ppow(x, 1)
    p12 = ppow(x, mpf(1) / 2)
    zt = mp.exp(PI * I * a / x)
    T = p * zt * zt
    r, r14 = p * p, p12
    e2, o2 = Hser(zt * p * p, r, r14, parts=True)
    e1, o1 = Hser(zt * p, r, r14, parts=True)
    f = 1 / (zt * p12)
    return mp.matrix([[1, p * T * Wser(p * p * T, p), -Wser(T, p)],
                      [0, e2, f * o1],
                      [0, o2, f * e1]])


def Delta(a, x):
    d = delta(a, x)
    return mp.diag([1, d, d])


def Lam(a, x):
    xp = x / (1 + 2 * x)
    ap = a / (1 + 2 * x)
    lm = delta(a, x) / delta(ap, xp)
    return mp.diag([1, lm, -lm])


def Omega_series(a, x):
    """J(a;x)^{-1} Lam^{-1} J(a';x'); Im x > 0."""
    a, x = mpc(a), mpc(x)
    xp = x / (1 + 2 * x)
    ap = a / (1 + 2 * x)
    return inv(Jframe(a, x)) * inv(Lam(a, x)) * Jframe(ap, xp)


# ------------------------------------------------------------------ the 2x2 block by series (both half-planes)
def I_series(a, x):
    """I(a/b) from Theorem C (Im x > 0) or Proposition Q (ii) (Im x < 0), as a function of a."""
    a, x = mpc(a), mpc(x)
    ze = mp.exp(PI * I * a)
    zt = mp.exp(PI * I * a / x)
    pre = cfac(x) * mp.exp(-PI * I * a * a / (2 * x))
    if mp.im(x) > 0:
        q, q14 = qpow(x, 1), qpow(x, mpf(1) / 4)
        p = ppow(x, 1)
        r, r14 = p * p, ppow(x, mpf(1) / 2)
        he, ho = Hser(zt * p, r, r14, parts=True)
        return pre * (Hser(ze, q, q14) * he - Hser(-ze, q, q14) * ho)
    else:
        qi, qi14 = qpow(x, -1), qpow(x, -mpf(1) / 4)
        pi2, pi214 = ppow(x, -2), ppow(x, -mpf(1) / 2)
        he, ho = Hser(ze * qpow(x, -mpf(1) / 2), qi, qi14, parts=True)
        return pre * (Hser(zt, pi2, pi214) * he - Hser(-zt, pi2, pi214) * ho)


def block_series(a, x):
    """the lower 2x2 block of S(a, x) by series."""
    a, x = mpc(a), mpc(x)
    P = Pfac(x)
    out = mp.matrix(2, 2)
    for col, aa in ((0, a), (1, a + x)):
        f = I * P * mp.exp(-PI * I * aa)
        out[0, col] = f * I_series(aa, x)
        out[1, col] = f * I_series(aa - 1, x)
    return out


def sub_block(M):
    return mp.matrix([[M[1, 1], M[1, 2]], [M[2, 1], M[2, 2]]])


def block_c_series(a, x):
    """lower block of S^c(a, x) = conj S(-abar, -xbar), by series."""
    B = block_series(-mp.conj(mpc(a)), -mp.conj(mpc(x)))
    return B.apply(mp.conj)


def Omega_blocks_series(a, x):
    """the lower 2x2 block of Omega1, Omega2, Omega3 by series (x not real, x' not real)."""
    a, x = mpc(a), mpc(x)
    xp, ap = x / (1 + 2 * x), a / (1 + 2 * x)
    o1 = inv(block_series(a, x)) * block_series(ap, xp)
    o2 = inv(block_c_series(a, x)) * block_c_series(ap, xp)
    o3 = inv(block_series(a, x + 1)) * block_c_series(ap, xp - 1)
    return o1, o2, o3


def Omega_series_block(a, x):
    """lower block of J^{-1} Lam^{-1} J' (Im x > 0)."""
    return sub_block(Omega_series(a, x))


def Omega3_block_series(a, x):
    a, x = mpc(a), mpc(x)
    xp, ap = x / (1 + 2 * x), a / (1 + 2 * x)
    return inv(block_series(a, x + 1)) * block_c_series(ap, xp - 1)
