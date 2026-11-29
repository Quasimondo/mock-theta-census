"""core4: own implementation for the fourth stress test (addenda v34-v45).

Builds on ../stress3/core3.py (own code of round 3: lines through 0, frames of v30, S, S^c, series).
New here: lines off the origin (v35), the kernel integral J(v; w) with a free w, the line choice by
heights, the general-y objects of v34/v35 (nu, frame, S_y, R, K, Delta_y, A_lat, S-action), with
automatic guard digits measured from the cancellation in each integral.

Conventions (v34): P = (a, c0, x); z = e^{2 pi i a}, y = -q e^{2 pi i c0}, kappa = c0 + x/2, a1 = a - c0,
wt = e^{2 pi i c0/x}, T = e^{pi i (2a-1)/x}; q^al = e^{2 pi i x al}, p^al = e^{-pi i al/x} (never principal powers).
"""
import os
import sys
import mpmath as mp
from mpmath import mpf, mpc
import flint
from flint import acb, arb

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress3"))
import core3 as c3          # noqa: E402

PI = mp.pi
I = mpc(0, 1)
to_acb, to_mpc = c3.to_acb, c3.to_mpc
qpow, ppow, sqrtp = c3.qpow, c3.ppow, c3.sqrtp
mnorm, inv = c3.mnorm, c3.inv


# ------------------------------------------------------------------ singularities and heights
def poles(kappa, x, nk=(-6, 7), nphi=5):
    """kernel poles s_n = i(kappa + n x)/b and poles of 1/Phi_b at -c_b - i m b - i n/b."""
    b = sqrtp(x)
    ker = {n: I * (kappa + n * x) / b for n in range(*nk)}
    cb = I * (b + 1 / b) / 2
    phi = [-cb - I * m * b - I * n / b for m in range(nphi) for n in range(nphi)]
    return ker, phi, cb


def height(s, d):
    return mp.im(s * mp.exp(I * d))


def window(kappa, x, k, d):
    """(lo, hi) of admissible heights for strip k at angle d (lo >= hi means none)."""
    b = sqrtp(x)
    cb = I * (b + 1 / b) / 2
    sk = I * (kappa + k * x) / b
    skm = I * (kappa + (k - 1) * x) / b
    lo = max(height(skm, d), height(-cb, d))
    hi = height(sk, d)
    return lo, hi


def choose_line(kappa, x, k, ngrid=60, margin=0.0):
    """the angle and height maximising (distance to the nearest singularity) * sin(2d); None if no window."""
    b = sqrtp(x)
    beta = mp.arg(b)
    dmax = PI / 2 - abs(beta)
    best = None
    angles = [dmax * j / ngrid for j in range(1, ngrid)]
    angles += [dmax * mpf(10) ** (-e) / 2 for e in range(2, 9)] + [dmax * (1 - mpf(10) ** (-e) / 2) for e in range(2, 9)]
    for d in angles:
        lo, hi = window(kappa, x, k, d)
        if hi - lo <= margin:
            continue
        h0 = (lo + hi) / 2
        dist = (hi - lo) / 2
        # nearest pole of 1/Phi_b on the same side is at height <= h(-c_b) <= lo: already in dist
        merit = dist * mp.sin(2 * d)
        if best is None or merit > best[0]:
            best = (merit, d, h0, dist)
    return None if best is None else best[1:]


def sector_contains(kappa, x, k):
    """kappa + k x in Sigma(x) = -(x+1)/2 + cone(i b, -1, -x): test the cone condition directly."""
    b = sqrtp(x)
    u = kappa + k * x + (x + 1) / 2
    if abs(u) == 0:
        return True
    gens = [I * b, mpc(-1), -x]
    # u is in the closed convex cone of three vectors in R^2 iff it is in the cone of some pair
    def in_pair(g1, g2):
        M = mp.matrix([[mp.re(g1), mp.re(g2)], [mp.im(g1), mp.im(g2)]])
        if abs(mp.det(M)) < mpf(10) ** (-40):
            return False
        sol = mp.lu_solve(M, mp.matrix([mp.re(u), mp.im(u)]))
        return sol[0] >= -mpf(10) ** (-30) and sol[1] >= -mpf(10) ** (-30)
    return in_pair(gens[0], gens[1]) or in_pair(gens[0], gens[2]) or in_pair(gens[1], gens[2])


# ------------------------------------------------------------------ the line integrals
class OffLine:
    """trapezoid rule on s = e^{-i d}(t + i h0), with G_k = h e^{-i d} e^{-pi i s^2}/Phi_b(s) and the kernel.
    Phi_b by products (at b for Im x > 0, at 1/b for Im x < 0), inversion on the right half."""

    def __init__(self, x, d, h0, umax, w=None, dist=None):
        x = mpc(x)
        self.x, self.d, self.h0 = x, mpf(d), mpf(h0)
        b = sqrtp(x)
        self.b = b
        flint.ctx.prec = mp.mp.prec + 30
        if mp.im(x) > 0:
            bb, xx = b, x
        else:
            bb, xx = 1 / b, 1 / x
        q = mp.exp(2 * PI * I * xx)
        p = mp.exp(-PI * I / xx)
        eps = mpf(10) ** (-(mp.mp.dps + 8))
        lq, lp2 = -mp.log(abs(q)), -2 * mp.log(abs(p))
        self.phi0sq = mp.exp(PI * I * (x + 1 / x) / 12)
        if dist is None:
            dist = mpf(0.05)
        sg = mp.sin(2 * self.d)
        L = (mp.mp.dps + 10) * mp.log(10)
        h = 2 * PI * mpf(0.8) * dist / (L + 2 * PI * umax * dist)
        U = umax + abs(self.h0) + 1
        R = (2 * PI * U + mp.sqrt((2 * PI * U) ** 2 + 4 * PI * sg * L)) / (2 * PI * sg) + 2
        N = int(mp.ceil(R / h))
        if N > 150000:
            raise RuntimeError("line too long (N = %d)" % N)
        self.h, self.N = h, N
        em = mp.exp(-I * self.d)
        self.em = em
        s0 = em * (-N * h + I * self.h0)
        ds = em * h
        self.s0, self.ds = s0, ds
        # coefficient lists, long enough for the largest |e1|, |e2| met on the line
        emax1 = emax2 = mpf(0)
        for t in (-N * h, 0, N * h):
            s = em * (t + I * self.h0)
            for ss in (s, -s):
                emax1 = max(emax1, mp.re(2 * PI * bb * ss))
                emax2 = max(emax2, mp.re(2 * PI * ss / bb))
        nq = int((mp.log(1 / eps) + max(emax1, 0)) / lq) + 3
        npp = int((mp.log(1 / eps) + max(emax2, 0)) / lp2) + 3
        if nq > 400000 or npp > 400000:
            raise RuntimeError("products too long")
        self.nq, self.np_ = nq, npp
        fq = [to_acb(mp.exp(PI * I * xx) * q ** n) for n in range(nq)]
        fp = [to_acb(p * (p * p) ** n) for n in range(npp)]
        fpi = acb.pi()
        fI = acb(0, 1)
        fbb, fb = to_acb(bb), to_acb(b)
        lq_f, lp_f = float(lq), float(lp2)
        lg = float(mp.log(1 / eps))

        def prod_at(s):
            x1 = 2 * fpi * fbb * s
            x2 = 2 * fpi * s / fbb
            l1 = float(x1.real.mid())
            l2 = float(x2.real.mid())
            e1, e2 = x1.exp(), x2.exp()
            n1 = min(nq, int((lg + max(l1, 0.0)) / lq_f) + 3)
            n2 = min(npp, int((lg + max(l2, 0.0)) / lp_f) + 3)
            num = acb(1)
            for i in range(n1):
                num *= 1 + fq[i] * e1
                if i & 7 == 7:
                    num = num.mid()
            den = acb(1)
            for i in range(n2):
                den *= 1 + fp[i] * e2
                if i & 7 == 7:
                    den = den.mid()
            return num.mid() / den.mid()

        fs0, fds = to_acb(s0), to_acb(ds)
        ss = [fs0 + k * fds for k in range(2 * N + 1)]
        self.fs = ss
        fphi0 = to_acb(self.phi0sq)
        fhem = to_acb(h * em)
        G = []
        self.logmag = []
        for k in range(2 * N + 1):
            s = ss[k]
            g = (-fpi * fI * s * s).exp()
            if k <= N:
                val = fhem * g / prod_at(s)
            else:
                val = fhem * g * g * prod_at(-s) / fphi0
            G.append(val.mid())
        self.G = G
        self.fb = fb
        self.fpi = fpi
        self._kern = {}

    def kern(self, w):
        key = mp.nstr(w, 30)
        if key not in self._kern:
            fw = to_acb(w)
            self._kern[key] = [(1 / (1 + (2 * self.fpi * s / self.fb).exp() / fw)).mid() for s in self.fs]
        return self._kern[key]

    def integral(self, u, w=None):
        """returns (value, digits lost to cancellation)."""
        flint.ctx.prec = mp.mp.prec + 30
        tp = 2 * self.fpi * to_acb(u)
        r = (tp * to_acb(self.ds)).exp()
        K = self.kern(w) if w is not None else None
        acc = acb(0)
        mx = -1e300
        wv = acb(0)
        for k in range(len(self.G)):
            if k % 32 == 0:
                wv = (tp * self.fs[k]).exp()
            term = self.G[k] * wv if K is None else self.G[k] * K[k] * wv
            acc += term
            tm = term.mid()
            if not tm.is_zero():
                a = float(abs(tm).mid().log())
                if a > mx:
                    mx = a
            wv = (wv * r).mid()
        val = to_mpc(acc)
        loss = (mx - float(mp.log(abs(val)))) / 2.302585 if abs(val) > 0 else 0.0
        return val, loss


def kernel_integral(v, w, kappa, x, k=0, target=None, line=None, umax=None):
    """J_k(v; w) for the kernel 1/(1 + e^{2 pi s/b}/w) with poles s_n = i(kappa + n x)/b; auto precision."""
    target = target or mp.mp.dps
    ch = line or choose_line(kappa, x, k)
    if ch is None:
        raise ValueError("no admissible line (kappa + k x in the sector)")
    d, h0, dist = ch
    extra = 8
    for _ in range(5):
        with mp.workdps(target + extra):
            ln = OffLine(x, d, h0, umax or (abs(v) + 0.5), dist=dist)
            val, loss = ln.integral(v, w)
        if loss < extra - 4:
            return val
        extra = int(loss) + 12
    raise RuntimeError("kernel_integral: precision")


def kfree_integral(v, x, target=None):
    """I(v) on a line through 0 at the bisecting angle (no kernel), auto precision."""
    target = target or mp.mp.dps
    b = sqrtp(x)
    d = (PI / 2 - abs(mp.arg(b))) * c3.auto_dfrac(x)
    # distance from the line through 0 to the nearest pole of 1/Phi_b
    _, phi, cb = poles(0, x)
    dist = min(abs(height(s, d)) for s in phi)
    extra = 8
    for _ in range(5):
        with mp.workdps(target + extra):
            ln = OffLine(x, d, 0, abs(v) + 0.5, dist=dist)
            val, loss = ln.integral(v, None)
        if loss < extra - 4:
            return val
        extra = int(loss) + 12
    raise RuntimeError("kfree_integral: precision")


# ------------------------------------------------------------------ series for general y
def F2(z, y, q, nmax=400000):
    """frak F(z, y; q) = sum z^n q^{n(n+1)/2} (y;q)_n."""
    t = mpf(1)
    s = mpf(1)
    mx = mpf(1)
    n = 0
    small = 0
    qn = mpf(1)
    while True:
        n += 1
        qn *= q
        t = t * z * qn * (1 - y * qn / q)
        s += t
        mx = max(mx, abs(t))
        if abs(t) < mx * mpf(10) ** (-(mp.mp.dps + 4)):
            small += 1
            if small > 3:
                break
        else:
            small = 0
        if n > nmax:
            raise RuntimeError("F2 did not converge")
    c3._loss(mx, s)
    return s


def tail(z, y, q, k):
    """sum_{n >= k} z^n q^{n(n+1)/2} (y;q)_n with (y;q)_n = (y;q)_inf/(y q^n;q)_inf for all n."""
    tot = F2(z, y, q)
    if k > 0:
        t = mpf(1)
        s = mpf(1)
        qn = mpf(1)
        for n in range(1, k):
            qn *= q
            t = t * z * qn * (1 - y * qn / q)
            s += t
        return tot - (1 if k > 0 else 0) * s
    # k < 0: add the terms n = -1 .. k: (y;q)_{-m} = 1/prod_{j=1}^{m} (1 - y q^{-j})
    s = tot
    for n in range(-1, k - 1, -1):
        m = -n
        pr = mpf(1)
        for j in range(1, m + 1):
            pr *= 1 - y * q ** (-j)
        s += z ** n * q ** (n * (n + 1) // 2) / pr
    return s


def qpoch(a, q, n=None):
    """(a; q)_n, n = None for infinity."""
    pr = mpf(1)
    k = 0
    t = a
    while True:
        if n is not None and k >= n:
            return pr
        pr *= 1 - t
        if n is None and abs(t) < mpf(10) ** (-(mp.mp.dps + 5)):
            return pr
        t *= q
        k += 1


class Pt:
    """a point P = (a, c0, x) with its derived quantities."""

    def __init__(self, a, c0, x):
        self.a, self.c0, self.x = mpc(a), mpc(c0), mpc(x)
        x = self.x
        self.b = sqrtp(x)
        self.q = qpow(x, 1)
        self.p = ppow(x, 1)
        self.z = mp.exp(2 * PI * I * self.a)
        self.y = -self.q * mp.exp(2 * PI * I * self.c0)
        self.kappa = self.c0 + x / 2
        self.a1 = self.a - self.c0
        self.wt = mp.exp(2 * PI * I * self.c0 / x)
        self.T = mp.exp(PI * I * (2 * self.a - 1) / x)

    @staticmethod
    def from_a0k(a0, kappa, x):
        return Pt(a0 + mpf(1) / 2, kappa - mpc(x) / 2, x)

    def a0k(self):
        return self.a - mpf(1) / 2, self.kappa, self.x

    def S(self):
        a0, k, x = self.a0k()
        return Pt.from_a0k(a0 / x, k / x, -1 / x)

    def Tm(self, n=1):
        a0, k, x = self.a0k()
        return Pt.from_a0k(a0, k + mpf(n) / 2, x + n)

    def phib_ikb(self):
        """Phi_b(i kappa/b); = (y;q)_inf / (p wt; p^2)_inf for Im x > 0, via Phi_b = Phi_{1/b} for Im x < 0."""
        return phib(I * self.kappa / self.b, self.x)

    def nu(self, a=None):
        a = self.a if a is None else mpc(a)
        x, c0 = self.x, self.c0
        return I * self.phib_ikb() * mp.exp(-PI * I * a) * mp.exp(PI * I * c0 ** 2 / x - 2 * PI * I * a * c0 / x) / \
            (self.b * qpow(x, mpf(1) / 8))


def phib(s, x):
    """Faddeev's Phi_b(s) by the product formula at b (Im x > 0) or at 1/b (Im x < 0)."""
    x = mpc(x)
    b = sqrtp(x)
    bb, xx = (b, x) if mp.im(x) > 0 else (1 / b, 1 / x)
    qq = mp.exp(2 * PI * I * xx)
    pp = mp.exp(-PI * I / xx)
    return qpoch(-mp.exp(PI * I * xx) * mp.exp(2 * PI * bb * s), qq) / qpoch(-pp * mp.exp(2 * PI * s / bb), pp * pp)


def H(v, q, q14):
    return c3.Hser(v, q, q14)


def frame(P):
    """the frame J(P) of v34 §2 (Im x > 0)."""
    x = P.x
    q, q14, q12 = P.q, qpow(x, mpf(1) / 4), qpow(x, mpf(1) / 2)
    ze1 = mp.exp(PI * I * P.a1)
    mu = mp.exp(-2 * PI * I * P.c0) * qpow(x, -mpf(3) / 4) / ze1
    return mp.matrix([[1, F2(P.z, P.y, q), F2(P.z * q, P.y, q)],
                      [0, H(ze1, q, q14), mu * H(ze1 * q12, q, q14)],
                      [0, H(-ze1, q, q14), -mu * H(-ze1 * q12, q, q14)]])


def Ivals(P):
    """I(a1/b), I((a1-1)/b), I((a1+x)/b), I((a1+x-1)/b)."""
    b = P.b
    a1, x = P.a1, P.x
    return [kfree_integral(u, x) for u in (a1 / b, (a1 - 1) / b, (a1 + x) / b, (a1 + x - 1) / b)]


def Sy(P, k=None, Iv=None):
    """the matrix of state integrals S_y(P) (v34 §2), first row continued by Proposition M (v35)."""
    x, b = P.x, P.b
    if k is None:
        k = 0
        while sector_contains(P.kappa, x, k) or choose_line(P.kappa, x, k) is None:
            k += 1
            if k > 20:
                raise RuntimeError("no strip")
    Iv = Iv or Ivals(P)
    out = mp.matrix(3, 3)
    out[0, 0] = 1
    for col, aa in ((1, P.a), (2, P.a + x)):
        nu = P.nu(aa)
        a1 = aa - P.c0
        Jk = kernel_integral(a1 / b, P.wt, P.kappa, x, k)
        tn = mpf(0)
        if k > 0:
            # t_n = z^n q^{n(n+1)/2} (y;q)_n for 0 <= n < k, at z of this column
            zz = mp.exp(2 * PI * I * aa)
            t = mpf(1)
            tn = mpf(1)
            for n in range(1, k):
                t = t * zz * P.q ** n * (1 - P.y * P.q ** (n - 1))
                tn += t
        out[0, col] = nu * Jk + tn
        i0 = Iv[0] if col == 1 else Iv[2]
        i1 = Iv[1] if col == 1 else Iv[3]
        out[1, col] = nu * i0
        out[2, col] = nu * i1
    return out


def Rmat(P):
    return mp.matrix([[1, 0, 0], [0, 0, -P.wt], [0, P.wt * P.p * P.T, 0]])


def Kmat(P):
    zt1 = mp.exp(PI * I * P.a1 / P.x)
    k = -1 / (2 * P.wt * ppow(P.x, mpf(1) / 2) * zt1)
    return mp.matrix([[1, 0, 0], [0, k, -k], [0, k, k]])


def Dy(P):
    d = P.nu() * c3.cfac(P.x) * mp.exp(-PI * I * P.a1 ** 2 / (2 * P.x))
    return mp.diag([1, d, d])


def Wmat(P, **kw):
    return Rmat(P) * Sy(P, **kw)


def Alat(P):
    qy = P.q / P.y
    r = qy - 1
    return mp.matrix([[1, qy, qy ** 2], [0, -r, -r * qy], [0, r * P.z * P.q, r * (P.z * P.q ** 2 / P.y - 1)]])


def rho(P):
    return Pt(-mp.conj(P.a), -mp.conj(P.c0), -mp.conj(P.x))


def Stilde(P):
    x = P.x
    return Pt((P.a - mpf(1) / 2) / x + mpf(1) / 2, (P.c0 + mpf(1) / 2) / x - mpf(1) / 2, -1 / x)


CT = c3.CT
