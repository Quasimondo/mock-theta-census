"""Round 23a, Priority 4: v259 Theorems 289, 290 (Corollary 121 (1)) and v248 Theorems 271, 272. Own code.

I(u) = int_L e^{-pi i y^2 + 2 pi u y}/Phi_b(y) dy with phib.py (complex b allowed, Re b > 0), on straight lines in
direction e^{-i theta}, 0 < theta < pi/2 - arg b, through 0 or through the saddle of the integrand (Newton on the
exact exponent, started from the leading-order saddle -w - Log(1+e^w) = 2 pi i u b, w = 2 pi b y); every value on two
lines, the relative difference printed.
"""
import sys, time
import numpy as np
import mpmath as mp
from phib import logphib
from contour import valid

T0 = time.time()
PHI = (1 + 5 ** 0.5) / 2


def pr(s):
    print(s, flush=True)


def lint(u, b, y0, theta, step_div=40.0):
    cb = ((b + 1 / b) / 2).real
    d = np.exp(-1j * theta)
    R = max(0.88 * cb / np.sin(theta), 8.0 / np.sqrt(np.sin(2 * theta)))
    h = min(abs(b), 1.0) / step_div
    rho = np.arange(-np.floor(R / h), np.floor(R / h) + 1) * h
    y = y0 + rho * d
    with np.errstate(over="ignore", invalid="ignore"):
        v = np.exp(-1j * np.pi * y * y + 2 * np.pi * u * y - logphib(y, b))
    m = np.abs(v)
    s = np.sum(v) * h * d
    return s, max(m[0], m[-1]) / m.max(), m.max() * h / abs(s)


def saddle(u, b):
    ut = complex(u * b)
    w = mp.mpc(-mp.log(PHI))
    for k in range(1, 41):
        tgt = ut * k / 40
        w = mp.findroot(lambda v: -v - mp.log(1 + mp.exp(v)) - 2j * mp.pi * tgt, w)
    y = complex(w) / (2 * np.pi * b)
    E = lambda yy: (-1j * np.pi * yy * yy + 2 * np.pi * u * yy - logphib(np.array([yy]), b)[0])
    h = 1e-4 * max(1.0, abs(y))
    for _ in range(30):
        d1 = (E(y + h) - E(y - h)) / (2 * h); d2 = (E(y + h) - 2 * E(y) + E(y - h)) / h ** 2
        dy = -d1 / d2; y += dy
        if abs(dy) < 1e-12 * max(1, abs(y)):
            break
    return y


def Iq(u, x):
    """returns (value, relative difference of two lines, cancellation factor)"""
    b = np.sqrt(complex(x)); beta = np.angle(b)
    th1 = 0.5 * (np.pi / 2 - beta); th2 = 0.3 * (np.pi / 2 - beta)
    best = None
    ys = saddle(u, b)
    for k in range(9):
        y0 = ys * k / 8
        if not (valid(y0, th1, b) and valid(y0, th2, b)):
            continue
        r = lint(u, b, y0, th1)
        if best is None or r[2] < best[1][2]:
            best = (y0, r)
    y0, r1 = best
    r2 = lint(u, b, y0, th2)
    return r1[0], abs(r1[0] / r2[0] - 1), r1[2]


def closed289(x):
    x = complex(x); b = np.sqrt(x)
    I0 = np.exp(-1j * np.pi / 4) * np.exp(-1j * np.pi * (x + 1 / x) / 30) / (2 * np.sin(np.pi / 5))
    return {(0, 0): I0, (0, 1): np.exp(-3j * np.pi / (5 * x)) * I0 / PHI, (1, 0): np.exp(-3j * np.pi * x / 5) * I0 / PHI,
            (1, 1): -np.exp(-3j * np.pi * (x + 1 / x) / 5) * I0}


XS = [0.37 + 0.2j, 0.8 + 0.5j, 0.15 + 0.03j, 1 / 9, 0.61, 1 / 21]


def block_289():
    pr("-- Theorem 289 (v259) and Corollary 121 (1): I(0), I(1/b), I(b), I(b+1/b) against the closed forms --")
    for x in XS:
        b = np.sqrt(complex(x)); cf = closed289(x)
        out = []
        for (m, n), v in cf.items():
            I, dl, cf_ = Iq(m * b + n / b, x)
            out.append("(%d,%d): %.1e [lines %.0e, canc %.0e]" % (m, n, abs(I / v - 1), dl, cf_))
        pr("  x = %s: %s   [%.0f s]" % (x, "; ".join(out), time.time() - T0))


def lattice(x, pts):
    """lambda_{m,n} I(0) from the closed forms of 289 and the recurrences (B1) of v12, own implementation"""
    x = complex(x); b = np.sqrt(x); p = np.exp(-1j * np.pi / x); qh = np.exp(1j * np.pi * x)
    L = dict(closed289(x))

    def get(m, n):
        if (m, n) in L:
            return L[(m, n)]
        if n >= 2 and m in (0, 1):      # I(u+2/b) = p (p e^{-2 pi i u/b} I(u) - I(u+1/b)), u = m b + (n-2)/b
            u = m * b + (n - 2) / b
            v = p * (p * np.exp(-2j * np.pi * u / b) * get(m, n - 2) - get(m, n - 1))
        elif n < 0 and m in (0, 1):     # I(u) = p^{-1} e^{2 pi i u/b} [I(u+1/b) + p^{-1} I(u+2/b)]
            u = m * b + n / b
            v = np.exp(2j * np.pi * u / b) / p * (get(m, n + 1) + get(m, n + 2) / p)
        elif m >= 2:                    # I(u+2b) = (qh^{-1} e^{-2 pi i u b} I(u) - I(u+b))/qh, u = (m-2) b + n/b
            u = (m - 2) * b + n / b
            v = (np.exp(-2j * np.pi * u * b) * get(m - 2, n) / qh - get(m - 1, n)) / qh
        else:                           # m < 0: I(u) = qh e^{2 pi i u b} [I(u+b) + qh I(u+2b)]
            u = m * b + n / b
            v = qh * np.exp(2j * np.pi * u * b) * (get(m + 1, n) + qh * get(m + 2, n))
        L[(m, n)] = v
        return v
    return {pt: get(*pt) for pt in pts}


def block_290():
    pr("-- Theorem 290 (v259): I(m b + n/b) = lambda_{m,n} I(0), lambda from the recurrences; quadrature at 6 points --")
    pts = [(2, 0), (0, 2), (-1, 0), (0, -1), (-1, 1), (2, -1)]
    for x in XS:
        b = np.sqrt(complex(x)); lam = lattice(x, pts)
        out = []
        for pt in pts:
            I, dl, cf_ = Iq(pt[0] * b + pt[1] / b, x)
            out.append("%s: %.1e [%.0e, %.0e]" % (pt, abs(I / lam[pt] - 1), dl, cf_))
        pr("  x = %s: %s   [%.0f s]" % (x, "; ".join(out), time.time() - T0))


def roots(a):
    z = mp.expjpi(2 * mp.mpf(a)); r = mp.sqrt(1 + 4 / z)
    W0 = (-1 + r) / 2
    if W0.imag <= 0:
        W0 = (-1 - r) / 2
    W1 = -1 - W0
    return z, W0, W1


def Vf(ap, w):
    """V = Q + Li2(-e^w), Q(w) = -w^2/2 - 2 pi i a' w, with a' the argument of the integral I(a'/b) (v248 eq. at line 66)"""
    return -w * w / 2 - 2j * mp.pi * ap * w + mp.polylog(2, -mp.exp(w))


def lead271(ap, X, W):
    t = -2j * mp.pi / X; b = mp.mpf(X) ** -0.5
    w = mp.log(W)
    root = mp.sqrt(2 * mp.pi * t * (1 + W) / (1 + 2 * W))
    return 1 / (2 * mp.pi * b) * root * mp.exp(Vf(ap, w) / t), t


def block_271():
    pr("-- Theorem 271 (v248): the state integrals at real x = 1/X to all orders --")
    mp.mp.dps = 30
    s3 = mp.sqrt(3)
    beta = [mp.mpc(1), mp.mpf(1) / 24 + 1j * s3 / 54, -mp.mpf(565) / 31104 + 25j * s3 / 1296, -mp.mpf(24391) / 746496 - 262187j * s3 / 25194240]
    pr("  (a) a = 1/2, growing I(-1/(2b)) against prefactor e^{V(w0)/t} e^{t/24} beta(t) truncated after t^K; the residual should scale like t^{K+1}")
    a = mp.mpf(1) / 2
    z, W0, W1 = roots(a)
    for X in (50, 100, 200, 400, 800):
        I, dl, cf_ = Iq(float((a - 1)) * X ** 0.5, 1 / X)
        L, t = lead271(a - 1, X, W0)
        ratio = mp.mpc(I) / L
        if abs(ratio + 1) < abs(ratio - 1):
            ratio = -ratio; flip = " (other root branch)"
        else:
            flip = ""
        res = []
        for K in range(4):
            ser = mp.exp(t / 24) * sum(beta[k] * t ** k for k in range(K + 1))
            res.append(abs(ratio / ser - 1) / abs(t) ** (K + 1))
        pr("    X = %4d: |ratio/series_K - 1|/|t|^{K+1}, K = 0..3: %s  (lines %.0e, canc %.0e)%s" % (
            X, " ".join("%.4f" % float(r) for r in res), dl, cf_, flip))
    pr("  (b) c_1 closed form at a = 0.3 and a = 0.8: ((ratio - 1)/t - c1) should be O(t), both integrals")
    for a in (mp.mpf("0.3"), mp.mpf("0.8")):
        z, W0, W1 = roots(a)
        for name, W, ap in (("growing I((a-1)/b)", W0, a - 1), ("decaying I(a/b)", W1, a)):
            c1 = W * (4 * W * W + 5 * W - 1) / (12 * (2 * W + 1) ** 3)
            out = []
            for X in (100, 200, 400, 800):
                I, dl, cf_ = Iq(float(ap) * X ** 0.5, 1 / X)
                L, t = lead271(ap, X, W)
                ratio = mp.mpc(I) / L
                if abs(ratio + 1) < abs(ratio - 1):
                    ratio = -ratio
                out.append("%.4f" % float(abs((ratio - 1) / t - c1) / abs(t)))
            pr("    a = %s %s: |(ratio-1)/t - c1|/|t| at X = 100..800: %s; |c1| = %.4f   [%.0f s]" % (
                a, name, " ".join(out), float(abs(c1)), time.time() - T0))


def block_272():
    pr("-- Theorem 272 (2) (v248): psi_1*, psi_0* at e^{2 pi i/X}, the second term -2 pi i s1bar/X --")
    sys.path.insert(0, '.')
    from vr import Y
    mp.mp.dps = 30
    cl = mp.clsin(2, mp.pi / 3)
    c1p = mp.pi * mp.sqrt(3) / 27 - 1j * mp.pi / 2
    c0p = mp.pi * mp.sqrt(3) / 27 + 1j * mp.pi / 6
    for par in (0, 1):
        out1 = []; out0 = []
        for X0 in (100, 200, 400, 800, 1600, 3200):
            X = X0 + par
            wX = 1 if X % 2 == 0 else mp.mpf(1) / 3
            lead = wX * mp.mpf(3) ** (-0.25) * mp.sqrt(mp.mpf(X) / 2) * mp.exp(cl * X / (2 * mp.pi))
            zeta = mp.expjpi(mp.mpf(2) / X)
            p1 = Y(mp.mpf(1) / 2, X, dps=40 + X // 8)
            p0 = zeta * Y(mp.mpf(1) / 2 + mp.mpf(1) / X, X, dps=40 + X // 8)
            if X % 2 == 1:
                p1 = p1 / 3; p0 = p0 / 3      # radial limits S_X/(1 - 2 z^X) with z^X = -1
            mp.mp.dps = 30
            r1 = p1 / (lead * mp.expj(2 * mp.pi / 3 - mp.pi * X / 6)) - 1
            r0 = p0 / (lead * mp.expj(4 * mp.pi / 3 - mp.pi * X / 6)) - 1
            out1.append(X * (X * r1 - c1p)); out0.append(X * (X * r0 - c0p))
        pr("  %s X: X (X R - c) for psi_1*: %s" % ("even" if par == 0 else "odd", " ".join("%.3f%+.3fi" % (v.real, v.imag) for v in out1)))
        pr("  %s X: X (X R - c) for psi_0*: %s   [%.0f s]" % ("even" if par == 0 else "odd", " ".join("%.3f%+.3fi" % (v.real, v.imag) for v in out0), time.time() - T0))
    pr("  (bounded X (X R - c) means the O(1/X) term is c = -2 pi i s1bar exactly; c(psi_1) = %s, c(psi_0) = %s)" % (mp.nstr(c1p, 8), mp.nstr(c0p, 8)))


if __name__ == "__main__":
    pr("== 23a.4 v259 and v248 ==")
    for s in sys.argv[1:]:
        dict(t289=block_289, t290=block_290, t271=block_271, t272=block_272)[s]()
