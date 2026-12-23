"""Round 23a, Priority 2: the kernel term (v256 Theorem 285, v262 Theorem 294, v263 Theorem 296). Own code.

Phi_b from phib.py (integral formula, trapezoid, double precision; controls in block 'ctrl').
In y:  g(y) = e^{-pi i y^2 + 2 pi (a/b) y} / Phi_b(y),  sigma(s) = e^s/(1+e^s),
  J - I = - int g(y) sigma(2 pi y/b) dy   (v256 Lemma P345, one integral; on the line y = rho e^{-i theta}),
  J     =   int g(y) / (1 + e^{2 pi y/b}) dy,
  I     =   int g(y) dy  (line through the saddle y* = -log(phi)/(2 pi b)).
Lines: straight, through the given point, direction e^{-i theta}, trapezoid in rho with step b/40,
range cut where |integrand| < 1e-18 of its max (checked) and inside 0.9 of the strip of phib.
P = 2^{-1/2} b^{-1} e^{pi^2/(12 t) + t/6}, t = -2 pi i/X; c1 = -3z/(1-2z)^3 (v33), so X (K - 1/(1-2z)) -> -2 pi i c1.
"""
import sys, time
import numpy as np
from phib import logphib

T0 = time.time()
PHI = (1 + 5 ** 0.5) / 2
GAM = np.log(2) / (2 * np.pi)
LOG = []


def pr(s):
    print(s, flush=True)


def line_int(F, X, y0, theta, step_div=40.0):
    b = X ** -0.5
    cb = (b + 1 / b) / 2
    d = np.exp(-1j * theta)
    # rho range: inside 0.88 c_b in Im y
    rmax_p = (0.88 * cb + y0.imag) / np.sin(theta) if np.sin(theta) > 0 else 60.0
    rmax_m = (0.88 * cb - y0.imag) / np.sin(theta) if np.sin(theta) > 0 else 60.0
    h = b / step_div
    rho = np.arange(-np.floor(rmax_m / h), np.floor(rmax_p / h) + 1) * h
    y = y0 + rho * d
    v = F(y, b, X)
    m = np.abs(v)
    mx = m.max()
    edge = max(m[0], m[-1]) / mx
    return np.sum(v) * h * d, mx, edge, len(rho)


def lg(y, b, X, a):
    return -1j * np.pi * y * y + 2 * np.pi * (a / b) * y - logphib(y, b)


def g(y, b, X, a):
    return np.exp(lg(y, b, X, a))


def softplus(s):
    """log(1 + e^s), principal, stable for large |Re s|"""
    with np.errstate(over="ignore", invalid="ignore"):
        return np.where(s.real > 0, s + np.log1p(np.exp(-s)), np.log1p(np.exp(s)))


def sig(s):
    with np.errstate(over="ignore", invalid="ignore"):
        return _sig(s)


def _sig(s):
    return np.where(s.real > 0, 1 / (1 + np.exp(-s)), np.exp(s) / (1 + np.exp(s)))


def JmI(a, X, theta=np.pi / 4):
    F = lambda y, b, X: -np.exp(lg(y, b, X, a) + 2 * np.pi * y / b - softplus(2 * np.pi * y / b))
    return line_int(F, X, 0j, theta)


def Jk(a, X, theta=np.pi / 6):
    F = lambda y, b, X: np.exp(lg(y, b, X, a) - softplus(2 * np.pi * y / b))
    return line_int(F, X, 0j, theta)


def Iint(a, X, theta=np.pi / 4):
    b = X ** -0.5
    ys = -np.log(PHI) / (2 * np.pi * b)
    F = lambda y, b, X: g(y, b, X, a)
    return line_int(F, X, complex(ys), theta)


def Pf(X):
    t = -2j * np.pi / X; b = X ** -0.5
    return 2 ** -0.5 / b * np.exp(np.pi ** 2 / (12 * t) + t / 6)


def kern(a, val, X):
    return 1j * Pf(X) * np.exp(-1j * np.pi * a) * val


def triv(a):
    z = np.exp(2j * np.pi * a); return 1 / (1 - 2 * z)


def c1t(a):
    z = np.exp(2j * np.pi * a); return -2j * np.pi * (-3 * z / (1 - 2 * z) ** 3)


def block_ctrl():
    pr("-- ctrl: the lines and the identities at moderate X --")
    for X in (100, 400):
        for a in (0.03, 0.08):
            r1 = JmI(a, X, np.pi / 4); r2 = JmI(a, X, np.pi / 3)
            Jl = Jk(a, X, np.radians(10)); Il = line_int(lambda y, b, X: g(y, b, X, a), X, 0j, np.radians(10))
            Is1 = Iint(a, X, np.pi / 4); Is2 = Iint(a, X, np.pi / 6)
            pr("  X=%d a=%.2f: J-I on -45 vs -60 deg: rel %.1e (max|f|/|res| %.1e, edge %.0e, %d pts); "
               "J - I on L(-10 deg) as a difference vs one integral: rel %.1e; I on L vs through saddle: rel %.1e; "
               "I through saddle at -45 vs -30: rel %.1e   [%.0f s]" % (
                   X, a, abs(r1[0] / r2[0] - 1), r1[1] * X ** -0.5 / abs(r1[0]), r1[2], r1[3],
                   abs((Jl[0] - Il[0]) / r1[0] - 1), abs(Il[0] / Is1[0] - 1), abs(Is1[0] / Is2[0] - 1), time.time() - T0))


def block_294():
    pr("-- Theorem 294 (v262): D = X (i P e^{-pi i a}(J - I) - 1/(1-2z)) vs -2 pi i c1; bounded? --")
    XS = [100, 200, 400, 800, 1600]
    for a_ in ["2/X", 0.02, 0.06, 0.1, 0.105, 0.109, 0.11, 0.1102]:
        Ds = []
        for X in XS:
            a = 2 / X if a_ == "2/X" else a_
            th = np.pi / 4 if a < 0.1 else np.pi / 3
            v, mx, edge, n = JmI(a, X, th)
            D = X * (kern(a, v, X) - triv(a))
            Ds.append((D, edge, a))
        pr("  a = %-6s |D| = %s; |D - (-2 pi i c1)| = %s; |2 pi c1| = %.3f; max edge %.0e   [%.0f s]" % (
            a_, " ".join("%.3f" % abs(D) for D, _, _ in Ds),
            " ".join("%.3f" % abs(D - c1t(aa)) for D, _, aa in Ds), abs(c1t(Ds[-1][2])), max(e for _, e, _ in Ds), time.time() - T0))


def block_296ctl():
    pr("-- ctrl for Theorem 296: J on the -30 deg line against the -20 deg line --")
    for X in (100, 800):
        for a in (0.11, 0.5, 0.9, 1.0):
            r1 = Jk(a, X, np.pi / 6); r2 = Jk(a, X, np.pi / 9)
            pr("  X=%d a=%.2f: rel %.1e, max|f| h/|J| = %.1e, edge %.0e" % (X, a, abs(r1[0] / r2[0] - 1), r1[1] * X ** -0.5 / 40 / abs(r1[0]), r1[2]))


def block_296():
    pr("-- Theorem 296 (v263): D = X (i P e^{-pi i a} J - 1/(1-2z)) on [a1, 1], line at -30 deg --")
    XS = [100, 200, 400, 800, 1600]
    for a_ in [0.11, 0.15, 0.3, 0.5, 0.7, 0.9, 0.99, "1-2/X", 1.0]:
        Ds = []
        for X in XS:
            a = 1 - 2 / X if a_ == "1-2/X" else a_
            v, mx, edge, n = Jk(a, X)
            D = X * (kern(a, v, X) - triv(a))
            Ds.append((D, edge, a))
        pr("  a = %-6s |D| = %s; |D - (-2 pi i c1)| = %s; |2 pi c1| = %.3f; max edge %.0e   [%.0f s]" % (
            a_, " ".join("%.3f" % abs(D) for D, _, _ in Ds),
            " ".join("%.3f" % abs(D - c1t(aa)) for D, _, aa in Ds), abs(c1t(Ds[-1][2])), max(e for _, e, _ in Ds), time.time() - T0))


def block_285():
    pr("-- Theorem 285 (v256): the layer a = c/X; items 1, 2, 3 as ratios to the claimed leading terms --")
    ke = (2 * 5 ** 0.5 / PHI) ** 0.5
    for c in (0.05, 0.5, 1, 2, 5):
        out = []
        for X in (100, 101, 400, 401, 1600, 1601):
            a = c / X; b = X ** -0.5
            D = JmI(a, X)[0]; Iv = Iint(a, X)[0]
            c1_ = 1 / (2 * np.pi * b) * np.exp(-1j * np.pi * X / 24) * (2 * 2 ** 0.5 * np.pi * 1j / X)
            c2_ = 1 / (2 * np.pi * b) * PHI ** (-c) * np.exp(-1j * np.pi * X / 30) * np.exp(-1j * np.pi / 4) * (2 * np.pi / X ** 0.5) * (PHI / 5 ** 0.5) ** 0.5
            c3_ = ke * PHI ** c * np.exp(1j * (3 * np.pi / 4 - np.pi * X / 120)) * X ** -0.5
            out.append((X, D / c1_ - 1, Iv / c2_ - 1, (D / Iv) / c3_ - 1))
        pr("  c = %-4s X (ratio - 1) for items 1 | 2 | 3:" % c)
        for X, r1, r2, r3 in out:
            pr("     X = %4d: %8.3f %8.3f | %8.3f %8.3f | %8.3f %8.3f" % (X, (X * r1).real, (X * r1).imag, (X * r2).real, (X * r2).imag, (X * r3).real, (X * r3).imag))
    pr("   [%.0f s]" % (time.time() - T0))


if __name__ == "__main__":
    pr("== 23a.2 the kernel term ==")
    for s in sys.argv[1:]:
        dict(ctrl=block_ctrl, t294=block_294, t296=block_296, t296ctl=block_296ctl, t285=block_285)[s]()
