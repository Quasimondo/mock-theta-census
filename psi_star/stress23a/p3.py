"""Round 23a, Priority 3: odd X, the exact formula and the Stokes line (v254 Theorem 282, v257 Theorem 287 and
Corollary 119, v258 Theorem 288 and Observation M104 / v259 Corollary 121). Own code.

State integrals at x = 1/X (odd X) with phib.py, on straight lines through 0 (directions e^{-i theta}); every
integral is computed on two lines (-45 and -30 deg) and the relative difference is printed.
Series: exact S_X (mpmath); F(z; zeta e^{-s}) summed term by term in mpmath until the terms are < 1e-30 of the sum.
theta_c and sigma(theta) from v257 Lemma P347 as stated there, with own bisection.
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


def line_int(F, X, theta, step_div=40.0):
    b = X ** -0.5; cb = (b + 1 / b) / 2
    d = np.exp(-1j * theta)
    R = max(0.88 * cb / np.sin(theta), 8.0 / np.sqrt(np.sin(2 * theta)))
    h = min(b, 1.0) / step_div
    rho = np.arange(-np.floor(R / h), np.floor(R / h) + 1) * h
    v = F(rho * d, b)
    m = np.abs(v)
    return np.sum(v) * h * d, max(m[0], m[-1]) / m.max()


def gu(y, b, u):
    return np.exp(-1j * np.pi * y * y + 2 * np.pi * u * y - logphib(y, b))


def saddle_y(u, X):
    """saddle of E(y) = -pi i y^2 + 2 pi u y - log Phi_b(y): leading order by continuation in ut = u b from 0
    (w* = -log phi) of -w - Log(1 + e^w) = 2 pi i ut, then Newton on E'(y) = 0 with central differences"""
    b = X ** -0.5; ut = u * b
    w = mp.mpc(-mp.log(PHI))
    for k in range(1, 41):
        tgt = ut * k / 40
        w = mp.findroot(lambda v: -v - mp.log(1 + mp.exp(v)) - 2j * mp.pi * tgt, w)
    y = complex(w) / (2 * np.pi * b)
    E = lambda yy: (-1j * np.pi * yy * yy + 2 * np.pi * u * yy - logphib(np.array([yy]), b)[0])
    h = 1e-4 * max(1.0, abs(y))
    for _ in range(30):
        d1 = (E(y + h) - E(y - h)) / (2 * h); d2 = (E(y + h) - 2 * E(y) + E(y - h)) / h ** 2
        dy = -d1 / d2
        y += dy
        if abs(dy) < 1e-12 * max(1, abs(y)):
            break
    return y


def line_int_at(F, X, y0, theta, step_div=40.0):
    b = X ** -0.5; cb = (b + 1 / b) / 2
    d = np.exp(-1j * theta)
    R = max(0.88 * cb / np.sin(theta), 8.0 / np.sqrt(np.sin(2 * theta)))
    h = min(b, 1.0) / step_div
    rho = np.arange(-np.floor(R / h), np.floor(R / h) + 1) * h
    v = F(y0 + rho * d, b)
    m = np.abs(v)
    return np.sum(v) * h * d, max(m[0], m[-1]) / m.max(), m.max() * h / abs(np.sum(v) * h)


def Iu(u, X, both=True):
    """I(u) on lines at -45 and -30 deg through y0 = k s/8 (s the saddle), the valid one (contour.py) with least cancellation"""
    ys = saddle_y(u, X); b = X ** -0.5
    best = None
    for k in range(9):
        y0 = ys * k / 8
        if not (valid(y0, np.pi / 4, b) and valid(y0, np.pi / 6, b)):
            continue
        r1, e1, c1 = line_int_at(lambda y, b: gu(y, b, u), X, y0, np.pi / 4)
        if best is None or c1 < best[3]:
            best = (y0, r1, e1, c1)
    y0, r1, e1, c1 = best
    if not both:
        return r1, 0.0, e1
    r2, e2, c2 = line_int_at(lambda y, b: gu(y, b, u), X, y0, np.pi / 6)
    return r1, abs(r1 / r2 - 1), max(e1, e2)


def Ju(u, X):
    f = lambda y, b: gu(y, b, u) / (1 + np.exp(np.clip((2 * np.pi * y / b).real, -700, 700) + 1j * (2 * np.pi * y / b).imag))
    r1, e1 = line_int(f, X, np.pi / 6)
    r2, e2 = line_int(f, X, np.pi / 9)
    return r1, abs(r1 / r2 - 1), max(e1, e2)


def Pf(X):
    t = -2j * np.pi / X; b = X ** -0.5
    return 2 ** -0.5 / b * np.exp(np.pi ** 2 / (12 * t) + t / 6)


def SX(a, X):
    mp.mp.dps = 30
    z = mp.expjpi(2 * mp.mpf(a)); zeta = mp.expjpi(mp.mpf(2) / X)
    s = 0; poch = mp.mpc(1); qp = mp.mpc(1); zp = mp.mpc(1)
    for n in range(X):
        s += zp * qp * poch
        zp *= z; qp *= zeta ** (n + 1); poch *= 1 + zeta ** (n + 1)
    return complex(s)


def block_282():
    pr("-- Theorem 282 (v254): S_X/(1-2z^X) = i P e^{-pi i a}[J(a/b) - (I((a-1)/b) - z^X I(a/b))/(1-2z^X)] --")
    for X in (3, 5, 9, 15, 41):
        b = X ** -0.5
        for a in (0.13, 0.37, 0.5, 0.62, 0.95):
            z = np.exp(2j * np.pi * a); zX = z ** X
            lhs = SX(a, X) / (1 - 2 * zX)
            J, dJ, eJ = Ju(a / b, X); I1, d1, e1 = Iu((a - 1) / b, X); I0, d0, e0 = Iu(a / b, X)
            rhs = 1j * Pf(X) * np.exp(-1j * np.pi * a) * (J - (I1 - zX * I0) / (1 - 2 * zX))
            th = np.angle(zX)
            pr("  X = %2d a = %.2f (|arg z^X| = %.3f %s theta_c): |rhs/lhs - 1| = %.1e   (lines: %.0e %.0e %.0e, edges %.0e)" % (
                X, a, abs(th), ">" if abs(th) > 0.6746 else "<", abs(rhs / lhs - 1), dJ, d1, d0, max(eJ, e1, e0)))
    pr("   [%.0f s]" % (time.time() - T0))


def Yp(th):
    e = mp.expj(th); return mp.expj(th / 2) * (mp.expj(th / 2) + mp.sqrt(4 + e)) / 2


def sigma(th):
    th = mp.mpf(th)
    Y = Yp(abs(th)); u = mp.log(Y) / 2
    S = -u * u + 1j * abs(th) * u + (mp.polylog(2, -mp.exp(-2 * u)) + mp.pi ** 2 / 12) / 2
    return S.real


def block_288():
    pr("-- Observation M104 / v259 Corollary 121: phi I(b) = omega_X I(b + 1/b), omega_X = e^{3 pi i (X-5)/5}; and c_X(1/X) --")
    mp.mp.dps = 20
    for X in (5, 7, 9, 11, 15, 25, 35, 45):
        b = X ** -0.5
        Ib, dIb, _ = Iu(b, X); Ibb, dIbb, _ = Iu(b + 1 / b, X); Ibm, dIbm, _ = Iu(b - 1 / b, X)
        om = np.exp(3j * np.pi * (X - 5) / 5)
        Y0 = complex(Yp(0))
        cX = -Ibm + Ib / Y0
        pr("  X = %2d: |phi I(b)/(omega I(b+1/b)) - 1| = %.1e; |c_X(1/X)|/|I(b+1/b)| = %.3e, |omega - 1| = %.3f; |c_X - (omega-1) I(b+1/b)|/|I(b+1/b)| = %.1e  (lines %.0e)" % (
            X, abs(PHI * Ib / (om * Ibb) - 1), abs(cX) / abs(Ibb), abs(om - 1), abs(cX - (om - 1) * Ibb) / abs(Ibb), max(dIb, dIbb, dIbm)))
    pr("-- Theorem 288 (v258): |rho| <= |I(a/b)|/|I((a-1)/b)| must be <= 2 phi e^{-Vol X/pi}; ratio of the two --")
    sys.path.insert(0, '.')
    from vr import Vol
    for X in (11, 21, 41, 81, 161):
        b = X ** -0.5; worst = (0, None)
        rows = []
        for a in (0.05, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95):
            I0, d0, _ = Iu(a / b, X); I1, d1, _ = Iu((a - 1) / b, X)
            bound = 2 * PHI * np.exp(-float(Vol(mp.mpf(a))) * X / np.pi)
            r = abs(I0) / abs(I1) / bound
            if max(d0, d1) > 1e-6:   # the two lines disagree: cancellation on straight lines, value not trusted
                rows.append("%.2f:n/c" % a)
            else:
                rows.append("%.2f:%.3f" % (a, r))
        pr("  X = %3d: (|I(a/b)/I((a-1)/b)|)/(2 phi e^{-Vol X/pi}) at a = %s   [%.0f s]  (n/c: the two lines differ by > 1e-6)" % (X, " ".join(rows), time.time() - T0))


def Frad(a, X, s):
    """two passes: the first finds the largest term, the second sums with dps = 30 + log10(max term); a third at +15 digits must agree"""
    tot, n, big = _Frad(a, X, s, 20)
    dps = 30 + max(0, int(mp.log10(big)) + 1)  # the sum is O(1) or larger; big is the largest term
    tot2, n2, big2 = _Frad(a, X, s, dps)
    tot3, _, _ = _Frad(a, X, s, dps + 15)
    assert abs(tot3 / tot2 - 1) < 1e-15, (a, X, s, dps)
    return tot3, n2


def _Frad(a, X, s, dps):
    mp.mp.dps = dps
    z = mp.expjpi(2 * mp.mpf(a)); q = mp.expjpi(mp.mpf(2) / X) * mp.exp(-mp.mpf(s))
    tot = mp.mpc(0); term = mp.mpc(1); qn = mp.mpc(1); n = 0
    big = mp.mpf(0)
    while True:
        tot += term
        big = max(big, abs(term))
        qn *= q
        term *= z * qn * (1 + qn)
        n += 1
        if n > 20 and abs(term) < mp.mpf(10) ** (-30) * max(abs(tot), big * 1e-40) and abs(qn) < 0.5:
            return tot, n, big


def block_287():
    pr("-- Theorem 287 / Corollary 119 (v257): the radial limit at the odd root, both sides of theta_c --")
    mp.mp.dps = 30
    thc = mp.findroot(sigma, 0.67)
    pr("  theta_c by own root of sigma = %s (text: 0.674599479768)" % mp.nstr(thc, 13))
    for X in (3, 5, 7):
        for th in (0.3, float(thc) - 0.05, float(thc) + 0.05, 2.0):
            a = (th / (2 * np.pi) + 1) / X
            z = np.exp(2j * np.pi * a)
            lim = SX(a, X) / (1 - 2 * z ** X)
            sg = float(sigma(th))
            vals = []
            for s in (1e-2, 1e-3, 1e-4, 3e-5, 1e-5):
                F, n = Frad(a, X, s)
                if th > float(thc):
                    vals.append("%.1e" % abs(complex(F) / lim - 1))
                else:
                    vals.append("%.3f" % float(mp.log(abs(F)) - 2 * sg / (X * X * s) - 0.5 * mp.log(1 / mp.mpf(s))))
            kind = "|F/lim - 1|" if th > float(thc) else "log|F| - 2 sigma/(X^2 s) - log(1/s)/2"
            pr("  X = %d theta = %.4f (%s theta_c), a = %.5f: %s at s = 1e-2, 1e-3, 1e-4, 3e-5, 1e-5: %s   [%.0f s]" % (
                X, th, ">" if th > float(thc) else "<", a, kind, " ".join(vals), time.time() - T0))


if __name__ == "__main__":
    pr("== 23a.3 odd X and the Stokes line ==")
    for s in sys.argv[1:]:
        dict(t282=block_282, t288=block_288, t287=block_287)[s]()
