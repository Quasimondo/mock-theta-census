"""Round 23b, Priority 2: G = T_grow (1 + c1 t + ...) at an angle (v267 Thm 299, v268 Thm 300, v269 Thm 301, v270 Thm 302).

G = -i P e^{-pi i a} I((a-1)/b),  P = 2^{-1/2} e^{pi^2/(12 t) + t/6}/b,  t = -2 pi i x,
T_grow = (1 + W0) W0^{1/2} (pi/(t (1 + 2 W0)))^{1/2} e^{(V(w0) + pi^2/12)/t}  (principal roots, W0^{1/2} = e^{w0/2}).
I(u) by my own quadrature (phib.py and contour.py, copied from my round 23a): straight lines in the y-plane
through k/8 of the saddle (k = 0..8), the valid one (no pole of 1/Phi_b between it and the line through 0) with the
least cancellation, at two angles (the local steepest-descent angle, clipped to the admissible range, and 0.15 rad
from it); this is not the contour of the text (a polygon in the w-plane through w0).
Reported: r = (G/T_grow - 1)/t at |x| = 1/20 ... 1/300, and a linear extrapolation of r in |x| from the last pair.
"""
import sys, time, math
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
        lv = -1j * np.pi * y * y + 2 * np.pi * u * y - logphib(y, b)
    sh = np.max(lv.real)
    v = np.exp(lv - sh)
    m = np.abs(v)
    s = np.sum(v) * h * d
    return s, sh, max(m[0], m[-1]) / m.max(), m.max() * h / abs(s)


def saddle(u, b):
    ut = complex(u * b)
    w = mp.mpc(-mp.log(PHI))
    for k in range(1, 41):
        tgt = ut * k / 40
        w = mp.findroot(lambda v: -v - mp.log(1 + mp.exp(v)) - 2j * mp.pi * tgt, w)
    y = complex(w) / (2 * np.pi * b)
    E = lambda yy: (-1j * np.pi * yy * yy + 2 * np.pi * u * yy - logphib(np.array([yy]), b)[0])
    h = 1e-4 * max(1.0, abs(y))
    d2 = None
    for _ in range(30):
        d1 = (E(y + h) - E(y - h)) / (2 * h); d2 = (E(y + h) - 2 * E(y) + E(y - h)) / h ** 2
        dy = -d1 / d2; y += dy
        if abs(dy) < 1e-12 * max(1, abs(y)):
            break
    return y, d2


def Ilog(u, x):
    """log I(u) (complex), the relative difference of two lines, the cancellation factor"""
    b = np.sqrt(complex(x)); beta = np.angle(b)
    ys, d2 = saddle(u, b)
    phi_sd = (np.pi - np.angle(d2)) / 2           # direction angle of steepest descent (mod pi)
    th_sd = (-phi_sd) % np.pi                      # as theta with direction e^{-i theta}, in [0, pi)
    lo, hi = 0.05, (np.pi / 2 - beta) - 0.05
    th1 = min(max(th_sd, lo), hi)
    th2 = th1 + 0.15 if th1 + 0.15 < hi else th1 - 0.15
    best = None
    for k in range(9):
        y0 = ys * k / 8
        if not (valid(y0, th1, b) and valid(y0, th2, b)):
            continue
        r = lint(u, b, y0, th1)
        if best is None or r[3] < best[1][3]:
            best = (y0, r)
    y0, r1 = best
    r2 = lint(u, b, y0, th2)
    v1 = np.log(r1[0]) + r1[1]; v2 = np.log(r2[0]) + r2[1]
    return v1, abs(np.exp(v1 - v2) - 1), r1[3]


def roots(a):
    z = np.exp(2j * np.pi * a); r = np.sqrt(complex(1 + 4 / z))
    W = (-1 + r) / 2
    if W.imag <= 0 and a < 1:
        W = (-1 - r) / 2
    return z, W


def logTgrow(a, x):
    t = -2j * np.pi * x
    z, W = roots(a); w0 = np.log(W)
    V0 = complex(-w0 * w0 / 2 - 2j * np.pi * (a - 1) * w0 + mp.polylog(2, -mp.exp(w0)))
    return np.log(1 + W) + w0 / 2 + 0.5 * np.log(np.pi / (t * (1 + 2 * W))) + (V0 + np.pi ** 2 / 12) / t


def logG(a, x):
    t = -2j * np.pi * x; b = np.sqrt(complex(x))
    lI, dl, cf = Ilog((a - 1) / b, x)
    lP = -0.5 * np.log(2) + np.pi ** 2 / (12 * t) + t / 6 - np.log(b)
    return np.log(-1j) + lP - 1j * np.pi * a + lI, dl, cf


def block(name, avals, angles=(0, 15, 30, 45, 60), Xs=(20, 40, 80, 160, 300)):
    pr("-- %s: r = (G/T_grow - 1)/t at |x| = %s --" % (name, ", ".join("1/%d" % X for X in Xs)))
    for a in avals:
        for ang in angles:
            rs = []; flag = []
            for X in Xs:
                x = np.exp(1j * np.radians(ang)) / X
                t = -2j * np.pi * x
                lg, dl, cf = logG(a, x)
                ratio = np.exp(lg - logTgrow(a, x))
                rs.append((ratio - 1) / t)
                flag.append(dl)
            x1, x2 = 1 / Xs[-2], 1 / Xs[-1]
            lim = rs[-1] + (rs[-1] - rs[-2]) * x2 / (x1 - x2)
            pr("  a = %.2f, arg x = %2d: r = %s; extrapolated %.4f%+.4fi; max line diff %.0e   [%.0f s]" % (
                a, ang, " ".join("%.4f%+.4fi" % (v.real, v.imag) for v in rs), lim.real, lim.imag, max(flag), time.time() - T0))


if __name__ == "__main__":
    pr("== 23b.2 the growing integral at an angle ==")
    which = sys.argv[1:]
    if "t299" in which:
        block("Theorem 299 (v267)", (0.3, 0.5, 0.95))
    if "t300" in which:
        block("Theorem 300 (v268); the statement covers arg x <= eps_1(a): 15 deg at a = 0.05, 20 deg at a = 0.10", (0.05, 0.1))
    if "t301" in which:
        block("Theorem 301 (v269)", (0.99,))
    if "t302" in which:
        block("Theorem 302 (v270)", (0.95, 0.99, 1.0))
