"""Round 23d, Priority 3: v260 numerically. Own code (phib.py, contour.py, vr.py from my round 23a).

F_k(z) = sum_{n=0}^{k/2-1} z^n q0^{n(n+1)/2} (-q0; q0)_n, q0 = e^{2 pi i h/k} (exact finite sum, mpmath);
W_[h](T; p) = sum_{n<=(h-1)/2} (-T)^n p^{n(n+1)} (p; p^2)_n, p0 = e^{-pi i k/h}, T0 = e^{pi i (2a-1) k/h};
Pi(z; x0) as in v252/v255 with t = -2 pi i x0, x0 = h/k;  K(a) = -pi i (W+1)(20W^2+9W+2)/(6 (2W+1)^3) (v262 / v252).
Theorem 291: F_k = i P e^{-pi i a} [J(a/b) - I((a-1)/b) W(T0; p0) + p0 T0 I(a/b) W(p0^2 T0; p0)], b = (h/k)^{1/2},
P = 2^{-1/2} e^{pi^2/(12t) + t/6}/b; I on lines through the saddle (valid by contour.py), J on the -45 deg line through 0
(and -30 deg as a check).
"""
import sys, time, math
import numpy as np
import mpmath as mp
from phib import logphib
from contour import valid
import vr

T0 = time.time()
PHI = (1 + 5 ** 0.5) / 2


def pr(s):
    print(s, flush=True)


def Fk(a, h, k, dps):
    with mp.workdps(dps):
        z = mp.expjpi(2 * mp.mpf(a)); q = mp.expjpi(mp.mpf(2 * h) / k)
        s = mp.mpc(0); poch = mp.mpc(1); zp = mp.mpc(1); qp = mp.mpc(1)
        for n in range(k // 2):
            if n:
                qn = q ** n
                poch *= 1 + qn; zp *= z; qp *= qn
            s += zp * qp * poch
        return +s


def Wh(T, p, h):
    s = 0; poch = 1
    for n in range((h - 1) // 2 + 1):
        if n:
            poch *= 1 - p ** (2 * n - 1)
        s += (-T) ** n * p ** (n * (n + 1)) * poch
    return s


def Kfun(a):
    z, W = vr.saddle(a)
    return -mp.pi * 1j * (W + 1) * (20 * W * W + 9 * W + 2) / (6 * (2 * W + 1) ** 3)


def block_292():
    pr("-- Theorem 292 (v260): D = (k/h)(F_k/(W_[h](T0; p0) Pi) - 1) against K(a); and Cor 124: (1/k) log|F_k| against Vol/(2 pi h) --")
    for h in (3, 9, 15):
        for a in (0.3, 0.5, 0.7):
            Ka = Kfun(a); vol = vr.Vol(a)
            out = []; rates = []
            for k0 in (100, 200, 400, 800, 1000):
                k = k0
                while math.gcd(h, k) != 1 or k % 2:
                    k += 1
                dps = 40 + k // 8
                F = Fk(a, h, k, dps)
                with mp.workdps(dps):
                    p0 = mp.expjpi(-mp.mpf(k) / h); T = mp.expjpi((2 * mp.mpf(a) - 1) * k / h)
                    Wv = Wh(T, p0, h)
                    Pv = vr.Pi(a, mp.mpf(k) / h)
                    D = (mp.mpf(k) / h) * (F / (Wv * Pv) - 1)
                out.append((k, D, abs(Wv)))
                rates.append(float(mp.log(abs(F)) / k))
            pr("  h = %2d, a = %.1f: D at k = %s: %s; K(a) = %s; |W_[h]| = %s; (1/k)log|F| at the last k: %.5f (Vol/(2 pi h) = %.5f)   [%.0f s]" % (
                h, a, ",".join(str(o[0]) for o in out), " ".join("%.3f%+.3fi" % (complex(o[1]).real, complex(o[1]).imag) for o in out),
                mp.nstr(Ka, 5), " ".join("%.2f" % float(o[2]) for o in out), rates[-1], float(vol / (2 * mp.pi * h)), time.time() - T0))


# ----- Theorem 291: state integrals at real x0 = h/k (from my round 23a p3.py, with b = (h/k)^{1/2})
def line_int_at(F, b, y0, theta, step_div=40.0):
    cb = (b + 1 / b) / 2
    d = np.exp(-1j * theta)
    R = max(0.88 * cb / np.sin(theta), 8.0 / np.sqrt(np.sin(2 * theta)))
    h = min(b, 1.0) / step_div
    rho = np.arange(-np.floor(R / h), np.floor(R / h) + 1) * h
    v = F(y0 + rho * d)
    return np.sum(v) * h * d


def gu(y, b, u):
    with np.errstate(over="ignore", invalid="ignore"):
        return np.exp(-1j * np.pi * y * y + 2 * np.pi * u * y - logphib(y, b))


def saddle_y(u, b):
    ut = u * b
    w = mp.mpc(-mp.log(PHI))
    for kk in range(1, 41):
        tgt = ut * kk / 40
        w = mp.findroot(lambda v: -v - mp.log(1 + mp.exp(v)) - 2j * mp.pi * tgt, w)
    y = complex(w) / (2 * np.pi * b)
    E = lambda yy: (-1j * np.pi * yy * yy + 2 * np.pi * u * yy - logphib(np.array([yy]), b)[0])
    hh = 1e-4 * max(1.0, abs(y))
    for _ in range(30):
        d1 = (E(y + hh) - E(y - hh)) / (2 * hh); d2 = (E(y + hh) - 2 * E(y) + E(y - hh)) / hh ** 2
        dy = -d1 / d2; y += dy
        if abs(dy) < 1e-12 * max(1, abs(y)):
            break
    return y


def Iu(u, b):
    ys = saddle_y(u, b)
    best = None
    for kk in range(9):
        y0 = ys * kk / 8
        if not (valid(y0, np.pi / 4, b) and valid(y0, np.pi / 6, b)):
            continue
        r1 = line_int_at(lambda y: gu(y, b, u), b, y0, np.pi / 4)
        r2 = line_int_at(lambda y: gu(y, b, u), b, y0, np.pi / 6)
        c = abs(r1 / r2 - 1)
        if best is None or c < best[1]:
            best = (r1, c)
    return best


def Ju(u, b):
    f = lambda y: gu(y, b, u) / (1 + np.exp(np.clip((2 * np.pi * y / b).real, -700, 700) + 1j * (2 * np.pi * y / b).imag))
    r1 = line_int_at(f, b, 0j, np.pi / 4); r2 = line_int_at(f, b, 0j, np.pi / 6)
    return r1, abs(r1 / r2 - 1)


def block_291():
    pr("-- Theorem 291 (v260): the exact formula at q0 = e^{2 pi i h/k} --")
    for h, k, a in ((3, 8, 0.3), (5, 12, 0.45), (7, 16, 0.62), (9, 20, 0.21), (11, 24, 0.8), (3, 28, 0.55)):
        x0 = h / k; b = x0 ** 0.5; t = -2j * np.pi * x0
        F = complex(Fk(a, h, k, 40))
        p0 = np.exp(-1j * np.pi * k / h); T = np.exp(1j * np.pi * (2 * a - 1) * k / h)
        J, dJ = Ju(a / b, b); I1, d1 = Iu((a - 1) / b, b); I0, d0 = Iu(a / b, b)
        P = 2 ** -0.5 * np.exp(np.pi ** 2 / (12 * t) + t / 6) / b
        rhs = 1j * P * np.exp(-1j * np.pi * a) * (J - I1 * Wh(T, p0, h) + p0 * T * I0 * Wh(p0 * p0 * T, p0, h))
        pr("  h = %2d, k = %2d, a = %.2f: |rhs/F_k - 1| = %.1e  (lines: J %.0e, I((a-1)/b) %.0e, I(a/b) %.0e; |F_k| = %.3g)   [%.0f s]" % (
            h, k, a, abs(rhs / F - 1), dJ, d1, d0, abs(F), time.time() - T0))
    pr("  control: the same with W_[h] replaced by 1 (the even-root formula of v22 Theorem 14, wrong here):")
    for h, k, a in ((3, 8, 0.3), (9, 20, 0.21)):
        x0 = h / k; b = x0 ** 0.5; t = -2j * np.pi * x0
        F = complex(Fk(a, h, k, 40))
        p0 = np.exp(-1j * np.pi * k / h); T = np.exp(1j * np.pi * (2 * a - 1) * k / h)
        J, _ = Ju(a / b, b); I1, _ = Iu((a - 1) / b, b); I0, _ = Iu(a / b, b)
        P = 2 ** -0.5 * np.exp(np.pi ** 2 / (12 * t) + t / 6) / b
        rhs = 1j * P * np.exp(-1j * np.pi * a) * (J - I1 + p0 * T * I0)
        pr("  h = %2d, k = %2d: |rhs/F_k - 1| = %.2f" % (h, k, abs(rhs / F - 1)))


if __name__ == "__main__":
    pr("== 23d.3 v260 numerically ==")
    for s in sys.argv[1:]:
        dict(t291=block_291, t292=block_292)[s]()
