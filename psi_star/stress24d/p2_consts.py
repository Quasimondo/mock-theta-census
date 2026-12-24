"""Round 24d, Priority 2: the constants of Section 5 (Lemma 5.2 (i), (ii); Lemma 5.3 (i), (ii)) and of Section 8 ((8.1)).
Lambda(w) = log Phi_b(w/(2 pi b)) from my round-23a phib.py (double precision); Li2(-e^w) from mpmath (principal in the
strip; the periodic power series for Re w <= 0 outside it). Grids in w; sup of the quotients."""
import numpy as np
import mpmath as mp
from realx import logphi_w

pr = lambda s: print(s, flush=True)
pr("== 24d.2 the constants of Section 5 ==")


def li2m(w):
    return complex(mp.polylog(2, -mp.exp(w)))


def li2_per(w):
    """the periodic power series for Re w <= 0"""
    return complex(mp.polylog(2, -mp.exp(complex(w.real, ((w.imag + np.pi) % (2 * np.pi)) - np.pi))))


def mod2pi(z):
    k = np.round(z.imag / (2 * np.pi))
    return z - 2j * np.pi * k


pr("-- Lemma 5.2 (i): sup over Re w <= 0, |Im w| <= pi of |Lambda(w) + Li2(-e^w)/t| e^{-Re w/2} (the constant C1) --")
rs = np.linspace(-12, 0, 49); ims = np.linspace(-np.pi, np.pi, 41)
for x in (2 / 3, 0.5, 0.25, 0.1, 0.05, 0.02, 0.01):
    b = np.sqrt(x); t = -2j * np.pi * x
    W = (rs[:, None] + 1j * ims[None, :]).ravel()
    lam = logphi_w(W, b)
    li = np.array([li2m(w) for w in W])
    d = np.abs(mod2pi(lam + li / t)) * np.exp(-W.real / 2)
    k = np.argmax(d)
    pr("  x = %.3f: C1 >= %.4f (at w = %.2f%+.2fi)" % (x, d[k], W[k].real, W[k].imag))
pr("-- Lemma 5.2 (ii): sup over |Im w| <= pi - eps1, Re w in [-12, 12], of |Lambda + Li2/t| / |t| (eps1 = 0.5, 1.0) --")
rs2 = np.linspace(-12, 12, 97)
for e1 in (0.5, 1.0):
    out = []
    for x in (0.5, 0.1, 0.02, 0.005):
        b = np.sqrt(x); t = -2j * np.pi * x
        ims2 = np.linspace(-np.pi + e1, np.pi - e1, 21)
        W = (rs2[:, None] + 1j * ims2[None, :]).ravel()
        lam = logphi_w(W, b)
        li = np.array([li2m(w) for w in W])
        d = np.abs(mod2pi(lam + li / t)) / abs(t)
        out.append("x=%.3f: %.4f" % (x, d.max()))
    pr("  eps1 = %.1f: " % e1 + "; ".join(out) + "   (bounded in x: the O(|t|) of (ii); the first correction is -(t/24) e^w/(1+e^w), so |.|/|t| -> about max|e^w/(1+e^w)|/24)")
pr("-- Lemma 5.3 (i): real x, Re w <= 0, Im w >= -pi: sup of (1/|Phi_b(w)|) / (2^N |exp(Li2(-e^w)/t)|), N the least integer with Im w - 2 pi N <= pi --")
for x in (2 / 3, 0.25, 0.05, 0.01):
    b = np.sqrt(x); t = -2j * np.pi * x
    best = 0
    for ii in np.linspace(-np.pi, 9 * np.pi, 41):
        W = rs + 1j * ii
        lam = logphi_w(W, b)
        N = max(0, int(np.ceil((ii - np.pi) / (2 * np.pi) - 1e-12)))
        li = np.array([li2_per(w) for w in W])
        q = np.exp(-lam.real) / (2 ** N * np.abs(np.exp(li / t)))
        best = max(best, q.max())
    pr("  x = %.3f: C >= %.4f" % (x, best))
pr("-- (8.1): 3/2 pi^2 tan(phi1) < Vol(z)/2 allows phi1 < arctan(Vol/(3 pi^2)); the bound used for Im V on C2' (min over C2' of Im V against -3/2 pi^2 tan phi1) --")
for a in (0.1, 0.3, 0.5, 0.8):
    z = np.exp(2j * np.pi * a)
    r = np.roots([1, 1, -1 / z]); Wq = r[0] if r[0].imag > 0 else r[1]
    xi = -Wq
    Vol = abs(float(mp.im(mp.polylog(2, xi))) + np.angle(1 - xi) * np.log(abs(xi)))
    phi1 = 0.99 * np.arctan(Vol / (3 * np.pi ** 2))
    etas = 2 * np.pi * (1 - a)
    mn = 9
    for eta in np.linspace(np.pi, 2 * np.pi, 400):
        rr = -(eta - np.pi) * np.tan(phi1)
        w = rr + 1j * eta
        Q = -w * w / 2 - 2j * np.pi * (a - 1) * w
        ImV = (Q + li2_per(w)).imag
        mn = min(mn, ImV)
    pr("  a = %.1f: Vol = %.4f, phi1 = %.4f rad (%.2f deg); min Im V on C2' = %.5f >= -3/2 pi^2 tan phi1 = %.5f: %s" % (
        a, Vol, phi1, np.degrees(phi1), mn, -1.5 * np.pi ** 2 * np.tan(phi1), mn >= -1.5 * np.pi ** 2 * np.tan(phi1)))
