# 26c: Faddeev's function at real x = 1/X and the integrals I, J of the paper (main.tex, Sections 2, 5, 7), written new for
# this round (nothing from psi_star/stress25d).
#  L(w) := log Phi_b(w/(2 pi b)) = int_{R + i0} e^{-i w s} / (4 s sinh(pi x s) sinh(pi s)) ds        (paper (5.1) with xi = pi b s)
#  * |Re w| < 3: trapezoid rule on Im s = 1/2 (step h, |Re s| <= S); first Im w is moved into [-pi/2, pi/2] by
#      Phi(w) = Phi(w + 2 pi i x m) prod_{j=0}^{m-1} (1 + e^{w + (2j+1) pi i x})     (the first functional equation)
#  * Re w <= -3: the residues at s = ik, k >= 1:  L(w) = sum_k -i (-1)^k e^{k w} / (2k sin(pi k x)) (X not dividing k),
#      up to O(e^{X Re w});  Re w >= 3: the inversion relation L(w) = -L(-w) - t/24 + pi^2/(6t) + w^2/(2t), t = -2 pi i x.
#  Only e^{-L} is used.
#  I(a'/b) = (1/(2 pi b)) int e^{(-i w^2/(4 pi) + a' w)/x - L(w)} dw,  J(a/b): the same with the factor 1/(1 + e^{w/x}).
import math, cmath
import numpy as np
np.seterr(over='ignore', invalid='ignore', under='ignore', divide='ignore')

class Fad:
    def __init__(self, X, h=0.06, S=48.0):
        self.X = X; self.x = 1.0 / X; self.t = -2j * math.pi / X
        s = np.arange(-S, S + h / 2, h) + 0.5j
        self.s = s
        self.wt = h / (4 * s * np.sinh(math.pi * self.x * s) * np.sinh(math.pi * s))
        k = np.arange(1, 120); k = k[k % X != 0]
        self.k = k; self.kc = -1j * (-1.0)**k / (2 * k * np.sin(math.pi * k / X))
    def _core(self, w):
        return (np.exp(-1j * np.outer(w, self.s)) @ self.wt)
    def _left(self, w):
        return np.exp(np.outer(w, self.k)) @ self.kc
    def _mid(self, w):
        x = self.x
        m = np.round(-w.imag / (2 * math.pi * x)).astype(int)        # number of upward steps
        out = self._core(w + 2j * math.pi * x * m)
        corr = np.zeros(len(w), dtype=complex)
        for i in np.nonzero(m)[0]:
            mi = m[i]
            if mi > 0:
                j = np.arange(mi); corr[i] = np.sum(np.log(1 + np.exp(w[i] + (2 * j + 1) * 1j * math.pi * x)))
            else:
                j = np.arange(1, -mi + 1); corr[i] = -np.sum(np.log(1 + np.exp(w[i] - (2 * j - 1) * 1j * math.pi * x)))
        return out + corr
    def L(self, w):
        w = np.atleast_1d(np.asarray(w, dtype=complex)); out = np.empty(len(w), dtype=complex)
        le = w.real <= -3; ri = w.real >= 3; mi = ~(le | ri); t = self.t
        left = self._left if self.X >= 10 else self._mid       # the residue series drops O(e^{X Re w}): only for X >= 10
        if le.any(): out[le] = left(w[le])
        if ri.any(): out[ri] = -left(-w[ri]) - t / 24 + math.pi**2 / (6 * t) + w[ri]**2 / (2 * t)
        if mi.any(): out[mi] = self._mid(w[mi])
        return out

_GL = np.polynomial.legendre.leggauss(16)

def line(F, ap, w0, direction, kernel=False, panel=None, tol=1e-19):
    """(1/(2 pi b)) int over the line w0 + direction*r, r in R (direction a unit complex number), of the integrand;
    extended until the integrand at both ends is below tol times its maximum"""
    x = F.x; b = math.sqrt(x)
    panel = panel or min(0.25 * math.sqrt(x), 0.5 * x * 8)
    gx, gw = _GL
    def f(w):
        e = (-1j * w * w / (4 * math.pi) + ap * w) / x - F.L(w)
        if kernel:
            u = w / x
            e = e - np.where(u.real > 0, u + np.log1p(np.exp(-u)), np.log1p(np.exp(u)))
        return e
    total = 0j; R = 0.0; peak = -np.inf; segs = []
    # integrate outwards in both directions panel by panel
    for sgn in (1, -1):
        r = 0.0; quiet = 0
        while True:
            a0, a1 = r, r + sgn * panel
            rr = 0.5 * (a0 + a1) + 0.5 * (a1 - a0) * gx
            w = w0 + direction * rr
            e = f(w)
            peak = max(peak, e.real.max())
            segs.append((e, gw * 0.5 * abs(a1 - a0) * direction))      # increasing r on both sides
            if e.real.max() < peak + math.log(tol): quiet += 1
            else: quiet = 0
            if quiet >= 3: break
            r = a1
            if abs(r) > 400: raise RuntimeError("no decay")
    # sum with a common scale
    tot = 0j
    for e, wts in segs: tot += np.sum(np.exp(e - peak) * wts)
    return tot * cmath.exp(peak) / (2 * math.pi * b), peak
