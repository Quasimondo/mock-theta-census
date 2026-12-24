# 25d: Faddeev's function and the integrals I, J of the z-family paper (main.tex), own code.
#   Lambda(w) = log Phi_b(w/(2 pi b)) = int_{R + i0} e^{-i w s} / (4 s sinh(pi s) sinh(pi x s)) ds   (|Im w| < pi(1 + Re x))
# evaluated by the trapezoid rule on the line Im s = 1/2 (between the poles at 0 and i), after moving Im w into
# [-pi/2, pi/2] with the functional equation Phi(w + 2 pi i x) = Phi(w)/(1 + e^{pi i x} e^w)
# (i.e. Lambda(w) = Lambda(w - 2 pi i x m) - sum_{j=1}^m log(1 + e^{w - (2j-1) pi i x}) for m >= 0, and the inverse for m < 0).
# Only exp(-Lambda) is used, so the branches of the logarithms do not matter. numpy complex128, vectorised in w.
import numpy as np
np.seterr(over='ignore', invalid='ignore', divide='ignore')   # np.where evaluates both branches of the kernel; the overflowing one is discarded

class Faddeev:
    def __init__(self, x, h=0.02, S=None):
        self.x = complex(x)
        self.h = h
        self.S = S if S is not None else 30.0
        s = np.arange(-self.S, self.S + h / 2, h) + 0.5j
        self.s = s
        self.wt = h / (4 * s * np.sinh(np.pi * s) * np.sinh(np.pi * self.x * s))

    def _core(self, w):
        # w: array with |Im w| <= ~pi/2 + pi|x|
        return (np.exp(-1j * np.outer(w, self.s)) * self.wt[None, :]).sum(axis=1)

    def _series(self, w):
        # Re w <= -3 (real x = 1/X with X integer): residues of the upper half-plane,
        # Lambda(w) = sum_{k >= 1, X does not divide k} -i (-1)^k e^{k w}/(2 k sin(pi k/X)) + O(e^{X Re w})
        X = int(round(1 / self.x.real))
        k = np.arange(1, 80); k = k[k % X != 0]
        return (np.exp(np.outer(w, k)) * (-1j * (-1.0)**k / (2 * k * np.sin(np.pi * k / X)))[None, :]).sum(axis=1)

    def Lam(self, w):
        w = np.atleast_1d(np.asarray(w, dtype=complex))
        if abs(self.x.imag) < 1e-15 and abs(1 / self.x.real - round(1 / self.x.real)) < 1e-12 and round(1 / self.x.real) >= 10:
            out = np.empty_like(w)
            le = w.real <= -3; ri = w.real >= 3; mid = ~(le | ri)
            if le.any(): out[le] = self._series(w[le])
            if ri.any():
                t = -2j * np.pi * self.x; wr = w[ri]
                out[ri] = -self._series(-wr) + (-t / 24 + np.pi**2 / (6 * t) + wr**2 / (2 * t))
            if mid.any(): out[mid] = self._Lam_general(w[mid])
            return out
        return self._Lam_general(w)

    def _Lam_general(self, w):
        w = np.atleast_1d(np.asarray(w, dtype=complex))
        x = self.x
        step = (2j * np.pi * x)
        m = np.round(w.imag / step.imag).astype(int)      # number of shifts to bring Im w near 0
        wr = w - m * step
        out = self._core(wr)
        corr = np.zeros_like(w)
        for i, (wi, mi) in enumerate(zip(w, m)):
            if mi > 0:
                j = np.arange(1, mi + 1)
                corr[i] = -np.sum(np.log(1 + np.exp(wi - (2 * j - 1) * 1j * np.pi * x)))
            elif mi < 0:
                # Lambda(w) = Lambda(w + 2 pi i x |m|) + sum_{j=1}^{|m|} log(1 + e^{w + (2j-1) pi i x})
                j = np.arange(1, -mi + 1)
                corr[i] = np.sum(np.log(1 + np.exp(wi + (2 * j - 1) * 1j * np.pi * x)))
        return out + corr

import cmath, math
import mpmath as mp

def shape(a):
    """W (Im W > 0) and W1 = -1 - W for W^2 + W = 1/z, z = e^{2 pi i a}; w0 = Log W, w1 = Log W1"""
    z = cmath.exp(2j * math.pi * a)
    r = cmath.sqrt(1 + 4 / z)
    Ws = [(-1 + r) / 2, (-1 - r) / 2]
    W = Ws[0] if Ws[0].imag > 0 else Ws[1]
    W1 = -1 - W
    return W, W1, cmath.log(W), cmath.log(W1)

def Vk(w, a, k):
    return complex(-w * w / 2 - 2j * math.pi * (a + k) * w + mp.polylog(2, -mp.exp(w)))

def line_integral(F, f_extra, ap, x, wc, theta, R, h):
    """(1/(2 pi b)) int e^{Q(w)/t - Lambda(w)} f_extra(w) dw on the line wc + r e^{i theta}, |r| <= R, oriented by r"""
    t = -2j * math.pi * x
    b = cmath.sqrt(x)
    r = np.arange(-R, R + h / 2, h)
    e = cmath.exp(1j * theta)
    w = wc + r * e
    Q = -w * w / 2 - 2j * math.pi * ap * w
    Lam = np.concatenate([F.Lam(w[i:i + 2000]) for i in range(0, len(w), 2000)])
    g = np.exp(Q / t - Lam) * f_extra(w)
    ends = max(abs(g[0]), abs(g[-1])) / max(abs(g).max(), 1e-300)
    return complex(np.sum(g) * h * e / (2 * math.pi * b)), ends, abs(g).max()

def steepest_theta(a, ap, x, wc):
    """direction of steepest descent at wc for exp(V/t), V = Q + Li2(-e^w), chosen with arg in (-pi/2, 0]"""
    t = -2j * math.pi * x
    ew = cmath.exp(wc)
    V2 = -1 - ew / (1 + ew)
    th = (math.pi + cmath.phase(t) - cmath.phase(V2)) / 2
    while th > 0: th -= math.pi
    while th <= -math.pi: th += math.pi
    if th < -math.pi / 2: th += math.pi       # bring into (-pi/2, pi/2]
    if th > 0: th -= math.pi / 2 * 0          # keep
    return th

def I_int(a, ap, x, F, crit, R=None, hfac=6.0):
    """I(a'/b) at real or complex x on the steepest line through the critical point crit (w0 for a' = a - 1, w1 for a' = a)"""
    th = steepest_theta(a, ap, x, crit)
    h = abs(x) / hfac
    if R is None:
        R = 1.0
    while True:
        val, ends, mx = line_integral(F, lambda w: 1.0, ap, x, crit, th, R, h)
        if ends < 1e-16: return val, th, R
        R *= 1.5
        if R > 40: raise RuntimeError("I: no decay on the line")

def J_int(a, x, F, delta=math.pi / 4, R=1.0, hfac=6.0):
    b = cmath.sqrt(x)
    th = cmath.phase(b) - delta
    h = abs(x) / hfac
    def ker(w):
        u = w / x
        return np.where(u.real > 0, np.exp(-u) / (1 + np.exp(-u)), 1 / (1 + np.exp(u)))
    while True:
        val, ends, mx = line_integral(F, ker, a, x, 0j, th, R, h)
        if ends < 1e-16: return val
        R *= 1.5
        if R > 40: raise RuntimeError("J: no decay")

def F_root(a, X):
    """sum_{n < X/2} z^n q0^{n(n+1)/2} (-q0; q0)_n, exact in mpmath"""
    with mp.workdps(30 + X // 3):          # the products (-q0; q0)_n are as large as 2^n: cancellation
        z = mp.expjpi(2 * mp.mpf(a)); q0 = mp.expjpi(mp.mpf(2) / X)
        s = mp.mpc(0); poch = mp.mpc(1)
        for n in range(X // 2):
            s += z**n * q0**(n * (n + 1) // 2) * poch
            poch *= (1 + q0**(n + 1))
        return complex(s)

def P_real(x):
    t = -2j * math.pi * x
    return cmath.exp(math.pi**2 / (12 * t) + t / 6) / (math.sqrt(2) * cmath.sqrt(x))

# ---------------- path integrals with Gauss-Legendre panels ----------------
_GL = np.polynomial.legendre.leggauss(20)

def path_nodes(segs, panel):
    """nodes and weights (dw) for a polygonal path given as a list of (start, end); panels of length <= panel"""
    W = []; N = []
    gx, gw = _GL
    for (A, B) in segs:
        L = abs(B - A)
        n = max(1, int(math.ceil(L / panel)))
        for k in range(n):
            a0 = A + (B - A) * k / n; b0 = A + (B - A) * (k + 1) / n
            mid = (a0 + b0) / 2; half = (b0 - a0) / 2
            N.append(mid + half * gx); W.append(half * gw)
    return np.concatenate(N), np.concatenate(W)

def integrate(F, ap, x, segs, extra=None, panel=None):
    t = -2j * math.pi * x
    b = cmath.sqrt(x)
    panel = panel if panel is not None else abs(x) / 2
    w, dw = path_nodes(segs, panel)
    Q = -w * w / 2 - 2j * math.pi * ap * w
    Lam = np.concatenate([F.Lam(w[i:i + 2000]) for i in range(0, len(w), 2000)])
    g = np.exp(Q / t - Lam)
    if extra is not None: g = g * extra(w)
    return complex(np.sum(g * dw) / (2 * math.pi * b)), np.abs(g)

def C1_tail(ap, x, R):
    """(1/(2 pi b)) int e^{Q(w)/t} dw on w = r + 2 pi i, r from -inf to -R (there Phi_b = 1 to within e^{-R}):
    with kappa = 1/(2t), B = -(2 pi i + 2 pi i a')/t:  e^{Q(2 pi i)/t} e^{B^2/(4 kappa)} sqrt(pi)/(2 sqrt(kappa)) erfc(sqrt(kappa)(R + B/(2 kappa)))"""
    t = -2j * mp.pi * x
    kap = 1 / (2 * t)
    w0 = 2j * mp.pi
    B = (-w0 - 2j * mp.pi * ap) / t
    Q0 = (-w0 * w0 / 2 - 2j * mp.pi * ap * w0) / t
    val = mp.exp(Q0 + B * B / (4 * kap)) * mp.sqrt(mp.pi) / (2 * mp.sqrt(kap)) * mp.erfc(mp.sqrt(kap) * (R + B / (2 * kap)))
    return complex(val / (2 * mp.pi * mp.sqrt(x)))

def I_grow(a, x, F, R1=40.0, R5=None):
    """I((a-1)/b) on the paper's contour C = C1..C5 (Section 8.1), real x; the far part of C1 (Re w < -R1,
    where Phi_b = 1 to e^{-R1}) in closed form"""
    W, W1, w0, w1 = shape(a)
    r0 = w0.real
    R5 = R5 if R5 is not None else r0 + 45 * abs(x) / (1 - a) + 1
    segs = [(-R1 + 2j * math.pi, 2j * math.pi), (2j * math.pi, 1j * math.pi), (1j * math.pi, r0 + 1j * math.pi), (r0 + 1j * math.pi, r0 + 0j), (r0 + 0j, R5 + 0j)]
    val, g = integrate(F, a - 1, x, segs)
    # the tail beyond Re w = -R1 is of the size e^{-a R1/x}; it is added only where it matters
    # (where it is negligible the erfc form is badly conditioned and is skipped)
    tail = 0j
    if a * R1 / abs(x) < 60:
        with mp.workdps(40):
            tail = C1_tail(a - 1, x, R1)
    return val + tail, float(g[-1] / g.max())

def I_dec(a, x, F, R=None):
    """I(a/b) on the horizontal line through w1 (Section 7)"""
    W, W1, w0, w1 = shape(a)
    R = R if R is not None else 6.0
    while True:
        segs = [(w1 - R, w1 + R)]
        val, g = integrate(F, a, x, segs)
        if max(g[0], g[-1]) / g.max() < 1e-17: return val
        R *= 1.5

def J_line(a, x, F, delta=math.pi / 4, R=1.5):
    b = cmath.sqrt(x); e = cmath.exp(1j * (cmath.phase(b) - delta))
    def ker(w):
        u = w / x
        return np.where(u.real > 0, np.exp(-u) / (1 + np.exp(-u)), 1 / (1 + np.exp(u)))
    while True:
        val, g = integrate(F, a, x, [(-R * e, R * e)], extra=ker, panel=abs(x) / 3)
        if max(g[0], g[-1]) / g.max() < 1e-17: return val
        R *= 1.5
