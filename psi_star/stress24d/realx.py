"""Round 24d: the paper's integrals at real x (own code; Faddeev's function from my round-23a phib.py, reused).
In w = 2 pi b y (paper (5.3)): I(a'/b) = (1/(2 pi b)) int e^{Q(w)/t} / Phi_b(w) dw, Q = -w^2/2 - 2 pi i a' w, t = -2 pi i x;
J(a/b) the same with the factor 1/(1 + e^{w/x}) and a' = a.
Lines: I on the line through the critical point (w0 for a' = a - 1, w1 for a' = a) in the steepest-descent direction
d = sqrt(-t/V''), after checking that no zero of Phi_b (w = -i pi (1 + x) - 2 pi i (x k + n)) lies between it and a line
through 0 with the same direction; J on lines through 0 (two directions, compared). Trapezoid rule, double precision."""
import os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23a"))
from phib import logphib


def shape(a):
    z = np.exp(2j * np.pi * a)
    r = np.roots([1, 1, -1 / z])
    W = r[0] if r[0].imag > 0 else r[1]
    W1 = -1 - W
    return z, W, W1, np.log(W), np.log(W1)


def zeros_w(x, N=60):
    k, n = np.meshgrid(np.arange(N), np.arange(N))
    return (-1j * np.pi * (1 + x) - 2j * np.pi * (x * k + n)).ravel()


def valid(ws, d, x):
    Z = zeros_w(x)
    s0 = np.imag(Z / d)              # side relative to the line through 0, direction d
    s1 = np.imag((Z - ws) / d)
    return not np.any(np.sign(s0) != np.sign(s1))


def line_int(f, w0, d, b, h, rmax):
    r = np.arange(-rmax, rmax + h / 2, h)
    w = w0 + r * d
    v = f(w)
    m = np.abs(v)
    return np.sum(v) * h * d, m.max(), max(m[0], m[-1]) / m.max()


def logphi_w(w, b):
    return logphib(w / (2 * np.pi * b), b)


def I_int(ap, x, ws, d, h=None, rmax=None):
    b = np.sqrt(x); t = -2j * np.pi * x
    if h is None:
        h = min(0.02, abs(x) / 6)
    if rmax is None:
        rmax = 20 * np.sqrt(abs(x)) + 8
    f = lambda w: np.exp((-w * w / 2 - 2j * np.pi * ap * w) / t - logphi_w(w, b))
    val, mx, edge = line_int(f, ws, d, b, h, rmax)
    return val / (2 * np.pi * b), mx, edge


def J_int(a, x, delta, h=None, rmax=None):
    b = np.sqrt(x); t = -2j * np.pi * x
    if h is None:
        h = min(0.02, abs(x) / 6)
    if rmax is None:
        rmax = 20 * np.sqrt(abs(x)) + 10
    def f(w):
        s = w / x
        with np.errstate(over="ignore"):
            lk = np.where(s.real > 0, s + np.log1p(np.exp(-s)), np.log1p(np.exp(s)))
        return np.exp((-w * w / 2 - 2j * np.pi * a * w) / t - logphi_w(w, b) - lk)
    val, mx, edge = line_int(f, 0j, np.exp(-1j * delta), b, h, rmax)
    return val / (2 * np.pi * b), mx, edge


def steep(ws, W, x):
    t = -2j * np.pi * x
    Vpp = -(1 + 2 * W) / (1 + W)
    d = np.sqrt(-t / Vpp)
    if d.real < 0:
        d = -d
    return d / abs(d)


def P_of(x):
    t = -2j * np.pi * x; b = np.sqrt(x)
    return np.exp(np.pi ** 2 / (12 * t) + t / 6) / (np.sqrt(2) * b)


def three_terms(a, x, deltaJ=np.pi / 4):
    """the three terms of Theorem 2.4 / 2.5 at real x: G = I((a-1)/b), D = I(a/b), J = J(a/b), and diagnostics"""
    z, W, W1, w0, w1 = shape(a)
    d0 = steep(w0, W, x); d1 = steep(w1, W1, x)
    ok0 = valid(w0, d0, x); ok1 = valid(w1, d1, x)
    G = I_int(a - 1, x, w0, d0)
    D = I_int(a, x, w1, d1)
    J = J_int(a, x, deltaJ)
    return dict(G=G[0], D=D[0], J=J[0], ok=(ok0, ok1), edges=(G[2], D[2], J[2]), d=(d0, d1), z=z, W=W, W1=W1, w0=w0, w1=w1)
