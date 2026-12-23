"""Faddeev's Phi_b by the integral formula, trapezoid rule on a shifted line (own code, round 23a).

log Phi_b(y) = int_{R + i h0} e^{-2 i y w} / (4 sinh(w b) sinh(w / b) w) dw,  h0 = pi Re(b)/2,
which lies above the pole at 0 and below the first pole i pi b of 1/sinh(w/b). The integrand is analytic in the
strip of half-width ~ pi b / 2 around the line, so the trapezoid rule with step b/8 has error ~ e^{-79}; it decays
like e^{-|u| (b + 1/b - 2 |Im y|)}, which fixes the range. Outside |Im y| <= 0.6 Re c_b the functional equation Phi_b(y - ib/2) = (1 + e^{2 pi b y}) Phi_b(y + ib/2)
is applied in steps of i b to bring y back (the log of the factors is summed; the branch of log does not matter for exp).
Convention: Phi_b(y) = (-q^{1/2} e^{2 pi b y}; q)_inf / (-qt^{1/2} e^{2 pi y/b}; qt)_inf, q = e^{2 pi i b^2}, qt = e^{-2 pi i/b^2}
(the v12 convention: p = qt^{1/2}). Double precision, vectorised over y.
"""
import numpy as np


def logphib(y, b, step=8.0, margin=45.0):
    y = np.atleast_1d(np.asarray(y, dtype=complex))
    b = complex(b)
    cb = (b + 1 / b).real / 2
    lim = 0.6 * cb
    out = np.zeros(y.shape, dtype=complex)
    yy = y.copy()
    # small steps i b with Phi_b(y) = Phi_b(y - i b)/(1 + e^{2 pi b (y - i b/2)}) (and the mirror) until |Im| <= lim
    kmax = int(np.ceil(max(0.0, np.max(np.abs(y.imag)) - lim) / abs(b.real))) if len(y) else 0
    for _ in range(kmax):
        up = yy.imag > lim
        dn = yy.imag < -lim
        if not (up.any() or dn.any()):
            break
        out[up] -= np.log(1 + np.exp(2 * np.pi * b * (yy[up] - 0.5j * b)))
        yy[up] -= 1j * b
        out[dn] += np.log(1 + np.exp(2 * np.pi * b * (yy[dn] + 0.5j * b)))
        yy[dn] += 1j * b
    return out + _logphib_strip(yy, b, step, margin)


def _logphib_strip(y, b, step, margin):
    br = b.real
    h0 = np.pi * br / 2
    h = abs(b) / step
    rate = (1 / b).real + br - 2 * np.max(np.abs(y.imag))
    U = margin / rate
    n = int(np.ceil(U / h))
    u = np.arange(-n, n + 1) * h
    w = u + 1j * h0
    den = 4 * np.sinh(w * b) * np.sinh(w / b) * w
    wt = h / den
    # chunk over y to keep memory small
    res = np.empty(y.shape, dtype=complex)
    for k in range(0, len(y), 512):
        yy = y[k:k + 512]
        res[k:k + 512] = np.exp(-2j * np.outer(yy, w)) @ wt
    return res


def logphib_product(y, b, tol=1e-17):
    """the product formula for Im b^2 > 0 (control)"""
    import mpmath as mp
    b = mp.mpc(b); q = mp.exp(2j * mp.pi * b * b); qt = mp.exp(-2j * mp.pi / (b * b))
    out = []
    for yy in np.atleast_1d(y):
        yy = mp.mpc(yy)
        num = mp.qp(-mp.exp(1j * mp.pi * b * b) * mp.exp(2 * mp.pi * b * yy), q)
        den = mp.qp(-mp.exp(-1j * mp.pi / (b * b)) * mp.exp(2 * mp.pi * yy / b), qt)
        out.append(complex(mp.log(num / den)))
    return np.array(out)
