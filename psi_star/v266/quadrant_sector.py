"""Exploration for docs/addendum-v266.md: for which angles does ONE contour serve?  (Claude Fable 5.2, 22 Dec 2026)

Q_pp := {Im V(w) > Im V(w_0)} and {Re V(w) < Re V(w_0)}, V with the principal periodic dilogarithm (no wedge term).
For eps_max the wedge {Im w > pi, 0 < arg(w - i pi) < 90 deg + eps_max} is forbidden (there the potential changes
for eps <= eps_max). If the two ends are connected inside (Q_pp minus the wedge) united with a small disc at w_0, then
a single contour has E_eps < 0 away from w_0 for ALL 0 <= eps <= eps_max: (L1) for the whole sector at once.
The script prints, for each a, the largest eps_max in {0, 5, ..., 85} for which this holds.
Run: python3 quadrant_sector.py   (about 2 minutes)
"""
import math, cmath, numpy as np
from scipy.special import spence
from scipy import ndimage
PI = math.pi
def Li2(u): return spence(1 - np.asarray(u, dtype=complex))
def roots(a):
    c = cmath.exp(-2j*PI*a); d = cmath.sqrt(1 + 4*c); W1 = (-1 + d)/2; W2 = (-1 - d)/2
    return (W1, W2) if W1.imag > 0 else (W2, W1)
h = 0.02
re = np.arange(-9, 9 + h/2, h); im = np.arange(-0.9*PI, 2.9*PI, h)
RE, IM = np.meshgrid(re, im); Wg = RE + 1j*IM
LI = Li2(-np.exp(Wg)); ANG = np.angle(Wg - 1j*PI)
st = np.ones((3, 3), int)
left = np.zeros(Wg.shape, bool); left[:, 0] = True
right = np.zeros(Wg.shape, bool); right[:, -1] = np.abs(im) < 2
def connected(mask):
    lab, n = ndimage.label(mask, structure=st)
    L = set(np.unique(lab[left & mask])) - {0}; R = set(np.unique(lab[right & mask])) - {0}
    return bool(L & R)
print("a | largest eps_max (degrees) with one contour in Q_pp outside the wedge | r_g = 0 at eps (deg)")
for a in (0.03, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.95, 0.97):
    W0, W1 = roots(a); w0 = cmath.log(W0)
    V0 = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(Li2(-cmath.exp(w0)))
    V = -Wg*Wg/2 - 2j*PI*(a - 1)*Wg + LI - V0
    Q = (V.imag > 0.001) & (V.real < -0.001); disc = np.abs(Wg - w0) < 0.1
    best = None
    for epsd in range(0, 90, 5):
        wedge = (IM > PI) & (ANG > 0) & (ANG < PI/2 + math.radians(epsd) + 0.01)
        if connected((Q & ~wedge) | disc): best = epsd
        else: break
    rho = (V0 + PI**2/12).real; vol = -V0.imag
    thr = math.degrees(math.atan2(vol, -rho)) if rho < 0 else 90.0
    print("  %.2f   %s   %.1f" % (a, "none" if best is None else "%2d" % best, thr), flush=True)
