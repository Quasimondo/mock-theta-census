"""Exploration for docs/addendum-v266.md (Claude Fable 5.2, 22 Dec 2026): one contour for all angles?

E_eps(w) = cos(eps) E_0(w) + sin(eps) E_90(w) with E_0 = -(Im V_eff(w) - Im V(w_0)), E_90 = Re V_eff(w) - Re V(w_0).
If a contour from the left end to the right end through w_0 lies in
    Q := {E_0 < 0} and {E_90 < 0}           (apart from w_0),
then E_eps < 0 on it for every 0 <= eps <= 90 deg at once: condition (L1) for all directions with one contour
(the idea of Lemma V of v26). The script tests by flood fill whether the two ends are connected inside
Q united with a small disc at w_0, with the wedge of V_eff taken for eps = 0, 30, 60, 85 degrees.
It also prints the two sectors of directions at w_0 that lie in Q (they have opening 45 degrees each).
Run: python3 quadrant_test.py    (about 1 minute)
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
LI = Li2(-np.exp(Wg))
st = np.ones((3, 3), int)
left = np.zeros(Wg.shape, bool); left[:, 0] = True
right = np.zeros(Wg.shape, bool); right[:, -1] = np.abs(im) < 2
def connected(mask):
    lab, n = ndimage.label(mask, structure=st)
    L = set(np.unique(lab[left & mask])) - {0}; R = set(np.unique(lab[right & mask])) - {0}
    return bool(L & R)
print("a | wedge angle | ends connected inside Q + disc | sector of descent directions at w_0 common to all eps (degrees)")
for a in (0.03, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.97):
    W0, W1 = roots(a); w0 = cmath.log(W0)
    V0 = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(Li2(-cmath.exp(w0)))
    V2 = -(1 + 2*W0)/(1 + W0)                                  # V''(w_0)
    # directions s with arg(V'' s^2) in (90, 180) degrees
    lo = (90 - math.degrees(cmath.phase(V2)))/2; hi = (180 - math.degrees(cmath.phase(V2)))/2
    out = []
    for epsd in (0, 30, 60, 85):
        V = -Wg*Wg/2 - 2j*PI*(a - 1)*Wg + LI
        ang = np.angle(Wg - 1j*PI)
        wedge = (IM > PI) & (ang > 0) & (ang < PI/2 + math.radians(epsd))
        V = np.where(wedge, V - 2j*PI*(Wg - 1j*PI), V) - V0
        Q = (V.imag > 0.001) & (V.real < -0.001)
        disc = np.abs(Wg - w0) < 0.1
        out.append("yes" if connected(Q | disc) else "NO")
    print("  %.2f   0/30/60/85: %s   directions %.1f .. %.1f (and opposite)" % (a, " ".join(out), lo % 180, hi % 180), flush=True)
