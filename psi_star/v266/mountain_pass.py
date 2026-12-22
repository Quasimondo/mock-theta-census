"""Exploration for docs/addendum-v266.md (Claude Fable 5.2, 22 Dec 2026): is the saddle w_0 = Log W_0 of the growing
integral I((a-1)/b) the mountain pass between the two ends of its contour, for x -> 0 at the angle eps = arg x?

Height function (so that |f_{a-1}(w)/f_{a-1}(w_0)| ~ exp(E(w)/(2 pi |x|))):
    E(w) = Re( i e^{-i eps} (V_eff(w) - V(w_0)) ),   V(w) = -w^2/2 - 2 pi i (a-1) w + Li_2(-e^w),
    V_eff = V with the principal (2 pi i-periodic) dilogarithm, minus 2 pi i (w - i pi) in the wedge
            {Im w > pi, 0 < arg(w - i pi) < 90 deg + eps}
(the wedge to the right of the ray of zeros of 1/Phi_b that starts at i pi in the direction i e^{i eps}; there
1/Phi_b carries the extra factor p e^{w/x}. E is continuous across the ray and across Im w = pi, Re w > 0.)
Domain: -0.9 pi < Im w < 2.9 pi (above the rays of poles of 1/Phi_b, below the next ray of zeros), |Re w| <= 9.
For each (a, eps) the script finds the minimax level c* := the smallest c for which the far left (Re w = -9) and the
far right (Re w = 9, |Im w| < 2) are connected inside {E < c}, by bisection with a flood fill on a grid of step 0.03,
and tests whether they are connected inside {E < -0.002} united with the disc |w - w_0| < 0.12.
    c* = 0 (within the grid) and 'through w_0: yes'  <=>  w_0 is the pass: a contour with (L1) exists.
Run: python3 mountain_pass.py    (about 2 minutes)
"""
import math, cmath, numpy as np
from scipy.special import spence
from scipy import ndimage
PI = math.pi
def Li2(u): return spence(1 - np.asarray(u, dtype=complex))
def roots(a):
    c = cmath.exp(-2j*PI*a); d = cmath.sqrt(1 + 4*c); W1 = (-1 + d)/2; W2 = (-1 - d)/2
    return (W1, W2) if W1.imag > 0 else (W2, W1)
h = 0.03
re = np.arange(-9, 9 + h/2, h); im = np.arange(-0.9*PI, 2.9*PI, h)
RE, IM = np.meshgrid(re, im); Wg = RE + 1j*IM
LI = Li2(-np.exp(Wg))                                    # principal, periodic
def height(a, eps):
    W0, W1 = roots(a); w0 = cmath.log(W0)
    V0 = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(Li2(-cmath.exp(w0)))
    V = -Wg*Wg/2 - 2j*PI*(a - 1)*Wg + LI
    ang = np.angle(Wg - 1j*PI)
    wedge = (IM > PI) & (ang > 0) & (ang < PI/2 + eps)
    V = np.where(wedge, V - 2j*PI*(Wg - 1j*PI), V)
    return (1j*cmath.exp(-1j*eps)*(V - V0)).real, w0
st = np.ones((3, 3), int)
left = np.zeros(Wg.shape, bool); left[:, 0] = True
right = np.zeros(Wg.shape, bool); right[:, -1] = np.abs(im) < 2
def connected(mask):
    lab, n = ndimage.label(mask, structure=st)
    L = set(np.unique(lab[left & mask])) - {0}; R = set(np.unique(lab[right & mask])) - {0}
    return bool(L & R)
print("a | eps | minimax level c* | connected through the disc at w_0 | connected below the saddle (without the disc)")
for a in (0.03, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.97):
    for epsd in (0, 5, 15, 30, 45, 60, 75, 85):
        E, w0 = height(a, math.radians(epsd))
        lo, hi = -3.0, 6.0
        if not connected(E < hi): cstar = float('inf')
        else:
            for _ in range(22):
                mid = (lo + hi)/2
                if connected(E < mid): hi = mid
                else: lo = mid
            cstar = hi
        disc = np.abs(Wg - w0) < 0.12
        thru = connected((E < -0.002) | disc); below = connected(E < -0.002)
        print("  %.2f  %2d   %+8.4f   %s   %s" % (a, epsd, cstar, "yes" if thru else "NO ", "yes" if below else "no"), flush=True)
