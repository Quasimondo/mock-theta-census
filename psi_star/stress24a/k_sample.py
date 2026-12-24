"""Round 24a: sampled true margin of the statement (K) (v225 Lemma P285 (d)) with the text's function
D(Xi, sigma) = min_i max(Re(e^{-i phi} Xi) - gamma, dist(Xi, S_i(phi))), on the nodes uh = (pi/2 - 1.54 + 0.002a) + 0.002b i
(the text's node set), for the candidates |f| <= 0.47 with l_phi <= l0, at sigma = 0.35, 0.5, 1, 1.966, 2.5.
f at the nodes from python-flint (53 bits)."""
import math, time
import numpy as np
from flint import acb, arb, ctx
ctx.prec = 53
T0 = time.time()
V = float(acb.polylog(acb.exp(acb(0, 1) * arb.pi() / 3), 2).imag)
xs = math.pi / 2 - 1.54 + 0.002 * np.arange(1146)
ys = 0.002 * np.arange(601)
F = np.empty((601, 1146), complex)
for b, y in enumerate(ys):
    for a, x in enumerate(xs):
        uh = acb(x, y); u = uh - math.pi / 2
        v = acb(0, V / 2) + u * u / 2 - acb.polylog(acb.exp(acb(0, 1) * uh), 2) / 2
        F[b, a] = complex(float(v.real), float(v.imag))
print("f at %d nodes [%.0f s]" % (F.size, time.time() - T0))
UH = xs[None, :] + 1j * ys[:, None]


def dist_sector(Xi, a1, a2):
    """distance from Xi to the closed sector a1 <= arg <= a2 (0 <= a1 <= a2 <= pi/2)"""
    ang = np.angle(Xi); r = np.abs(Xi)
    inside = (ang >= a1) & (ang <= a2)
    d1 = np.where(np.cos(ang - a1) > 0, r * np.abs(np.sin(ang - a1)), r)
    d2 = np.where(np.cos(ang - a2) > 0, r * np.abs(np.sin(ang - a2)), r)
    return np.where(inside, 0.0, np.minimum(d1, d2))


for sg in (0.35, 0.5, 1.0, 1.5, 1.966, 2.5):
    ph = math.atan(sg); m = math.hypot(1, sg)
    g = m * (max(0, V * sg / (2 * m * m) - V / 36) + 0.0007)
    ell = UH.real * math.sin(ph) - UH.imag * math.cos(ph)
    cand = (np.abs(F) <= 0.46 + 4.66 * 0.002 / math.sqrt(2)) & (ell <= 0.004 + 0.002 / math.sqrt(2) + 2.62 * 0.001)
    Xi = F[cand]
    re = (np.exp(-1j * ph) * Xi).real - g
    D1 = np.maximum(re, dist_sector(Xi, ph, math.pi / 2))
    D2 = np.maximum(re, dist_sector(Xi, min(ph, math.pi / 3), ph))
    D = np.minimum(D1, D2)
    if D.size:
        k = np.argmin(D)
        print("  sigma = %.3f: %d candidates; smallest D = %.4f at uh = %.3f%+.3fi" % (sg, D.size, D[k], UH[cand][k].real, UH[cand][k].imag))
    else:
        print("  sigma = %.3f: no candidates" % sg)
print("  text: smallest D 0.0408 at sigma = 0.35, uh = 0.455 + 0.152i; 0.0698 at 0.5; 0.1618 at 1; no pairs for sigma > 1.966   [%.0f s]" % (time.time() - T0))
