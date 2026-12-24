"""Round 24a, Priority 1: v225 Lemma P285 (f) gamma < 0.3975 by bisection, and sampled true margins of (e1)-(e7). f1 refinement: 0.3975 - gamma(sigma) > 0 on [0.35, 20] by bisection (the 2000-interval run in c_285k.py e
loses ~0.003 to interval dependency near sigma = 2.5). Also sampled true margins of (e1)-(e7)."""
import math, cmath
from flint import arb, acb
from ivlib import *
from c_285k import gam, THS
from c_rect import fnum
def cert(a, b, d=0):
    v = arb("0.3975") - gam(iv(a, b))
    if v.lower() > 0: return 1, float(v.lower())
    if d > 30: raise SystemExit("f1 FAILED at %r" % a)
    m = (a + b) / 2
    n1, l1 = cert(a, m, d + 1); n2, l2 = cert(m, b, d + 1)
    return n1 + n2, min(l1, l2)
n, lo = cert(0.35, 20.0)
print("  f1: 0.3975 - gamma(sigma) > 0 on [0.35, 20]: CERTIFIED by bisection (%d intervals, certified margin %.5f)" % (n, lo))
Vf = float(V.mid())
fxb = fnum(-1.47)
mins = {}
for k in range(0, 196501):
    s = 0.35 + k * 1e-4; ph = math.atan(s); c, sn = math.cos(ph), math.sin(ph); m = math.hypot(1, s)
    g = m * (max(0, Vf * s / (2 * m * m) - Vf / 36) + 0.0007)
    e = cmath.exp(-1j * ph)
    vals = dict(e1=(e * fxb).real - g - 0.03, e2=0.47 * math.cos(math.pi / 3 - ph) - g - 0.06,
                e3=0.468 * min(math.cos(math.radians(59.7) - ph), math.cos(math.radians(66) - ph)) - g - 0.06,
                e4=math.pi ** 2 / 3 * c - g - 0.09, e6=0.411 * c + Vf / 2 * sn - g - 0.2, e7=6.5 * c - g - 0.3, f1=0.3975 - g)
    for nm, v in vals.items():
        if v < mins.get(nm, (9,))[0]: mins[nm] = (v, s)
print("  sampled true margins (sigma step 1e-4): " + "; ".join("%s %.5f at sigma %.3f" % (nm, v, s) for nm, (v, s) in sorted(mins.items())))
# e5 sampled
best = (9, 0, 0)
for k in range(0, 19651, 10):
    s = 0.35 + k * 1e-3; ph = math.atan(s); c = math.cos(ph); m = math.hypot(1, s)
    g = m * (max(0, Vf * s / (2 * m * m) - Vf / 36) + 0.0007)
    for j in range(0, 951):
        x = -1.47 + j * (1.47 - math.pi / 6) / 950
        v = (cmath.exp(-1j * ph) * fnum(x)).real + math.pi * (x + math.pi / 2) * c - g - 0.007
        if v < best[0]: best = (v, s, x)
print("  e5 sampled true margin: %.5f at sigma %.3f, x %.4f" % best)
