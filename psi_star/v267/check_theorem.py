"""Numerical checks for docs/addendum-v267.md (Claude Fable 5.2, 22 Dec 2026). Floating point; this is not the certificate.

1. The contours of contours.json sampled densely (floats, another dilogarithm): the smallest value of Im D / min(dist^2, dist)
   and the largest of Re D / min(dist^2, dist) on C_a, for three a in each of the 65 boxes; the geometric facts.
2. The enclosures of certify_contour.py: on random boxes, sampled values of g must lie inside the ball the script works with.
3. Theorem 299: G = -i P e^{-pi i a} I((a-1)/b), by quadrature over C_a with Faddeev's function from its product formula,
   against T_grow, at |x| = 1/40 and 1/80, arg x = 10, 35, 60 degrees.
4. The same integral over another contour (the -45 degree line through w_0 used in v265).
Run: python3 check_theorem.py        (about 3 minutes)
"""
import math, cmath, json, random, time, sys
import numpy as np
from scipy.special import spence
PI = math.pi; t00 = time.time(); allok = True
def ok(c, msg):
    global allok
    allok = allok and bool(c); print(("PASS  " if c else "FAIL  ") + msg, flush=True)
def Li2(u): return spence(1 - np.asarray(u, dtype=complex))
def W0f(a):
    c = cmath.exp(-2j*PI*a); r = cmath.sqrt(1 + 4*c); W = (-1 + r)/2
    return W if W.imag > 0 else (-1 - r)/2
def Vf(w, a): return -w*w/2 - 2j*PI*(a - 1)*w + Li2(-np.exp(w))
T = json.load(open('contours.json')); EPS = math.radians(T['eps']); E = 1j*cmath.exp(1j*EPS)

def pieces(a, b, n=3000, far=14.0):
    """the pieces of C_a from left to right as arrays of points (floats), for the box b of the table"""
    w0 = cmath.log(W0f(a)); d = cmath.exp(1j*math.radians(b['th'])); etaL = b['eta_L']
    sR = w0.imag/d.imag; rR = (w0 - sR*d).real
    if b['case'] == 'B':
        A = np.array([[d.real, -E.real], [d.imag, -E.imag]]); s, u = np.linalg.solve(A, np.array([-w0.real, PI - w0.imag]))
        uL = (etaL - PI)/E.imag; corner = 1j*PI + uL*E
        mid = [('ray', 1j*PI + np.linspace(uL, u, n)*E)]; sEnd = s
    else:
        sEnd = (etaL - w0.imag)/d.imag; corner = w0 + sEnd*d; mid = []
    out = [('left', corner - np.linspace(far, 0, n))] + mid + [('line', w0 + np.linspace(sEnd, -sR, 2*n)*d), ('axis', rR + np.linspace(0, far, n) + 0j)]
    return w0, d, out

# ---------------------------------------------------------------- 1
mI = 9.0; mR = -9.0; geo = True; where = None
for b in T['boxes']:
    for a in (b['a_lo'], (b['a_lo'] + b['a_hi'])/2, b['a_hi']):
        w0, d, P = pieces(a, b)
        V0 = complex(Vf(np.array([w0]), a)[0])
        for name, w in P:
            dist = np.abs(w - w0); keep = dist > 1e-3; w = w[keep]; dist = dist[keep]; sc = np.minimum(dist**2, dist)
            D = Vf(w, a) - V0
            v = (D.imag/sc).min()
            if v < mI: mI = v; where = (a, name)
            mR = max(mR, (D.real/sc).max())
            lam = ((w - 1j*PI)*cmath.exp(-1j*EPS)).real
            geo = geo and not np.any((w.imag > PI + 1e-9) & (lam > 1e-9)) and not np.any((w.real > 0) & (w.imag >= PI)) and w.imag.max() < 3*PI and w.imag.min() > -1e-9
ok(mI >= 0.05 and mR < 0 and geo, "1. 65 boxes x 3 values of a, about 12000 points on each contour: min of Im D/min(dist^2, dist) = %.3f (at a = %.2f on the piece '%s'; certified: >= 0.05), max of Re D/min(dist^2, dist) = %.3f (certified: <= 0); no point in the wedge, none with Re w > 0 and Im w >= pi, all with 0 <= Im w < 3 pi" % (mI, where[0], where[1], mR))

# ---------------------------------------------------------------- 2
import certify_contour as cc
from flint import arb, acb
random.seed(7); bad = 0; tot = 0; tight = 0.0
for trial in range(300):
    b = random.choice(T['boxes']); d = cmath.exp(1j*math.radians(b['th'])); dA = acb(d.real, d.imag)
    a0 = random.uniform(b['a_lo'], b['a_hi'] - 0.002); a1 = a0 + random.uniform(1e-4, 0.002)
    s0 = random.uniform(-b['S_R'], b['S_L'] - 0.05); s1 = s0 + random.uniform(1e-3, 0.05)
    ac = arb((a0 + a1)/2); sc = arb((s0 + s1)/2); ra = (a1 - a0)/2; rs = (s1 - s0)/2
    a = arb((a0 + a1)/2, ra); s = arb((s0 + s1)/2, rs)
    gc = cc.Vfun(cc.w0(ac) + sc*dA, ac) - cc.Vfun(cc.w0(ac), ac)
    w = cc.w0(a) + s*dA; v1 = cc.V1(w, a)
    g = gc + dA*v1*arb(0, rs) + (v1*cc.dw0(a) - 2*arb.pi()*acb(0, 1)*s*dA)*arb(0, ra)
    for j in range(20):
        af = random.uniform(a0, a1); sf = random.uniform(s0, s1); w0f = cmath.log(W0f(af))
        val = complex(Vf(np.array([w0f + sf*d]), af)[0] - Vf(np.array([w0f]), af)[0]); tot += 1
        if not (g.real.contains(arb(val.real, 1e-11)) or g.real.overlaps(arb(val.real, 1e-11))) or not g.imag.overlaps(arb(val.imag, 1e-11)): bad += 1
    tight = max(tight, float(g.imag.rad()))
ok(bad == 0, "2. mean value enclosures of g on 300 random boxes (s, a) of the line: %d of %d sampled values outside (largest radius of an enclosure %.3f)" % (bad, tot, tight))

# ---------------------------------------------------------------- 3
def l1p(L):
    L = np.asarray(L, dtype=complex); big = L.real > 30
    return np.where(big, L + np.log1p(np.exp(-np.where(big, L, 0))), np.log1p(np.exp(np.where(big, 0, L))))
def logf(w, al, x):                           # log of (2 pi b) e^{-w^2/(2t) + al w/x}/Phi_b(w) e^{pi^2/(12 t)}, product formula, Im x > 0
    t = -2j*PI*x; lq = 2j*PI*x; lp = -1j*PI/x
    w = np.asarray(w, dtype=complex); out = -w*w/(2*t) + al*w/x + PI**2/(12*t)
    nq = int((40 + max(0.0, w.real.max()))/(-lq.real)) + 2
    for i in range(0, len(w), 500):
        ww = w[i:i + 500]; j = np.arange(nq)[:, None]
        num = l1p(lq*(j + 0.5) + ww[None, :]).sum(axis=0)
        m = (ww/x).real.max(); npf = int((40 + max(0.0, m))/(-2*lp.real)) + 2
        jp = np.arange(npf)[:, None]
        den = l1p(lp*(2*jp + 1) + (ww/x)[None, :]).sum(axis=0)
        out[i:i + 500] += den - num
    return out
def box_of(a):
    for b in T['boxes']:
        if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12: return b
def G_contour(a, x):
    w0, d, P = pieces(a, box_of(a), n=1500, far=6.0); t = -2j*PI*x; tot = 0
    for name, w in P:
        f = np.exp(logf(w, a - 1, x)); dw = np.diff(w)
        tot += np.sum((f[1:] + f[:-1])/2*dw)
    return tot*(-1j*cmath.exp(-1j*PI*a)*cmath.exp(t/6)/(2**0.5*2*PI*x))
def T_grow(a, x):
    t = -2j*PI*x; W = W0f(a); w0 = cmath.log(W); V0 = complex(Vf(np.array([w0]), a)[0])
    return (1 + W)*cmath.exp(w0/2)*cmath.sqrt(PI/(t*(1 + 2*W)))*cmath.exp((V0 + PI**2/12)/t)
def G_line45(a, x):
    w0 = cmath.log(W0f(a)); d = cmath.exp(-1j*PI/4); du = 0.004; u = np.arange(-6, 6 + du/2, du); t = -2j*PI*x
    return np.sum(np.exp(logf(w0 + u*d, a - 1, x)))*du*d*(-1j*cmath.exp(-1j*PI*a)*cmath.exp(t/6)/(2**0.5*2*PI*x))
print("   a | arg x | |x| | |T_grow| | |G/T_grow - 1|/|t| | (the same with G over the -45 degree line)")
worst = 0; ratio = 0; w4 = 0
for a in (0.30, 0.50, 0.75, 0.95):
    for epsd in (10, 35, 60):
        r = []
        for N in (40, 80):
            x = cmath.exp(1j*math.radians(epsd))/N; t = abs(2*PI*x)
            G = G_contour(a, x); Tg = T_grow(a, x); rel = abs(G/Tg - 1)/t; r.append(rel)
            G2 = G_line45(a, x); rel2 = abs(G2/Tg - 1)/t
            print("   %.2f  %4.1f  1/%d  %9.3e  %6.3f  %6.3f" % (a, epsd, N, abs(Tg), rel, rel2), flush=True)
            worst = max(worst, rel)
            w4 = max(w4, abs(G2/G - 1))
        ratio = max(ratio, r[1]/max(r[0], 1e-9))
ok(worst < 1.0 and ratio < 1.6, "3. Theorem 299 at 24 points: |G/T_grow - 1| <= %.3f |t|; from |x| = 1/40 to 1/80 this quotient changes by at most the factor %.2f (an O(t) term)" % (worst, ratio))
ok(w4 < 1e-4, "4. G over C_a and over the -45 degree line through w_0 (the line used in v265) agree at all 24 points: relative difference <= %.1e (two quadratures with steps 0.004)" % w4)
print("ALL CHECKS PASS" if allok else "SOME CHECK FAILED", " (%.0f s)" % (time.time() - t00))
