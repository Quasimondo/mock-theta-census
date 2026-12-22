"""Numerical checks for docs/addendum-v268.md (Claude Fable 5.2, 22 Dec 2026). Floating point; this is not the certificate.

1. The contours of contours2.json sampled densely (floats, another dilogarithm): the smallest value of Im D / min(dist^2, dist)
   and the largest of Re D / min(dist^2, dist) on C_a, for three a in each of the 25 boxes; the geometric facts.
2. Theorem 300: G = -i P e^{-pi i a} I((a-1)/b), by quadrature over C_a with Faddeev's function from its product formula,
   against T_grow, at |x| = 1/40 and 1/80, for six pairs (a, arg x) inside the staircase.
3. Failure test: with c = 0.2 in place of 0.02 the certificate must refuse the box [0.05, 0.06].
Run: python3 check_theorem2.py        (about 1 minute)
"""
import math, cmath, json, time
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
T = json.load(open('contours2.json'))
def pieces(a, b, n=1500, far=14.0):
    w0 = cmath.log(W0f(a)); e = 1j*cmath.exp(1j*math.radians(b['eps'])); d = cmath.exp(1j*math.radians(b['th']))
    X = complex(*b['X']); Y = 1j*PI + 0.15*e; U = 1j*PI + (b['eta_L'] - PI)/e.imag*e
    M = w0 + b['s2']*d; K = w0 - b['s1']*d; R = b['R'] + 0j
    lin = lambda A, B, m=n: A + np.linspace(0, 1, m)*(B - A)
    return w0, [('left', U - np.linspace(far, 0, n)), ('ray', lin(U, Y, 2*n)), ('Y->X', lin(Y, X)), ('X->M', lin(X, M)), ('core', lin(M, K)), ('K->R', lin(K, R, 2*n)), ('axis', R + np.linspace(0, far, n))]

# ---------------------------------------------------------------- 1
mI = 9.0; mR = -9.0; geo = True; where = None; per = {}
for b in T['boxes']:
    le = ((1j*cmath.exp(1j*math.radians(b['eps'])))/1j)
    for a in (b['a_lo'], (b['a_lo'] + b['a_hi'])/2, b['a_hi']):
        w0, P = pieces(a, b); V0 = complex(Vf(np.array([w0]), a)[0])
        for name, w in P:
            dist = np.abs(w - w0); keep = dist > 1e-3; w = w[keep]; dist = dist[keep]; sc = np.minimum(dist**2, dist)
            D = Vf(w, a) - V0; v = (D.imag/sc).min()
            per[b['eps']] = min(per.get(b['eps'], 9.0), v)
            if v < mI: mI = v; where = (a, name)
            mR = max(mR, (D.real/sc).max())
            lam = ((w - 1j*PI)/le).real
            geo = geo and not np.any((w.imag > PI + 1e-9) & (lam > 1e-9)) and not np.any((w.real > 0) & (w.imag >= PI)) and w.imag.max() < 3*PI and w.imag.min() > -1e-9
ok(mI >= 0.02 and mR < 0 and geo, "1. 25 boxes x 3 values of a, about 15000 points on each contour: min of Im D/min(dist^2, dist) = %.3f (at a = %.2f on the piece '%s'; certified: >= 0.02), max of Re D/min(dist^2, dist) = %.3f (certified: <= 0); per wedge angle the minima are %s; no point in the wedge, none with Re w > 0 and Im w >= pi, all with 0 <= Im w < 3 pi" % (mI, where[0], where[1], mR, ", ".join("%d deg: %.3f" % (k, v) for k, v in sorted(per.items()))))

# ---------------------------------------------------------------- 2
def l1p(L):
    L = np.asarray(L, dtype=complex); big = L.real > 30
    return np.where(big, L + np.log1p(np.exp(-np.where(big, L, 0))), np.log1p(np.exp(np.where(big, 0, L))))
def logf(w, al, x):                           # log of (2 pi b) e^{-w^2/(2t) + al w/x}/Phi_b(w) e^{pi^2/(12 t)}, product formula, Im x > 0
    t = -2j*PI*x; lq = 2j*PI*x; lp = -1j*PI/x
    w = np.asarray(w, dtype=complex); out = -w*w/(2*t) + al*w/x + PI**2/(12*t)
    nq = int((40 + max(0.0, w.real.max()))/(-lq.real)) + 2
    for i in range(0, len(w), 300):
        ww = w[i:i + 300]; j = np.arange(nq)[:, None]
        num = l1p(lq*(j + 0.5) + ww[None, :]).sum(axis=0)
        m = (ww/x).real.max(); npf = int((40 + max(0.0, m))/(-2*lp.real)) + 2
        jp = np.arange(npf)[:, None]
        den = l1p(lp*(2*jp + 1) + (ww/x)[None, :]).sum(axis=0)
        out[i:i + 300] += den - num
    return out
def box_of(a):
    for b in T['boxes']:
        if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12: return b
def G_contour(a, x):
    w0, P = pieces(a, box_of(a), n=700, far=5.0); t = -2j*PI*x; tot = 0
    for name, w in P:
        f = np.exp(logf(w, a - 1, x)); tot += np.sum((f[1:] + f[:-1])/2*np.diff(w))
    return tot*(-1j*cmath.exp(-1j*PI*a)*cmath.exp(t/6)/(2**0.5*2*PI*x))
def T_grow(a, x):
    t = -2j*PI*x; W = W0f(a); w0 = cmath.log(W); V0 = complex(Vf(np.array([w0]), a)[0])
    return (1 + W)*cmath.exp(w0/2)*cmath.sqrt(PI/(t*(1 + 2*W)))*cmath.exp((V0 + PI**2/12)/t)
print("   a | arg x | |x| | |T_grow| | |G/T_grow - 1|/|t|")
worst = 0; ratio = 0
for a, epsd in ((0.05, 6), (0.05, 15), (0.10, 20), (0.17, 30), (0.22, 40), (0.27, 50)):
    r = []
    for N in (40, 80):
        x = cmath.exp(1j*math.radians(epsd))/N; t = abs(2*PI*x)
        G = G_contour(a, x); Tg = T_grow(a, x); rel = abs(G/Tg - 1)/t; r.append(rel); worst = max(worst, rel)
        print("   %.2f  %2d  1/%d  %9.3e  %6.3f" % (a, epsd, N, abs(Tg), rel), flush=True)
    ratio = max(ratio, r[1]/max(r[0], 1e-9))
ok(worst < 2.0 and ratio < 1.6, "2. Theorem 300 at 12 points: |G/T_grow - 1| <= %.3f |t|; from |x| = 1/40 to 1/80 this quotient changes by at most the factor %.2f (an O(t) term)" % (worst, ratio))

# ---------------------------------------------------------------- 3
import certify_contour2 as cc
from flint import arb
cc.C = arb(20)/100; cc.NMAX = 200000
info, err = cc.box(0.05, 0.06, 15.0)
ok(info is None, "3. with c = 0.2 the certificate refuses the box [0.05, 0.06] (%s)" % (str(err)[:60] if err else "it passed"))
print("ALL CHECKS PASS" if allok else "SOME CHECK FAILED", " (%.0f s)" % (time.time() - t00))
