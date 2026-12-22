"""Numerical checks for docs/addendum-v269.md (Claude Fable 5.2, 22 Dec 2026). Floating point; this is not the certificate.

1. The window contours of windows.json sampled densely: the smallest value of Im(e^{-i e} D)/min(dist^2, dist), e = e1, e2,
   and, on a grid of angles inside each window, of -E_eps/min(dist^2, dist); the geometric facts.
2. The contours of high.json (0.95 <= a <= 0.99) sampled: Im D/min(dist^2, dist) and Re D/min(dist^2, dist).
3. Theorem 301: G by quadrature over the contours against T_grow at |x| = 1/40, 1/80.
4. Failure test: with c = 0.5 the window certificate must refuse the box [0.05, 0.06] of the window [30, 60].
Run: python3 check_theorem3.py        (about 1 minute)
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
TW = json.load(open('windows.json')); TH = json.load(open('high.json'))
lin = lambda A, B, m: A + np.linspace(0, 1, m)*(B - A)
def pieces_w(a, b, n=1200, far=14.0):          # the shape of v268 / windows
    w0 = cmath.log(W0f(a)); e = 1j*cmath.exp(1j*math.radians(b['eps'])); d = cmath.exp(1j*math.radians(b['th']))
    X = complex(*b['X']); Y = 1j*PI + 0.15*e; U = 1j*PI + (b['eta_L'] - PI)/e.imag*e
    M = w0 + b['s2']*d; K = w0 - b['s1']*d; R = b['R'] + 0j
    return w0, [('left', U - np.linspace(far, 0, n)), ('ray', lin(U, Y, 2*n)), ('Y->X', lin(Y, X, n)), ('X->M', lin(X, M, n)), ('core', lin(M, K, n)), ('K->R', lin(K, R, 2*n)), ('axis', R + np.linspace(0, far, n))]
def pieces_h(a, b, n=1500, far=14.0):          # the shape of v267, case A
    w0 = cmath.log(W0f(a)); d = cmath.exp(1j*math.radians(b['th'])); assert b['case'] == 'A'
    sEnd = (b['eta_L'] - w0.imag)/d.imag; corner = w0 + sEnd*d; sR = w0.imag/d.imag; rR = (w0 - sR*d).real
    return w0, [('left', corner - np.linspace(far, 0, n)), ('line', w0 + np.linspace(sEnd, -sR, 2*n)*d), ('axis', rR + np.linspace(0, far, n) + 0j)]

# ---------------------------------------------------------------- 1
res = {}; geo = True; inner = 9.0
for b in TW['boxes']:
    key = (b['e1'], b['eps']); le = cmath.exp(1j*math.radians(b['eps']))
    for a in (b['a_lo'], (b['a_lo'] + b['a_hi'])/2, b['a_hi']):
        w0, P = pieces_w(a, b); V0 = complex(Vf(np.array([w0]), a)[0])
        for name, w in P:
            dist = np.abs(w - w0); keep = dist > 1e-3; w = w[keep]; dist = dist[keep]; sc = np.minimum(dist**2, dist)
            D = Vf(w, a) - V0
            for e in (b['e1'], b['eps']):
                v = ((cmath.exp(-1j*math.radians(e))*D).imag/sc).min()
                if v < res.get(key, (9, 0, ''))[0]: res[key] = (v, a, name)
            for e in np.linspace(b['e1'], b['eps'], 7):
                inner = min(inner, ((cmath.exp(-1j*math.radians(e))*D).imag/sc).min())
            lam = ((w - 1j*PI)/le).real
            geo = geo and not np.any((w.imag > PI + 1e-9) & (lam > 1e-9)) and not np.any((w.real > 0) & (w.imag >= PI)) and w.imag.max() < 3*PI and w.imag.min() > -1e-9
mn = min(v[0] for v in res.values())
ok(mn >= 0.05 and inner >= mn - 1e-9 and geo, "1. window contours, 2 x 25 boxes x 3 values of a: smallest value of Im(e^{-i e} D)/min(dist^2, dist) at the two ends of the window: %s (certified: >= 0.05); over 7 angles inside each window the minimum is %.3f; no point in the wedge of e2, none with Re w > 0 and Im w >= pi" % ("; ".join("[%d, %d]: %.3f (a = %.2f, %s)" % (k[0], k[1], v[0], v[1], v[2]) for k, v in sorted(res.items())), inner))

# ---------------------------------------------------------------- 2
mI = 9.0; mR = -9.0; g2 = True
for b in TH['boxes']:
    for a in (b['a_lo'], (b['a_lo'] + b['a_hi'])/2, b['a_hi']):
        w0, P = pieces_h(a, b); V0 = complex(Vf(np.array([w0]), a)[0])
        for name, w in P:
            dist = np.abs(w - w0); keep = dist > 1e-3; w = w[keep]; dist = dist[keep]; sc = np.minimum(dist**2, dist)
            D = Vf(w, a) - V0; mI = min(mI, (D.imag/sc).min()); mR = max(mR, (D.real/sc).max())
            lam = ((w - 1j*PI)*cmath.exp(-1j*PI/3)).real
            g2 = g2 and not np.any((w.imag > PI + 1e-9) & (lam > 1e-9)) and not np.any((w.real > 0) & (w.imag >= PI))
ok(mI >= 0.05 and mR < 0 and g2, "2. contours for 0.95 <= a <= 0.99 (16 boxes x 3 values of a): min of Im D/min(dist^2, dist) = %.3f (certified: >= 0.05; the rate on the real axis is eta* = 2 pi (1 - a) >= 0.063), max of Re D/min(dist^2, dist) = %.3f" % (mI, mR))

# ---------------------------------------------------------------- 3
def l1p(L):
    L = np.asarray(L, dtype=complex); big = L.real > 30
    return np.where(big, L + np.log1p(np.exp(-np.where(big, L, 0))), np.log1p(np.exp(np.where(big, 0, L))))
def logf(w, al, x):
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
def G_over(P, a, x):
    t = -2j*PI*x; tot = 0
    for name, w in P:
        f = np.exp(logf(w, a - 1, x)); tot += np.sum((f[1:] + f[:-1])/2*np.diff(w))
    return tot*(-1j*cmath.exp(-1j*PI*a)*cmath.exp(t/6)/(2**0.5*2*PI*x))
def T_grow(a, x):
    t = -2j*PI*x; W = W0f(a); w0 = cmath.log(W); V0 = complex(Vf(np.array([w0]), a)[0])
    return (1 + W)*cmath.exp(w0/2)*cmath.sqrt(PI/(t*(1 + 2*W)))*cmath.exp((V0 + PI**2/12)/t)
def find(T, a, eps=None):
    for b in T['boxes']:
        if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12 and (eps is None or b['e1'] <= eps <= b['eps']): return b
print("   a | arg x | |x| | |T_grow| | |G/T_grow - 1|/|t|")
worst = 0; ratio = 0
for a, epsd in ((0.05, 20), (0.05, 45), (0.05, 60), (0.12, 35), (0.20, 55), (0.28, 60), (0.97, 10), (0.97, 60), (0.99, 30), (0.99, 60)):
    r = []
    for N in (40, 80):
        x = cmath.exp(1j*math.radians(epsd))/N; t = abs(2*PI*x)
        if a < 0.5: w0, P = pieces_w(a, find(TW, a, epsd), n=600, far=5.0)
        else: w0, P = pieces_h(a, find(TH, a), n=2500, far=40.0 if a > 0.98 else 12.0)
        G = G_over(P, a, x); Tg = T_grow(a, x); rel = abs(G/Tg - 1)/t; r.append(rel); worst = max(worst, rel)
        print("   %.2f  %2d  1/%d  %9.3e  %6.3f" % (a, epsd, N, abs(Tg), rel), flush=True)
    ratio = max(ratio, r[1]/max(r[0], 1e-9))
ok(worst < 2.0 and ratio < 1.6, "3. Theorem 301 at 20 points: |G/T_grow - 1| <= %.3f |t|; from |x| = 1/40 to 1/80 this quotient changes by at most the factor %.2f (an O(t) term)" % (worst, ratio))

# ---------------------------------------------------------------- 4
import certify_window as cw
from flint import arb
cw.C = arb(50)/100; cw.NMAX = 200000
r1 = cw.box(0.05, 0.06, 30.0, 60.0, 'aim')[0]; r2 = cw.box(0.05, 0.06, 30.0, 60.0, 'mid')[0]
ok(r1 is None and r2 is None, "4. with c = 0.5 the window certificate refuses the box [0.05, 0.06] of the window [30, 60]")
print("ALL CHECKS PASS" if allok else "SOME CHECK FAILED", " (%.0f s)" % (time.time() - t00))
