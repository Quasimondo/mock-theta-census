"""Numerical checks for docs/addendum-v270.md (Claude Fable 5.2, 22 Dec 2026). Floating point; this is not the certificate.

1. The contours of z1.json sampled densely: Im D/min(dist^2, dist) and Re D/min(dist^2, dist), three values of a per box, a = 1 included.
2. Theorem 302: G by quadrature over C_a against T_grow at |x| = 1/40, 1/80, for a = 0.96, 0.995, 1.
3. Corollary 137: F from its q-series against T_grow + 1/(1 - 2z), at a = 0.97, 0.995, 1 and arg x = 20, 45, 60 degrees.
4. Failure test: with c = 0.9 (the true minimum is about 0.5) the certificate must refuse the box [0.9975, 1].
Run: python3 check_z1.py        (about 1 minute)
"""
import math, cmath, json, time
import numpy as np, mpmath as mp
from scipy.special import spence
PI = math.pi; t00 = time.time(); allok = True
def ok(c, msg):
    global allok
    allok = allok and bool(c); print(("PASS  " if c else "FAIL  ") + msg, flush=True)
def Li2(u): return spence(1 - np.asarray(u, dtype=complex))
def W0f(a): return (-1 + cmath.sqrt(1 + 4*cmath.exp(-2j*PI*a)))/2          # the branch with W_0(1) = 1/phi (a >= 0.9)
def Vf(w, a): return -w*w/2 - 2j*PI*(a - 1)*w + Li2(-np.exp(w))
T = json.load(open('z1.json'))
def pieces(a, b, n=1500, far=14.0):
    w0 = cmath.log(W0f(a)); d = cmath.exp(1j*math.radians(b['th']))
    sL = (b['eta_L'] - w0.imag)/d.imag; sR = (w0.imag + b['h'])/d.imag; cL = w0 + sL*d; cR = w0 - sR*d
    return w0, [('left', cL - np.linspace(far, 0, n)), ('line', w0 + np.linspace(sL, -sR, 3*n)*d), ('right', cR + np.linspace(0, far, n))]
# ---------------------------------------------------------------- 1
mI = 9.0; mR = -9.0; where = None; geo = True
for b in T['boxes']:
    for a in (b['a_lo'], (b['a_lo'] + b['a_hi'])/2, b['a_hi']):
        w0, P = pieces(a, b); V0 = complex(Vf(np.array([w0]), a)[0])
        for name, w in P:
            dist = np.abs(w - w0); keep = dist > 1e-3; w = w[keep]; dist = dist[keep]; sc = np.minimum(dist**2, dist)
            D = Vf(w, a) - V0; v = (D.imag/sc).min()
            if v < mI: mI = v; where = (a, name)
            mR = max(mR, (D.real/sc).max()); geo = geo and np.abs(w.imag).max() < PI - 1.5
ok(mI >= 0.05 and mR < 0 and geo, "1. 20 boxes x 3 values of a (a = 1 included): min of Im D/min(dist^2, dist) = %.3f (at a = %.4f on the piece '%s'; certified: >= 0.05), max of Re D/min(dist^2, dist) = %.3f; all points have |Im w| < pi - 1.5" % (mI, where[0], where[1], mR))
# ---------------------------------------------------------------- 2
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
def box_of(a):
    for b in T['boxes']:
        if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12: return b
def G_contour(a, x):
    w0, P = pieces(a, box_of(a), n=1200, far=6.0); t = -2j*PI*x; tot = 0
    for name, w in P:
        f = np.exp(logf(w, a - 1, x)); tot += np.sum((f[1:] + f[:-1])/2*np.diff(w))
    return tot*(-1j*cmath.exp(-1j*PI*a)*cmath.exp(t/6)/(2**0.5*2*PI*x))
def T_grow(a, x):
    t = -2j*PI*x; W = W0f(a); w0 = cmath.log(W); V0 = complex(Vf(np.array([w0]), a)[0])
    return (1 + W)*cmath.exp(w0/2)*cmath.sqrt(PI/(t*(1 + 2*W)))*cmath.exp((V0 + PI**2/12)/t)
print("   a | arg x | |x| | |T_grow| | |G/T_grow - 1|/|t|")
worst = 0; ratio = 0
for a in (0.96, 0.995, 1.0):
    for epsd in (10, 35, 60):
        r = []
        for N in (40, 80):
            x = cmath.exp(1j*math.radians(epsd))/N; t = abs(2*PI*x)
            rel = abs(G_contour(a, x)/T_grow(a, x) - 1)/t; r.append(rel); worst = max(worst, rel)
            print("   %.3f  %2d  1/%d  %9.3e  %6.3f" % (a, epsd, N, abs(T_grow(a, x)), rel), flush=True)
        ratio = max(ratio, r[1]/max(r[0], 1e-9))
ok(worst < 1.0 and ratio < 1.6, "2. Theorem 302 at 18 points, a = 1 among them: |G/T_grow - 1| <= %.3f |t|; from |x| = 1/40 to 1/80 the quotient changes by at most the factor %.2f" % (worst, ratio))
# ---------------------------------------------------------------- 3
def F_series(a, x):
    mp.mp.dps = 40 + int(0.07/abs(x)/math.sin(cmath.phase(x)))
    q = mp.expjpi(2*mp.mpmathify(x)); z = mp.expjpi(2*a); s = mp.mpc(0); poch = mp.mpc(1); n = 0; qn = mp.mpc(1); zq = mp.mpc(1)
    while True:
        s += zq*poch; n += 1; qn *= q; poch *= 1 + qn; zq *= z*qn
        if n > 50 and abs(zq*poch) < mp.mpf(10)**(-mp.mp.dps + 8)*max(abs(s), 1) and abs(qn) < 0.5: break
    return complex(s)
print("   a | arg x | |x| | |F| | |T_grow| | |F - T_grow - 1/(1 - 2z)| / (|x| (|T_grow| + 1))")
w3 = {20: 0, 45: 0, 60: 0}
for a in (0.97, 0.995, 1.0):
    for epsd in (20, 45, 60):
        for N in (40, 80):
            x = cmath.exp(1j*math.radians(epsd))/N; z = cmath.exp(2j*PI*a)
            Fv = F_series(a, x); Tg = T_grow(a, x); res = abs(Fv - Tg - 1/(1 - 2*z))/(abs(x)*(abs(Tg) + 1)); w3[epsd] = max(w3[epsd], res)
            print("   %.3f  %2d  1/%d  %9.3e  %9.3e  %6.3f" % (a, epsd, N, abs(Fv), abs(Tg), res), flush=True)
ok(max(w3.values()) < 8.0, "3. F = T_grow + 1/(1 - 2z) + R with |R| <= %.2f |x| (|T_grow| + 1) at arg x = 45, 60 degrees (proved range) and <= %.2f at 20 degrees (not proved uniformly), a = 0.97, 0.995, 1" % (max(w3[45], w3[60]), w3[20]))
# ---------------------------------------------------------------- 4
import certify_z1 as cz
from flint import arb
cz.cc.C = arb(90)/100; cz.cc.NMAX = 200000
ok(cz.box(0.9975, 1.0)[0] is None, "4. with c = 0.9 the certificate refuses the box [0.9975, 1] (the true minimum of Im D/min(dist^2, dist) is about 0.5)")
print("ALL CHECKS PASS" if allok else "SOME CHECK FAILED", " (%.0f s)" % (time.time() - t00))
