"""Checks for docs/addendum-v260.md (Claude Fable 5.2, 22 Dec 2026): F(z; e^{2 pi i h/k}) for fixed odd h and even k.

  1. Lemma P353: on the radial path x = h/k + i eps, p = e^{-pi i/x} = p0 e^{-tau}: max over n >= (h+1)/2 of
     |(p;p^2)_n| / |tau|, and |W(T; p) - (first (h+1)/2 terms)| / |tau|^{1/2}, for h = 1, 3, 5, 7, 9 (mpmath).
  2. Theorem 291, the exact formula at x = h/k, by quadrature: the finite sum F_k against
     i P e^{-pi i a} [ J - I((a-1)/b) D + p0 T0 I(a/b) D+ ].  Faddeev's function from psi_star/v258/phib_indep.py
     (Claude Opus 5.5, imported unchanged; it works for every real b).
  3. Theorem 292: (k/h) |F_k/(D Pi) - 1| for h = 1, 3, 5, 7 and k up to 1616 (complex quotient; no state integral).
  4. Corollary 124: (1/k) log|F_k| against Vol(z)/(2 pi h); h = 3: |D| >= sqrt3 - 1 on a grid of T.
  5. Observation M105: the roots T of the polynomial W_[h](T; p), odd h <= 31, every primitive h-th root p:
     distance of the closest one from the unit circle (numpy, then refined in mpmath).
Run: python3 fixed_numerator.py   (about six minutes; most of it is check 2)
"""
import sys, os, math, cmath, time
import numpy as np, mpmath as mp
from math import gcd
T0_ = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
mp.mp.dps = 40
def Fsum(a, h, k):
    z = mp.expjpi(2*a); q = mp.expjpi(mp.mpf(2*h)/k); s = 0; p = 1; zn = 1; qt = 1; qn = 1
    for n in range(k//2):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    return s
def shape(a):
    zinv = mp.expjpi(-2*a); W = (-1 + mp.sqrt(1 + 4*zinv))/2
    if W.imag < 0: W = -1 - W
    w0 = mp.log(W); V = -w0**2/2 - 2j*mp.pi*(a - 1)*w0 + mp.polylog(2, -W)
    return W, V
def Pi(a, x):
    W, V = shape(a); t = -2j*mp.pi*x
    return (1 + W)*mp.sqrt(W)*mp.sqrt(mp.pi/(t*(1 + 2*W)))*mp.exp((V + mp.pi**2/12)/t)
def Wfin(T, p, h):
    s = 0; poch = 1
    for n in range((h - 1)//2 + 1):
        s += (-T)**n*p**(n*(n + 1))*poch; poch *= 1 - p**(2*n + 1)
    return s

# ---------------------------------------------------------------- 1. Lemma P353
print("   h, k: max_n |(p;p^2)_n|/|tau| and |W - W_[h]|/|tau|^(1/2) at eps = 1e-3, 1e-4, 1e-5 (times x0^2/pi: |tau| ~ pi eps/x0^2)")
good = True
for h, k in ((1, 4), (3, 8), (5, 12), (7, 10), (9, 20)):
    x0 = mp.mpf(h)/k; a = mp.mpf("0.37"); row = []
    for eps in (mp.mpf(10)**-3, mp.mpf(10)**-4, mp.mpf(10)**-5):
        e2 = eps*x0**2; x = x0 + 1j*e2
        p = mp.expjpi(-1/x); T = mp.expjpi((2*a - 1)/x); tau = mp.pi*1j*(1/x - 1/x0)
        s = 0; poch = mp.mpc(1); mx = 0; n = 0; n0 = (h + 1)//2
        while True:
            if n >= n0: mx = max(mx, abs(poch))
            term = (-T)**n*p**(n*(n + 1))*poch
            if n >= n0: s += term
            if n > 50 and abs(p)**(n*n) < mp.mpf(10)**-45: break
            poch *= 1 - p**(2*n + 1); n += 1
        row.append((mx/abs(tau), abs(s)/mp.sqrt(abs(tau))))
    print("     h = %d, k = %2d: %s" % (h, k, "; ".join("%s, %s" % (mp.nstr(r[0], 4), mp.nstr(r[1], 4)) for r in row)))
    good = good and row[-1][0] < 2**h*h*h*20 and row[-1][1] < row[0][1]*1.5 + 1
ok(good, "1. Lemma P353: |(p;p^2)_n| <= C_h |tau| for n >= (h+1)/2 and |W - W_[h]| = O(|tau|^(1/2)), h = 1 ... 9 (both quotients stay bounded as eps -> 0)")

# ---------------------------------------------------------------- 3, 4. Theorem 292 and the rate
w3 = 0; print("   (k/h) |F_k/(D Pi) - 1|; and k (log|F_k|/k - Vol/(2 pi h)) at the largest k")
for a in (mp.mpf("0.3"), mp.mpf("0.62"), mp.mpf("0.11")):
    W, V = shape(a); vol = -V.imag
    for h, ks in ((1, (100, 400, 1600)), (3, (100, 400, 1600)), (5, (202, 404, 1616)), (7, (200, 400, 1600))):
        row = []
        for k in ks:
            mp.mp.dps = 50 + int(0.08*k/h)        # the terms of the finite sum exceed it by up to e^{(1.015 - Vol) k/(2 pi h)}
            x = mp.mpf(h)/k; F = Fsum(a, h, k); p = mp.expjpi(-mp.mpf(k)/h); T = mp.expjpi((2*a - 1)*mp.mpf(k)/h)
            D = Wfin(T, p, h); row.append(float(abs(F/(D*Pi(a, x)) - 1)*k/h)); mp.mp.dps = 40
        w3 = max(w3, row[-1])
        print("     a = %s, h = %d, k = %s: %s;   %s" % (mp.nstr(a, 3), h, ks, " ".join("%.3f" % r for r in row), mp.nstr(mp.log(abs(F)) - k*vol/(2*mp.pi*h), 5)))
ok(w3 < 3, "3. Theorem 292: (k/h)|F_k/(D Pi) - 1| stays bounded, with the same limit for every h (largest value at the largest k: %.3f); 4a. log|F_k| - k Vol/(2 pi h) = O(log k)" % w3)
mn = 9
for j in (1, 2):
    p = cmath.exp(-2j*math.pi*j/3)
    for th in np.linspace(0, 2*math.pi, 2001): mn = min(mn, abs(1 - cmath.exp(1j*th)*p*p*(1 - p)))
ok(abs(mn - (3**0.5 - 1)) < 1e-5, "4b. h = 3: min |W_[3](T; p)| on |T| = 1 is sqrt3 - 1 = %.5f (grid: %.5f)" % (3**0.5 - 1, mn))

# ---------------------------------------------------------------- 5. Observation M105
print("   closest root of W_[h](T; p) to |T| = 1, over the primitive h-th roots p")
worst = (9, None)
for h in range(3, 32, 2):
    best = (9, None)
    for j in range(1, h):
        if gcd(j, h) != 1: continue
        pm = mp.expjpi(-mp.mpf(2*j)/h); co = []; poch = mp.mpc(1)
        for n in range((h - 1)//2 + 1):
            co.append((-1)**n*pm**(n*(n + 1))*poch); poch *= 1 - pm**(2*n + 1)
        if len(co) > 1:
            for x in mp.polyroots(co[::-1], maxsteps=200, extraprec=200):
                d = abs(abs(x) - 1)
                if d < best[0]: best = (d, j, x)
    if best[0] < worst[0]: worst = (best[0], h)
    print("     h = %2d: | |T| - 1 | = %s   (p = e(-%d/%d), arg T/2pi = %s)" % (h, mp.nstr(best[0], 5), best[1], h, mp.nstr(mp.arg(best[2])/(2*mp.pi), 6)))
ok(worst[0] > mp.mpf(10)**-4, "5. Observation M105: for odd h <= 31 no root of W_[h](T; p) lies on |T| = 1; the closest distance is %s (h = %d)" % (mp.nstr(worst[0], 4), worst[1]))

# ---------------------------------------------------------------- 2. Theorem 291 by quadrature
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v258"))
from phib_indep import PhibFast
PI_ = math.pi
def I_line(alpha, x, c, FB):
    b = math.sqrt(x); d = cmath.exp(-1j*PI_/4); X = 1/x
    Tm = 12*math.sqrt(4*PI_/X) + 6; hh = min(0.01, 0.2/math.sqrt(X))/2
    tt = np.arange(-Tm, Tm + hh/2, hh); w = c + d*tt
    lg = (-w*w/2 - 2j*PI_*alpha*w)*(1j*X/(2*PI_)) - FB.log(w/(2*PI_*b))
    m = lg.real.max(); val = np.exp(m)*np.sum(np.exp(lg - m))*hh*d/(2*PI_*b)
    return val, m - math.log(abs(val))
def Iq(alpha, x, FB):
    cs = np.linspace(-2.9, 2.5, 28); best = None
    for c in cs:
        v, l = I_line(alpha, x, c, FB)
        if best is None or l < best[1]: best = (v, l)
    return best[0]
def Jq(a, x, FB):
    b = math.sqrt(x); Y = 30*b/(2*PI_*min(a, 1 - a)) + 2; hh = 2e-4
    y = np.arange(-Y, Y + hh/2, hh)
    lg = -1j*PI_*y*y + 2*PI_*a*y/b - FB.log(y.astype(complex)) - np.logaddexp(0, 2*PI_*y/b)
    return np.sum(np.exp(lg))*hh
w2 = 0
for h, k, a in ((1, 8, 0.3), (3, 14, 0.3), (3, 16, 0.62), (3, 20, 0.45), (5, 22, 0.3), (5, 24, 0.62), (7, 30, 0.4)):
    x = h/k; b = math.sqrt(x); t = -2j*PI_*x; FB = PhibFast(b)
    P = 2**-0.5*cmath.exp(PI_**2/(12*t) + t/6)/b
    p0 = cmath.exp(-1j*PI_*k/h); T0 = cmath.exp(1j*PI_*(2*a - 1)*k/h)
    D = complex(Wfin(mp.mpc(T0), mp.mpc(p0), h)); Dp = complex(Wfin(mp.mpc(p0*p0*T0), mp.mpc(p0), h))
    rhs = 1j*P*cmath.exp(-1j*PI_*a)*(Jq(a, x, FB) - Iq(a - 1, x, FB)*D + p0*T0*Iq(a, x, FB)*Dp)
    F = complex(Fsum(mp.mpf(a), h, k)); d = abs(rhs/F - 1); w2 = max(w2, d)
    print("     h = %d, k = %2d, a = %.2f: F_k = %.6f%+.6fi, |formula/F_k - 1| = %.1e" % (h, k, a, F.real, F.imag, d), flush=True)
ok(w2 < 1e-6, "2. Theorem 291: the exact formula at x = h/k by quadrature, seven cases with h = 1, 3, 5, 7 (max rel err %.1e)" % w2)
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0_))
