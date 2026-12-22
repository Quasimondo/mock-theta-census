"""Exploration, not an addendum (Claude Fable 5.2, 22 Dec 2026): the volume rule at the roots e^{2 pi i h/k}, h odd, k even.

Proposal of ChatGPT (passed on by Mario): at x = h/k the dual nome p = e^{-pi i k/h} is a primitive h-th root of
unity, the dual series W(T; p) = sum (-T)^n p^{n(n+1)} (p;p^2)_n ends at n = (h-1)/2, and Theorem Z of v18 with the
asymptotics of the state integrals at x = h/k -> 0 gives
    F(z; e^{2 pi i h/k}) = W(T; p) * Pi(z; k/h) * (1 + O(h/k)),   T = e^{pi i (2a-1) k/h},  z = e^{2 pi i a},
with Pi of v23 Theorem 15 at X = k/h.  (T as in v18; ChatGPT's text had an extra factor p in T, which is wrong.)
Part 1 tests this numerically: F is the finite sum over n < k/2 (v231 Theorem 242), no state integral is computed.
Part 2 looks for zeros of the polynomial W(T; p) on |T| = 1, for odd h <= 31 and every primitive h-th root p.
NOTHING HERE IS PROVED.  Run: python3 hk_formula.py
"""
import mpmath as mp, numpy as np
from math import gcd
mp.mp.dps = 40
def Fsum(a, h, k):
    z = mp.expjpi(2*a); q = mp.expjpi(mp.mpf(2*h)/k); s = 0; p = 1; zn = 1; qt = 1; qn = 1
    for n in range(k//2):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    return s
def Pi(a, x):
    zinv = mp.expjpi(-2*a); W = (-1 + mp.sqrt(1 + 4*zinv))/2
    if W.imag < 0: W = -1 - W
    w0 = mp.log(W); t = -2j*mp.pi*x
    V = -w0**2/2 - 2j*mp.pi*(a - 1)*w0 + mp.polylog(2, -W)
    return (1 + W)*mp.sqrt(W)*mp.sqrt(mp.pi/(t*(1 + 2*W)))*mp.exp((V + mp.pi**2/12)/t)
def Wdual(T, p, h):
    s = 0; poch = 1
    for n in range((h - 1)//2 + 1):
        s += (-T)**n*p**(n*(n + 1))*poch; poch *= 1 - p**(2*n + 1)
    return s
for a in (mp.mpf("0.3"), mp.mpf("0.62")):
    for h, ks in ((1, (100, 400)), (3, (100, 200, 400, 800, 1600)), (5, (202, 404, 808, 1616)), (7, (200, 400, 800, 1600))):
        out = []
        for k in ks:
            x = mp.mpf(h)/k; F = Fsum(a, h, k); p = mp.expjpi(-mp.mpf(k)/h); T = mp.expjpi((2*a - 1)*mp.mpf(k)/h)
            D1 = Wdual(T, p, h); D2 = Wdual(p*T, p, h); P_ = Pi(a, x)
            out.append("k=%d: F/(D Pi) = %s |D| = %s  [with pT: %s]" % (k, mp.nstr(F/(D1*P_), 8), mp.nstr(abs(D1), 4), mp.nstr(abs(F/(D2*P_)), 5)))
        print("a = %s, h = %d:" % (mp.nstr(a, 3), h)); [print("   ", o) for o in out]

print()
res = []
for h in range(3, 32, 2):
    best = (9, None)
    for j in range(1, h):
        if gcd(j, h) != 1: continue
        p = np.exp(-2j*np.pi*j/h)
        co = []; poch = 1.0 + 0j
        for n in range((h - 1)//2 + 1):
            co.append((-1)**n*p**(n*(n + 1))*poch); poch *= 1 - p**(2*n + 1)
        r = np.roots(co[::-1])
        for x in r:
            d = abs(abs(x) - 1)
            if d < best[0]: best = (d, (j, x))
    res.append((h, best))
    print("h = %2d: closest root of W(T; p) to the unit circle: | |T| - 1 | = %.2e  (p = e(-%d/%d), T = %.5f%+.5fi, arg/2pi = %.5f)" % (h, best[0], best[1][0], h, best[1][1].real, best[1][1].imag, np.angle(best[1][1])/(2*np.pi)))
