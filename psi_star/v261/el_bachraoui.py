# v261 section 3c (Claude Opus 5.5, 22 Dec 2026): the fifth-order mock theta functions
# phi0(-q), phi1(-q) at odd roots of unity are values of W_[h] on |T| = 1, and the partial
# sums used in El Bachraoui, arXiv:2106.12953, Theorems 1-5, are not bounded.
import math, mpmath as mp
mp.mp.dps = 250
def W(h, p, T):
    d = (h - 1)//2; s = 0; po = mp.mpc(1)
    for n in range(d + 1):
        s += (-T)**n*p**(n*n + n)*po; po *= 1 - p**(2*n + 1)
    return s
def phi(h, z, e):          # sum_k (-1)^k z^{e(k)} (z; z^2)_k, terminating at k = (h-1)/2
    s = 0; po = mp.mpc(1); terms = []
    for k in range((h - 1)//2 + 1):
        terms.append((-1)**k*z**e(k)*po); po *= 1 - z**(2*k + 1)
    assert abs(po) < mp.mpf(10)**-200      # (z; z^2)_k = 0 beyond (h-1)/2
    return terms
err = 0; n = 0
for h in range(3, 62, 2):
    for k in range(1, h):
        if math.gcd(k, h) != 1: continue
        z = mp.expjpi(mp.mpf(2*k)/h)
        f0 = sum(phi(h, z, lambda j: j*j)); f1 = sum(phi(h, z, lambda j: (j + 1)**2))
        err = max(err, abs(f0 - W(h, z, 1/z)), abs(f1 - z*W(h, z, z))); n += 1
print("phi0(-z) = W_[h](1/z; z), phi1(-z) = z W_[h](z; z): %d roots z of odd order h <= 61, max error %s" % (n, mp.nstr(err, 3)))
print("El Bachraoui's step: |sum of all terms but the last| <= M1 (a constant). For phi0(-z):")
print("   h   sqrt(h)   k   |last term|   |partial sum|   |phi0(-z)|")
for h in (51, 101, 201, 401, 801):
    for k in (1, 2, (h + 1)//4, (h - 1)//2):
        if math.gcd(k, h) != 1: continue
        t = phi(h, mp.expjpi(mp.mpf(2*k)/h), lambda j: j*j)
        print("%5d %7.1f %4d %10s %14s %13s" % (h, math.sqrt(h), k, mp.nstr(abs(t[-1]), 5), mp.nstr(abs(sum(t[:-1])), 5), mp.nstr(abs(sum(t)), 5)))
