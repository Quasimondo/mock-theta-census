"""Addendum v74, §0 item 4 and §3 Remark 1 (added 2 Dec 2026 after round 12b of the stress test):
the numbers c_k = b_k (-11 pi^2/30)^k / Gamma(k + 1/2) to k = 60, their maximum, and estimates of the limit.

b_k exact from laplace.py. Estimates of C = lim c_k: least squares C + c1/k (+ c2/k^2) on k = 30..60 and 40..60,
and from two points: c1 = (c_{k-2} - c_k) k (k-2)/2, C = c_k - c1/k (exact if c_k = C + c1/k).

python3 constant.py [K]      (default 60: about four minutes)
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from laplace import expansion
from mpmath import mp, mpf, pi, gamma
import numpy as np
mp.dps = 40
K = int(sys.argv[1]) if len(sys.argv) > 1 else 60
A, a, b = expansion(K)
xi = 11*pi**2/30
c = [b[k].hi(40)*(-xi)**k/gamma(k + mpf(1)/2) for k in range(K + 1)]
print("c_k = b_k (-11 pi^2/30)^k / Gamma(k + 1/2)")
for k in range(10, K + 1, 2): print("  k = %2d: %s" % (k, mp.nstr(c[k], 10)))
kmax = max(range(5, K + 1), key=lambda k: c[k])
print("maximum at k = %d: %s" % (kmax, mp.nstr(c[kmax], 8)))
for lo in (30, 40):
    if K < lo + 8: continue
    ks = np.array(range(lo, K + 1), dtype=float); ys = np.array([float(c[int(k)]) for k in ks])
    for deg in (1, 2):
        M = np.vstack([ks**(-i) for i in range(deg + 1)]).T
        sol = np.linalg.lstsq(M, ys, rcond=None)[0]
        print("least squares c_k = C + c1/k%s on k = %d..%d: C = %.5f, c1 = %.4f" % (" + c2/k^2" if deg == 2 else "", lo, K, sol[0], sol[1]))
for k in range(46, K + 1, 2):
    c1 = (c[k - 2] - c[k])*k*(k - 2)/2
    print("two points k = %d, %d: c1 = %s, C = %s" % (k - 2, k, mp.nstr(c1, 4), mp.nstr(c[k] - c1/k, 6)))
