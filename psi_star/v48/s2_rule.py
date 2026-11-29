"""Addendum v48: test of the selection rule.
   Rule: in every direction |arg w| < pi/2 the expansion of O(zeta e^(-w)) consists of the principal saddles only (roots.expansion):
   x0 = y^(1/N') with the principal root and y = (3 - sqrt 5)/2 (N odd) or y = e^(+-pi i/3) (N even).
   Test: O(zeta e^(-w)) summed directly against the expansion H(w) truncated at w^K, on the rays arg w = 0, +-0.6, +-1.2, at |w| = 1/100 and 1/400.
   If the rule and the coefficients are right, |O/H - 1| is of the size of the first omitted term, so it falls by about 4^(K+1) from 1/100 to 1/400.
   A missing or superfluous saddle would give an error O(1) on at least one of the rays (compare s1_select.py).
Usage: python3 s2_rule.py [NMAX] [K]      (defaults 12, 12)"""
import sys
from roots import *
from mpmath import nstr, exp, cos, sin, mpc, mpf, log10
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
K = int(sys.argv[2]) if len(sys.argv) > 2 else 12
ctx.prec = 600; mp.dps = 60
print(f"order K = {K};  columns: max over the five rays of |O/H - 1| at |w| = 1/100 and at |w| = 1/400, their ratio as a power of 4, the largest number of digits cancelled in the direct sum")
NMIN = int(sys.argv[3]) if len(sys.argv) > 3 else 1
for N in range(NMIN, NMAX + 1):
    for p in ([0] if N == 1 else [1] if N == 2 else [p for p in range(1, (N + 1)//2) if gcd(p, N) == 1]):
        ex = [(tomp(E, 60), [tomp(x, 60) for x in c]) for E, c in expansion(p, N, K)]
        def H(w):
            tot = mpc(0)
            for E, c in ex:
                s = mpc(0)
                for k in range(K, -1, -1): s = s*w + c[k]
                tot += exp(E/w)*s
            return tot
        errs = []; lostmax = 0
        for rho in (mpf(1)/100, mpf(1)/400):
            worst = mpf(0)
            for th in (0, 0.6, -0.6, 1.2, -1.2):
                w = rho*mpc(cos(th), sin(th))
                val, lost = direct_auto(p, N, w)
                worst = max(worst, abs(val/H(w) - 1)); lostmax = max(lostmax, lost)
            errs.append(worst)
        print(f"   e({p}/{N}): {nstr(errs[0], 3):>9s} {nstr(errs[1], 3):>9s}   4^{float(log10(errs[0]/errs[1])/log10(4)):.1f}   {lostmax} digits", flush=True)
