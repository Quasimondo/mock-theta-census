"""Addendum v44: radial growth of O(q) = sum q^(m(m+1)/2)/(q^2;q^2)_m at roots of unity zeta = e(h/k):
   eps log|O(zeta e^(-eps))| at eps = 1/32, 1/64, 1/128 (tends to the growth exponent c in |O| ~ e^(c/eps)), and k^2 times the last value.
   Compare pi^2/20 = 0.49348 (the exponent at q = 1).  80 digits.
Usage: python3 r1_roots.py"""
from mpmath import mp, mpf, mpc, exp, pi, nstr, log
mp.dps = 80
I = mpc(0, 1)
def O(q):
    tot = mpc(0); term = mpc(1); m = 0
    while True:
        tot += term; m += 1
        term *= q**m/(1 - q**(2*m))
        if m > 30 and abs(term) < mpf(10)**(-mp.dps): return tot
print("pi^2/20 =", nstr(pi**2/20, 8))
for (h, k) in ((0, 1), (1, 3), (1, 5), (2, 5), (1, 7), (1, 2), (1, 4), (1, 6), (1, 8), (3, 8), (1, 10), (1, 12)):
    z = exp(2*pi*I*mpf(h)/k)
    row = [log(abs(O(z*exp(-mpf(1)/2**j))))/2**j for j in (5, 6, 7)]
    print(f"   zeta = e({h}/{k:2d}):  " + "  ".join(f"{nstr(x, 5):>10s}" for x in row) + f"    k^2 x last = {nstr(row[-1]*k*k, 5)}")
