#!/usr/bin/env python3
"""
Addendum v212, Observation M85: the formal recipe of v45 at A = 0.

For A = 0 the sum of v45 is F_s = sum_m s^m Q^(Bm)/(Q;Q)_m = 1/(s Q^B; Q)_inf exactly (Euler), Q = e^(-h).
The recipe (sum over m replaced by an integral, Gaussian integration at the saddle 1 - X = s) should then give the
expansion of the product:  exp(sum_k B_2k h^(2k-1) Li_(2-2k)(s)/(2k)!)  for B = 0.
Checked here in exact arithmetic to the order 8 at s = 1/3, 3/4, 1/6 (y0 = (1-s)/s = 2, 1/3, 5).
Usage: python3 probe_formal.py      (a few seconds; imports ../v45/formal.py)
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v45'))
from fractions import Fraction as Fr
from math import factorial
import formal
QF = formal.QF
ORDER = 8
def target(y0, order):
    s = Fr(1)/(1 + y0); y = s/(1 - s)
    li = {0: y}; p = [Fr(0), Fr(1)]
    for k in range(1, 2*order + 2):
        p = formal.pdiff(p); li[-k] = sum(c*y**i for i, c in enumerate(p))
    expo = [Fr(0)]*(order + 1); k = 1
    while 2*k - 1 <= order:
        expo[2*k - 1] += formal.bernoulli(2*k)*li[2 - 2*k]/factorial(2*k); k += 1
    out = [Fr(1)] + [Fr(0)]*order
    for n in range(1, order + 1):
        out[n] = sum(Fr(j)*expo[j]*out[n - j] for j in range(1, n + 1))/n
    return out[1:]
ok = True
for y0 in (Fr(2), Fr(1, 3), Fr(5)):
    got, D = formal.coeffs(0, 0, QF(y0), ORDER)
    a = [x.a for x in got]; t = target(y0, ORDER)
    same = (a == t) and all(x.b == 0 for x in got); ok &= same
    print(("ok   " if same else "FAIL ") + "s = %s (y0 = %s): the %d coefficients of the recipe at A = 0 equal those of the product;  a_1, a_2, a_3 = %s, %s, %s" % (Fr(1)/(1 + y0), y0, ORDER, a[0], a[1], a[2]))
print("all checks passed:", ok)
