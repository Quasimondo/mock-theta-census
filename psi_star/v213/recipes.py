#!/usr/bin/env python3
"""
Addendum v213: the two recipes for the coefficients agree (Lemmas P251 to P253, Theorem 226, Corollaries 74, 75).

  recipe (R) of v190 (../v190/recipe.py):  c_j(y_R),  y_R = w0/(1 - w0)            (the integral of Lemma P184 of v189)
  recipe of v45    (../v45/formal.py):     a_j(y),    y = X/(1 - X), X = 1 - w0     (the sum over m as an integral), A = 1/2, B = 1/4
  Theorem 226:  c_j(y_R) = 2^j a_j(1/y_R)  as rational functions.

Part A  the identity of Theorem 226 in exact arithmetic at rational y_R, to the order 10
Part B  Lemma P252 numerically: F_s(e^{-h}) = sum_m s^m Q^{m^2/4 + m/4}/(Q;Q)_m (positive terms, s real) against the recipe of v45
Part C  Lemma P251 (a): s^m Q^{A m^2/2 + B m}/(Q;Q)_m <= exp(Psi_s(hm)/h) for integers m
Part D  Corollary 74 (the case A = 0): the recipe of v45 against the expansion of 1/(s;Q)_inf, exactly, to the order 10
Part E  Lemma P254 (the duality A -> 1 - A, B -> 1/2 - B, y -> -1 - y, h -> -h) exactly to the order 8, and the parity of Corollary 76 to the order 12
Usage: python3 recipes.py        (about 1 minute; mpmath; imports recipe.py and formal.py)
"""
import sys, os, time
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'v190')); sys.path.insert(0, os.path.join(here, '..', 'v45'))
from fractions import Fraction as Fr
from math import factorial
from mpmath import mp, mpf, polylog, log, exp, sqrt, pi
import recipe, formal
QF = formal.QF; QF.d = 5
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

print("A. Theorem 226 at rational points")
N = 10; pts = (Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(5), Fr(1, 7), Fr(7, 3), Fr(-3), Fr(-1, 3), Fr(-5, 2))
ok = True
for r in pts:
    cR = recipe.coefficients(QF(r), N)
    c45 = formal.coeffs(Fr(1, 2), Fr(1, 4), QF(1/r), N)[0]
    a = [x.a for x in cR]; b = [Fr(1)] + [x.a*2**(k + 1) for k, x in enumerate(c45)]
    ok &= (a == b) and all(x.b == 0 for x in cR)
report("c_j(y_R) = 2^j a_j(1/y_R) for j <= %d at y_R = %s   [%.0f s]" % (N, ", ".join(str(r) for r in pts), time.time() - T0), ok)

print("B. Lemma P252 at real s (A = 1/2, B = 1/4)")
mp.dps = 40
A, B = mpf(1)/2, mpf(1)/4
okB = True
for y0 in (Fr(2), Fr(1, 2)):
    X = mpf(y0.numerator)/y0.denominator; X = X/(1 + X)
    s = (1 - X)/sqrt(X); lam = log(s); u0 = log(X)
    aj = [mpf(x.a.numerator)/x.a.denominator for x in formal.coeffs(Fr(1, 2), Fr(1, 4), QF(y0), 5)[0]]
    Phi0 = pi**2/6 - polylog(2, X) - A*u0**2/2 - lam*u0
    lead = X**B/sqrt(X + A*(1 - X))
    rows = []
    for h in (mpf('0.08'), mpf('0.04'), mpf('0.02')):
        Q = exp(-h); tot = mpf(0); m = 0; prod = mpf(1)
        while True:
            term = s**m*Q**(A*m*m/2 + B*m)/prod; tot += term
            if m > 10 and term < tot*mpf(10)**(-38): break
            m += 1; prod *= (1 - Q**m)
        val = tot*exp(-Phi0/h)/lead
        r = []
        for J in range(1, 5):
            part = 1 + sum(aj[j - 1]*h**j for j in range(1, J))
            q = (val - part)/(aj[J - 1]*h**J); r.append(q); okB &= abs(q - 1) < 4*h
        rows.append("h = %s: %s" % (h, "  ".join("%.5f" % float(x) for x in r)))
    print("     y = %s (s = %.6f): (F_s e^{-Phi_0/h}/lead - sum_{j<J} a_j h^j)/(a_J h^J), J = 1..4:   " % (y0, float(s)) + ";   ".join(rows))
report("the quotients tend to 1 (within 4h)", okB)

print("C. Lemma P251 (a)")
okC = True; worst = mpf(-1)
for (Av, Bv, s) in ((mpf(1)/2, mpf(1)/4, mpf('0.4')), (mpf(1)/2, mpf(1)/4, mpf('0.9')), (mpf(0), mpf(0), mpf('0.7')), (mpf(1), mpf(0), mpf(3))):
    for h in (mpf('0.2'), mpf('0.05')):
        Q = exp(-h); prod = mpf(1)
        for m in range(0, int(12/h)):
            if m > 0: prod *= (1 - Q**m)
            mu = h*m
            lhs = m*log(s) - h*(Av*m*m/2 + Bv*m) - log(prod)
            rhs = (mu*log(s) - Av*mu*mu/2 + pi**2/6 - (polylog(2, exp(-mu)) if m > 0 else pi**2/6))/h - Bv*mu
            okC &= lhs <= rhs + mpf(10)**(-30); worst = max(worst, lhs - rhs)
report("log of the summand <= Psi_s(hm)/h - B hm for all integers 0 <= m < 12/h, four (A, B, s), two h (largest difference %.2e)" % float(worst), okC)

print("D. Corollary 74 (A = 0, B = 0)")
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
okD = True; ptsD = (Fr(2), Fr(1, 3), Fr(5), Fr(1), Fr(7, 2), Fr(-4))
for y0 in ptsD:
    got = formal.coeffs(0, 0, QF(y0), N)[0]
    okD &= [x.a for x in got] == target(y0, N) and all(x.b == 0 for x in got)
report("the recipe of v45 at A = B = 0 gives the coefficients of exp(sum_k B_2k h^(2k-1) Li_(2-2k)(s)/(2k)!) for j <= %d at y = (1-s)/s = %s   [%.0f s]" % (N, ", ".join(str(r) for r in ptsD), time.time() - T0), okD)
print("E. Lemma P254 (the duality) and Corollary 76 (the parity)")
okE = True; cases = ((Fr(1, 2), Fr(1, 4)), (Fr(2), Fr(0)), (Fr(1), Fr(1, 3)), (Fr(1, 3), Fr(-2)), (Fr(0), Fr(0)), (Fr(5, 2), Fr(7, 4)))
ptsE = (Fr(2), Fr(1, 3), Fr(-5, 3), Fr(4, 7))
for (Av, Bv) in cases:
    for y0 in ptsE:
        a = formal.coeffs(Av, Bv, QF(y0), 8)[0]
        b = formal.coeffs(1 - Av, Fr(1, 2) - Bv, QF(-1 - y0), 8)[0]
        okE &= all(b[j].a == (-1)**(j + 1)*a[j].a and b[j].b == 0 == a[j].b for j in range(8))
report("a_j(1 - A, 1/2 - B; -1 - y) = (-1)^j a_j(A, B; y) for j <= 8, (A, B) = %s, y = %s   [%.0f s]" % ("; ".join("(%s, %s)" % c for c in cases), ", ".join(str(r) for r in ptsE), time.time() - T0), okE)
P = formal.points(12); okP = True
for name, (d, a) in P.items():
    okP &= all((u == 0) if j % 2 == 1 else (w == 0) for j, (u, w) in enumerate(a, 1))
report("the coefficients of v45 at s = 1 and s = i for j <= 12: rational for even j, a rational multiple of sqrt(5), resp. sqrt(-3), for odd j", okP)
QF.d = 5
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
