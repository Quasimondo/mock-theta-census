"""Addendum v58: how the combination was found.  Im u > 0, R = e^(pi i u), Rt = e^(-pi i/u), c(u) = e^(pi i/4) u^(-1/2).
   For a power series f the defect is  D_f(u) = R^(-1/8) f(R) + c(u) Rt^(-1/8) f(Rt);  the law of Y (v57) asks for D_f = N2.
   (1) single functions: mu, A, B (second order) and S0, S1, T0, T1, U0, U1, V0, V1 (Gordon-McIntosh), at R and at -R: the ratio N2/D_f at four points (constant only for a solution)
   (2) mu(-R) together with one eta quotient  (q;q)^a (q^2;q^2)^b (q^4;q^4)^c  of weight 1/2 and exponent -1/8  (a + b + c = 1, a + 2b + 4c = -3), at q = R or -R:
       least squares over 14 points; residual and coefficients.
Usage: python3 fit_search.py"""
import sys, os, random
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v57"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp, matrix, lu_solve, conj
import w1_twist as W
mp.dps = 25
I = mpc(0, 1)
c = lambda u: exp(I*pi/4)/sqrt(u)
def ser(term):
    s = mpc(0); n = 0
    while True:
        t = term(n); s += t
        if n > 5 and abs(t) < mpf(10)**(-mp.dps - 6): return s
        n += 1
CAND = {
 "mu": lambda q: ser(lambda n: (-1)**n*q**(n*n)*qp(q, q*q, n)/qp(-q*q, q*q, n)**2),
 "A":  lambda q: ser(lambda n: q**((n + 1)**2)*qp(-q, q*q, n)/qp(q, q*q, n + 1)**2),
 "B":  lambda q: ser(lambda n: q**(n*(n + 1))*qp(-q*q, q*q, n)/qp(q, q*q, n + 1)**2),
 "S0": lambda q: ser(lambda n: q**(n*n)*qp(-q, q*q, n)/qp(-q*q, q*q, n)),
 "S1": lambda q: ser(lambda n: q**(n*(n + 2))*qp(-q, q*q, n)/qp(-q*q, q*q, n)),
 "T0": lambda q: ser(lambda n: q**((n + 1)*(n + 2))*qp(-q*q, q*q, n)/qp(-q, q*q, n + 1)),
 "T1": lambda q: ser(lambda n: q**(n*(n + 1))*qp(-q*q, q*q, n)/qp(-q, q*q, n + 1)),
 "U0": lambda q: ser(lambda n: q**(n*n)*qp(-q, q*q, n)/qp(-q**4, q**4, n)),
 "U1": lambda q: ser(lambda n: q**((n + 1)**2)*qp(-q, q*q, n)/qp(-q*q, q**4, n + 1)),
 "V0": lambda q: -1 + 2*ser(lambda n: q**(n*n)*qp(-q, q*q, n)/qp(q, q*q, n)),
 "V1": lambda q: ser(lambda n: q**((n + 1)**2)*qp(-q, q*q, n)/qp(q, q*q, n + 1)),
}
def defect(f, u, sg): return exp(-I*pi*u/8)*f(sg*exp(I*pi*u)) + c(u)*exp(I*pi/(8*u))*f(sg*exp(-I*pi/u))
def etaq(a, b, c4): return lambda q: qp(q, q)**a*qp(q*q, q*q)**b*qp(q**4, q**4)**c4
ETA = [(5, -4, 0), (3, -1, -1), (1, 2, -2), (7, -7, 1), (-1, 5, -3), (-3, 8, -4)]
if __name__ == "__main__":
    random.seed(3)
    us = [mpc(random.uniform(-0.6, 0.6), random.uniform(0.7, 1.4)) for _ in range(14)]
    n2 = [W.k2*W.Pi2(-u) for u in us]
    print("(1) single functions: spread of N2/D_f over four points (0 for a solution)")
    for name, f in CAND.items():
        for sg in (1, -1):
            r = [n2[i]/defect(f, us[i], sg) for i in range(4)]
            print(f"   {name}({'+' if sg > 0 else '-'}R): {nstr(max(abs(x - r[0]) for x in r)/abs(r[0]), 3)}")
    print("(2) N2 = x1 D[mu(-R)] + x2 D[eta quotient]: residual, x1, x2")
    d1 = [defect(CAND["mu"], u, -1) for u in us]
    for abc in ETA:
        for sg in (1, -1):
            d2 = [defect(etaq(*abc), u, sg) for u in us]
            G = matrix([[sum(conj(x)*z for x, z in zip(p, r)) for r in (d1, d2)] for p in (d1, d2)])
            rhs = matrix([sum(conj(x)*z for x, z in zip(p, n2)) for p in (d1, d2)])
            x = lu_solve(G, rhs)
            res = sqrt(sum(abs(x[0]*d1[i] + x[1]*d2[i] - n2[i])**2 for i in range(len(us))))
            print(f"   (a, b, c) = {abc} at {'+' if sg > 0 else '-'}R: {nstr(res, 3)},  {nstr(x[0], 12)},  {nstr(x[1], 12)}", flush=True)
