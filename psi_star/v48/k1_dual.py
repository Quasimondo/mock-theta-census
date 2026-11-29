"""Addendum v48: Proposition K, the exact dual formula at q = -1.
   With Im x > 0, q = e^(pi i x), p = e^(-pi i/x), b^2 = x, u_k = b/2 + k/(2b), J_k = e^(pi i u_k^2/2) I(u_k)/c  (the state integral of Proposition J, v43):
       O(-q) = (1/2)(1 + i) J_1 A_3(p) + (1/2)(1 - i) J_(-1) B_1(p),
       A_3(p) = sum eps_n  p^(n(n+3)/2)/(p^2;p^2)_n, eps  = (+,+,-,-),
       B_1(p) = sum eps'_n p^(n(n+1)/2)/(p^2;p^2)_n, eps' = (+,-,-,+)   (so B_1(p) = O(-p)).
   Here O(-q) = sum (-1)^(m(m+1)/2) q^(m(m+1)/2)/(q^2;q^2)_m.
   The state integrals are computed by quadrature (psi_star/v12/common.py), 20 digits; for Re x < 0 the line of integration is turned (delta = 1/5).
   Also printed: the same with B_1(p), A_3(p) replaced by 1 (the error is then of order p), to show that the test sees the p-series;
   and for real q the second form  O(-q) = Re[(1 + i) J_1]/A_1(p),  A_1(p) = sum eps_n p^(n(n+1)/2)/(p^2;p^2)_n.
Usage: python3 k1_dual.py"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v12"))
from mpmath import mp, mpf, mpc, exp, pi, nstr
from common import Setup, I
mp.dps = 20
def nahm(q, pat, shift):
    """sum_n pat[n mod 4] q^(n(n+1)/2 + shift n)/(q^2;q^2)_n"""
    tot = mpc(0); n = 0; poch = mpc(1)
    while True:
        term = pat[n % 4]*q**(n*(n + 1)//2 + shift*n)/poch
        tot += term; n += 1; poch *= 1 - q**(2*n)
        if n > 6 and abs(term) < mpf(10)**(-mp.dps - 5): return tot
if __name__ == "__main__":
    print("x, |p|, |O(-q)|, |lhs - rhs|/|O(-q)|, the same with A_3 = B_1 = 1")
    for x, kw in ((I/(2*pi), {}), (I/(4*pi), {}), (mpc("0.3", "0.8"), {}), (mpc("0.45", "0.25"), {}), (mpc("-0.7", "0.3"), dict(delta=mpf(1)/5, Lmax=16))):
        S = Setup(x); b = S.b; c = S.cconst(); p = S.p; q = exp(pi*I*x)
        J = {}
        for k in (1, -1):
            u = b/2 + k/(2*b); J[k] = exp(pi*I*u*u/2)*S.Iu(u, **kw)/c
        lhs = nahm(q, (1, -1, -1, 1), 0)
        A3 = nahm(p, (1, 1, -1, -1), 1); B1 = nahm(p, (1, -1, -1, 1), 0)
        rhs = (1 + I)/2*J[1]*A3 + (1 - I)/2*J[-1]*B1
        rhs0 = (1 + I)/2*J[1] + (1 - I)/2*J[-1]
        print(f"   x = {nstr(x, 6)}: |p| = {nstr(abs(p), 3)};  |O(-q)| = {nstr(abs(lhs), 6)};  {nstr(abs(lhs - rhs)/abs(lhs), 3)};  {nstr(abs(lhs - rhs0)/abs(lhs), 3)}", flush=True)
        if x.real == 0:                               # real q: O(-q) = Re[(1 + i) J_1]/A_1(p), A_1 with the pattern (+,+,-,-)
            A1 = nahm(p, (1, 1, -1, -1), 0)
            print(f"      real q: |O(-q) - Re[(1+i) J_1]/A_1(p)|/|O(-q)| = {nstr(abs(lhs - ((1 + I)*J[1]).real/A1)/abs(lhs), 3)};  without A_1: {nstr(abs(lhs - ((1 + I)*J[1]).real)/abs(lhs), 3)}", flush=True)
