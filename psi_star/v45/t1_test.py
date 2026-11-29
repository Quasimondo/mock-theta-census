"""Addendum v45: the exact coefficients of formal.py against (1) the generating functions and (2) the numbers OE(n) of odd-even partitions.
   O(e^(-eps))    = lam e^(A0/eps) sum_j alpha_j eps^j,    lam = sqrt(2/sqrt 5), A0 = pi^2/20,      alpha_j = 2^j a_j (s = 1)
   G(i; e^(-eps)) = amp e^(A/eps)  sum_j beta_j eps^j,     amp = sqrt(2/sqrt 3), A = i Cl2(pi/3)/2, beta_j  = 2^j a_j (s = i)
   M_K(n) = lam sum_(j <= K) alpha_j (A0/n)^((j+1)/2) I_(j+1)(2 sqrt(A0 n)),   W_K(n) = Re{(1+i) amp sum_(j <= K) beta_j (A/n)^((j+1)/2) I_(j+1)(2 sqrt(A n))}
   a: the generating functions at eps = 1/4 .. 1/128 with K = 2, 4, 8, 14 terms (relative error of the truncated series)
   b: OE(n)/M_K(n) - 1;  (OE(n) - M_14(n))/((-1)^n W_14(n));  the remainder OE - M_14 - (-1)^n W_14 relative to W_14, and log|remainder|/sqrt(n)
Usage: python3 t1_test.py [a b]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v44"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, besseli, clsin, log
from formal import points
from o1_coeffs import oe
parts = sys.argv[1:] or ["a", "b"]
ORD = 14
mp.dps = 60
I = mpc(0, 1)
P = points(ORD)
toc = lambda d, u, w: mpf(u.numerator)/u.denominator + mpf(w.numerator)/w.denominator*(sqrt(5) if d == 5 else I*sqrt(3))
al = [mpf(1)] + [toc(5, u, w)*2**k for k, (u, w) in enumerate(P["s = 1"][1], 1)]
be = [mpc(1)] + [toc(-3, u, w)*2**k for k, (u, w) in enumerate(P["s = i"][1], 1)]
lam = sqrt(2/sqrt(5)); A0 = pi**2/20; amp = sqrt(2/sqrt(3)); Cl = clsin(2, pi/3); A = I*Cl/2
print("alpha_j:", [nstr(x, 6) for x in al]); print("beta_j:", [nstr(x, 6) for x in be])
print("ratios alpha_(j+1)/alpha_j / j at j = 11, 12, 13:", [nstr(al[j + 1]/al[j]/j, 5) for j in (11, 12, 13)],
      ";  beta_(j+1)/beta_j / j:", [nstr(be[j + 1]/be[j]/j, 5) for j in (11, 12, 13)], ";  1/Cl2 =", nstr(1/Cl, 5))

if "a" in parts:
    print("(a) generating functions: |exact/(leading term x truncated series) - 1| for K = 2, 4, 8, 14")
    for k in range(2, 8):
        eps = mpf(1)/2**k; mp.dps = 60 + int(pi**2/(20*eps)/2.3)            # the terms of the series reach e^(pi^2/(20 eps))
        def G(s, q):
            tot = mpc(0); term = mpc(1); m = 0
            while True:
                tot += term; m += 1
                term *= s*q**m/(1 - q**(2*m))
                if m > 20 and abs(term) < mpf(10)**(-mp.dps - 5): return tot
        r1 = G(1, exp(-eps))/(lam*exp(A0/eps)); ri = G(I, exp(-eps))/(amp*exp(A/eps))
        print(f"   eps = 1/{2**k:3d}:  O: " + " ".join(f"{nstr(abs(r1/sum(al[j]*eps**j for j in range(K + 1)) - 1), 3):>9s}" for K in (2, 4, 8, 14))
              + "    G(i): " + " ".join(f"{nstr(abs(ri/sum(be[j]*eps**j for j in range(K + 1)) - 1), 3):>9s}" for K in (2, 4, 8, 14)))
    mp.dps = 60

if "b" in parts:
    OE = oe(6100)
    def Bes(A, n, j): return (A/n)**(mpf(j + 1)/2)*besseli(j + 1, 2*sqrt(A*n))
    def M(n, K): return lam*sum(al[j]*Bes(A0, n, j) for j in range(K + 1))
    def W(n, K): return ((1 + I)*amp*sum(be[j]*Bes(A, n, j) for j in range(K + 1))).real
    print("(b) OE(n)/M_K(n) - 1 for K = 0, 1, 2, 4, 14;   (OE - M_14)/((-1)^n W_14);   remainder/W_14;   log|remainder|/sqrt(n)")
    for n in (50, 51, 100, 101, 200, 201, 400, 401, 800, 801, 1600, 1601, 3200, 3201, 6000, 6001):
        w = (-1)**n*W(n, 14); rem = OE[n] - M(n, 14) - w
        print(f"   n = {n:4d}: " + " ".join(f"{nstr(OE[n]/M(n, K) - 1, 3):>10s}" for K in (0, 1, 2, 4, 14))
              + f"   {nstr((OE[n] - M(n, 14))/w, 12):>16s}   {nstr(rem/w, 3):>10s}   {nstr(log(abs(rem))/sqrt(n), 4)}")
