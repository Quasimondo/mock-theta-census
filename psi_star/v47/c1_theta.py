"""Addendum v47: the theta-weighted sums  c(n) = sum over integers j of (-1)^j OE(n - j^2)  (the coefficients of theta_4(q) O(q)).
   Prediction from the expansion of O at q = -1 (v45) and theta_4(-e^(-eps)) = sqrt(pi/eps) (1 + exponentially small):
     C(n) = (-1)^n sqrt(pi) Re{ (1+i) sqrt(2/sqrt 3) sum_k beta_k (A/n)^((2k+1)/4) I_(k+1/2)(2 sqrt(A n)) },   A = i Cl2(pi/3)/2,
   leading form  (-1)^n 3^(-1/4) n^(-1/2) e^(sqrt(Cl2 n)) cos(sqrt(Cl2 n) + pi/4).
   By Ramanujan's identities (v46): c(n) = (-1)^n V1(n) - 2 p(n), with V1, p the coefficients of v1(q) and P(q).
   a: c(n) against C(n) with 15 terms and with 1 term, and against the leading form
   b: p(n) against -C(n)/2;  c(n) - C(n) against (-1)^n V1(n);  V1(n) against the main term of Folsom-Males-Rolen-Storzer, Theorem 1.3
Usage: python3 c1_theta.py"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v45")); sys.path.insert(0, os.path.join(here, "..", "v44"))
from mpmath import mp, mpf, mpc, pi, sqrt, exp, cos, clsin, besseli, nstr
from formal import points
from o1_coeffs import oe
mp.dps = 50
I = mpc(0, 1); Cl = clsin(2, pi/3); A = I*Cl/2; amp = sqrt(2/sqrt(3))
toc = lambda u, w: mpf(u.numerator)/u.denominator + mpf(w.numerator)/w.denominator*I*sqrt(3)
be = [mpc(1)] + [toc(u, w)*2**k for k, (u, w) in enumerate(points(14)["s = i"][1], 1)]
N = 6100; OE = oe(N)
def c(n):
    tot = OE[n]; j = 1
    while j*j <= n: tot += 2*(-1)**j*OE[n - j*j]; j += 1
    return tot
def C(n, K=14):
    return (-1)**n*sqrt(pi)*((1 + I)*amp*sum(be[j]*(A/n)**(mpf(2*j + 1)/4)*besseli(j + mpf(1)/2, 2*sqrt(A*n)) for j in range(K + 1))).real
env = lambda n: mpf(3)**(-mpf(1)/4)*mpf(n)**(-mpf(1)/2)*exp(sqrt(Cl*n))
lead = lambda n: (-1)**n*env(n)*cos(sqrt(Cl*n) + pi/4)
print("c(n), n = 0..24:", [c(n) for n in range(25)])
print("(a) c(n) against the prediction:  c/C_14 - 1;  c/C_0 - 1;  (c - leading form)/envelope")
for n in (50, 51, 100, 101, 200, 400, 800, 1600, 3200, 6000):
    print(f"   n = {n:4d}: c = {nstr(mpf(c(n)), 12):>18s}   {nstr(c(n)/C(n) - 1, 3):>10s}   {nstr(c(n)/C(n, 0) - 1, 3):>10s}   {nstr((c(n) - lead(n))/env(n), 3):>10s}")
# b: coefficients of v1 and P
M = 3000
def series_div(expo, steps):
    tot = [0]*(M + 1); cur = [1] + [0]*M; m = 0
    while expo(m) <= M:
        e = expo(m)
        for i in range(M + 1 - e): tot[i + e] += cur[i]
        m += 1
        for k in steps(m):
            for i in range(k, M + 1): cur[i] -= cur[i - k]         # divide by 1 + q^k
    return tot
v1 = series_div(lambda m: m*(m + 1)//2, lambda m: (2*m,))
Praw = [0]*(M + 1); cur = [1] + [0]*M; n = 1
while 2*n*n <= M:
    for k in (4*n - 3, 4*n - 1):
        for i in range(k, M + 1): cur[i] -= cur[i - k]
    for i in range(M + 1 - 2*n*n): Praw[i + 2*n*n] += (-1)**(n - 1)*cur[i]
    n += 1
print("(b) Ramanujan's identity c(n) = (-1)^n V1(n) - 2 p(n) for n <= 3000:", all(c(n) == (-1)**n*v1[n] - 2*Praw[n] for n in range(M + 1)))
Vabs = Cl/8; gp = 1/(2*(3*(2 - sqrt(3)))**mpf("0.25")); gm = 1/(2*(3*(2 + sqrt(3)))**mpf("0.25"))
def fmrs(n):                                  # the main term of Theorem 1.3 of Folsom-Males-Rolen-Storzer
    w = sqrt(2*Vabs*n)
    return (-1)**(n//2)*exp(w)/sqrt(mpf(n))*(gp + (-1)**n*gm)*(cos(w) - (-1)**n*mp.sin(w))
print("    p(n)/(-C(n)/2) - 1;   (c(n) - C(n))/((-1)^n V1(n));   |V1(n)/c(n)|;   V1(n) against the main term of FMRS, Theorem 1.3, divided by its envelope e^(sqrt(2|V|n))/sqrt(n)")
for n in (400, 401, 800, 801, 1600, 1601, 3000):
    print(f"   n = {n:4d}: {nstr(Praw[n]/(-C(n)/2) - 1, 3):>10s}   {nstr((c(n) - C(n))/((-1)**n*v1[n]), 10):>14s}   {nstr(abs(mpf(v1[n])/c(n)), 3):>9s}   {nstr((v1[n] - fmrs(n))/(exp(sqrt(2*Vabs*n))/sqrt(mpf(n))), 3):>9s}")
