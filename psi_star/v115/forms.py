"""Addendum v115, Lemma P96: three forms of the second solution and of the double sums G'(+-1), checked as exact power series to p^300.

   definition (v114):  Ft(y) = -(1-p) sum_{k>=1} y^(-k) p^(k(k-1)) / (-p/y;p^2)_k ,   G'(eps) = sum_s w_s Ft(eps p^(-s)),  w_s = p^(s(s+1)/2)/(p^2;p^2)_s
   (a) Ft(y) = (1-p) sum_{n>=1} (-1)^n p^(n-1) (p;p^2)_(n-1) y^(-n)                       (checked at y = eps p^(-s), s = 0, 1, 2, 5)
   (b) G'(eps) = (1-p) sum_{n,s>=0} (-eps)^(n+1) p^(n + s n + s(s+3)/2) (p;p^2)_n / (p^2;p^2)_s
   (c) G'(eps) = -eps (1-p) (p;p^2)_inf sum_{s,j>=0} p^(s(s+3)/2 + j) / ((p^2;p^2)_s (p^2;p^2)_j (1 + eps p^(s+2j+1)))
   (d) G'(eps) = (1-p) sum_n (-eps)^(n+1) p^n (p;p^2)_n a_n,  a_n = sum_s p^(s(s+1)/2 + s(n+1))/(p^2;p^2)_s,  and  a_n = a_(n+2) + p^(n+2) a_(n+1)
   (e) f(z) = sum_n (p;p^2)_n z^n satisfies (1-z) f(z) = 1 - p z f(p^2 z);  Ft(y) = -(1-p) y^(-1) f(-p/y)      (checked at z = eps p^(s+1), s = 0, 1, 2, 5)

python3 forms.py        (about a minute)
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import setup, Gprime_series
N = 300
p, one, zero = setup(N)
def P(e, c=1): return c*p**e if 0 <= e < N else zero
def geo(e): return one/(one - p**e) if e < N else one
def eq(a, b): return all(a[i] == b[i] for i in range(N))
inv_s = [one]
for s in range(1, N + 2): inv_s.append(inv_s[-1]*geo(2*s))
w = [P(s*(s + 1)//2)*inv_s[s] for s in range(80)]
def invpoch(sg, base, step, n):
    r = one
    for i in range(n):
        if base + step*i < N: r = r/(one + sg*p**(base + step*i))
    return r
def Ft(eps, s): return -(one - p)*sum((P(s*k + k*(k - 1), eps**k)*invpoch(eps, s + 1, 2, k) for k in range(1, 30)), zero)
Gdef = {eps: sum((w[s]*Ft(eps, s) for s in range(0, 40)), zero) for eps in (1, -1)}
oddp = [one]
for n in range(0, N + 2): oddp.append(oddp[-1]*(one - P(2*n + 1)))
pinf = oddp[-1]
Gb = Gprime_series(N)
def a(n): return sum((P(s*(s + 1)//2 + s*(n + 1))*inv_s[s] for s in range(0, 40)), zero)
def f(e, sg): return sum((sg**n*P(e*n)*oddp[n] for n in range(0, N//max(e, 1) + 2) if e*n < N), zero)        # f(sg p^e), e >= 1
ok = True
for eps in (1, -1):
    oka = all(eq(Ft(eps, s), (one - p)*sum(((-eps)**n*P(n - 1 + s*n)*oddp[n - 1] for n in range(1, N + 2) if n - 1 + s*n < N), zero)) for s in (0, 1, 2, 5))
    okb = eq(Gdef[eps], Gb[eps])
    c = zero
    for s in range(0, 40):
        for j in range(0, N):
            e = s*(s + 3)//2 + j
            if e >= N: break
            d = s + 2*j + 1
            c += P(e)*inv_s[s]*inv_s[j]*(one/(one + eps*p**d) if d < N else one)
    okc = eq(Gdef[eps], -eps*(one - p)*pinf*c)
    okd = eq(Gdef[eps], (one - p)*sum(((-eps)**(n + 1)*P(n)*oddp[n]*a(n) for n in range(0, N)), zero)) and all(eq(a(n), a(n + 2) + P(n + 2)*a(n + 1)) for n in range(0, 12))
    oke = all(eq((one - (-eps)*P(s + 1))*f(s + 1, -eps), one - (-eps)*P(s + 2)*f(s + 3, -eps)) and eq(Ft(eps, s), -(one - p)*eps*P(s)*f(s + 1, -eps)) for s in (0, 1, 2, 5))
    print("eps = %2d:  (a) %s  (b) %s  (c) %s  (d) %s  (e) %s" % (eps, oka, okb, okc, okd, oke))
    ok = ok and oka and okb and okc and okd and oke
print("G'( 1):", [int(Gb[1][i]) for i in range(16)])
print("G'(-1):", [int(Gb[-1][i]) for i in range(16)])
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
