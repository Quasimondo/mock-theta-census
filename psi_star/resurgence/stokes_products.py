"""Are the trivial-sector Stokes series (or sign variants) infinite products?

Writes each normalised series as prod (1-p^n)^(-c_n) and prints c_n.
A modular/eta-type product would give periodic c_n; none does.
Also prints Sigma_Sbar - Sigma_S (after 1/(p;p^2)) to show they agree at high order.
"""
from fractions import Fraction
import stokes_series as ss
N = ss.N = 100
mul = ss.mul

def B(e, sg):
    """sum_n sg^n p^((n^2+e n)/2)/(p^2;p^2)_n, truncated at N."""
    s = [0]*(N+1); n = 0
    while (n*n+e*n)//2 <= N:
        a = [0]*(N+1); a[(n*n+e*n)//2] = sg**n
        for j in range(1, n+1):
            for k in range(2*j, N+1): a[k] += a[k-2*j]
        s = [x+y for x, y in zip(s, a)]; n += 1
    return s

def euler_exps(a, K=36):
    a = [Fraction(x) for x in a]; b = [Fraction(0)]*(K+1); c = [Fraction(0)]*(K+1)
    for n in range(1, K+1):
        b[n] = n*a[n] - sum(b[k]*a[n-k] for k in range(1, n))
        c[n] = (b[n] - sum(d*c[d] for d in range(1, n) if n % d == 0))/n
    return [int(x) if x.denominator == 1 else x for x in c[1:]]

def ioddp():
    """1/(p;p^2)_inf."""
    a = [0]*(N+1); a[0] = 1
    for m in range(1, N+1, 2):
        for k in range(m, N+1): a[k] += a[k-m]
    return a

W = ss.W(1); pW3 = ss.shift(ss.W(3), 1)
for s1 in (1, -1):
    for sg in (1, -1):
        c = [a+s1*b for a, b in zip(mul(W, B(3, sg)), mul(pW3, B(1, sg)))]
        k = next(i for i, x in enumerate(c) if x); c0 = c[k:]+[0]*k
        if c0[0] < 0: c0 = [-x for x in c0]
        print(f'W B(3,{sg:+d}) {"+" if s1 > 0 else "-"} pW3 B(1,{sg:+d}): p^{k} x {c0[:16]}...')
        print('   Euler exponents', euler_exps(c0)[:24])

# Sigma_Sbar and Sigma_S, each divided by (p;p^2)_inf, from stokes_vs_tmin's definitions
E1, O1, E3, O3 = B(1, 1), B(1, -1), B(3, 1), B(3, -1)
E1, O1 = [(x+y)//2 for x, y in zip(E1, O1)], [(x-y)//2 for x, y in zip(E1, O1)]
E3, O3 = [(x+y)//2 for x, y in zip(E3, O3)], [(x-y)//2 for x, y in zip(E3, O3)]
io = ioddp()
Sb = mul(io, [a+b for a, b in zip(mul(W, E3), mul(pW3, O1))])
Ss = mul(io, [a+b for a, b in zip(mul(W, O3), mul(pW3, E1))])
print('Sigma_Sbar/(p;p^2):', Sb[:24])
print('Sigma_S   /(p;p^2):', Ss[:24])
d = [a-b for a, b in zip(Sb, Ss)]
print('difference        :', d[:40])
print('|diff|/Sigma_Sbar at n=40,60,80,100:',
      [round(abs(d[n])/Sb[n], 4) for n in (40, 60, 80, 100)])
