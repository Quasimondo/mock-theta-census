# Compare Part IV bounded term at z=1, F_[m](1;zeta)/(1-2), with BKLMR Thm 1.2(a) constant for psi_1
from mpmath import mp, mpf, exp, pi, mpc
mp.dps=25
def poch(a,q,n):
    p=mpc(1)
    for k in range(n): p*=1-a*q**k
    return p
for m in (3,5,7,9,11):
    for h in range(1,m):
        from math import gcd
        if gcd(h,m)!=1: continue
        z=exp(2j*pi*h/m)
        Fm=sum(z**(n*(n+1)//2)*poch(-z,z,n) for n in range(m))
        ours=Fm/(1-2)
        bk=-mpf(1)/2-sum(z**(n*(n+1))/poch(-z,z,n) for n in range(1,m+1))
        print(m,h,complex(ours),complex(bk),complex(ours-bk))
