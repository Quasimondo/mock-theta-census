# BKLMR Thm 1.2(a): lim_{q->zeta} (psi_j(q) - B(psi_j;q)) at odd order m. psi - B = -(sum over negative indices).
# c(-n) for psi_1: q^{n(n-1)/2} (-q;q)_{-n}, (-q;q)_{-n} = 1/prod_{i=1-n}^{0}(1+q^i). psi_0: extra factor q^{-n+1}.
from mpmath import mp, mpf, exp, pi, mpc
mp.dps=25
def poch(a,q,n):
    p=mpc(1)
    for k in range(n): p*=1-a*q**k
    return p
def neg(q,N,shift):
    s=0; den=mpc(1)
    for n in range(1,N):
        den*=1+q**(1-n)
        s+=q**((n*(n-1))//2+shift*(1-n))/den
    return s
for m in (3,5,7):
    z=exp(2j*pi/m)
    pr1=-mpf(1)/2-sum(z**(n*(n+1))/poch(-z,z,n) for n in range(1,m+1))
    pr0=-mpf(1)/2-sum(z**(n*n)/poch(-z,z,n) for n in range(1,m+1))
    for t in (mpf('1e-2'),mpf('1e-3'),mpf('1e-4'),mpf('1e-5')):
        q=z*exp(-t); N=int((80/t)**0.5)+5
        print(m,float(t),'psi1',complex(-neg(q,N,0)),'pred',complex(pr1))
        print(m,float(t),'psi0',complex(-neg(q,N,1)),'pred',complex(pr0))
