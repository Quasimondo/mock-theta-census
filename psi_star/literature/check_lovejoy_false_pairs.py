"""Lovejoy II (draft): the seeds (4.1), (4.17) and Theorem 1.3 (ii) as Bailey pairs relative to 1, n <= 4, with sgn(j) = +-1. Opus, 6 Dec 2026."""
from mpmath import mp, mpf
from itertools import combinations_with_replacement
from math import comb
mp.dps=40
q=mpf('0.27')
def qp(a,n):
    p=mpf(1)
    for i in range(n): p*=1-a*q**i
    return p
def beta_from_alpha(alpha,n,a):  # relative to a
    return sum(alpha(k)/(qp(q,n-k)*qp(a*q,n+k)) for k in range(n+1))
sg=lambda j:1 if j>=0 else -1
# seed (4.1)-(4.2)
al=lambda n: mpf(1) if n==0 else q**(mpf(n*n)/2)*(q**(mpf(n)/2)-q**(-mpf(n)/2))
for n in range(4): print('seed4.1',n, beta_from_alpha(al,n,1) - 2*q**n/(qp(q,n)**2*(1+q**n)))
al=lambda n: mpf(1) if n==0 else q**(n*n)*(q**n-q**(-n))
for n in range(4): print('seed4.17',n, beta_from_alpha(al,n,1) - q**n/qp(q,n)**2)
# Theorem 1.3 (ii) with K, m
def T13ii(k,K,l,m):
    def alpha(n):
        s=q**((K+1)*n*n+m*n)*sum(q**(-k*j*j-l*j)*sg(j) for j in range(-n,n+1))
        if n: s-=q**((K+1)*n*n-m*n)*sum(q**(-k*j*j-l*j)*sg(j) for j in range(-n+1,n))
        return s
    def beta(n):
        s=mpf(0)
        L=k+K-1
        for t in combinations_with_replacement(range(n+1),L):
            nn=(0,)+t
            e=sum(nn[k+i]**2 for i in range(K))+sum(nn[k+i] for i in range(m))-comb(nn[k]+1,2)-sum(nn[i]*nn[i+1] for i in range(1,k))-sum(nn[i] for i in range(1,l+1))+comb(nn[1]+1,2)
            den=qp(q,n-nn[L])*qp(q,nn[1])**2
            for i in range(2,L+1): den*=qp(q,nn[i]-nn[i-1])
            s+=q**e*(-1)**(nn[k]+nn[1])/den
        return s
    return [beta_from_alpha(alpha,n,1)-beta(n) for n in range(5)]
for (k,K,l,m) in [(2,1,1,0),(2,1,1,1),(3,2,1,0),(3,2,2,1),(2,2,1,2)]:
    print('T1.3ii',k,K,l,m,[mp.nstr(x,3) for x in T13ii(k,K,l,m)])
