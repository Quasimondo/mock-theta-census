"""Addendum v194: identity (VII) of v8,  J(r) + K(r) = psi(r) (r^2;r^4)_inf O(r),  and its form with a variable z (Lemma P201).
     J(r) = sum_{m>=0} r^{2m^2+m}/(-r^2;r^2)_m,   K(r) = 2 sum_{n>=0} r^{(n+1)^2} (-r^2;r^2)_n,
     psi(r) = sum_{n>=0} r^{n(n+1)/2},   O(r) = sum_{m>=0} r^{m(m+1)/2}/(r^2;r^2)_m   (the series of the odd-even partitions)
   Part 1: (VII) as an identity of integer power series up to r^1200.
   Part 2: Lemma P201 at complex points:  sum_{m in Z} z^m Q^{m^2}/(-Q;Q)_m = (Q;Q^2)_inf [theta(z) E(z) + theta(zQ) Od(z)].
python3 seven.py     10 seconds; mpmath for part 2; writes nothing"""
import time
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
NT=1201
def mul(a,b):
    out=[0]*NT
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>=NT: break
                if y: out[i+j]+=x*y
    return out
print('Part 1. (VII) up to r^%d'%(NT-1))
J=[0]*NT; D=[0]*NT; D[0]=1; m=0                 # D = 1/(-r^2;r^2)_m
while 2*m*m+m<NT:
    if m>0:
        for j in range(2*m,NT): D[j]-=D[j-2*m]
    sh=2*m*m+m
    for j in range(sh,NT): J[j]+=D[j-sh]
    m+=1
K=[0]*NT; P=[0]*NT; P[0]=1; n=0                 # P = (-r^2;r^2)_n
while (n+1)**2<NT:
    if n>0:
        for j in range(NT-1,2*n-1,-1): P[j]+=P[j-2*n]
    sh=(n+1)**2
    for j in range(sh,NT): K[j]+=2*P[j-sh]
    n+=1
O=[0]*NT; D=[0]*NT; D[0]=1; m=0                 # D = 1/(r^2;r^2)_m
while m*(m+1)//2<NT:
    if m>0:
        for j in range(2*m,NT): D[j]+=D[j-2*m]
    sh=m*(m+1)//2
    for j in range(sh,NT): O[j]+=D[j-sh]
    m+=1
psi=[0]*NT; n=0
while n*(n+1)//2<NT: psi[n*(n+1)//2]=1; n+=1
E2=[0]*NT; E2[0]=1; k=0                         # (r^2;r^4)_inf
while 4*k+2<NT:
    for j in range(NT-1,4*k+1,-1): E2[j]-=E2[j-(4*k+2)]
    k+=1
R=mul(mul(psi,E2),O)
print('   J = %s ...'%J[:14]); print('   K = %s ...'%K[:14]); print('   psi (r^2;r^4)_inf O = %s ...'%R[:14])
check('J + K = psi(r) (r^2;r^4)_inf O(r) as integer power series up to r^%d'%(NT-1),all(J[i]+K[i]==R[i] for i in range(NT)))
check('the coefficients of r^n in O are those of the odd-even partitions: O(0..9) = %s'%O[:10],O[:9]==[1,1,0,2,0,2,1,3,1])

print('Part 2. Lemma P201 at complex points   [%.0f s]'%(time.time()-T0))
from mpmath import mp, mpc, mpf, fabs, nstr
mp.dps=40
def qp(a,Q,n):
    p=mpc(1)
    for i in range(n): p*=1-a*Q**i
    return p
def inv_poch(Q,m):                              # 1/(-Q;Q)_m for every integer m
    if m>=0: return 1/qp(-Q,Q,m)
    return qp(-Q**(m+1),Q,-m)                   # (-Q^{m+1};Q)_{-m} = prod_{j=m+1}^{0} (1 + Q^j)
ok=True; rows=[]
for (z,Q) in ((mpc('0.7','0.4'),mpc('0.3','0.2')),(mpc('-1.3','0.5'),mpc('-0.25','0.3')),(mpc('0.2','-0.1'),mpc('0.4','-0.1'))):
    lhs=sum(z**m*Q**(m*m)*inv_poch(Q,m) for m in range(-40,41))
    th=lambda x: sum(Q**(m*m)*x**m for m in range(-40,41))
    Ev=sum(Q**(j*j+j)*z**(-j)/qp(Q,Q,2*j) for j in range(40)); Od=sum(Q**(j*j+2*j+1)*z**(-j)/qp(Q,Q,2*j+1) for j in range(40))
    inf=mpc(1); k=0
    while fabs(Q)**(2*k+1)>mpf(10)**(-45): inf*=1-Q**(2*k+1); k+=1
    rhs=inf*(th(z)*Ev+th(z*Q)*Od); rows.append(fabs(lhs-rhs)); ok=ok and fabs(lhs-rhs)<mpf(10)**(-30)
print('   differences at three points (z, Q): %s'%', '.join(nstr(x,2) for x in rows))
check('sum_{m in Z} z^m Q^{m^2}/(-Q;Q)_m = (Q;Q^2)_inf [theta(z) E(z) + theta(zQ) Od(z)] to 1e-30',ok)
print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
