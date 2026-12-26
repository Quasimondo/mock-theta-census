# Own check of the two Lean notes of 26 Dec (v187, v224). Claude Opus 5.5.
from mpmath import *
mp.dps=40
# (1) sigma(e(-1/N)) = -sqrt2 N e(-N/48) + O(1) for even N, sigma(q) = 1 + sum (-1)^n q^{n+1} (q;q)_n (terminating)
def sigma(z,N):
    with workdps(200):
        s=mpc(1); P=mpc(1)
        for n in range(N):
            s+=(-1)**n*z**(n+1)*P; P*=1-z**(n+1)
        return s
for N in [20,50,100,200,400,800,1600]:
    with workdps(200):
        z=exp(-2j*pi/N); e=sigma(z,N)+sqrt(2)*N*exp(-2j*pi*N/48)
    print('sigma N=%d  |sigma + sqrt2 N e(-N/48)| = %s'%(N,nstr(abs(e),6)))
# (2) the lattice argument for KKSW (10): t(n)=T(q^n), recursion t(n-1)+(2+q^n)t(n)+t(n+1)=4, S recursion, E = 0
p=mpf('0.6'); q=p*p
def T(z):
    s=mpf(0); j=0; poch=mpf(1)
    while True:
        term=(-1)**j*q**(j*(j+1)/2)*z**j/poch**2
        s+=term
        if j>10 and abs(term)<mpf(10)**-35: return s
        j+=1; poch*=1+q**j
def S(n):
    s=mpc(0); m=0; prod=mpc(1)
    while True:
        s+=(-1)**m*prod
        prod=mpc(1)
        m+=1
        for j in range(m): prod/=1-1j*p**(n+1+2*j-m)
        if abs(prod)<mpf(10)**-35: return s
t=lambda n:T(q**n)
for n in [-3,0,2,5]:
    print('t recursion n=%d: %s'%(n,nstr(t(n-1)+(2+q**n)*t(n)+t(n+1)-4,5)))
E=lambda n:(-1)**n*(t(n)-2+2*re(S(n)))
print('E(n) for n=-4..4:',[nstr(E(n),3) for n in range(-4,5)])
def _unused(x):
    return None
def v1(x):
    s=mpf(0); n=0; poch=mpf(1)
    while True:
        term=x**(n*(n+1)/2)/poch; s+=term
        if n>5 and abs(term)<mpf(10)**-35: return s
        n+=1; poch*=1+x**(2*n)
def P(q):
    s=mpf(0); m=1
    while True:
        poch=mpf(1)
        for k in range(1,2*m+1): poch*=1+q**(2*k-1)
        term=(-1)**(m-1)*q**(2*m*m)/poch; s+=term
        if abs(term)<mpf(10)**-35: return s
        m+=1
print('S(0) + conj S(0) - (2(1-P) - v1(-q)) =', nstr(2*re(S(0))-(2*(1-P(q))-v1(-q)),5))
print('v3 - v1(-q) - 2P =', nstr(T(1)-v1(-q)-2*P(q),5))
