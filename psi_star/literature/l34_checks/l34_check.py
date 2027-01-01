# L34 items 3, 4: (a) 2^(t-1) | h(D) for every fundamental D<0, |D|<=LIM (even D included);
# (b) Chen-Garvan (2.1) read with D<0 the fundamental discriminant: H(n)=2h(D)/w(D) sum_{d|f} mu(d)(D/d) sigma1(f/d).
# Class numbers by counting reduced forms; Hurwitz H(n) by counting reduced forms of disc -n with weights 1/2, 1/3.
from fractions import Fraction
from sympy import factorint, divisors
from sympy.functions.combinatorial.numbers import mobius, jacobi_symbol
import math
def kron(D,n):
    if n==0: return 1 if abs(D)==1 else 0
    r=1
    while n%2==0:
        n//=2
        if D%2==0: return 0
        r*= 1 if D%8 in (1,7) else -1
    return r*jacobi_symbol(D% n,n) if n>1 else r
def forms(N):  # reduced forms of discriminant -N, with weights
    out=Fraction(0); cnt=0
    a=1
    while 3*a*a<=N:
        for b in range(-a+1,a+1):
            if (b*b+N)%(4*a): continue
            c=(b*b+N)//(4*a)
            if c<a or (c==a and b<0): continue
            g=math.gcd(math.gcd(a,abs(b)),c)
            w=Fraction(1,2) if (a==c and b==0) else Fraction(1,3) if (a==b==c) else 1
            out+=w; 
            if g==1: cnt+=1
        a+=1
    return out,cnt
def fund(D):
    if D%4==1: return all(e==1 for e in factorint(-D).values())
    if D%4==0:
        m=D//4
        return m%4 in (2,3) and all(e==1 for e in factorint(-m).values())
    return False
LIM=3000
bad=0; ntest=0; even=0
for N in range(3,LIM+1):
    D=-N
    if not fund(D): continue
    _,h=forms(N)
    t=len(factorint(N))
    ntest+=1; even+= (N%2==0)
    if h % 2**(t-1): bad+=1; print('genus fail',D,h,t)
print(f'(a) fundamental D, |D|<={LIM}: {ntest} tested ({even} even), failures {bad}')
fails=0; tested=0; ev=0
for n in range(3,1501):
    if n%4 not in (0,3): continue
    H,_=forms(n)
    # write n=-D f^2 with D fundamental <0
    fs=[f for f in range(1,math.isqrt(n)+1) if n%(f*f)==0 and fund(-(n//(f*f)))]
    assert len(fs)==1, (n,fs)
    f=fs[0]
    D=-(n//(f*f)); _,h=forms(-D)
    w=6 if D==-3 else 4 if D==-4 else 2
    rhs=Fraction(2*h,w)*sum(mobius(d)*kron(D,d)*sum(divisors(f//d)) for d in divisors(f))
    tested+=1; ev+=(D%2==0)
    if rhs!=H: fails+=1; print('CG fail',n,D,f,H,rhs)
print(f'(b) n<=1500, n=0,3 mod 4: {tested} tested ({ev} with even D), failures {fails}')
