# power series check of Section 4 (Theorem single (c), leading terms), order 80
from fractions import Fraction
Nn=80
def mul(a,b):
    c=[0]*Nn
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>=Nn: break
                c[i+j]+=x*y
    return c
def inv(a):
    b=[Fraction(0)]*Nn; b[0]=Fraction(1)/a[0]
    for n in range(1,Nn):
        b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))/a[0]
    return b
def mono(e,c=1):
    v=[0]*Nn
    if e<Nn: v[e]=c
    return v
def add(a,b): return [x+y for x,y in zip(a,b)]
one=mono(0)
def qp_r2(m):  # (r^2;r^2)_m
    v=one[:]
    for k in range(1,m+1): v=mul(v,add(one,mono(2*k,-1)))
    return v
def poch(n):   # (-r;r^2)_n
    v=one[:]
    for k in range(n): v=mul(v,add(one,mono(2*k+1)))
    return v
eps=[1,1,-1,-1]; epp=[1,-1,-1,1]
def S(sig,k):  # sum sig_m r^{m(m+k)/2}/(r^2;r^2)_m
    v=[Fraction(0)]*Nn; m=0
    while m*(m+k)//2<Nn:
        v=add(v,[sig[m%4]*x for x in mul(mono(m*(m+k)//2),inv(qp_r2(m)))]); m+=1
    return v
A1=S(eps,1); B1=S(epp,1); A3=S(eps,3); A2=S(epp,3)
def U(j):
    v=[0]*Nn; n=0
    while n*n+n+2*j*n<Nn:
        v=add(v,[(-1)**n*x for x in mul(mono(n*n+n+2*j*n),poch(n))]); n+=1
    return v
u=U(0); v=U(1)
T=[]; acc=[Fraction(0)]*Nn
for n in range(40):
    acc=add(acc,[(-1)**n*x for x in mul(mono(n),inv(qp_r2(n)))]); T.append(acc[:])
def tsum(sig):
    w=[Fraction(0)]*Nn; n=0
    while n*(n+1)//2<Nn:
        w=add(w,[sig[n%4]*x for x in mul(mono(n*(n+1)//2),T[n])]); n+=1
    return w
rm=mono(1)
mup=add(mul(A3,u),[-x for x in mul(mul(rm,B1),v)])
mum=add(mul(A2,u),mul(mul(rm,A1),v))
z=lambda a,b: max(abs(x-y) for x,y in zip(a,b))
print('mu+ = sum eps\' r^.. T_n:', z(mup,tsum(epp)))
print('mu- = sum eps  r^.. T_n:', z(mum,tsum(eps)))
print('A1A3+A2B1 = 2:', z(add(mul(A1,A3),mul(A2,B1)),mono(0,2)))
print('2u = mu+A1+mu-B1:', z([2*x for x in u],add(mul(mup,A1),mul(mum,B1))))
print('2rv = mu-A3-mu+A2:', z([2*x for x in mul(rm,v)],add(mul(mum,A3),[-x for x in mul(mup,A2)])))
print('u  =',u[:12]); print('mu+=',[int(x) for x in mup[:14]]); print('mu-=',[int(x) for x in mum[:14]])
