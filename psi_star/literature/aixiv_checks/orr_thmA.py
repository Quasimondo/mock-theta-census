# Ortiz-Raum-Richter arXiv:2606.18110 Theorem A (p. 2), relations for f, checked for N <= 60 (and omega for N in Z/2).
from fractions import Fraction as Fr
M=1600
def ser_f():
    c=[0]*(M+1); c[0]=1
    for n in range(1,60):
        if n*n>M: break
        p=[0]*(M+1); p[n*n]=1
        for k in range(1,n+1):  # divide by (1+q^k)^2
            for _ in range(2):
                for i in range(k,M+1): p[i]-=p[i-k]
        for i in range(M+1): c[i]+=p[i]
    return c
def ser_w():
    c=[0]*(M+1)
    for n in range(0,60):
        e=2*n*n+2*n
        if e>M: break
        p=[0]*(M+1); p[e]=1
        for k in range(1,2*n+2,2):
            for _ in range(2):
                for i in range(k,M+1): p[i]+=p[i-k]
        for i in range(M+1): c[i]+=p[i]
    return c
cf=ser_f(); cw=ser_w()
def sig(s,x):
    if x!=int(x) or x<=0: return 0
    x=int(x); return sum(d**s for d in range(1,x+1) if x%d==0)
def lam(N,nu,res,w=False):
    T=int(24*N); s=0
    for d in range(-T,T+1):
        if d==0 or T%d: continue
        e=T//d
        if (e-d)%2: continue
        a,b=(e-d)//2,(e+d)//2
        if a%6!=res or b%6!=res: continue
        v=(e*e>d*d)-(e*e<d*d)
        sg=(-1)**((e-4)//6) if w else 1
        s+=sg*v*min(abs(d),abs(e))**nu
    return s
g3=lambda N,m:m**3-18*m*N; g5=lambda N,m:m**5-30*m**3*N+180*m*N*N
bad=[]
for N in range(1,61):
    L3=L5=0
    for m in range(-400,401):
        if m%6!=1: continue
        k=Fr(N)-Fr(m*m-1,24)
        if k<0 or k.denominator!=1: continue
        L3+=g3(N,m)*cf[int(k)]; L5+=g5(N,m)*cf[int(k)]
    R3=lam(N,3,1)-32*(sig(3,N)-16*sig(3,Fr(N,2))); R5=lam(N,5,1)+64*(sig(5,N)-64*sig(5,Fr(N,2)))
    if 2*L3!=R3 or 8*L5!=R5: bad.append(('f',N,2*L3,R3,8*L5,R5))
for twoN in range(1,61):
    N=Fr(twoN,2); L3=L5=0
    for m in range(-400,401):
        if m%6!=2: continue
        k=2*N-Fr(m*m+8,12)
        if k<0 or k.denominator!=1: continue
        s=(-1)**((m-2)//6); L3+=s*g3(N,m)*cw[int(k)]; L5+=s*g5(N,m)*cw[int(k)]
    R3=-lam(N,3,2,True)-32*(sig(3,2*N)-sig(3,N)); R5=-lam(N,5,2,True)+64*(sig(5,2*N)-sig(5,N))
    if 4*L3!=R3 or 16*L5!=R5: bad.append(('w',float(N),4*L3,R3,16*L5,R5))
print("failures:",len(bad)); print(bad[:6])
