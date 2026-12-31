# Hakimoglu-Brown hexagon:2612.08804 (2) (= Jennings-Shaffer-Milas Thm 1.1) for k=1,2 at a=1, and the a=0, k=1 identity; exact series to q^N
N=70
def mul(a,b):
    c=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j]+=x*b[j]
    return c
def inv(a):
    b=[0]*(N+1); b[0]=1
    for n in range(1,N+1): b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))
    return b
def poch(n):
    p=[1]+[0]*N
    for k in range(1,n+1):
        f=[0]*(N+1); f[0]=1; f[k]=-1; p=mul(p,f)
    return p
P=[inv(poch(n)) for n in range(N+1)]
qinf=poch(N)
import itertools
def S(k,a):
    s=[0]*(N+1)
    for ns in itertools.product(range(0,(N+1 if (k==1) else 12)),repeat=k):
        Nn=[sum(ns[i:]) for i in range(k)]
        e=a*Nn[0]**2+sum(x*x for x in Nn[1:])+sum(Nn)
        if e>N: continue
        t=[0]*(N+1); t[e]=1
        t=mul(t,mul(P[ns[-1]],P[ns[-1]]))
        for n in ns[:-1]: t=mul(t,P[n])
        s=[x+y for x,y in zip(s,t)]
    return s
for k in (1,2):
    L=mul(qinf,S(k,1)); R=[0]*(N+1)
    for n in range(-20,21):
        e=(k+1)*n*n+k*n
        if 0<=e<=N: R[e]+= 1 if n>=0 else -1
    print("k=%d (2):"%k, L==R)
L=mul(mul(qinf,qinf),S(1,0)); R=[0]*(N+1)
for j in range(0,20):
    e=j*(j+1)//2
    if e<=N: R[e]+=(-1)**j
print("a=0,k=1:",L==R)
