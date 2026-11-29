# Admissibility test (GSWZ Def. 1.7) via truncated q-series with exact rationals.
from fractions import Fraction as Fr
import random, sys
M=260; N=7
def mul(a,b):
    c=[Fr(0)]*M
    for i,x in enumerate(a):
        if x:
            for j in range(M-i):
                if b[j]: c[i+j]+=x*b[j]
    return c
def inv(a):  # a[0]!=0
    b=[Fr(0)]*M; b[0]=1/a[0]
    for n in range(1,M):
        b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1) if a[k])/a[0]
    return b
def poly(d): # dict exp->coef
    a=[Fr(0)]*M
    for e,c in d.items():
        if e<M: a[e]+=c
    return a
def subsq(a,l):
    b=[Fr(0)]*M
    for i,x in enumerate(a):
        if i*l<M: b[i*l]=x
    return b
def run(f,label):
    a={}
    for n in range(1,N+1):
        s=[n*x for x in f[n]]
        for k in range(1,n):
            p=mul(a[k],f[n-k]); s=[x-k*y for x,y in zip(s,p)]
        a[n]=[x/n for x in s]
    one_q=poly({0:1,1:-1}); L={}
    for n in range(1,N+1):
        s=[-x for x in mul(one_q,a[n])]
        for l in [d for d in range(2,n+1) if n%d==0]:
            r=mul(one_q,inv(poly({0:1,l:-1})))
            p=mul(r,subsq(L[n//l],l)); s=[x-y/l for x,y in zip(s,p)]
        L[n]=s
        nz=[i for i,x in enumerate(s) if x]
        top=max(nz) if nz else -1
        integ=all(x.denominator==1 for x in s)
        print(f"{label:28s} n={n} deg={top:4d} {'(finite)' if top<M-40 else '(NOT terminating)'} integer={integ} L_n(1)={sum(s[:M-40]) if top<M-40 else '-'}",flush=True)
def pochpoly(y_exp,y_sign,n,step=1):  # prod_{j<n}(1 - y q^j), y = y_sign*q^y_exp, q->q^step
    p=poly({0:1})
    for j in range(n): p=mul(p,poly({0:1,step*(y_exp+j):-y_sign}))
    return p
psi={n:mul(poly({n*(n+1)//2:1}),pochpoly(1,-1,n)) for n in range(N+1)}
run(psi,'psi: y=-q')
psin={n:mul(poly({n*(n+1)//2:(-1)**n}),pochpoly(1,-1,n)) for n in range(N+1)}
run(psin,'psi*: z=-1, y=-q')
phi={n:mul(poly({n*(n+1):1}),pochpoly(1,-1,n,step=2)) for n in range(N+1)}  # y=-q^{1/2}, q->q^2
run(phi,'phi: y=-q^1/2 (q->q^2)')
yq={n:mul(poly({n*(n+1)//2:1}),pochpoly(1,1,n)) for n in range(N+1)}
run(yq,'y=+q')
A3={n:mul(poly({3*n*(n+1)//2:(-1)**n}),inv(pochpoly(1,1,n))) for n in range(N+1)}
run(A3,'control: GSWZ A=3')
random.seed(1)
rnd={0:poly({0:1})}
for n in range(1,N+1): rnd[n]=poly({e:random.randint(-2,2) for e in range(n+2)})
run(rnd,'control: random polys')
