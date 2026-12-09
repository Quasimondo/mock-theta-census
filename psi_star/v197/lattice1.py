#!/usr/bin/env python3
"""v197: the lattice values of k = 1 at j >= 0 as series with Rogers-Szego polynomials; P_1 and P_3.
Exact integer / rational power series in Q.  Run:  python3 lattice1.py > run_log.txt   (about 20 seconds)"""
import sys, time
from fractions import Fraction as Fr
t0=time.time(); ok_all=True
def report(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print("%-4s %s   %s" % ("ok" if ok else "FAIL", name, extra)); sys.stdout.flush()
L=160
one=[1]+[0]*(L-1)
def mul(a,b):
    r=[0]*L
    for i,x in enumerate(a):
        if x:
            for j in range(L-i):
                y=b[j]
                if y: r[i+j]+=x*y
    return r
def mulb(a,k,sg):
    r=a[:]
    for e in range(k,L): r[e]+=sg*a[e-k]
    return r
def divb(a,k,sg):
    r=a[:]
    for e in range(k,L): r[e]-=sg*r[e-k]
    return r
def add(a,b,c=1): return [x+c*y for x,y in zip(a,b)]
def shift(a,k): return [0]*min(k,L)+a[:max(0,L-k)]
def order(a):
    for e,x in enumerate(a):
        if x: return e
    return L
_g={}
def gauss(n,k):
    if (n,k) not in _g:
        r=one[:]
        for i in range(1,k+1):
            if n-k+i<L: r=mulb(r,n-k+i,-1)
        for i in range(1,k+1): r=divb(r,i,-1)
        _g[(n,k)]=r
    return _g[(n,k)]
QP=[one[:]]
for n in range(1,L+1): QP.append(mulb(QP[-1],n,-1) if n<L else QP[-1])
T=[None]*(L+30); cur=one[:]
for N in range(L+29,-1,-1):
    if N+1<L: cur=mulb(cur,N+1,-1)
    T[N]=cur
def OmegaP(K):
    r={}
    if K>=0: rng=range(1,K+1); sg=1
    else: rng=range(K+1,1); sg=-1
    for a in rng:
        e=a*(K+1-a); r[e]=r.get(e,0)+sg
    return r
def Adef(j):
    r=[0]*L
    for N in range(0,L+29):
        for e,c in OmegaP(N+j).items():
            if e<L:
                for i in range(L-e): r[i+e]+=c*T[N][i]
    return r
def h(n,j):               # h_n(Q^j) = sum_k [n;k] Q^{jk}
    r=[0]*L
    for k in range(0,n+1):
        if j*k<L: r=add(r,shift(gauss(n,k),j*k))
    return r
def series(j, off=0):     # sum_{n>=0} Q^{n+1}(Q)_n h_{n+off}(Q^j)
    r=[0]*L
    for n in range(0,L-1):
        t=mul(QP[n],h(n+off,j))
        for e in range(L-n-1): r[e+n+1]+=t[e]
    return r
ok=True
Ad={j:Adef(j) for j in range(-1,6)}
for j in range(0,6):
    rhs=shift(series(j),j)
    for i in range(1,j+1): rhs=add(rhs,shift(QP[j-i],i*(j+1-i)))
    ok&=(Ad[j]==rhs)
report("1  Theorem 207: A'_j = Q^j sum_n Q^(n+1)(Q)_n h_n(Q^j) + sum_{i=1}^j Q^(i(j+1-i))(Q)_(j-i), 0<=j<=5, below Q^%d"%L, ok)
# h_{n+1}(1) = h_n(1) + h_n(Q)
report("2  h_(n+1)(x) = h_n(xQ) + x h_n(x) at x=1, n<=40", all(h(n+1,0)==add(h(n,0),h(n,1)) for n in range(0,41)))
# A'_{-1} = A'_0 + A'_1/Q - 2   (three-term relation at j = 0:  A'_1 = Q(A'_{-1} - A'_0 + 2))
lhs=shift(Ad[-1],1); rhs=add(shift(Ad[0],1),Ad[1]); rhs[1]-=2
report("3  Q A'_(-1) = Q A'_0 + A'_1 - 2Q (Lemma P207 (ii) of v195 at j=0)", lhs==rhs)
S0=series(0); S1=series(0,off=1)
d=add(Ad[-1],S1,-1)
report("4  Corollary 58 (a): A'_(-1) = sum_n Q^(n+1)(Q)_n h_(n+1)(1) - 1", d==[-1]+[0]*(L-1))
def cone_sum(al,be):
    r=[Fr(0)]*L
    B=int((24*L)**0.5)+40
    for nu in range(-B,B):
        Yv=6*nu+be
        for n_ in range(-B,B):
            X=10*n_+al
            if abs(X)<=abs(Yv):
                e=5*Yv*Yv-3*X*X+3*al*al-5*be*be
                assert e%120==0
                e//=120
                if 0<=e<L: r[e]+=(Fr(1) if abs(X)<abs(Yv) else Fr(1,2))*(-1)**(nu+n_)
    return r
P1=cone_sum(3,1); P3=cone_sum(1,1)
report("5  (given Theorem 103) P_1 = -(1/2) sum_n Q^(n+1)(Q)_n h_n(1), against the cone sum", all(Fr(-a,2)==b for a,b in zip(S0,P1)))
p3=[Fr(-x,2) for x in S1]; p3[0]+=Fr(1,2)
report("6  (given Theorem 103) P_3 = 1/2 - (1/2) sum_n Q^(n+1)(Q)_n h_(n+1)(1), against the cone sum", all(x==y for x,y in zip(p3,P3)))
print("time %.0f s"%(time.time()-t0))
print("all checks passed:", ok_all)
