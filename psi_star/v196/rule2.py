#!/usr/bin/env python3
"""v196: Lemma P208 and Theorem 206 (the window sums as q-hypergeometric series, with a variable x), the
lattice values of the sigma family at all integers j, and the rule of v101 for the second family
F_2(k,l), F_4(k,l) of Bringmann, Lovejoy and Rolen against cone sums.

Exact integer / rational power series in Q.  Run:  python3 rule2.py > run_log.txt   (about 1.5 minutes)
"""
import sys, time, itertools
from fractions import Fraction as Fr
t0=time.time()
ok_all=True
def report(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print("%-4s %s   %s" % ("ok" if ok else "FAIL", name, extra)); sys.stdout.flush()

class S:
    """truncated power series arithmetic at a fixed length"""
    def __init__(self,L): self.L=L; self.one=[1]+[0]*(L-1); self._g={}
    def mul(self,a,b):
        L=self.L; r=[0]*L
        for i,x in enumerate(a):
            if x:
                for j in range(L-i):
                    y=b[j]
                    if y: r[i+j]+=x*y
        return r
    def mulb(self,a,k,sg):
        r=a[:]
        for e in range(k,self.L): r[e]+=sg*a[e-k]
        return r
    def divb(self,a,k,sg):
        r=a[:]
        for e in range(k,self.L): r[e]-=sg*r[e-k]
        return r
    def shift(self,a,k): return [0]*min(k,self.L)+a[:max(0,self.L-k)]
    def add(self,a,b,c=1): return [x+c*y for x,y in zip(a,b)]
    def gauss(self,n,k):
        if k<0 or k>n: return None
        if (n,k) not in self._g:
            r=self.one[:]
            for i in range(1,k+1):
                if n-k+i<self.L: r=self.mulb(r,n-k+i,-1)
            for i in range(1,k+1): r=self.divb(r,i,-1)
            self._g[(n,k)]=r
        return self._g[(n,k)]
    def order(self,a):
        for e,x in enumerate(a):
            if x: return e
        return self.L

def OmegaP(K):
    """Omega'(K) = sum_{a=1}^{K} Q^{a(K+1-a)}, oriented for K<0 (v195 section 5); dict exponent -> coefficient"""
    r={}
    if K>=0: rng=range(1,K+1); sg=1
    else: rng=range(K+1,1); sg=-1
    for a in rng:
        e=a*(K+1-a); assert e>=0
        r[e]=r.get(e,0)+sg
    return r

def base_series(P):
    L=P.L
    C=[0]*L; p=P.one[:]                 # C(Q) = sum_{n>=0} Q^{n+1}(Q^2;Q^2)_n = -sigma*(Q)/2
    for n in range(0,L):
        for e in range(L-n-1): C[e+n+1]+=p[e]
        if 2*(n+1)<L: p=P.mulb(p,2*(n+1),-1)
    sig=P.one[:]; p=P.one[:]            # sigma(Q) = 1 + sum (-1)^n Q^{n+1}(Q)_n
    for n in range(0,L):
        for e in range(L-n-1): sig[e+n+1]+=(-1)**n*p[e]
        if n+1<L: p=P.mulb(p,n+1,-1)
    C2=[0]*L
    for e in range(0,L):
        if 2*e<L: C2[2*e]=C[e]
    sigm=[(-1)**e*x for e,x in enumerate(sig)]
    return C,sig,C2,sigm

# ============ part 0: Lemma P208 and Theorem 206 ============
L=300
P=S(L)
C,sig,C2,sigm=base_series(P)
T1=[None]*(L+2); cur=P.one[:]
for N in range(L+1,-1,-1):
    if N+1<L: cur=P.mulb(cur,N+1,-1)
    T1[N]=cur                                   # (Q^{N+1};Q)_inf
QP=[P.one[:]]
for n in range(1,L): QP.append(P.mulb(QP[-1],n,-1))   # (Q;Q)_n
ok=True
for k in range(0,9):
    lhs=[0]*L
    for N in range(k+1,L):
        e=(k+1)*N
        if e>=L: break
        for i in range(L-e): lhs[i+e]+=T1[N][i]
    rhs=[0]*L
    for n in range(k,L-1):
        t=P.mul(QP[n],P.gauss(n,k)); e=n+1+k*(k+1)
        if e>=L: break
        for i in range(L-e): rhs[i+e]+=t[i]
    ok&=(lhs==rhs)
report("0a Lemma P208: sum_{N>k} Q^((k+1)N)(Q^(N+1))_inf = Q^(k(k+1)) sum_{n>=k} Q^(n+1)(Q)_n[n;k], k<=8", ok)
def lhs_x(x, expo):
    r=[0]*L
    for N in range(1,L):
        for m in range(1,N+1):
            e=expo(m,N)
            if e<L:
                c=x**(m-1)
                for i in range(L-e): r[i+e]+=c*T1[N][i]
    return r
ok=True
for x in (1,-1,2,-3):
    rhs=[0]*L; p=P.one[:]
    for n in range(0,L-1):
        for e in range(L-n-1): rhs[e+n+1]+=p[e]
        p=P.mulb(P.mulb(p,n+1,-1),n+1,x)
    ok&=(lhs_x(x,lambda m,N: m*(2*N+1-m)//2)==rhs)
report("0b Theorem 206 (a): sum_N (Q^(N+1))_inf sum_{m<=N} x^(m-1) Q^(m(2N+1-m)/2) = sum_n Q^(n+1)(Q)_n(-xQ)_n at x=1,-1,2,-3", ok)
ok=True
LC=120
for x in (1,-1,2):
    rhs=[0]*L
    for n in range(0,LC-1):
        h=[0]*L
        for k in range(0,n+1):
            g=P.gauss(n,k)
            c=x**k
            h=[a+c*b for a,b in zip(h,g)]
        t=P.mul(QP[n],h)
        for e in range(L-n-1): rhs[e+n+1]+=t[e]
    l=lhs_x(x,lambda m,N: m*(N+1-m))
    ok&=(l[:LC]==rhs[:LC])
    if x==1: M_series=l
report("0c Theorem 206 (b): sum_N (Q^(N+1))_inf sum_{a<=N} x^(a-1) Q^(a(N+1-a)) = sum_n Q^(n+1)(Q)_n H_n(x) at x=1,-1,2, below Q^120", ok)
def cone_sum(Lc,p,pp,al,be):
    r=[Fr(0)]*Lc
    Bd=int((8*p*pp*Lc)**0.5)//(2*min(p,pp))+12; den=8*p*pp
    for nu in range(-Bd,Bd+1):
        Y=2*pp*nu+be
        for n_ in range(-Bd,Bd+1):
            X=2*p*n_+al
            if abs(X)<=abs(Y):
                e=p*Y*Y-pp*X*X+pp*al*al-p*be*be
                assert e%den==0
                e//=den
                if 0<=e<Lc: r[e]+=(Fr(1) if abs(X)<abs(Y) else Fr(1,2))*(-1)**(nu+n_)
    return r
P1=cone_sum(L,5,3,3,1)
report("0d (given Theorem 103 of v96) P_1 = -(1/2) sum_n Q^(n+1)(Q)_n sum_k [n;k]: against the cone sum below Q^%d"%L, all(Fr(a)==-2*b for a,b in zip(M_series,P1)))
sigalt=QP[-1][:]   # (Q)_inf up to truncation
n=0
while 2*n+1<L:
    for e in range(L-2*n-1): sigalt[e+2*n+1]+=2*QP[2*n][e]
    n+=1
report("0e sigma(Q) = (Q)_inf + 2 sum_n Q^(2n+1)(Q)_(2n)", sigalt==sig)

# ============ part 1: the family script-A_j = sum_N (Q^{2N+2};Q^2)_inf Omega'(2N+j) ============
NT=L//2+40
T=[None]*NT; cur=P.one[:]
for N in range(NT-1,-1,-1):
    if 2*(N+1)<L: cur=P.mulb(cur,2*(N+1),-1)
    T[N]=cur
def Adef(j):
    r=[0]*L
    for N in range(0,NT):
        for e,c in OmegaP(2*N+j).items():
            if e<L:
                t=T[N]
                for i in range(L-e): r[i+e]+=c*t[i]
    return r
Ad={j:Adef(j) for j in range(-13,7)}
two=[2]+[0]*(L-1)
ok=True
for j in range(-13,5):
    # A_j = (1+Q^{-j-2}) A_{j+2} - 2
    a,b=Ad[j],Ad[j+2]
    if j+2<=0: res=P.add(P.add(P.add(a,b,-1),P.shift(b,-j-2),-1),two)
    else: res=P.add(P.add(P.shift(P.add(a,b,-1),j+2),b,-1),P.shift(two,j+2))
    ok&=(P.order(res)>=L-30)
report("1  Lemma P209 (i): A_j = (1+Q^(-j-2)) A_(j+2) - 2 for -13<=j<=4 (script A, from the definition), below Q^%d"%(L-30), ok)
report("2  A_0 = 2C(Q^2) = -sigma*(Q^2) (Theorem 205 of v195 in base Q^2)", Ad[0]==[2*x for x in C2])
report("3  Theorem 206 (c): A_(-1) = -sigma(-Q)", Ad[-1]==[-x for x in sigm])
# the form of sigma itself
B=[0]*L
for N in range(0,NT):
    if N==0: terms={0:1}
    else:
        terms={}
        for jj in range(-N+1,N):
            e=N*N-jj*jj; terms[e]=terms.get(e,0)+(-1)**(N-1-jj)
    for e,c in terms.items():
        if e<L:
            for i in range(L-e): B[i+e]+=c*T[N][i]
report("3' sigma(Q) = sum_N (Q^(2N+2);Q^2)_inf (-1)^(N-1) Q^(N^2) sum_{|j|<N} (-1)^j Q^(-j^2)  (N=0: 1)", B==sig)
# the limit of the odd chain
D2=[0]*L
for n in range(1,L):
    for m in range(n,L,n):
        if 2*m<L: D2[2*m]+=1
ok=True; ords=[]
for kap in range(1,7):
    r=P.add(Ad[-2*kap-1],D2,-2); r[0]+=2*kap+1
    ords.append(P.order(r)); ok&=(P.order(r)>=2*kap)
report("4  Lemma P209 (ii): A_(-2kappa-1) + 2kappa + 1 - 2D(Q^2) = O(Q^(2kappa)), kappa=1..6", ok, "orders "+str(ords))
# tails form of A_{-1} and the identity of Ramanujan (Andrews 1986), quoted from memory
mQ=P.one[:]
k=1
while k<L: mQ=P.mulb(mQ,k,+1); k+=2            # (-Q;Q^2)_inf
tails=[0]*L; cur=mQ[:]
i=1
while True:
    if 2*i-1<L: cur=P.divb(cur,2*i-1,+1)        # (-Q^{2i+1};Q^2)_inf
    else: break
    t=cur[:]; t[0]-=1
    tails=P.add(tails,t); i+=1
rhs=[2*x for x in D2]; rhs[0]-=1
rhs=P.add(rhs,[2*x for x in tails])
report("5  Corollary 57 (b), tails form: (-Q;Q^2)_inf A_(-1) = 2D(Q^2) - 1 + 2 sum_i[(-Q^(2i+1);Q^2)_inf - 1]", P.mul(mQ,Ad[-1])==rhs)
mQQ=P.one[:]
for k in range(1,L): mQQ=P.mulb(mQQ,k,+1)        # (-Q;Q)_inf
s=[0]*L; cur=P.one[:]
for n in range(0,L):
    if 2*n+1<L: cur=P.divb(cur,2*n+1,-1)         # 1/(Q;Q^2)_{n+1}
    else: break
    s=P.add(s,P.add(mQQ,cur,-1))
hm=[Fr(-1,2)]+[Fr(0)]*(L-1)
hm=[x+y for x,y in zip(hm,D2)]
rr=[x+Fr(y,2) for x,y in zip(P.mul(mQQ,hm),sig)]
report("6  Corollary 57 (b): Ramanujan's identity (its form in Andrews 1986 quoted from memory): sum_n[(-Q)_inf - 1/(Q;Q^2)_(n+1)] = (-Q)_inf(-1/2+D(Q^2)) + sigma/2", all(Fr(a)==b for a,b in zip(s,rr)))

# aside: the chain z = -Q^(2i).  First half of the window with the sign (-1)^n, against U(-1;Q^2), U(-1;q) = sum (q;q)_n^2 q^(n+1)
def half_minus(j):
    r=[Fr(0)]*L
    for N in range(0,NT):
        K=2*N+j-1
        terms=[]
        if K>=0:
            for n in range(0,K+1):
                if 2*n<K: terms.append((n,2))
                elif 2*n==K: terms.append((n,1))
                else: break
        else:
            for n in range(K+1,0):
                if 2*n>K: terms.append((n,-2))
                elif 2*n==K: terms.append((n,-1))
        for n,w in terms:
            e=(n+1)*(K+1-n)
            if 0<=e<L:
                c=w*(-1)**(n%2)
                for i in range(L-e): r[i+e]+=c*T[N][i]
    return r
U=[0]*L; p=P.one[:]
n=0
while 2*(n+1)<L:
    pp2=P.mul(p,p)
    for e in range(L-2*(n+1)): U[e+2*(n+1)]+=pp2[e]
    n+=1
    p=P.mulb(p,2*n,-1)
hm0=half_minus(0); hm2=half_minus(-2); hm1=half_minus(-1)
report("6' the chain z = -Q^j, first half of the window: at z=-1: 2U(-1;Q^2) (Theorem 206 (a), x=-1, base Q^2); at z=-Q^(-2): 2; at z=-Q^(-1): sigma(Q)",
       all(a==2*b for a,b in zip(hm0,U)) and hm2==[2]+[0]*(L-1) and all(a==b for a,b in zip(hm1,sig)))

# ============ part 2: the rule for F_2(k,l), F_4(k,l) ============
def lattice(P,C2,sigm,jmin):
    """A_j for jmin<=j<=0 from A_0 = 2C(Q^2), A_{-1} = -sigma(-Q) and A_j = (1+Q^{-j-2})A_{j+2} - 2"""
    A={0:[2*x for x in C2], -1:[-x for x in sigm]}
    for j in range(-2,jmin-1,-1):
        b=A[j+2]
        r=P.add(b,P.shift(b,-j-2)); r[0]-=2
        A[j]=r
    return A
def cone(L,p,pp,al,be):
    r=[Fr(0)]*L
    Bd=int((8*p*pp*L)**0.5)//(2*min(p,pp))+12; den=8*p*pp
    for nu in range(-Bd,Bd+1):
        Y=2*pp*nu+be
        for n_ in range(-Bd,Bd+1):
            X=2*p*n_+al
            if abs(X)<=abs(Y):
                e=p*Y*Y-pp*X*X+pp*al*al-p*be*be
                assert e%den==0
                e//=den
                if 0<=e<L: r[e]+=(Fr(1) if abs(X)<abs(Y) else Fr(1,2))*(-1)**(nu+n_)
    return r
def rule(P,A,k,l,fam,MMAX):
    """fam=2: sum over tuples of Q^{e0} prod [..] (1/(Q)_c) sum_j (-1)^j [c;j] Q^{j(j-1)/2+(1-m)j} V_{j-c},   V_i = Q^{-i} A_i/2
       fam=4: -2 * the same with b=1 and Q^{j-c-1} V_{j-c-1} = A_{j-c-1}/2 in place of V_{j-c}"""
    L=P.L; b=0 if fam==2 else 1
    chi=[1 if l>r else 0 for r in range(1,k)]
    acc={}; edge_ok=True
    for ns in itertools.combinations_with_replacement(range(0,MMAX+1),k-1):
        cs=[]; s=0
        for i in range(1,k):
            s+=2*ns[i-1]+chi[i-1]; cs.append(s-b*i)
        if any(c<0 for c in cs): continue
        m,c=(ns[-1],cs[-1]) if k>1 else (0,0)
        e0=-sum(n*n+(1-b)*n for n in ns)-sum((ns[i+1]-ns[i])*cs[i] for i in range(k-2))+m*c
        sh=(lambda j: c-j) if fam==2 else (lambda j: 0)
        lo=min(e0+j*(j-1)//2+(1-m)*j+sh(j) for j in range(0,c+1))
        if lo>=L: continue
        if k>1 and m==MMAX: edge_ok=False
        pref=P.one[:]
        for i in range(k-2): pref=P.mul(pref,P.gauss(ns[i+1]-ns[i]+cs[i],cs[i]))
        for i in range(1,c+1): pref=P.divb(pref,i,-1)
        for j in range(0,c+1):
            base=e0+j*(j-1)//2+(1-m)*j+sh(j)
            if base>=L: continue
            val=A[j-c] if fam==2 else A[j-c-1]
            g=P.mul(P.mul(pref,P.gauss(c,j)),val)
            sgn=(-1)**j
            for e,x in enumerate(g):
                if x and e+base<L: acc[e+base]=acc.get(e+base,0)+sgn*x
    neg=[e for e,x in acc.items() if e<0 and x]
    fac=Fr(1,2) if fam==2 else Fr(-1)
    return [fac*acc.get(e,0) for e in range(L)], neg, edge_ok
for k,Lk,MM in ((1,300,0),(2,200,26),(3,90,20),(4,60,14)):
    P=S(Lk)
    C,sig,C2,sigm=base_series(P)
    A=lattice(P,C2,sigm,-(4*MM*(k-1)+8))
    if k==2:
        okd=all(A[j][:Lk]==Ad[j][:Lk] for j in range(-13,1))
        report("7  Corollary 57 (a): the lattice values from the recurrence agree with the double sums, -13<=j<=0, below Q^%d"%Lk, okd)
    for l in range(1,k+1):
        be=2*k+1-2*l
        for fam in (2,4):
            R,neg,edge=rule(P,A,k,l,fam,MM)
            c=cone(Lk,2*k+2,2*k+1,2*k if fam==2 else 0,be)
            want=[(Fr(-1,2) if fam==2 else Fr(1))*x for x in c]
            nz=sum(1 for x in R if x)
            report("8  Observation M78, k=%d l=%d: rule(F_%d) = %s N^-_(%d,%d) for (p,p')=(%d,%d), below Q^%d"%(k,l,fam,"-1/2" if fam==2 else "+",2*k if fam==2 else 0,be,2*k+2,2*k+1,Lk),
                   R==want and not neg and edge, "%d nonzero coefficients; truncation of the tuples safe: %s"%(nz,edge))
print("time %.0f s"%(time.time()-t0))
print("all checks passed:", ok_all)
