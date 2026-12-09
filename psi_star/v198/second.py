#!/usr/bin/env python3
"""v198: towards a proof of Observation M78 of v196 for every k.
 - Lemma P210: the lattice values of the second family are an Euler transform of those of the first;
 - Lemma P211: the folding of the cone sums of (p, P) = (2k+2, 2k+1) (exponent identity symbolically, the sums numerically);
 - Observation M79: V_{-kappa} = -(1/2) Q^{kappa/2} CT[Theta E H_kappa L~(sz)];
 - its recurrence and its two starting values (the case k = 1).
Exact arithmetic; series in s = Q^{1/2}.  Run:  python3 second.py > run_log.txt   (about 1 minute; needs sympy for check 2a)"""
import sys, time
from fractions import Fraction as Fr
t0=time.time(); ok_all=True
def report(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print("%-4s %s   %s" % ("ok" if ok else "FAIL", name, extra)); sys.stdout.flush()

# ---------------- Q-series part ----------------
L=200
one=[1]+[0]*(L-1)
def mulb(a,k,sg):
    r=a[:]
    for e in range(k,L): r[e]+=sg*a[e-k]
    return r
def divb(a,k,sg):
    r=a[:]
    for e in range(k,L): r[e]-=sg*r[e-k]
    return r
def mul(a,b):
    r=[0]*L
    for i,x in enumerate(a):
        if x:
            for j in range(L-i):
                y=b[j]
                if y: r[i+j]+=x*y
    return r
def OmegaP(K):
    r={}
    if K>=0: rng=range(1,K+1); sg=1
    else: rng=range(K+1,1); sg=-1
    for a in rng:
        e=a*(K+1-a); r[e]=r.get(e,0)+sg
    return r
NT=L+30
T1=[None]*NT; cur=one[:]
for N in range(NT-1,-1,-1):
    if N+1<L: cur=mulb(cur,N+1,-1)
    T1[N]=cur
T2=[None]*NT; cur=one[:]
for N in range(NT-1,-1,-1):
    if 2*(N+1)<L: cur=mulb(cur,2*(N+1),-1)
    T2[N]=cur
def fam(T,step,j):
    r=[0]*L
    for N in range(0,NT):
        for e,c in OmegaP(step*N+j).items():
            if e<L:
                t=T[N]
                for i in range(L-e): r[i+e]+=c*t[i]
    return r
KMAX=14
A1={j:fam(T1,1,j) for j in range(-KMAX,L+2)}        # A'_j,  u_j = Q^{-j} A'_j / 2
A2={j:fam(T2,2,j) for j in range(-KMAX,3)}          # script A_j,  V_j = Q^{-j} A_j / 2
mQ=one[:]
for k in range(1,L): mQ=mulb(mQ,k,+1)
ok=True
for j in range(-KMAX,3):
    s=[0]*L; inv=one[:]
    for i in range(0,L+KMAX+2):
        if 1<=i<L: inv=divb(inv,i,-1)
        if j+i>=L: break
        t=mul(inv,A1[j+i])
        s=[x+(-1)**i*y for x,y in zip(s,t)]
    ok&=(mul(mQ,s)==A2[j])
report("1  Lemma P210: script-A_j = (-Q)_inf sum_i (-1)^i A'_(j+i)/(Q)_i, -%d<=j<=2, below Q^%d"%(KMAX,L), ok)

# ---------------- Lemma P211: the exponent identity ----------------
try:
    import sympy as sp
    a,b,P,j,be=sp.symbols('a b P j beta')
    p=P+1; al=P-1-2*j; n=a+b+1
    ok=True
    for row,(c,X,Y) in enumerate(((j, -(2*p*b+p+2*j+2), 2*a+2*p*b+p+2*j+3), (-j-2, 2*p*b+al, 2*a+2*p*b+al+1))):
        m=n+c
        EL=a*b+b*(b+1)/2+n/sp.Integer(2)+m*(m+2)/(2*P)+((P-2)**2-be**2)/(8*P)-j/sp.Integer(2)
        ER=(p*Y**2-P*X**2+P*al**2-p*be**2)/(8*p*P)
        ok&=(sp.simplify(EL-ER)==0)
    report("2a Lemma P211: ab + b(b+1)/2 + (n-j)/2 + m(m+2)/(2P) + ((P-2)^2-beta^2)/(8P) = (pY^2 - PX^2 + P alpha^2 - p beta^2)/(8pP), both rows, symbolically", ok)
except ImportError:
    print("     (sympy not available: check 2a skipped)")

# ---------------- s-series part ----------------
LS=2*L-120
def gt(n):                       # gamma~_n = sum_{b<n} Q^{b(2n-1-b)/2}; dict s-exponent -> coefficient
    r={}
    for b_ in range(n):
        e=b_*(2*n-1-b_); r[e]=r.get(e,0)+1
    return r
def bbeta(m,P,be):               # b_beta(m) of v150: (sign, s-exponent) or None
    l=(P-be)//2; M=m+1
    for eps in (1,-1):
        if (M-eps*l)%P==0:
            t=(M-eps*l)//P
            e2=Fr(M*M-l*l,P)+(l-1)
            assert e2.denominator==1
            # sign (-1)^{floor(m/P)}
            return ((-1)**(m//P), int(e2))
    return None
def fold_lhs(k,l,j):
    P=2*k+1; be=P-2*l
    tot={}
    for n in range(1,LS):
        g=gt(n)
        for m,sg in ((n+j,1),(n-j-2,-1)):
            bb=bbeta(m,P,be)
            if bb is None: continue
            for e,c in g.items():
                ee=e+n+bb[1]
                if ee<LS: tot[ee]=tot.get(ee,0)+sg*bb[0]*c
    return {e:c for e,c in tot.items() if c}
def cone(p,pp,al,be,lim):
    r={}
    B=int((8*p*pp*lim)**0.5)//(2*min(p,pp))+12; den=8*p*pp
    for nu in range(-B,B+1):
        Y=2*pp*nu+be
        for n_ in range(-B,B+1):
            X=2*p*n_+al
            if abs(X)<=abs(Y):
                e=p*Y*Y-pp*X*X+pp*al*al-p*be*be
                assert e%den==0
                e//=den
                assert abs(X)!=abs(Y)
                if 0<=e<lim: r[e]=r.get(e,0)+(-1)**(nu+n_)
    return {e:c for e,c in r.items() if c}
ok=True; cnt=0
for k in (1,2,3,4,5):
    for l in range(1,k+1):
        for j in range(0,k+1):
            Lh=fold_lhs(k,l,j)
            C=cone(2*k+2,2*k+1,2*k-2*j,2*k+1-2*l,LS//2)
            Cs={2*e+j:c for e,c in C.items() if 2*e+j<LS}
            ok&=(Lh==Cs); cnt+=1
report("2b Lemma P211: sum_n g~_n s^n (b_beta(n+j) - b_beta(n-j-2)) = Q^(j/2) N^-_(2k-2j,beta), k<=5, all l and 0<=j<=k (%d cases), below Q^%d"%(cnt,LS//2), ok)

# ---------------- Observation M79 ----------------
def tau(N):
    if N%3==2: return None
    return ((-1)**(N//3), N*(N+2)//3)
def theta(n):
    r={}
    for N,sg in ((n,1),(n-2,-1)):
        t=tau(N)
        if t: r[t[1]]=r.get(t[1],0)+sg*t[0]
    return r
_G={}
def gauss(n,k):
    if k<0 or k>n: return {}
    if (n,k) not in _G:
        if k==0 or k==n: _G[(n,k)]={0:1}
        else:
            r=dict(gauss(n-1,k-1))
            for e,c in gauss(n-1,k).items(): r[e+2*k]=r.get(e+2*k,0)+c
            _G[(n,k)]=r
    return _G[(n,k)]
LY=150
def dmul(x,y,lim):
    r={}
    for i,c in x.items():
        for jj,d in y.items():
            if i+jj<lim: r[i+jj]=r.get(i+jj,0)+c*d
    return r
def ytilde(kap):                 # Q^{kap/2} CT[Theta E H_kap L~(sz)] as dict of s-exponents
    tot={}
    for n in range(1,LY):
        inner={}
        for m in range(0,kap+1):
            th=theta(n+kap-2*m)
            if not th: continue
            for e,c in dmul(gauss(kap,m),th,LY).items(): inner[e]=inner.get(e,0)+c
        if not inner: continue
        for e,c in dmul(gt(n),inner,LY).items():
            if e+n+kap<LY: tot[e+n+kap]=tot.get(e+n+kap,0)+c
    return {e:c for e,c in tot.items() if c}
Y={kap:ytilde(kap) for kap in range(0,KMAX+1)}
ok=True
for kap in range(0,KMAX+1):
    want={2*e+2*kap:-c for e,c in enumerate(A2[-kap]) if c and 2*e+2*kap<LY}     # -2 V_{-kap} = -Q^kap script-A_{-kap}
    ok&=(Y[kap]==want)
report("3  Observation M79: Q^(kappa/2) CT[Theta E H_kappa L~(sz)] = -2 V_(-kappa), 0<=kappa<=%d, below Q^%d"%(KMAX,LY//2), ok)
ok=True
for kap in range(0,KMAX-1):
    # y_{kap+2} = (Q^2 + Q^{kap+2}) y_kap + 2 Q^{kap+2}
    rhs={}
    for e,c in Y[kap].items():
        for sh in (4,2*kap+4):
            if e+sh<LY: rhs[e+sh]=rhs.get(e+sh,0)+c
    rhs[2*kap+4]=rhs.get(2*kap+4,0)+2
    ok&=({e:c for e,c in rhs.items() if c}=={e:c for e,c in Y[kap+2].items() if e<LY})
report("4  the recurrence y_(kappa+2) = (Q^2 + Q^(kappa+2)) y_kappa + 2 Q^(kappa+2) for the constant terms, kappa<=%d"%(KMAX-2), ok)
C2=[0]*L; pp_=one[:]
for n in range(0,L):
    if 2*(n+1)>=L: break
    for e in range(L-2*n-2):
        if pp_[e]: C2[e+2*n+2]+=pp_[e]
    pp_=mulb(pp_,4*(n+1),-1)
sig=one[:]; pp_=one[:]
for n in range(0,L):
    for e in range(L-n-1): sig[e+n+1]+=(-1)**n*pp_[e]
    if n+1<L: pp_=mulb(pp_,n+1,-1)
c21=cone(4,3,2,1,L); c01=cone(4,3,0,1,L)
report("5  the case k = 1: N^-_(2,1) = sigma*(Q^2) and N^-_(0,1) = sigma(-Q) for (p,P) = (4,3), below Q^%d"%L,
       all(c21.get(e,0)==-2*C2[e] for e in range(L)) and all(c01.get(e,0)==(-1)**e*sig[e] for e in range(L)))
print("time %.0f s"%(time.time()-t0))
print("all checks passed:", ok_all)
