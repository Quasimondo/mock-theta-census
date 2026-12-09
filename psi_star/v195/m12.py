#!/usr/bin/env python3
"""v195: Observation M12 of v101 (the double sum for sigma*) -- checks of the lemmas and of the theorem.

All series are exact integer power series in Q, truncated at Q^L.
Run:  python3 m12.py > run_log.txt     (about 1 minute)
"""
import sys, time
t0 = time.time()
L = 400          # lemma checks
LBIG = 2000      # the theorem itself
ok_all = True
def report(name, ok, extra=""):
    global ok_all
    ok_all &= bool(ok)
    print("%-4s %s   %s" % ("ok" if ok else "FAIL", name, extra)); sys.stdout.flush()

# ---------- series arithmetic (lists of ints, length n) ----------
def zero(n=L): return [0]*n
def one(n=L):
    r=[0]*n; r[0]=1; return r
def mul(a,b):
    n=len(a); r=[0]*n
    for i,x in enumerate(a):
        if x:
            for j in range(n-i):
                y=b[j]
                if y: r[i+j]+=x*y
    return r
def mul_bin(a,k,sg):          # a*(1+sg*Q^k)
    n=len(a); r=a[:]
    for e in range(k,n): r[e]+=sg*a[e-k]
    return r
def div_bin(a,k,sg):          # a/(1+sg*Q^k)
    n=len(a); r=a[:]
    for e in range(k,n): r[e]-=sg*r[e-k]
    return r
def add(a,b,c=1): return [x+c*y for x,y in zip(a,b)]
def shift(a,k):               # Q^k * a, k>=0
    n=len(a); return [0]*min(k,n)+a[:max(0,n-k)]
def sparse_mul(sp,a):         # sp: dict exponent->coef (exponents >=0)
    n=len(a); r=[0]*n
    for e,c in sp.items():
        if e<n:
            for i in range(n-e): r[i+e]+=c*a[i]
    return r
def order(a):
    for e,x in enumerate(a):
        if x: return e
    return len(a)
def inf_prod(sg,start=1,step=1,n=L):   # prod_{i>=0} (1+sg*Q^{start+i*step})
    r=one(n); k=start
    while k<n: r=mul_bin(r,k,sg); k+=step
    return r

Qinf   = inf_prod(-1)              # (Q;Q)_inf
mQinf  = inf_prod(+1)              # (-Q;Q)_inf
Q2inf  = inf_prod(-1,2,2)          # (Q^2;Q^2)_inf
Dser=zero()
for n in range(1,L):
    for m in range(n,L,n): Dser[m]+=1          # sum Q^n/(1-Q^n)

# ---------- the window sums ----------
def Omega(M):
    """sum_{m=1}^{2M} Q^{m(2M+1-m)/2}, oriented for M<0; dict exponent->coef"""
    r={}
    if M>=0:
        rng=range(1,2*M+1); sg=1
    else:
        rng=range(2*M+1,1); sg=-1
    for m in rng:
        e=m*(2*M+1-m); assert e%2==0 and e>=0
        r[e//2]=r.get(e//2,0)+sg
    return r
def S(N):
    r={}
    for d in range(1,N+1):
        e=(N+1-d)*(2*d-1); r[e]=r.get(e,0)+1
    return r
def dadd(a,b,c=1):
    r=dict(a)
    for e,x in b.items(): r[e]=r.get(e,0)+c*x
    return {e:x for e,x in r.items() if x}

# check 1: Lemma P202
ok=True
for M in range(-9,10):
    lhs=Omega(M+1)
    rhs={e+M+1:c for e,c in dadd(Omega(M),{0:2}).items()} if M+1>=0 else None
    if rhs is None:        # multiply the other side by Q^{-(M+1)}
        ok&=({e-(M+1):c for e,c in lhs.items()}==dadd(Omega(M),{0:2}))
    else: ok&=(lhs==rhs)
    if M>=1: ok&=(Omega(M)=={e:2*c for e,c in S(M).items()})
    if M>=1: ok&=(Omega(-M)==dadd({0:-2},Omega(M-1),-1))
report("1  Lemma P202: Omega(M+1)=Q^(M+1)(Omega(M)+2), Omega(M)=2S_M, Omega(-r)=-2-Omega(r-1); -9<=M<=9", ok)

# ---------- A_j ----------
def tails(n=L, top=None):
    """list T with T[N] = (Q^{N+1};Q)_inf for 0<=N<=top"""
    top = top or n+12
    T=[None]*(top+1); cur=one(n)
    for N in range(top,-1,-1):
        if N+1<n: cur=mul_bin(cur,N+1,-1)
        T[N]=cur
    return T
T=tails()
def A(j):
    r=zero()
    for N in range(0,len(T)):
        om=Omega(N+j)
        if om: r=add(r,sparse_mul(om,T[N]))
    return r
Aj={j:A(j) for j in range(-12,6)}
# check 2: Lemma P203, in the form  Q^(kappa-1) A_{1-kappa} = A_{-kappa} - A_{1-kappa} + 2  (j=-kappa<=-1)
#          and A_{j+1} = Q^(j+1)(A_j - A_{j+1} + 2) (j>=-1)
ok=True; worst=L
for j in range(-12,5):
    two=zero(); two[0]=2
    if j>=-1:
        res=add(Aj[j+1], shift(add(add(Aj[j],Aj[j+1],-1),two),j+1), -1)
    else:
        res=add(shift(Aj[j+1],-j-1), add(add(Aj[j],Aj[j+1],-1),two), -1)
    o=order(res); worst=min(worst,o); ok&=(o>=L-20)
report("2  Lemma P203: A_j=(1+Q^(-j-1))A_(j+1)-2 for -12<=j<=4", ok, "residual below Q^%d: none"%worst)

# check 3: Lemma P204
ok=True; ords=[]
for k in range(1,13):
    r=add(Aj[-k],Dser,-2); r[0]+=2*k
    o=order(r); ords.append(o); ok&=(o>=k)
report("3  Lemma P204: A_(-kappa)+2kappa-2D = O(Q^kappa), kappa=1..12", ok, "orders "+str(ords))

# check 4: Theorem 205 (a):  (-Q)_inf A_0 = sum_{i>=1} [(-Q^i)_inf-(Q^i)_inf]
def sum_tails():
    r=zero(); p=mQinf[:]; m=Qinf[:]
    for i in range(1,L+2):
        r=add(r,add(p,m,-1))
        if i<L:
            p=div_bin(p,i,+1); m=div_bin(m,i,-1)
    return r
ST=sum_tails()
report("4  Theorem 205 (a): (-Q)_inf*A_0 = sum_i[(-Q^i)_inf-(Q^i)_inf]", mul(mQinf,Aj[0])==ST)

# check 5: Lemma P205:  2Y = the same sum,  Y = sum_{n>=1} (-Q)_{n-1} Q^n/(1-Q^n)
Y=zero(); p=one()
for n in range(1,L):
    Y=add(Y,shift(div_bin(p,n,-1),n))
    p=mul_bin(p,n,+1)
report("5  Lemma P205: 2Y = sum_i[(-Q^i)_inf-(Q^i)_inf]", [2*x for x in Y]==ST)

# check 6: Lemma P206
def C(j, n=L):               # C(Q^j) = sum_{n>=1} (Q^2;Q^2)_{n-1} Q^{jn}
    r=[0]*n; p=one(n); k=1
    while j*k<n:
        r=add(r,shift(p,j*k)); p=mul_bin(p,2*k,-1); k+=1
    return r
CQ=C(1)
u=[None]; w=[]
p=one()
for l in range(0,25):
    if l>=1:
        p=div_bin(p,2*l-1,-1)                      # 1/(Q;Q^2)_l
        u.append([(-1)**l*x for x in shift(p,l*l)])
p=one()
for j in range(0,25):
    if j>=1: p=div_bin(p,2*j,-1)
    w.append([(-1)**j*x for x in shift(p,j*(j+1))])
def tail(seq,i):
    r=zero()
    for x in seq[i+1:]: r=add(r,x)
    return r
ok=True
for i in range(0,7):
    # Q^{i^2} C(Q^{2i+1}) = (-1)^{i+1} (Q;Q^2)_i sum_{l>i} u_l
    f=one()
    for l in range(1,i+1): f=mul_bin(f,2*l-1,-1)
    ok&=(shift(C(2*i+1),i*i)[:L-60]==[(-1)**(i+1)*x for x in mul(f,tail(u,i))][:L-60])
    f=one()
    for l in range(1,i+1): f=mul_bin(f,2*l,-1)
    ok&=(shift(C(2*i+2),i*(i+1))[:L-60]==[(-1)**(i+1)*x for x in mul(f,tail(w,i))][:L-60])
report("6a Lemma P206 (i),(ii): C(Q^(2i+1)), C(Q^(2i+2)) through the tails, i<=6", ok)
wsum=zero()
for x in w: wsum=add(wsum,x)
report("6b sum_j w_j = (Q^2;Q^2)_inf and C(Q) = -sum_{l>=1} u_l", wsum==Q2inf and CQ==[-x for x in tail(u,0)])
report("6c Lemma P206: Y = (-Q)_inf * C(Q)", Y==mul(mQinf,CQ))

# check 7: Theorem 205 (b) = Observation M12, to Q^LBIG
def m12(n):
    lhs=[0]*n; p=one(n)
    for k in range(0,n-1):
        for e in range(n-k-1):
            if p[e]: lhs[e+k+1]+=p[e]
        if 2*(k+1)<n: p=mul_bin(p,2*(k+1),-1)
        else:
            # (Q^2;Q^2)_k is constant below Q^n from here on
            for kk in range(k+1,n-1):
                for e in range(n-kk-1):
                    if p[e]: lhs[e+kk+1]+=p[e]
            break
    rhs=[0]*n; cur=one(n)
    for N in range(n,0,-1):
        if N+1<n: cur=mul_bin(cur,N+1,-1)
        for d in range(1,N+1):
            e=(N+1-d)*(2*d-1)
            if e<n:
                for i in range(n-e):
                    if cur[i]: rhs[i+e]+=cur[i]
    return lhs,rhs
lhs,rhs=m12(LBIG)
nz=sum(1 for x in lhs if x)
report("7  Theorem 205 (b) (Observation M12): sum_{c,d}Q^(c(2d-1))(Q^(c+d))_inf = sum_n Q^(n+1)(Q^2;Q^2)_n below Q^%d"%LBIG,
       lhs==rhs, "%d nonzero coefficients, max |coef| %d"%(nz,max(abs(x) for x in lhs)))
report("7b the same from A_0: A_0 = 2 C(Q) below Q^%d"%L, Aj[0]==[2*x for x in CQ])

# check 8: Corollary 55
# (a) sum_{n>=0}[1/(-Q)_n - 1/(-Q)_inf] = 2C(Q) - D/(-Q)_inf
inv=one()
for i in range(1,L): inv=div_bin(inv,i,+1)        # 1/(-Q)_inf
s=zero(); p=one()
for n in range(0,L+1):
    s=add(s,add(p,inv,-1))
    if n+1<L: p=div_bin(p,n+1,+1)
report("8a Corollary 55 (a): sum_n[1/(-Q)_n-1/(-Q)_inf] = -sigma* - D/(-Q)_inf", s==add([2*x for x in CQ],mul(Dser,inv),-1))
# (b) C(Q) = (Q;Q^2)_inf D(Q^2) + sum_i[(Q;Q^2)_i-(Q;Q^2)_inf]
D2=zero()
for e in range(0,(L+1)//2):
    if 2*e<L: D2[2*e]=Dser[e]
s=zero(); p=one()
for i in range(0,L):
    s=add(s,add(p,inv,-1)); 
    if 2*i+1<L: p=mul_bin(p,2*i+1,-1)
report("8b Corollary 55 (b): -sigma*/2 = (Q;Q^2)_inf D(Q^2) + sum_i[(Q;Q^2)_i-(Q;Q^2)_inf]", CQ==add(mul(inv,D2),s))
# (b') the limit in the proof of (b): c^_mu = -mu + D(Q^2) + O(Q^(2mu+1)), c^_mu from c^_(mu-1) = 1+(1-Q^(2mu-1)) c^_mu
ok=True; cur=CQ[:]; ords=[]
for mu in range(1,13):
    cur[0]-=1
    cur=div_bin(cur,2*mu-1,-1)
    r=add(cur,D2,-1); r[0]+=mu
    ords.append(order(r)); ok&=(order(r)>=2*mu+1)
report("8b' proof of (b): c^_mu + mu - D(Q^2) = O(Q^(2mu+1)), mu=1..12", ok, "orders "+str(ords))
# (c) Cohen's cone form (classical, quoted from memory): -sigma*/2 = sum_{eta>=1}(-1)^(eta+1) Q^(eta^2) sum_{0<x<4eta, x=6k+-1} (-1)^k Q^(-(x^2-1)/24)
cone=zero()
eta=1
while True:
    lo=None
    for x in range(1,4*eta):
        if x%6 in (1,5):
            k=(x+1)//6
            e=eta*eta-(x*x-1)//24
            if e<L: cone[e]+=(-1)**(eta+1+k)
            lo=e if lo is None else min(lo,e)
    if lo is not None and lo>=L: break
    eta+=1
report("8c Cohen's cone sum (classical, quoted from memory) = C(Q) below Q^%d"%L, cone==CQ)

# check 9: the family of Theorem 103 (k = 1 of v92): Lemma P207
def OmegaP(M):
    r={}
    if M>=0: rng=range(1,M+1); sg=1
    else: rng=range(M+1,1); sg=-1
    for a in rng:
        e=a*(M+1-a); assert e>=0
        r[e]=r.get(e,0)+sg
    return r
def AP(j):
    r=zero()
    for N in range(0,len(T)):
        om=OmegaP(N+j)
        if om: r=add(r,sparse_mul(om,T[N]))
    return r
APj={j:AP(j) for j in range(-12,6)}
ok=True
two=zero(); two[0]=2
for j in range(-11,5):
    inner=add(add(APj[j-1],APj[j],-1),two)
    if j+1>=0: res=add(APj[j+1],shift(inner,j+1),-1)
    else: res=add(shift(APj[j+1],-j-1),inner,-1)
    ok&=(order(res)>=L-20)
report("9a Lemma P207: A'_(j+1) = Q^(j+1)(A'_(j-1)-A'_j+2), -11<=j<=4", ok)
ok=True; ords=[]
for k in range(1,13):
    r=add(APj[-k],Dser,-2); r[0]+=2*k-1
    o=order(r); ords.append(o); ok&=(o>=k-1)
report("9b Lemma P207: A'_(-kappa)+2kappa-1-2D = O(Q^(kappa-1))", ok, "orders "+str(ords))
# against the cone sums of v85/v93 (Theorem 103 of v96): u_0 = -P_1 = A'_0/2, u_{-1} = -Q P_3 = Q A'_{-1}/2
from fractions import Fraction as Fr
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
                if 0<=e<L: r[e]+=Fr(1 if abs(X)<abs(Yv) else Fr(1,2))*(-1)**(nu+n_)
    return r
P1=cone_sum(3,1); P3=cone_sum(1,1)
ok1=all(Fr(APj[0][e],2)==-P1[e] for e in range(L-5))
ok3=all(Fr(APj[-1][e],2)==-P3[e] for e in range(L-5))
report("9c (verification, not used) A'_0/2 = -P_1 and A'_(-1)/2 = -P_3 against the cone sums below Q^%d"%(L-5), ok1 and ok3)

# check 9e: the sums of Theorem 94 (b) of v92 are Q^(-k) A'_k / 2
def invq(N):                      # 1/(Q;Q)_N
    r=one()
    for i in range(1,N+1): r=div_bin(r,i,-1)
    return r
INV=[invq(N) for N in range(0,L+16)]
def G94(k):
    """2 Q^k Ghat(-Q^k) by the formula of Theorem 94 (b) of v92; single terms may have negative exponents (k<0)"""
    OFF=12
    r=[0]*(L+OFF)
    def put(a,b,c):
        N=a+b-1
        if N<0 or N>=len(INV): return
        e=k*(a-1)+a*b+k+OFF
        assert e>=0
        if e<L+OFF:
            for i in range(min(L,L+OFF-e)): r[i+e]+=c*INV[N][i]
    B=L+14
    if k>=0:
        for a in range(1,B):
            for b in range(a,B):
                if a*(b+k)>=L: break
                put(a,b,1)
            for b in range(a+1-2*k,B):
                if a*(b+k)>=L: break
                put(a,b,1)
    else:
        for a in range(1,B):
            for b in range(a,B):
                if a*(b+k)>=L: break
                put(a,b,2)
        for a in range(-B,B):
            for b in range(a,a-2*k+1):
                if a+b-1>=0 and a*(b+k)<L: put(a,b,-1)
    assert not any(r[:OFF])
    return mul(Qinf,r[OFF:])
ok=True
for k in range(-4,5):
    ok&=(G94(k)[:L-10]==APj[k][:L-10])
report("9e the sums of Theorem 94 (b) of v92: 2 Q^k Ghat(-Q^k) = A'_k for -4<=k<=4", ok)

# check 9d: Corollary 56: H*A'_0 + G*A'_(-1) = 2D + 2p - 1
g0,g1=zero(),one(); h0,h1=one(),zero(); p0,p1=zero(),zero()
pfr=zero()                       # sum_{kappa>=0} Q^kappa p_kappa
for k in range(0,L+5):
    pfr=add(pfr,shift(p0,k))
    g0,g1=g1,add(g1,shift(g0,k))
    h0,h1=h1,add(h1,shift(h0,k))
    pn=add(p1,shift(p0,k)); pn[0]+=1
    p0,p1=p1,pn
G=zero(); H=zero(); q=one()
n=0
while n*n<L:
    if n>=1: q=div_bin(q,n,-1)
    G=add(G,shift(q,n*n))
    if n*n+n<L: H=add(H,shift(q,n*n+n))
    n+=1
okGH=(g0==G and h0==H)
lhs=add(mul(H,APj[0]),mul(G,APj[-1]))
rhs=add([2*x for x in Dser],[2*x for x in pfr]); rhs[0]-=1
report("9d Corollary 56: limits of the continuants are G, H (Rogers-Ramanujan); H*A'_0+G*A'_(-1) = 2D+2p-1", okGH and lhs==rhs,
       "p = "+" ".join("%+dQ^%d"%(pfr[e],e) for e in range(2,9)))

print("time %.0f s"%(time.time()-t0))
print("all checks passed:", ok_all)
