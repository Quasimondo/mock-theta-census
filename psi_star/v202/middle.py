#!/usr/bin/env python3
"""addendum v202: the middle rows of the second family.

The weights psi2_r (r >= 1) of the tilted series B2[psi] = sum_n (-1)^n (q^2;q^2)_n psi(q^n) H_n(k,l;0;q), defined by the
formal Bailey transform T2' (ADDENDUM section 1), and the rule of v101 for them with the lattice values V_j of the sigma family:

    rule(B2[psi2_r]) = -1/2 N^-_(2k+2-2r, beta) + 1/2 [alpha < beta] sum_{i=0}^{beta-alpha} Q^(i(beta-alpha-i)/2).

Exact rational power series in Q.  The classes and the functions base_series, lattice, cone are those of psi_star/v196/rule2.py.
usage: python3 middle.py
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
def lattice_all(P,C2,sigm,jmin,jmax):
    """A_j for jmin<=j<=jmax; forwards A_(j+2) = Q^(j+2)(A_j + 2)/(1 + Q^(j+2))"""
    A=lattice(P,C2,sigm,jmin)
    for j in range(-1,jmax-1):
        b=A[j][:]; b[0]+=2
        b=P.shift(b,j+2)
        A[j+2]=P.divb(b,j+2,+1) if j+2<P.L else b      # divide by 1 + Q^(j+2)
    return A
def rule_shift(P,A,k,l,dj,MMAX):
    """the rule of v196 for F_2(k,l) with V_(j-c+dj) in place of V_(j-c);  returns dict exponent -> coefficient (exponents may be negative)"""
    L=P.L; b=0
    chi=[1 if l>r else 0 for r in range(1,k)]
    acc={}; edge_ok=True
    for ns in itertools.combinations_with_replacement(range(0,MMAX+1),k-1):
        cs=[]; s=0
        for i in range(1,k):
            s+=2*ns[i-1]+chi[i-1]; cs.append(s-b*i)
        if any(c<0 for c in cs): continue
        m,c=(ns[-1],cs[-1]) if k>1 else (0,0)
        e0=-sum(n*n+(1-b)*n for n in ns)-sum((ns[i+1]-ns[i])*cs[i] for i in range(k-2))+m*c
        sh=lambda j: c-j-dj
        lo=min(e0+j*(j-1)//2+(1-m)*j+sh(j) for j in range(0,c+1))
        if lo>=L: continue
        if k>1 and m==MMAX: edge_ok=False
        pref=P.one[:]
        for i in range(k-2): pref=P.mul(pref,P.gauss(ns[i+1]-ns[i]+cs[i],cs[i]))
        for i in range(1,c+1): pref=P.divb(pref,i,-1)
        for j in range(0,c+1):
            base=e0+j*(j-1)//2+(1-m)*j+sh(j)
            if base>=L: continue
            g=P.mul(P.mul(pref,P.gauss(c,j)),A[j-c+dj])
            sgn=(-1)**j
            for e,x in enumerate(g):
                if x and e+base<L: acc[e+base]=acc.get(e+base,0)+sgn*x
    return {e:x for e,x in acc.items() if x}, edge_ok          # twice the rule
# ---------------- the weights psi2_r: T[x^-J (xq)_j (-xq)_j'] = (q^(J(J+1)/2)/(-q;q)_J) x^-J (x q^(1-j))_(2j) (-x q^(1-j'))_(2j'),  T psi2_r = x^(1-r)(1 - q^r x^(2r))/(1 - q x^2)
import sympy as sp
q,x=sp.symbols('q x')
def qp(a,n):
    r=sp.Integer(1)
    for i in range(n): r*=(1-a*q**i)
    return r
def psi2(r):
    target=sp.expand(sum(x**(1-r)*(q*x**2)**t for t in range(r)))
    basis=[]; images=[]
    for J in range(0,r):
        j=(J+1)//2; jp=J//2
        basis.append(sp.expand(x**(-J)*qp(x*q,j)*qp(-x*q,jp)))
        images.append(sp.expand(sp.cancel(q**sp.Rational(J*(J+1),2)/qp(-q,J))*x**(-J)*qp(x*q**(1-j),2*j)*qp(-x*q**(1-jp),2*jp)))
    cs=sp.symbols('c0:%d'%r)
    eq=sp.expand(sp.cancel((sum(c*im for c,im in zip(cs,images))-target)*qp(-q,r)*x**(r-1)))
    eqs=sp.Poly(eq,x).all_coeffs()
    sol=sp.solve(eqs,cs,dict=True)[0]
    w=sp.expand(sp.cancel(sum(sol[c]*b for c,b in zip(cs,basis))*x**(r-1)))
    return {i:sp.expand(sp.cancel(w.coeff(x,r-1-i))) for i in range(0,r)}          # psi2_r = sum_i w_i(q) x^(-i)
def laurent_at_inverse(expr):
    """a Laurent polynomial in q -> dict exponent of Q -> coefficient, at q = 1/Q"""
    e=sp.expand(expr)
    out={}
    for term in sp.Add.make_args(e):
        c,pw=term.as_coeff_exponent(q)
        assert c.is_Rational, (expr,term)
        assert c.q==1
        out[-int(pw)]=out.get(-int(pw),0)+int(c.p)
    return out
# ================= part 1: the weights =================
Qs,ws=sp.symbols('Q w')
def psit(R):
    """psi~_0 = 0, psi~_1 = 1, psi~_(r+1) = (x/Q + 1/x) psi~_r(x) - (x/Q - Q/x) psi~_r(x/Q) - psi~_(r-1)(x)/Q"""
    out=[sp.Integer(0),sp.Integer(1)]
    for r in range(1,R):
        p=out[r]
        out.append(sp.expand(sp.cancel((x/Qs+1/x)*p-(x/Qs-Qs/x)*p.subs(x,x/Qs)-out[r-1]/Qs)))
    return out
RW=9
PS=psit(RW)
ok=all(sp.expand(sum(v.subs(q,1/Qs)*x**(-i) for i,v in psi2(r).items())-PS[r])==0 for r in range(1,8))
report("1  Observation M80: the weights of the formal Bailey transform, at q = 1/Q, are the psi~_r of the recurrence, r <= 7", ok)
gtil=lambda n: sum(Qs**sp.Rational(b*(2*n-1-b),2) for b in range(n))
ok=all(sp.expand(PS[r].subs(x,1)-gtil(r))==0 for r in range(1,RW+1))
N=sp.symbols('N')                      # N = Q^n
lhs=(1-N**2)+N**2*(1-ws/N)*(1-ws/(N*Qs)); rhs=(1-ws*N)*(1-ws/(N*Qs))+ws*(1-N**2)/(N*Qs)
report("2  Lemma P221: psi~_r(1) = gamma~_r, r <= %d; the identity of its proof (N = Q^n) symbolically"%RW, ok and sp.expand(lhs-rhs)==0)
def xterms(f):
    out={}
    for term in sp.Add.make_args(sp.expand(f)):
        c,pw=term.as_coeff_exponent(x)
        out[int(pw)]=out.get(int(pw),0)+c
    return {e:c for e,c in out.items() if sp.expand(c)!=0}
ok=all(all((-e) in range(0,r) and (r-1+e)%2==0 for e in xterms(PS[r])) for r in range(1,RW+1))
report("   psi~_r contains only the powers x^(-i), 0 <= i <= r-1, i = r-1 mod 2, r <= %d"%RW, ok)
WQ={r:{-e:laurent_at_inverse(sp.expand(c).subs(Qs,1/q)) for e,c in xterms(PS[r]).items()} for r in range(1,RW+1)}
# ================= part 2: Lemma P222 for the lattice values =================
LL=60
P=S(LL+40)
C,sig,C2,sigm=base_series(P)
A=lattice_all(P,C2,sigm,-30,RW+2)
def twoV(j):                           # 2 V_j = Q^(-j) A_j, as a list below Q^LL
    if j<=0: return P.shift(A[j],-j)[:LL]
    assert all(c==0 for c in A[j][:j])
    return (A[j][j:]+[0]*j)[:LL]
ss,zz=sp.symbols('s z')
def Hpoly(kap):
    r=0
    for m in range(kap+1):
        g=sp.Integer(1)
        for i in range(1,m+1): g=sp.cancel(g*(1-ss**(2*(kap-m+i)))/(1-ss**(2*i)))
        r+=sp.expand(g)*zz**(kap-2*m)
    return sp.expand(r)
def Ucheb(c): return sum(zz**(c-2*i) for i in range(c+1))
def zterms(f):                         # Laurent polynomial in z -> {exponent: coefficient}
    out={}
    f=sp.expand(f)
    if f==0: return out
    for term in sp.Add.make_args(f):
        c,pw=term.as_coeff_exponent(zz)
        out[int(pw)]=out.get(int(pw),0)+c
    return {e:sp.expand(c) for e,c in out.items() if sp.expand(c)!=0}
def decompose(f):                      # f symmetric Laurent polynomial in z -> {lambda: coefficient} in the basis H_lambda
    d=zterms(f); out={}
    while d:
        lam=max(d); c=d[lam]; out[lam]=c
        for e,ce in zterms(Hpoly(lam)).items():
            v=sp.expand(d.get(e,0)-c*ce)
            if v==0: d.pop(e,None)
            else: d[e]=v
    return out
def ser(expr,shift=0):                 # a Laurent polynomial in s with even exponents -> dict Q-exponent -> coefficient
    e=sp.expand(expr); out={}
    if e==0: return out
    for term in sp.Add.make_args(e):
        c,pw=term.as_coeff_exponent(ss)
        assert int(pw)%2==0 and c.is_Rational and c.q==1, term
        out[int(pw)//2]=out.get(int(pw)//2,0)+int(c.p)
    return out
def addmul(acc,lau,series):
    for e1,c1 in lau.items():
        for e2,c2 in enumerate(series):
            if c2 and e1+e2<LL: acc[e1+e2]=acc.get(e1+e2,0)+c1*c2
ok=True; cnt=0
gts=lambda n: sum(ss**(b*(2*n-1-b)) for b in range(n))
for r in range(1,6):
    for kap in range(0,7):
        left={}                        # 2 s^kappa Lambda[psi~_r tau H_kappa] = sum_i psi~_(r,i) 2V_(-kappa+i)
        for i,lau in WQ[r].items(): addmul(left,lau,twoV(-kap+i))
        right={}                       # 2 s^kappa M[U_r H_kappa] + 2 s^kappa tau(P~_r H_kappa)(Q)
        for lam,c in decompose(Ucheb(r-1)*Hpoly(kap)).items():
            addmul(right,ser(c*ss**(kap+1-r-lam)),twoV(-lam))
        for m in range(1,r):
            for lam,c in decompose(Ucheb(r-m-1)*Hpoly(kap)).items():
                for e,cc in ser(2*gts(m)*c*ss**(kap+1+m-r+lam)).items():
                    if e<LL: right[e]=right.get(e,0)+cc
        ok=ok and all(left.get(e,0)==right.get(e,0) for e in set(left)|set(right) if e<LL-12); cnt+=1
report("3  Lemma P222: Lambda[psi~_r tau H_kappa] = M[U_r H_kappa] + tau(P~_r H_kappa)(Q) for the lattice values V, r <= 5, kappa <= 6 (%d cases), below Q^%d"%(cnt,LL-12), ok)
# ================= part 3: the rule =================
CASES=((1,150,0,3),(2,60,20,4),(3,36,12,5)) if len(sys.argv)<2 else ((int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])),)
def gt_list(n,L):
    out=[0]*L
    for b in range(max(n,0)):
        e=b*(2*n-1-b)//2
        if e<L: out[e]+=1
    return out
for k,Lk,MM,RMAX in CASES:
    P=S(Lk+30)
    C,sig,C2,sigm=base_series(P)
    A=lattice_all(P,C2,sigm,-(4*MM*(k-1)+8)-8,RMAX+1)
    cnt=0; okk=True; edge_all=True
    for l in range(1,k+1):
        be=2*k+1-2*l
        Rsh={}
        for r in range(1,RMAX+1):
            tot={}
            for i,lau in WQ[r].items():
                if i not in Rsh: Rsh[i]=rule_shift(P,A,k,l,i,MM)
                R,ed=Rsh[i]; edge_all=edge_all and ed
                for e1,c1 in lau.items():
                    for e2,c2 in R.items():
                        tot[e1+e2]=tot.get(e1+e2,0)+c1*c2
            al=2*k+2-2*r
            c=cone(Lk,2*k+2,2*k+1,abs(al),be)                 # N^-_(alpha,beta) = N^-_(-alpha,beta)
            g=gt_list(r-l,Lk)
            want={e:-c[e]+2*g[e] for e in range(Lk) if -c[e]+2*g[e]}          # twice the claimed value
            good=all(tot.get(e,0)==want.get(e,0) for e in set(tot)|set(want) if e<Lk)
            okk=okk and good; cnt+=1
            if not good: print("      differs: k=%d l=%d r=%d"%(k,l,r))
    report("4  Theorem 214, k=%d: rule(B2[psi_r]) = -1/2 N^-_(2k+2-2r,beta) + gamma~_(r-l), all l, 1 <= r <= %d (%d identities; r = k+2 included, outside the theorem), below Q^%d"%(k,RMAX,cnt,Lk),
           okk and edge_all, "truncation of the tuples safe: %s"%edge_all)
print("time %.0f s"%(time.time()-t0))
print("all checks passed:", ok_all)
