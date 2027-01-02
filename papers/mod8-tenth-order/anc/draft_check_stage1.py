# Draft check, stage 1 of the paper on the tenth-order mock theta functions phi, psi modulo 4 and 8.
# (1) Ramanujan's two identities for phi, psi, X, chi in the form of Mortenson, arXiv:1609.04974, (1.6), (1.7)
#     (taken from a search result, not yet read from the page: request L36), as power series;
# (2) the ten product identities of Theorem 265 of addendum v245 are the components of these two identities
#     in the five residue classes modulo 8 in which the other two terms of the left side have no exponent;
# (3) Theorem 264 (the classification modulo 4) and Theorem 266 (modulo 8, with class numbers) of v245.
# Exact integer power series. Python 3, no packages. Run without arguments.
import time
from fractions import Fraction
t0=time.time()
N=488
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i):
                y=b[j]
                if y: c[i+j]+=x*y
    return c
def inv(a):
    assert a[0] in (1,-1)
    b=[0]*N; b[0]=a[0]
    for n in range(1,N):
        b[n]=-a[0]*sum(a[k]*b[n-k] for k in range(1,n+1))
    return b
def mono(e,s=1):
    p=[0]*N
    if 0<=e<N: p[e]=s
    return p
def lin(e,s): # 1 + s q^e
    p=[0]*N; p[0]=1
    if e<N: p[e]+=s
    return p
def sgn(n): return -1 if n%2 else 1
def phipsi(sh):   # sum q^{(n+sh)(n+sh+1)/2} / (q;q^2)_{n+1}
    tot=[0]*N; den=mono(0); n=0
    while (n+sh)*(n+sh+1)//2<N:
        den=mul(den,lin(2*n+1,-1))
        tot=[x+y for x,y in zip(tot,mul(mono((n+sh)*(n+sh+1)//2),inv(den)))]; n+=1
    return tot
def Xchi(kind):   # X = sum (-1)^n q^{n^2}/(-q;q)_{2n},  chi = sum (-1)^n q^{(n+1)^2}/(-q;q)_{2n+1}
    tot=[0]*N; den=mono(0); n=0; m=0
    while (n*n if kind=='X' else (n+1)**2)<N:
        top=2*n if kind=='X' else 2*n+1
        while m<top:
            m+=1; den=mul(den,lin(m,1))
        tot=[x+y for x,y in zip(tot,mul(mono(n*n if kind=='X' else (n+1)**2,sgn(n)),inv(den)))]; n+=1
    return tot
phi=phipsi(0); psi=phipsi(1); X=Xchi('X'); chi=Xchi('chi')
def sub(a,s,k):   # a(s q^k)
    b=[0]*N
    for i,x in enumerate(a):
        if i*k<N: b[i*k]+=x*(s if i%2 else 1)
    return b
def shift(a,k):
    b=[0]*N
    for i,x in enumerate(a):
        if x:
            assert i+k>=0
            if i+k<N: b[i+k]+=x
    return b
def theta(f):
    a=[0]*N
    for k in range(-80,81):
        e,c=f(k)
        if 0<=e<N: a[e]+=c
    return a
th3=theta(lambda k:(k*k,1)); th4=theta(lambda k:(k*k,sgn(k)))
ps=theta(lambda k:(k*(k+1)//2,1 if k>=0 else 0))
R1=theta(lambda r:(r*(5*r-1)//2,sgn(r))); R2=theta(lambda r:(r*(5*r-3)//2,sgn(r)))
def jac(xs,xe,Qs,Qe):  # j(x;Q) = sum_n (-1)^n Q^{n(n-1)/2} x^n,  x = xs q^xe, Q = Qs q^Qe
    a=[0]*N
    for n in range(-60,61):
        e=Qe*n*(n-1)//2+xe*n
        if 0<=e<N: a[e]+=sgn(n)*(Qs if (n*(n-1)//2)%2 else 1)*(xs if n%2 else 1)
    return a
res=[]
def chk(name,ok,extra=''):
    res.append(ok); print(('PASS  ' if ok else 'FAIL  ')+name+('   ['+extra+']' if extra else ''))
L1=[x-y+z for x,y,z in zip(phi,shift(sub(psi,-1,4),-1),shift(sub(chi,1,8),-2))]
L2=[x+y+z for x,y,z in zip(psi,shift(sub(phi,-1,4),1),sub(X,1,8))]
J28=jac(1,2,1,8)
P1=mul(mul(th3,jac(-1,2,-1,10)),inv(J28)); P2=mul(mul(th3,jac(-1,6,-1,10)),inv(J28))
K=N-8
chk('phi(q) - psi(-q^4)/q + chi(q^8)/q^2 = theta_3(q) j(-q^2;-q^10)/j(q^2;q^8), to q^%d'%K, L1[:K]==P1[:K])
chk('psi(q) + q phi(-q^4) + X(q^8) = theta_3(q) j(-q^6;-q^10)/j(q^2;q^8), to q^%d'%K, L2[:K]==P2[:K])
M=N//8-2
ith42=inv(mul(th4,th4))
def d(a,k): return sub(a,1,k)
P={0:mul(th3,th3),2:[2*x for x in mul(d(ps,2),th3)],4:[4*x for x in mul(d(ps,2),d(ps,2))],1:[2*x for x in mul(ps,d(th3,2))],5:[4*x for x in mul(ps,d(ps,4))]}
ok1=ok2=ok3=True
for r,rr in ((0,2),(2,4),(4,6),(1,3),(5,7)):
    a=mul(mul(P[r],ith42),R1)[:M]; b=mul(mul(P[r],ith42),R2)[:M]
    ok1&=[phi[8*k+r] for k in range(M)]==a; ok2&=[psi[8*k+rr] for k in range(M)]==b
    ok3&=[P1[8*k+r] for k in range(M)]==a and [P2[8*k+rr] for k in range(M)]==b
chk('Theorem 265 of v245: the ten product formulas for Phi_0,1,2,4,5 and Psi_2,3,4,6,7, %d coefficients each'%M, ok1 and ok2)
chk('... and they are the components of the right sides of the two identities in these classes modulo 8', ok3)
print('      (not a check: psi(-q^4)/q has exponents 3 mod 4, chi(q^8)/q^2 exponents 6 mod 8, q phi(-q^4) exponents 1 mod 4, X(q^8) exponents 0 mod 8)')
ok=all(phi[8*k+6]==P1[8*k+6]-chi[k+1] for k in range(M)) and all(psi[8*k]==P2[8*k]-X[k] for k in range(M)) \
   and all(phi[4*m+3]==P1[4*m+3]-sgn(m)*psi[m+1] for m in range(2*M)) and all(psi[4*m+1]==P2[4*m+1]-sgn(m)*phi[m] for m in range(2*M))
chk('the mock classes: c(phi;8k+6) = P_1[8k+6] - c(chi;k+1), c(psi;8k) = P_2[8k] - c(X;k), c(phi;4m+3) = P_1[4m+3] - (-1)^m c(psi;m+1), c(psi;4m+1) = P_2[4m+1] - (-1)^m c(phi;m)', ok)
# Theorem 264
def isq(n):
    r=int(n**0.5)
    while r*r>n: r-=1
    while (r+1)**2<=n: r+=1
    return r if r*r==n else None
def fac(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def pred264(Mn):
    s=isq(Mn)
    if s is not None:
        so=s
        while so%2==0: so//=2
        return (sgn((2*s)//5)*(1 if so%4==1 else -1))%4
    mo=Mn
    while mo%2==0: mo//=2
    odd=[(p,e) for p,e in fac(mo).items() if e%2]
    return 2 if (len(odd)==1 and odd[0][0]%4==3 and odd[0][1]%4==1) else 0
chk('Theorem 264 of v245 (phi, psi modulo 4), n < %d'%K, all(phi[n]%4==pred264(5*n+1) for n in range(K)) and all(psi[n]%4==pred264(5*n-1) for n in range(1,K)))
# Theorem 266
def H(n):
    if n<=0 or n%4 in (1,2): return Fraction(0)
    t=Fraction(0); a=1
    while 3*a*a<=n:
        for b in range(-a+1,a+1):
            if (b*b+n)%(4*a)==0:
                c=(b*b+n)//(4*a)
                if c>=a and not (a==c and b<0):
                    t+=Fraction(1,2) if (a==c and b==0) else (Fraction(1,3) if a==b==c else 1)
        a+=1
    return t
def sig(D): return sum({0:0,1:1,4:1,2:-1,3:-1}[x%5]*x for x in range(1,D+1) if D%x==0)
def nh5(D):
    s=0; k=1
    while 4*k*k<D:
        x=isq(20*k*k-D) if 20*k*k>D else None
        if x and 0<x<4*k: s+=5*k-x
        k+=1
    return s
t4phi=mul(th4,phi); t4psi=mul(th4,psi)
def rhs(D,c): 
    v=2*H(D)+Fraction(sig(D),2)+2*nh5(D)+c
    assert v.denominator==1
    return int(v)
ok=all((phi[8*k+6]-rhs(40*k+31,t4phi[8*k+6]))%8==0 for k in range(M)) and all((psi[8*k]-rhs(40*k-1,t4psi[8*k]))%8==0 for k in range(1,M))
chk('Theorem 266 of v245: c(f;n) = 2H(D) + sigma/2 + 2 nh_5(D) + (theta_4 f)[n] (mod 8) on n = 8k+6 (phi), 8k (psi), k < %d'%M, ok)
ok=all((P1[8*k+6]-chi[k+1]-rhs(40*k+31,t4phi[8*k+6]))%8==0 for k in range(M)) and all((P2[8*k]-X[k]-rhs(40*k-1,t4psi[8*k]))%8==0 for k in range(1,M))
chk('... which is a statement about chi and X: c(chi;k+1) = P_1[8k+6] - (right side), c(X;k) = P_2[8k] - (right side) (mod 8)', ok)
print('first coefficients: phi',phi[:10],' psi',psi[:10],' X',X[:10],' chi',chi[:10])
print('\n%d checks, %d passed, %d failed; %d s'%(len(res),sum(res),len(res)-sum(res),time.time()-t0))
