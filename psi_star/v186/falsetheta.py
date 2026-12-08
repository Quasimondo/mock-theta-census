"""Addendum v186: the four functions (1, -1, 3; -, +; d = 1, e) of the class of d437 as a false theta series weighted by the
   partial sums of a divisor series (Lemma P182, Theorem 192), their values at the roots of odd order (Observation M70),
   and the term of rate 0 of v185 as four times a product of two radial limits (Observation M71).
python3 falsetheta.py     about 10 seconds; python-flint, mpmath; reads ../../census2/cands2.json, imports ../v184/partner.py; writes nothing

   A(z) = sum_m (-z)^m q^{m(m+1)/2}/(-q;q)_m,   Psi = A(1) = sum_{n>=0} q^{n(3n+1)/2} (1 - q^{2n+1})   (Rogers' false theta function),
   V_e^{(m)} = 1 + 2 sum_{n=1}^m (-1)^n q^{n^2 + (e+1) n/2}/(1 + q^n),   V_e = its limit,
   f = sum_m (-1)^m q^{m(m+1)/2}/(-q;q)_m * V_e^{(m)}                      (Theorem 192; f = d437, d457, d477, d497 for e = -1, 1, 3, 5)."""
import sys, os, time
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','v184'))
from partner import cands, phi, tomp, leading
from flint import fmpq_poly
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, fabs, matrix, lu_solve
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
FOUR=((437,-1),(457,1),(477,3),(497,5))

print('Part 1. Power series to q^159')
M=160
def tr(p): return fmpq_poly([p[i] for i in range(min(M,p.length()))]) if p.length() else fmpq_poly([0])
one=fmpq_poly([1])
def qp(k): return fmpq_poly([0]*k+[1]) if 0<=k<M else fmpq_poly([0])
def inv(p):
    r=fmpq_poly([1])
    while True:
        r2=tr(r*(fmpq_poly([2])-tr(p*r)))
        if r2==r: return r
        r=r2
P=[one]
for k in range(1,40): P.append(tr(P[-1]*(one+qp(k))))
iP=[inv(p) for p in P[:40]]
A1=sum(((-1)**m*tr(qp(m*(m+1)//2)*iP[m]) for m in range(18)),fmpq_poly([0]))
Psi=fmpq_poly([0])
for n in range(12): Psi+=qp(n*(3*n+1)//2)-qp(n*(3*n+1)//2+2*n+1)
check('sum_m (-1)^m q^{m(m+1)/2}/(-q)_m = sum_n q^{n(3n+1)/2}(1 - q^{2n+1})',A1==Psi)
psi6={1:1,5:-1}
check('= q^{-1/24} sum_{k>=1} psi(k) q^{k^2/24}, psi the odd character modulo 6',
      all(int(Psi[j])==sum(psi6.get(k%6,0) for k in range(1,70) if k*k-1==24*j) for j in range(M)))
# Lemma P182 for n <= 8: q^{n(n-1)/2} A(q^{-n}) = 2 (-1)^n (-q)_{n-1} sum_{m>=n} (-1)^m q^{m(m+1)/2}/(-q)_m
ok=True
for n in range(1,9):
    sh=n*(n-1)//2
    lhs=fmpq_poly([0])
    for m in range(40):
        ex=m*(m+1)//2-m*n+sh
        if 0<=ex<M: lhs+=(-1)**m*tr(qp(ex)*iP[m])
    rhs=2*(-1)**n*tr(P[n-1]*sum(((-1)**m*tr(qp(m*(m+1)//2)*iP[m]) for m in range(n,18)),fmpq_poly([0])))
    ok=ok and lhs==rhs
check('Lemma P182 for n = 1, ..., 8',ok)
def census(a,b,c,d,e,s1,s2):
    f=fmpq_poly([0])
    for m in range(23):
        for n in range(23):
            ex=(a*m*m+d*m)//2+b*m*n+(c*n*n+e*n)//2
            if 0<=ex<M: f+=s1**m*s2**n*tr(qp(ex)*tr(iP[m]*iP[n]))
    return f
def single(e):
    f=fmpq_poly([0]); V=one
    for m in range(18):
        if m>=1: V+=2*(-1)**m*tr(qp(m*m+(e+1)*m//2)*inv(one+qp(m)))
        f+=(-1)**m*tr(qp(m*(m+1)//2)*tr(iP[m]*V))
    return f,V
ok=True
for fid,e in FOUR:
    x=cands[fid]; ok=ok and (x['a'],x['b'],x['c'],x['d'],x['e'],x['s1'],x['s2'])==(1,-1,3,1,e,-1,1) and census(1,-1,3,1,e,-1,1)==single(e)[0]
check('Theorem 192: d437, d457, d477, d497 equal the single sum',ok)
V0=single(-1)[1]
check('V_{-1} = 1 + 2 sum_N q^N sum_{n | N, n <= sqrt N} (-1)^{N/n}',
      all(int(V0[N])==2*sum((-1)**(N//n) for n in range(1,int(N**0.5)+1) if N%n==0) for N in range(1,M)))
th4=one+sum((2*(-1)**n*qp(n*n) for n in range(1,13)),fmpq_poly([0]))
L=fmpq_poly([sum(1 for d in range(1,N+1) if N%d==0) if N else 0 for N in range(M)])
L2=fmpq_poly([L[N//2] if N%2==0 else 0 for N in range(M)])
S2=fmpq_poly([0])
for n in range(1,13):
    if n*(n+1)<M: S2+=2*(-1)**(n+1)*tr(qp(n*(n+1))*inv(one-qp(2*n)))
check('V_{-1} = (1 + theta_4)/2 + 2 L(q^2) - L(q) + 2 sum_n (-1)^{n+1} q^{n(n+1)}/(1 - q^{2n}),  L = sum d(N) q^N',V0==(one+th4)/2+2*L2-L+S2)
cons=fmpq_poly([0])
for n in range(1,18):
    if n*(n+1)//2<M: cons+=(-1)**(n+1)*tr(qp(n*(n+1)//2)*inv(one-qp(n)))
def runs(Mm): return sum((-1)**(n+1) for n in range(1,Mm+1) for k in range(0,Mm) if n*(n+1)//2+n*k==Mm)
check('the coefficient of Q^M in sum_n (-1)^{n+1} Q^{n(n+1)/2}/(1 - Q^n) counts the sums of consecutive positive integers equal to M, odd length minus even length',
      all(int(cons[Mm])==runs(Mm) for Mm in range(1,M)))

print('Part 2. The roots of odd order  [%.0f s]'%(time.time()-T0))
mp.dps=40
def Psi0(N):
    """the radial limit of Psi at e(-1/N), N odd, by the Euler-Maclaurin formula"""
    z=lambda k: exp(-2j*pi*mpf(k%N)/N)
    return sum(z(r*(3*r+1)//2)*(mpf(1)/2-(r+mpf(1)/6)/N) for r in range(N))-sum(z(r*(3*r-1)//2)*(mpf(1)/2-(r-mpf(1)/6)/N) for r in range(1,N+1))
def Vlim(N,e):
    z=lambda k: exp(-2j*pi*mpf(k%N)/N)
    return 1+sum((-1)**r*z(r*r+(e+1)*r//2)/(1+z(r)) for r in range(1,N+1))
def atroot(N,e):
    """(2/3) sum_{m<N} a_m and 2 sum_{m<N} a_m V^{(m)} at zeta = e(-1/N)"""
    z=lambda k: exp(-2j*pi*mpf(k%N)/N)
    Pm=mpc(1); V=mpc(1); S=mpc(0); SA=mpc(0)
    for m in range(N):
        if m>=1: Pm*=1+z(m); V+=2*(-1)**m*z(m*m+(e+1)*m//2)/(1+z(m))
        a=(-1)**m*z(m*(m+1)//2)/Pm; S+=a*V; SA+=a
    return SA*2/3, 2*S
worst=0; worstA=0
for fid,e in FOUR:
    for N in (7,15,41,99):
        A0,S2_=atroot(N,e); v=tomp(phi(cands[fid],-1,N))
        worst=max(worst,fabs(v-(-2*A0*Vlim(N,e)+S2_))/fabs(v)); worstA=max(worstA,fabs(A0-Psi0(N)))
print('   four functions, N = 7, 15, 41, 99: largest relative difference of phi(-1/N) and -2 Psi0 V0 + 2 sum_{m<N} a_m V^{(m)}: %s; largest |(2/3) sum a_m - Psi0|: %s'%(nstr(worst,3),nstr(worstA,3)))
check('the value at the root is -2 Psi0 V0 + 2 sum_{m<N} a_m V^{(m)} (to 1e-30), and the two formulas for Psi0 agree',worst<mpf(10)**(-30) and worstA<mpf(10)**(-30))
def direct(N,t):
    q=exp(-2j*pi/N-t); Pv=mpc(0); n=0
    while True:
        a=q**(n*(3*n+1)//2)*(1-q**(2*n+1)); Pv+=a; n+=1
        if fabs(a)<mpf(10)**(-30) and n>50: break
    V=mpc(1); n=1
    while True:
        a=2*(-1)**n*q**(n*n)/(1+q**n); V+=a; n+=1
        if fabs(a)<mpf(10)**(-30): break
    return Pv,V
d0=direct(7,mpf('0.001')); d1=direct(7,mpf('0.00025')); d2=direct(7,mpf('0.0000625')); ex=[(4*d2[i]-d1[i])/3 for i in (0,1)]
print('   N = 7, q = zeta e^{-t}: Psi = %s, %s, %s at t = 0.001, 0.00025, 0.0000625 (formula %s); V_{-1} = %s, %s, %s (formula %s)'%(nstr(d0[0],8),nstr(d1[0],8),nstr(d2[0],8),nstr(Psi0(7),8),nstr(d0[1],8),nstr(d1[1],8),nstr(d2[1],8),nstr(Vlim(7,-1),8)))
print('      linear extrapolation from the last two: differences %s and %s from the formulas'%(nstr(fabs(ex[0]-Psi0(7)),3),nstr(fabs(ex[1]-Vlim(7,-1)),3)))
check('the radial limits of Psi and V_{-1} at e(-1/7) are the two formulas (extrapolated within 1e-4)',fabs(ex[0]-Psi0(7))<1e-4 and fabs(ex[1]-Vlim(7,-1))<1e-4)

print('Part 3. Size of the two limits at e(-1/N), and the term of rate 0  [%.0f s]'%(time.time()-T0))
w=exp(1j*pi/4)
print('   N, Psi0 e^{-i pi N/3}/sqrt N, V_{-1}/N, V_1/N        (-(1/3) e^{i pi/4} = %s)'%nstr(-w/3,6))
tab={}
for N in (41,81,201,401,801,803,805,1601,1603,1605):
    tab[N]=(Psi0(N)*exp(-1j*pi*N/3)/sqrt(mpf(N)),Vlim(N,-1)/N,Vlim(N,1)/N)
    print('   %5d  %-28s %-28s %s'%(N,nstr(tab[N][0],6),nstr(tab[N][1],6),nstr(tab[N][2],6)))
check('N = 1601, 1603, 1605: Psi0 e^{-i pi N/3}/sqrt N within 0.03 of -(1/3) e^{i pi/4}, V_{-1}/N within 0.03 of -1/2, V_1/N within 0.03 of 1/2',
      all(fabs(tab[N][0]+w/3)<0.03 and fabs(tab[N][1]+0.5)<0.03 and fabs(tab[N][2]-0.5)<0.03 for N in (1601,1603,1605)))
d24=[(tab[N][0]+w/3)*sqrt(mpf(N)) for N in (801,803,805,1601,1603,1605)]
print('   (Psi0 e^{-i pi N/3}/sqrt N + (1/3) e^{i pi/4}) sqrt N at N = 801, 803, 805, 1601, 1603, 1605: %s'%', '.join(nstr(t,4) for t in d24))
check('this second term has modulus 2/3 within 0.005',all(fabs(fabs(t)-mpf(2)/3)<0.005 for t in d24))
res=[Psi0(N)+w/3*sqrt(mpf(N))*exp(1j*pi*N/3)-mpf(2)/3 for N in (801,803,805,1601,1603,1605)]
print('   Psi0 + (1/3) e^{i pi/4} sqrt N e^{i pi N/3} - 2/3 at the same N: %s'%', '.join(nstr(t,3) for t in res))
check('Psi0 = -(1/3) e^{i pi/4} sqrt N e^{i pi N/3} + 2/3 within 0.006 at these N',all(fabs(t)<0.006 for t in res))
lead_rate=mpf('0.1500365366750726627725')
for fid,e in ((437,-1),(457,1)):
    x=cands[fid]
    def val(N):
        v=tomp(phi(x,-1,N)); return v,leading(x,N,1,0.1)[0]
    Ns=[241,281,321,361,401,441]; A=matrix(len(Ns),5); bb=matrix(len(Ns),1)
    for i,N in enumerate(Ns):
        v,L_=val(N)
        for k in range(5): A[i,k]=mpf(N)**(-k)
        bb[i]=v/L_
    cf=lu_solve(A.H*A,A.H*bb); sm=lambda N: sum(cf[k]/mpf(N)**k for k in range(5))
    qs=[]; qu=[]
    for N in range(41,114,8):
        v,L_=val(N); T=v-L_*sm(N); qs.append(T/(4*Psi0(N)*Vlim(N,e))); qu.append(T/(-(1-Psi0(N))*Vlim(N,e)))
    mean=sum(qs)/len(qs)
    print('   d%d, N = 41, 49, ..., 113: T/(4 Psi0 V0) = %s; mean %s'%(fid,', '.join(nstr(t,3) for t in qs),nstr(mean,5)))
    print('      T/(-U0 V0) with U0 = 1 - Psi0 (the product of v185): moduli between %s and %s'%(nstr(min(fabs(t) for t in qu),3),nstr(max(fabs(t) for t in qu),3)))
    check('      the mean of T/(4 Psi0 V0) is within 0.06 of 1, the single values within 0.6',fabs(mean-1)<0.06 and all(fabs(t-1)<0.6 for t in qs))
print('all checks passed: %s   (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
