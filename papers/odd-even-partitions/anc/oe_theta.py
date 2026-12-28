"""Checks for Sections 8 and 10 of 'The number of odd-even partitions: a parity term governed by the volume of the ideal
tetrahedron': the coefficients c(n) of theta_4(q) O(q) and p(n) of P(q).
     O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m = sum OE(n) q^n,   c(n) = sum_j (-1)^j OE(n - j^2),
     v_1(q) = sum q^{m(m+1)/2}/(-q^2;q^2)_m = sum V_1(n) q^n,   P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2}/(-q;q^2)_{2m} = sum p(n) q^n.
   V = Cl_2(pi/3), A1 = iV/2, B^{1/2}_j(A, n) = (A/n)^{(2j+1)/4} I_{-j-1/2}(2 sqrt(An)); b_j from oe_recipe.py.
   Part 1: the integer sequences, and Ramanujan's identity c(n) = (-1)^n V_1(n) - 2 p(n)  ((L1) of Section 10).
   Part 2: Lemma 10.1 (theta functions near +-1) and the size of theta_4 O on the arc at q = 1.
   Part 3: Lemma 8.1 (the Bessel terms).      Part 4: Theorem 10.2, Corollaries 10.3, 10.4 against the exact integers.
python3 oe_theta.py     no arguments; about 1 minute; mpmath; imports oe_recipe.py; writes nothing"""
import time, sys, os
from fractions import Fraction as Fr
import oe_recipe as recipe
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, cos, cosh, clsin, nstr, fabs, re, besseli, gamma, factorial, quad, linspace
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
NMAX=6401
print('Part 1. The integer sequences up to n = %d'%NMAX)
OE=[0]*(NMAX+1); P=[0]*(NMAX+1); P[0]=1; m=0                      # OE: 1/(q^2;q^2)_m built up, shifted by m(m+1)/2
while m*(m+1)//2<=NMAX:
    if m>0:
        for j in range(2*m,NMAX+1): P[j]+=P[j-2*m]
    sh=m*(m+1)//2
    for j in range(sh,NMAX+1): OE[j]+=P[j-sh]
    m+=1
c=[0]*(NMAX+1)
for n in range(NMAX+1):
    s=OE[n]; j=1
    while j*j<=n: s+=2*(-1)**j*OE[n-j*j]; j+=1
    c[n]=s
V1=[0]*(NMAX+1); D=[0]*(NMAX+1); D[0]=1; m=0                      # v_1: 1/(-q^2;q^2)_m
while m*(m+1)//2<=NMAX:
    if m>0:
        for j in range(2*m,NMAX+1): D[j]-=D[j-2*m]
    sh=m*(m+1)//2
    for j in range(sh,NMAX+1): V1[j]+=D[j-sh]
    m+=1
p=[0]*(NMAX+1); D=[0]*(NMAX+1); D[0]=1; m=1                       # P: 1/(-q;q^2)_{2m}
while 2*m*m<=NMAX:
    for k in (4*m-3,4*m-1):                                       # the factors 1 + q^{2(2m-1)-1}, 1 + q^{2(2m)-1}
        for j in range(k,NMAX+1): D[j]-=D[j-k]
    sh=2*m*m
    for j in range(sh,NMAX+1): p[j]+=(-1)**(m-1)*D[j-sh]
    m+=1
print('   c(0..15) = %s'%c[:16]); print('   V_1(0..15) = %s'%V1[:16]); print('   p(0..15) = %s'%p[:16])
check('Ramanujan\'s identity theta_4 O = v_1(-q) - 2P: c(n) = (-1)^n V_1(n) - 2 p(n) for all n <= %d'%NMAX,all(c[n]==(-1)**n*V1[n]-2*p[n] for n in range(NMAX+1)))
mp.dps=30
V=clsin(2,pi/3)
print('   log|V_1(n)|/sqrt(n) at n = 1600, 3200, 6400: %s   (sqrt(V)/2 = %s)'%(', '.join(nstr(log(abs(V1[n]) or 1)/sqrt(n),5) for n in (1600,3200,6400)),nstr(sqrt(V)/2,5)))
check('|V_1(n)| < e^{0.52 sqrt n} for 400 <= n <= %d'%NMAX,all(abs(V1[n])<exp(mpf('0.52')*sqrt(n)) for n in range(400,NMAX+1)))

print('Part 2. Lemma 10.1   [%.0f s]'%(time.time()-T0))
def th3(q): 
    s=mpc(1); k=1
    while fabs(q)**(k*k)>mpf(10)**(-40): s+=2*q**(k*k); k+=1
    return s
def th4(q): return th3(-q)
def Oser(q):
    s=mpc(1); t=mpc(1); m=0; small=mpf(10)**(-mp.dps-8)
    while True:
        m+=1; t=t*q**m/(1-q**(2*m)); s+=t
        if fabs(t)<small*max(1,fabs(s)) and m>20: return s
mp.dps=120; ok=True
for t in (mpf('0.5'),mpf('0.25')):
    for sg in (0,1,-2,mpf('3.8')):
        tau=t*(1+1j*sg)
        a=fabs(th3(exp(-tau))/sqrt(pi/tau)-1)*exp(pi**2*re(1/tau)); b=fabs(th4(exp(-tau))/(2*sqrt(pi/tau)*exp(-pi**2/(4*tau)))-1)*exp(2*pi**2*re(1/tau))
        ok=ok and a<mpf('2.1') and b<mpf('1.1')
mp.dps=30
check('theta_3(e^{-tau}) = (pi/tau)^{1/2}(1 + r), |r| <= 2.1 e^{-pi^2 Re(1/tau)}; theta_4(e^{-tau}) = 2 (pi/tau)^{1/2} e^{-pi^2/(4 tau)}(1 + r\'), |r\'| <= 1.1 e^{-2 pi^2 Re(1/tau)}  (8 points of the sector)',ok)
mp.dps=60; rows=[]; ok=True
for t in (mpf('0.04'),mpf('0.02')):
    r=[]
    for sg in (0,'0.5',1,'1.5',2,3,'3.87'):
        tau=t*(1+1j*mpf(sg)); x=t*log(fabs(th4(exp(-tau))*Oser(exp(-tau)))); r.append(x); ok=ok and x<mpf('0.151')+t*5*log(1/t)
    rows.append((t,r))
for t,r in rows: print('   t = %s: t log|theta_4 O|(e^{-t(1+i sigma)}) at sigma = 0, 0.5, 1, 1.5, 2, 3, 3.87: %s'%(nstr(t,2),', '.join(nstr(x,3) for x in r)))
check('on the arc at q = 1: t log|theta_4 O| <= 0.151 + 5 t log(1/t) (the proof uses 0 for |sigma| <= 2 and 0.151 beyond)',ok)

print('Part 3. Lemma 8.1   [%.0f s]'%(time.time()-T0))
mp.dps=40
A1=1j*V/2
def Bh(j,A,n): return (A/n)**(mpf(2*j+1)/4)*besseli(-j-mpf(1)/2,2*sqrt(A*n))
ok=True
for j in (0,1,4):
    for n in (5,40):
        ser=sum(A1**m_*mpf(n)**(m_-j-mpf(1)/2)/(factorial(m_)*gamma(m_-j+mpf(1)/2)) for m_ in range(0,160))
        ok=ok and fabs(ser-Bh(j,A1,n))<mpf(10)**(-25)*fabs(ser)
check('sum_m A^m n^{m-j-1/2}/(m! Gamma(m-j+1/2)) = (A/n)^{(2j+1)/4} I_{-j-1/2}(2 sqrt(An)) at A = A1, j = 0, 1, 4, n = 5, 40',ok)
check('B^{1/2}_0(A, n) = cosh(2 sqrt(An))/sqrt(pi n) at A = A1, n = 7, 300',all(fabs(Bh(0,A1,n)-cosh(2*sqrt(A1*n))/sqrt(pi*n))<mpf(10)**(-25)*fabs(Bh(0,A1,n)) for n in (7,300)))
n=100; t=sqrt(V/(4*n)); lam=sqrt(15); ok=True; vals=[]
for j in (0,2,5):
    I=quad(lambda s_: exp(A1/(t*(1+1j*s_))+n*t*(1+1j*s_))*(t*(1+1j*s_))**(j-mpf(1)/2)*t,linspace(0,lam,60))/(2*pi)
    d=fabs(I-Bh(j,A1,n))/exp(sqrt(V*n)); vals.append(d); ok=ok and d<exp((mpf('0.7421')-1)*sqrt(V*n))
print('   n = 100: |integral over Gamma^+ - B^{1/2}_j| e^{-sqrt(Vn)} for j = 0, 2, 5: %s;   e^{(0.7421-1) sqrt(Vn)} = %s'%(', '.join(nstr(x,3) for x in vals),nstr(exp((mpf('0.7421')-1)*sqrt(V*n)),3)))
check('the integral over the segment sigma in [0, lambda] differs from the Bessel term by less than e^{0.7421 sqrt(Vn)} (n = 100)',ok)

print('Part 4. Theorem 10.2 and Corollary 10.3   [%.0f s]'%(time.time()-T0))
mp.dps=70
JMAX=14
b_ex=recipe.both(JMAX)[1]
B=[mpf(u.numerator)/u.denominator+(mpf(w.numerator)/w.denominator)*sqrt(3)*1j for u,w in b_ex]
V=clsin(2,pi/3); A1=1j*V/2; c3=sqrt(2/sqrt(mpf(3)))
def term(j,n): return (-1)**n*sqrt(pi)*re((1+1j)*c3*B[j]*Bh(j,A1,n))
def CJ(J,n): return sum(term(j,n) for j in range(J))
def amp(n): return mpf(3)**mpf('-0.25')*mpf(n)**mpf('-0.5')*exp(sqrt(V*n))
okc=okp=ok1=True
print('   n,  c(n),  c(n)/((-1)^n amp) - cos(sqrt(Vn) + pi/4) times sqrt n  [amp = 3^{-1/4} n^{-1/2} e^{sqrt(Vn)}],  then (c - C_J)/(amp |b_J| (V/2n)^{J/2}) for J = 1, ..., Jtop')
for n,Jtop in ((100,1),(101,1),(400,3),(401,3),(1600,4),(1601,4),(6400,10),(6401,10)):
    lead=(mpf(c[n])/((-1)**n*amp(n))-cos(sqrt(V*n)+pi/4))*sqrt(mpf(n)); ok1=ok1 and fabs(lead)<1
    r=[(c[n]-CJ(J,n))/(amp(n)*fabs(B[J])*(V/(2*n))**(mpf(J)/2)) for J in range(1,Jtop+1)]
    okc=okc and all(fabs(x)<mpf('1.3') for x in r)
    print('      %5d  %s  %s   %s'%(n,nstr(mpf(c[n]),12),nstr(lead,4),'  '.join(nstr(x,3) for x in r)))
check('Theorem 10.2, J = 1: c(n) = (-1)^n 3^{-1/4} n^{-1/2} e^{sqrt(Vn)} [cos(sqrt(Vn) + pi/4) + r], |r| < n^{-1/2}',ok1)
check('Theorem 10.2: |c(n) - C_J(n)| < 1.3 amp |b_J| (V/2n)^{J/2} for the J listed (J <= 10 at n = 6400, 6401)',okc)
print('   n,  (c(n) - C_14(n))/((-1)^n V_1(n)),  (-2p(n) - C_14(n))/amp,  |V_1(n)|/amp')
for n in (1600,1601,3200,6400,6401):
    x=(c[n]-CJ(14,n))/((-1)**n*V1[n]); y=(-2*p[n]-CJ(14,n))/amp(n); z=fabs(mpf(V1[n]))/amp(n)
    okp=okp and fabs(y)<z and fabs(x-1)<mpf('0.01')
    print('      %5d  %s  %s  %s'%(n,nstr(x,8),nstr(y,3),nstr(z,3)))
check('c(n) - C_14(n) = (-1)^n V_1(n) (1 + r), |r| < 0.01, and |-2p(n) - C_14(n)| < |V_1(n)|, for n = 1600, ..., 6401',okp)
print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
