"""Addendum v193: numerical checks of the formula for the false theta function Psi with Dawson's function, and of its values
   at the roots of unity (Lemma P200, Theorems 202, 203, Corollary 54).
     Psi(q) = sum_{m>=0} (-1)^m q^{m(m+1)/2}/(-q;q)_m = sum_{n>=0} q^{n(3n+1)/2} (1 - q^{2n+1})     (Rogers-Fine)
     q^{1/24} Psi(q) = (4/sqrt(alpha)) sum_{k>=1} sin(pi k/3) F(pi k/sqrt(alpha)),   alpha = 3 tau/2, q = e^{-tau},  F = Dawson's function
     Psi(zeta) zeta^{1/24} = -2 e^{i pi/4} (N/(3h))^{1/2} G(N, h) + Lambda(N/h)   at zeta = e(-h/N)
   Part 1: the Rogers-Fine identity and its special case.      Part 2: Theorem 202 at points of the disc.
   Part 3: Theorem 203 against the finite sums of v191.        Part 4: the expansion of Lambda and the constants at h = 1.
python3 quantum.py     about 1 minute; mpmath; writes nothing"""
import time
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, erfc, nstr, fabs, qp, zeta as rzeta
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
mp.dps=40
def e(x): return exp(2j*pi*x)
print('Part 1. The Rogers-Fine identity  sum (a)_n t^n/(b)_n = sum (a)_n (a t q/b)_n b^n t^n q^{n^2-n} (1 - a t q^{2n})/((b)_n (t)_{n+1})')
def poch(a,q,n):
    p=mpc(1)
    for i in range(n): p*=1-a*q**i
    return p
ok=True
for (a,b,t,q) in ((mpc('0.3','0.4'),mpc('-0.2','0.5'),mpc('0.4','-0.3'),mpc('0.35','0.25')),(mpc('-1.7','0.2'),mpc('0.6','0.1'),mpc('0.2','0.3'),mpc('-0.4','0.3'))):
    L=sum(poch(a,q,n)*t**n/poch(b,q,n) for n in range(400))
    R=sum(poch(a,q,n)*poch(a*t*q/b,q,n)*b**n*t**n*q**(n*n-n)*(1-a*t*q**(2*n))/(poch(b,q,n)*poch(t,q,n+1)) for n in range(60))
    ok=ok and fabs(L-R)<mpf(10)**(-30)
check('at two sets of complex parameters, to 1e-30',ok)
def theta(q):
    s=mpc(0); n=0
    while True:
        s+=q**(n*(3*n+1)//2)*(1-q**(2*n+1))
        if fabs(q)**(n*(3*n+1)//2)<mpf(10)**(-mp.dps-5): return s
        n+=1
def by_am(q,mmax=80):
    s=mpc(0); a=mpc(1)
    for m in range(mmax+1):
        s+=a; a=-a*q**(m+1)/(1+q**(m+1))
    return s
ok=all(fabs(theta(q)-by_am(q))<mpf(10)**(-30) for q in (mpc('0.3','0.2'),mpc('-0.5','0.1'),mpc('0.1','-0.6')))
check('the special case a t = q, b = -q, t -> 0: sum (-1)^m q^{m(m+1)/2}/(-q)_m = sum q^{n(3n+1)/2}(1 - q^{2n+1}) at three points',ok)

def scaled_erfc(w):                 # e^{w^2} erfc(w) for Re w >= 0
    if fabs(w)<8: return exp(w*w)*erfc(w)
    s=mpc(1); term=mpc(1); m=0
    while True:
        m+=1; new=-term*(2*m-1)/(2*w*w)
        if fabs(new)>fabs(term) or fabs(new)<mpf(10)**(-mp.dps-5): break
        term=new; s+=term
    return s/(w*sqrt(pi))
SIN=[sin(pi*k/3) for k in range(6)]
def Lam_sum(alpha,KMAX=4000):
    """sum_{k>=1} sin(pi k/3) e^{w_k^2} erfc(w_k), w_k = i pi k/sqrt(alpha): the term 1/(w sqrt(pi)) summed exactly (sum sin(pi k/3)/k = pi/3),
       the rest summed to KMAX with the next term of the expansion for the tail"""
    c=1j*pi/sqrt(alpha); s=(pi/3)/(c*sqrt(pi))
    for k in range(1,KMAX+1):
        if k%3: w=c*k; s+=SIN[k%6]*(scaled_erfc(w)-1/(w*sqrt(pi)))
    # tail: -1/(2 w^3 sqrt(pi)) summed from KMAX+1 on:  sum_{k>K} sin(pi k/3)/k^3 = L3 - partial
    L3=5*pi**3/162; part=sum(SIN[k%6]/mpf(k)**3 for k in range(1,KMAX+1))
    return s-(L3-part)/(2*c**3*sqrt(pi))
def gauss_part(alpha,KMAX):         # sum_{k>=1} sin(pi k/3) e^{-pi^2 k^2/alpha}
    s=mpc(0)
    for k in range(1,KMAX+1):
        if k%3: s+=SIN[k%6]*exp(-pi**2*k*k/alpha)
    return s
print('Part 2. Theorem 202 in the disc   [%.0f s]'%(time.time()-T0))
ok=True; rows=[]
for tau in (mpc('0.3','0.2'),mpc('0.05','0.4'),mpc('0.8','-0.5'),mpc('0.02','0')):
    alpha=3*tau/2; lhs=exp(-tau/24)*theta(exp(-tau))
    K1=int((mp.dps*2.4*fabs(alpha)**2/(pi**2*alpha.real if hasattr(alpha,'real') else alpha))**0.5)+20
    rhs=(4/sqrt(alpha))*(sqrt(pi)/2)*(-1j*gauss_part(alpha,K1)+1j*Lam_sum(alpha))
    rows.append(fabs(lhs-rhs)); ok=ok and fabs(lhs-rhs)<mpf(10)**(-12)
print('   differences at tau = 0.3+0.2i, 0.05+0.4i, 0.8-0.5i, 0.02: %s'%', '.join(nstr(x,2) for x in rows))
check('q^{1/24} Psi(q) = (4/sqrt(alpha)) sum sin(pi k/3) F(pi k/sqrt(alpha)) to 1e-12 (the tail of the series is summed with its expansion)',ok)

print('Part 3. Theorem 203 against the finite sums of Theorems 199, 200 of v191   [%.0f s]'%(time.time()-T0))
def radial(N,h):                    # the radial limit of Psi at e(-h/N), by the finite sums
    z=e(-mpf(h)/N)
    if N%2==0:
        M=N//2; P=mpc(1); s=mpc(0)
        for i in range(M): s+=(-1)**i*P; P*=1+z**(i+1)
        return 2*s
    a=mpc(1); s=mpc(0)
    for m in range(N): s+=a; a=-a*z**(m+1)/(1+z**(m+1))
    return 2*s/3
def Gsum(N,h): return -sum(r*SIN[r%6]*e(mpf(N)*r*r/(6*h)) for r in range(1,6*h+1))/(6*h)
def Lam(y): alpha0=3j*pi/y; return (4/sqrt(alpha0))*(sqrt(pi)/2)*1j*Lam_sum(alpha0)
def formula(N,h): return e(mpf(h)/(24*N))*(-2*exp(1j*pi/4)*sqrt(mpf(N)/(3*h))*Gsum(N,h)+Lam(mpf(N)/h))
ok=True; worst=mpf(0); cnt=0
for N in (1,2,3,4,5,6,7,8,9,10,11,12,15,20,33,64,101):
    for h in [h for h in range(1,min(N,8)+1) if gcd(h,N)==1][:3]:
        d=fabs(radial(N,h)-formula(N,h)); worst=max(worst,d); cnt+=1; ok=ok and d<mpf(10)**(-10)
print('   %d roots e(-h/N), N from 1 to 101: largest difference %s'%(cnt,nstr(worst,2)))
check('Psi(zeta) zeta^{1/24} = -2 e^{i pi/4} (N/(3h))^{1/2} G(N,h) + Lambda(N/h), with Psi(zeta) from the finite sums, to 1e-10',ok)
ok=all(fabs(sum(SIN[r%6]*e(mpf(N)*r*r/(6*h)) for r in range(1,6*h+1)))<mpf(10)**(-30) for N in (5,8,9,14) for h in (1,3,5,7) if gcd(N,h)==1)
check('the sequence sin(pi r/3) e(N r^2/(6h)) has the period 6h and the mean 0',ok)
ok=all(fabs(Gsum(N,1)-sqrt(mpf(3))/6*e(mpf(N)/6)*(2+(-1)**N))<mpf(10)**(-30) for N in range(1,14))
check('G(N, 1) = (sqrt 3/6) e(N/6) (2 + (-1)^N), N = 1, ..., 13',ok)

print('Part 4. Lambda and the constants   [%.0f s]'%(time.time()-T0))
rows=[]; ok=True
for y in (mpf(10),mpf(40),mpf(160),mpf(640)):
    d=(Lam(y)-mpf(2)/3-5j*pi/(54*y))*y*y; rows.append(d)
ok=fabs(rows[3]+17*pi**2/432)<mpf('0.002')
print('   (Lambda(y) - 2/3 - (5 pi i/54)/y) y^2 at y = 10, 40, 160, 640: %s;   -17 pi^2/432 = %s'%(', '.join(nstr(x,6) for x in rows),nstr(-17*pi**2/432,6)))
check('Lambda(y) = 2/3 + (5 pi i/54)/y - (17 pi^2/432)/y^2 + O(y^{-3})',ok)
L=[sum(SIN[k%6]/mpf(k)**p for k in range(1,400000)) for p in (3,5)]
check('L_3 = 5 pi^3/162, L_5 = 17 pi^5/5832 (sum sin(pi k/3)/k^p to 1e-15)',fabs(L[0]-5*pi**3/162)<mpf(10)**(-10) and fabs(L[1]-17*pi**5/5832)<mpf(10)**(-15))
rows=[]
for N in (101,1001,10001,100,1000,10000):
    if N<2000:
        mp.dps=40+N//5; v=radial(N,1); mp.dps=40; v=mpc(v)              # the finite sums lose about 0.07 N digits
    else: v=formula(N,1)
    rows.append((N,v*e(-mpf(N)/6)/sqrt(mpf(N))))
print('   Psi(e(-1/N)) e^{-i pi N/3}/N^{1/2} (from the finite sums for N <= 1001, from the formula for N = 10000, 10001): '+';  '.join('N = %d: %s'%(N,nstr(v,6)) for N,v in rows))
print('   -(1/3) e^{i pi/4} = %s,   -e^{i pi/4} = %s'%(nstr(-exp(1j*pi/4)/3,6),nstr(-exp(1j*pi/4),6)))
ok=fabs(rows[1][1]+exp(1j*pi/4)/3)<mpf('0.03') and fabs(rows[4][1]+exp(1j*pi/4))<mpf('0.03')
check('at N = 1001 and N = 1000 within 0.03 of -(1/3) e^{i pi/4} and -e^{i pi/4} (the difference is (2/3) N^{-1/2} in modulus)',ok)
print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
