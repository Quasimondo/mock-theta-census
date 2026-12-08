"""Addendum v191: numerical checks of the radial limits of the false theta function Psi and of the divisor series V_e
   at the roots of unity (Lemmas P195 to P197, Theorems 199, 200).
     a_m(q) = (-1)^m q^{m(m+1)/2}/(-q;q)_m,   Psi = sum_{m>=0} a_m = 1 - sum_{j>=0} (-1)^j q^{j+1} (-q;q)_j  (Lemma P181 of v185),
     V_e = 1 + 2 sum_{n>=1} c_n,  c_n = (-1)^n q^{n^2+(e+1)n/2}/(1+q^n).
   Part 1: the three forms of Psi at a point of the disc.     Part 2: even order, Theorem 199 and Lemma P195.
   Part 3: odd order, Lemma P196 and Theorem 200.             Part 4: odd order, Lemma P197 (V_e).
python3 radial.py     about 1 minute; mpmath; writes nothing"""
import time
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, fabs
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
mp.dps=40
def e(x): return exp(2j*pi*x)
def theta(q):                      # sum_n q^{n(3n+1)/2} (1 - q^{2n+1})   (the classical form; used only to evaluate Psi)
    s=mpc(0); n=0
    while True:
        term=q**(n*(3*n+1)//2)*(1-q**(2*n+1)); s+=term
        if fabs(q)**(n*(3*n+1)//2)<mpf(10)**(-mp.dps-5): return s
        n+=1
def by_am(q,mmax):
    s=mpc(0); a=mpc(1)
    for m in range(mmax+1):
        s+=a; a=-a*q**(m+1)/(1+q**(m+1))
    return s
def by_tail(q,jmax):               # 1 - sum_{j<jmax} (-1)^j q^{j+1} (-q;q)_j
    s=mpc(1); P=mpc(1)
    for j in range(jmax):
        s-=(-1)**j*q**(j+1)*P; P*=1+q**(j+1)
    return s
print('Part 1. Three forms of Psi at q = 0.3 + 0.2i and q = -0.5 + 0.1i')
ok=True
for q in (mpc('0.3','0.2'),mpc('-0.5','0.1')):
    a,b,c=theta(q),by_am(q,60),by_tail(q,400); ok=ok and fabs(a-b)<mpf(10)**(-30) and fabs(a-c)<mpf(10)**(-30)
check('sum a_m = 1 - sum (-1)^j q^{j+1} (-q)_j = sum q^{n(3n+1)/2}(1 - q^{2n+1}) to 1e-30',ok)

print('Part 2. Even order N = 2M   [%.0f s]'%(time.time()-T0))
ok1=ok2=ok3=ok4=True
for N in (2,4,6,8,10,12):
    M=N//2
    for h in [h for h in range(1,N) if gcd(h,N)==1][:2]:
        z=e(mpf(h)/N)
        P=[mpc(1)]
        for i in range(1,M): P.append(P[-1]*(1+z**i))
        K1=sum((-1)**i*P[i] for i in range(M)); lim=2*K1
        ok1=ok1 and fabs(lim-(1-z*sum((-z)**i*P[i] for i in range(M))))<mpf(10)**(-30)       # 2K(1) = 1 - zeta K(zeta)
        row=[]
        for t in [mpf(c)/(N*N) for c in ('0.4','0.2','0.1','0.05')]:
            q=z*exp(-t); psi=theta(q)
            d0=fabs(psi-lim)/t
            d1=fabs(psi-by_tail(q,N))/t; d2=fabs(psi-by_tail(q,2*N))/t**2
            row.append((d0,d1,d2))
        ok2=ok2 and row[3][0]<1.3*row[0][0]+1
        ok3=ok3 and row[3][1]<1.3*row[0][1]+1 and row[3][2]<1.3*row[0][2]+1
        if h==1: print('   N = %2d, zeta = e(1/N): limit 2 sum_{i<M} (-1)^i (-zeta;zeta)_i = %s;  |Psi - limit|/t = %s;  |Psi - (1 - sum_{j<N})|/t = %s;  |Psi - (1 - sum_{j<2N})|/t^2 = %s   (t N^2 = 0.4, 0.2, 0.1, 0.05)'%(N,nstr(lim,10),', '.join(nstr(r[0],4) for r in row),', '.join(nstr(r[1],4) for r in row),', '.join(nstr(r[2],4) for r in row)))
check('2K(1) = 1 - zeta K(zeta) at 11 roots of the orders 2, ..., 12',ok1)
check('Psi(zeta e^{-t}) - 2 sum_{i<M} (-1)^i (-zeta;zeta)_i = O(t): the quotient by t does not grow from t = 0.4/N^2 to 0.05/N^2',ok2)
check('Psi - (1 - sum_{j<NJ} (-1)^j q^{j+1} (-q)_j) = O(t^J) for J = 1, 2 (Theorem 199 states O(t^{J-1/2}))',ok3)
rows=[]
for N in (2,6,12):
    z=e(mpf(1)/N); r=[]
    for t in [mpf(c)/(N*N) for c in ('0.4','0.2','0.1','0.05')]:
        q=z*exp(-t); Pj=mpc(1); s=mpf(0); j=0
        while t*j<60:
            if j>=N: s+=exp(-t*j)*fabs(Pj)
            j+=1; Pj*=1+q**j
        r.append(s/t)
    rows.append((N,r)); ok4=ok4 and r[3]<1.3*r[0]+1
for N,r in rows: print('   N = %2d: sum_{j>=N} e^{-tj} |(-q;q)_j| / t at t N^2 = 0.4, 0.2, 0.1, 0.05: %s'%(N,', '.join(nstr(x,4) for x in r)))
check('Lemma P195 with G = N: the tail is O(t^{1/2}); in fact its quotient by t stays bounded',ok4)

print('Part 3. Odd order N   [%.0f s]'%(time.time()-T0))
ok5=ok6=ok7=True
for N in (1,3,5,7,9,15):
    for h in [h for h in range(1,N+1) if gcd(h,N)==1][:2]:
        z=e(mpf(h)/N)
        am=[mpc(1)]
        for m in range(1,2*N): am.append(-am[-1]*z**m/(1+z**m))
        ok5=ok5 and all(fabs(am[m+N]+am[m]/2)<mpf(10)**(-30) for m in range(N))
        lim=mpf(2)/3*sum(am[:N])
        P=[mpc(1)]
        for i in range(1,N): P.append(P[-1]*(1+z**i))
        ok5=ok5 and fabs(lim-mpf(2)/3*sum((-1)**i*P[i] for i in range(N)))<mpf(10)**(-30)
        worst=mpf(0)
        for t in (mpf(1),mpf('0.3'),mpf('0.1'),mpf('0.03'),mpf('0.01'),mpf('0.003'),mpf('0.001'),mpf('0.0001')):
            q=z*exp(-t); a=mpc(1)
            for m in range(0,30*N+1):
                worst=max(worst,fabs(a)*mpf('1.15')**(m//N)); a=-a*q**(m+1)/(1+q**(m+1))
        ok6=ok6 and worst<50
        row=[fabs(theta(z*exp(-t))-lim)/t for t in [mpf(c)/(N*N) for c in ('0.4','0.2','0.1','0.05')]]
        ok7=ok7 and row[3]<1.3*row[0]+1
        if h==1: print('   N = %2d, zeta = e(1/N): limit (2/3) sum_{m<N} a_m(zeta) = %s;  |Psi - limit|/t = %s (t N^2 = 0.4, 0.2, 0.1, 0.05);  max_{t, m <= 30N} |a_m(zeta e^{-t})| 1.15^{[m/N]} = %s'%(N,nstr(lim,10),', '.join(nstr(x,4) for x in row),nstr(worst,4)))
check('a_{m+N} = -a_m/2 at zeta, and (2/3) sum_{m<N} a_m = (2/3) sum_{i<N} (-1)^i (-zeta;zeta)_i',ok5)
check('Lemma P196: |a_m(zeta e^{-t})| <= 50 * 1.15^{-[m/N]} for t = 1, ..., 1e-4, m <= 30N, N = 1, ..., 15',ok6)
check('Theorem 200: Psi(zeta e^{-t}) - (2/3) sum_{m<N} a_m(zeta) = O(t)',ok7)

print('Part 4. V_e at odd order   [%.0f s]'%(time.time()-T0))
mp.dps=25; ok8=True
def Vser(ee,q,t):
    s=mpc(1); n=0
    while True:
        n+=1; term=(-1)**n*q**(n*n+(ee+1)*n//2)/(1+q**n); s+=2*term
        if t*n*n>70: return s
for N in (3,5,9):
    z=e(mpf(1)/N)
    for ee in (-1,1,3,5):
        V0=1+sum((-1)**r*z**(r*r+(ee+1)*r//2)/(1+z**r) for r in range(1,N+1))
        row=[fabs(Vser(ee,z*exp(-t),t)-V0)/sqrt(t) for t in (mpf('1e-3'),mpf('2.5e-4'),mpf('6.25e-5'))]
        ok8=ok8 and row[2]<1.2*row[0]+mpf('0.01')
        if ee in (-1,5): print('   N = %d, e = %2d: V_e° = %s;  |V_e(zeta e^{-t}) - V_e°|/t^{1/2} at t = 1e-3, 2.5e-4, 6.25e-5: %s'%(N,ee,nstr(V0,8),', '.join(nstr(x,3) for x in row)))
check('Lemma P197: V_e(zeta e^{-t}) - V_e°(zeta) = O(t^{1/2}) for e = -1, 1, 3, 5 and N = 3, 5, 9',ok8)
print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
