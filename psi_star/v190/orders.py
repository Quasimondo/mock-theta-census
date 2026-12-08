"""Addendum v190: numerical checks of the expansions to every order (Lemmas P190 to P194, Theorems 197, 198, Corollary 50).
   O(q) = sum_m q^{m(m+1)/2}/(q^2;q^2)_m = sum_n OE(n) q^n;  g_c(tau) = sum_n c^n e^{-tau n(n+1)/2}/(Q;Q)_n, Q = e^{-2 tau};
   V = Cl_2(pi/3), A0 = pi^2/20, A1 = iV/2, lambda = sqrt 15, t_n = sqrt(V/(4n)).
   Part 1: the coefficients a_j, b_j of the recipe (recipe.py) against those of v45, exactly, j <= 20.
   Part 2: Lemma P191 (the product to every order).         Part 3: Lemma P192 (g_i and g_1 in the sector to the order 5).
   Part 4: Corollary 50 on the radius.                      Part 5: Theorems 197, 198 against exact OE(n) and the arc integral.
python3 orders.py     about 5 minutes; mpmath; imports recipe.py (which imports ../v45/formal.py); writes nothing"""
import time
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, cos, quad, linspace, clsin, polylog, nstr, fabs, re, im, besseli, bernoulli, factorial
import recipe
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
mp.dps=30
JMAX=20
print('Part 1. The coefficients of the recipe (R), exact arithmetic')
a_ex,b_ex=recipe.both(JMAX); old=recipe.formal.points(JMAX)
al=[(Fr(1),Fr(0))]+[(u*2**k,w*2**k) for k,(u,w) in enumerate(old['s = 1'][1],1)]
be=[(Fr(1),Fr(0))]+[(u*2**k,w*2**k) for k,(u,w) in enumerate(old['s = i'][1],1)]
print('   a_1, ..., a_4 = %s'%', '.join(('%s'%u if w==0 else '(%s) sqrt 5'%w) for u,w in a_ex[1:5]))
print('   b_1, ..., b_4 = %s'%', '.join(('%s'%u if w==0 else '(%s) sqrt(-3)'%w) for u,w in b_ex[1:5]))
check('a_j = alpha_j and b_j = beta_j (the coefficients of the formal expansion of v45) for j <= %d, as elements of Q(sqrt 5), Q(sqrt -3)'%JMAX,a_ex==al and b_ex==be)
check('a_j is rational for even j and a rational multiple of sqrt 5 for odd j; b_j likewise with sqrt(-3)',all((w==0) if j%2==0 else (u==0) for j,(u,w) in enumerate(a_ex)) and all((w==0) if j%2==0 else (u==0) for j,(u,w) in enumerate(b_ex)))
def setcoef():
    global A,B,V,A0,A1,LAM,c3,c5
    A=[mpf(u.numerator)/u.denominator+(mpf(w.numerator)/w.denominator)*sqrt(5) for u,w in a_ex]
    B=[mpf(u.numerator)/u.denominator+(mpf(w.numerator)/w.denominator)*sqrt(3)*1j for u,w in b_ex]
    V=clsin(2,pi/3); A0=pi**2/20; A1=1j*V/2; LAM=sqrt(15); c3=sqrt(2/sqrt(mpf(3))); c5=sqrt(2/sqrt(mpf(5)))
setcoef()
def Oser(q):
    s=mpc(1); t=mpc(1); m=0; small=mpf(10)**(-mp.dps-8)
    while True:
        m+=1; t=t*q**m/(1-q**(2*m)); s+=t
        if fabs(t)<small*max(1,fabs(s)) and m>20: return s
def gser(c,tau):
    Q=exp(-2*tau); s=mpc(1); t=mpc(1); n=0; small=mpf(10)**(-mp.dps-8)
    while True:
        n+=1; t=t*c*exp(-tau*n)/(1-Q**n); s+=t
        if fabs(t)<small*max(1,fabs(s)) and n>20: return s

print('Part 2. Lemma P191: log 1/(z;Q)_inf = Li_2(z)/(2 tau) - log(1-z)/2 + sum_{k<K} B_2k (2 tau)^{2k-1} Li_{2-2k}(z)/(2k)! + R_K   [%.0f s]'%(time.time()-T0))
def logqp(z,Q):
    s=mpc(0); zz=z
    while fabs(zz)>mpf(10)**(-mp.dps-5): s-=log(1-zz); zz*=Q
    return s
def Lineg(k,z):          # Li_{-k}(z), k >= 0, as a polynomial in y = z/(1-z)
    p=[Fr(0),Fr(1)]
    for _ in range(k): p=recipe.formal.pdiff(p)
    y=z/(1-z); v=mpc(0)
    for c in reversed(p): v=v*y+mpf(c.numerator)/c.denominator
    return v
def term(k,z,tau): return bernoulli(2*k)*(2*tau)**(2*k-1)/factorial(2*k)*Lineg(2*k-2,z)
ok=True; rows=[]
for z in (exp(1j*pi/3),exp(2j),exp(-1j),exp(1j*pi/3-mpf('0.3')),1/((1+sqrt(5))/2)*exp(mpf('0.7')*1j)):
    for sg in (0,1,mpf('3.8'),-2):
        w=[]
        for K in (1,2,3):
            r=[]
            for t in ((mpf('0.02'),mpf('0.01')) if abs(sg)<3 else (mpf('0.004'),mpf('0.002'))):
                tau=t*(1+1j*sg); RK=logqp(z,exp(-2*tau))-polylog(2,z)/(2*tau)+log(1-z)/2-sum(term(k,z,tau) for k in range(1,K))
                r.append(fabs(RK/term(K,z,tau)-1)/fabs(tau))
            w.append(max(r)); ok=ok and max(r)<60 and r[1]<1.5*r[0]+1e-9
        rows.append((z,sg,w))
print('   |R_K/(the term k = K) - 1|/|tau|, the larger of t = 0.02, 0.01 (t = 0.004, 0.002 for sigma = 3.8), for K = 1, 2, 3:')
for z,sg,w in rows[::4]+rows[1:4]: print('      z = %s, sigma = %s: %s'%(nstr(z,3),nstr(mpf(sg),2),'  '.join(nstr(x,3) for x in w)))
check('R_K = (the term k = K)(1 + O(|tau|)) at 5 points z with |z| <= 1 (three of them on |z| = 1), sigma = 0, 1, 3.8, -2, K = 1, 2, 3',ok)

print('Part 3. Lemma P192: the functions in the sector to the order 5   [%.0f s]'%(time.time()-T0))
mp.dps=70; setcoef()
def part3(fun,coef,sigmas,name):
    ok=True; worst=[mpf(0)]*6
    for sg in sigmas:
        for t in (mpf('0.02'),mpf('0.01')):
            tau=t*(1+1j*mpf(sg)); h=fun(tau)
            for J in range(1,6):
                d=(h-sum(coef[j]*tau**j for j in range(J)))/tau**J/coef[J]-1      # = O(|tau|)
                worst[J]=max(worst[J],fabs(d)/fabs(tau)); ok=ok and fabs(d)<12*fabs(tau)
    print('   %s: max of |(h - sum_{j<J} c_j tau^j)/(c_J tau^J) - 1|/|tau| for J = 1, ..., 5: %s'%(name,'  '.join(nstr(x,3) for x in worst[1:])))
    return ok
ok3a=part3(lambda tau: gser(1j,tau)*exp(-1j*V/(2*tau))/c3,B,(0,'0.5',1,2,'3.8'),'g_i(tau) e^{-iV/(2 tau)}/sqrt(2/sqrt 3), sigma = 0, 0.5, 1, 2, 3.8, t = 0.02, 0.01')
check('g_i = e^{iV/(2 tau)} sqrt(2/sqrt 3) (sum_{j<J} b_j tau^j + b_J tau^J (1 + r)), |r| < 12 |tau|, J = 1, ..., 5',ok3a)
ok3c=part3(lambda tau: Oser(exp(-tau))*exp(-A0/tau)/c5,A,(0,'0.5','-0.5',1,-1),'O(e^{-tau}) e^{-pi^2/(20 tau)}/sqrt(2/sqrt 5), sigma = 0, +-0.5, +-1, t = 0.02, 0.01')
check('g_1 = e^{pi^2/(20 tau)} sqrt(2/sqrt 5) (sum_{j<J} a_j tau^j + a_J tau^J (1 + r)), |r| < 12 |tau|, J = 1, ..., 5',ok3c)

print('Part 4. Corollary 50 on the radius   [%.0f s]'%(time.time()-T0))
mp.dps=110; setcoef(); ok4=True; rows=[]
for t in (mpf('0.04'),mpf('0.02'),mpf('0.01')):
    f=Oser(-exp(-t)); r=[]
    for J in range(1,6):
        d=f-c3*re((1+1j)*exp(1j*V/(2*t))*sum(B[j]*t**j for j in range(J)))
        bound=c3*sqrt(2)*fabs(B[J])*t**J; r.append(re(d)/bound); ok4=ok4 and fabs(d)<1.3*bound
    rows.append((t,r))
for t,r in rows: print('   t = %s: [O(-e^{-t}) - sqrt(2/sqrt 3) Re((1+i) e^{iV/(2t)} sum_{j<J} b_j t^j)]/(sqrt 2 sqrt(2/sqrt 3) |b_J| t^J), J = 1..5: %s'%(nstr(t,2),'  '.join(nstr(x,3) for x in r)))
check('the difference is below 1.3 times the modulus of the next term, J = 1, ..., 5, t = 0.04, 0.02, 0.01',ok4)

print('Part 5. Theorems 197 and 198   [%.0f s]'%(time.time()-T0))
NMAX=6401
coef=[0]*(NMAX+1); P=[0]*(NMAX+1); P[0]=1; m=0
while m*(m+1)//2<=NMAX:
    if m>0:
        for j in range(2*m,NMAX+1): P[j]+=P[j-2*m]
    sh=m*(m+1)//2
    for j in range(sh,NMAX+1): coef[j]+=P[j-sh]
    m+=1
def count(n,least,par):
    if n==0: return 1
    return sum(count(n-p,p+1,1-par) for p in range(least,n+1) if p%2==par)
check('OE(n) = the number of partitions of n into parts that alternate in parity with the smallest part odd, counted directly for n <= 30 (OE(0..15) = %s)'%coef[:16],coef[:31]==[count(n,1,1) for n in range(31)])
mp.dps=60; setcoef()
def Mterm(j,n): return c5*A[j]*(A0/n)**(mpf(j+1)/2)*besseli(j+1,2*sqrt(A0*n))
def Wterm(j,n): return re((1+1j)*c3*B[j]*(A1/n)**(mpf(j+1)/2)*besseli(j+1,2*sqrt(A1*n)))
def MJ(J,n): return sum(Mterm(j,n) for j in range(J))
def WJ(J,n): return sum(Wterm(j,n) for j in range(J))
def amp(n): return c3/sqrt(2*pi)*(V/2)**mpf('0.25')*mpf(n)**mpf('-0.75')*exp(sqrt(V*n))
def arc(n):
    t=sqrt(V/(4*n)); th=LAM*t; npc=2*max(8,int(n*2*th/(2*pi))+4)
    f=lambda x: Oser(exp(-t+1j*x))*exp(n*(t-1j*x))
    v,err=quad(f,linspace(-th,th,npc+1),method='gauss-legendre',maxdegree=5,error=True)
    return re(v)/(2*pi),err/(2*pi)
okM=True; okW=True; Mstar={}
print('   Theorem 198: (M* - M_J)/(the term j = J), M* the arc integral at q = 1 (numerical integration, with its error estimate relative to M*):')
for n in (900,1600,1601):
    M,err=arc(n); Mstar[n]=M; r=[]
    for J in range(1,7):
        x=(M-MJ(J,n))/Mterm(J,n); r.append(x); okM=okM and (fabs(x-1)<mpf('0.03') or (n==900 and J>4)) and err/M<mpf(10)**(-20)
    print('      n = %d: M* = %s (error %s);  J = 1..6: %s;  (M* - M_20)/M* = %s   [%.0f s]'%(n,nstr(M,25),nstr(err/M,2),'  '.join(nstr(x,6) for x in r),nstr((M-MJ(20,n))/M,3),time.time()-T0),flush=True)
check('M* = sum_{j<J} (Bessel terms with a_j) + (the term j = J)(1 + r), |r| < 0.03: J = 1, ..., 4 at n = 900, J = 1, ..., 6 at n = 1600, 1601',okM)
print('   Theorem 197: R = (-1)^n (OE(n) - M) against W_J = Re((1+i) sqrt(2/sqrt 3) sum_{j<J} b_j (A1/n)^{(j+1)/2} I_{j+1}(2 sqrt(A1 n)));')
print('   (R - W_J)/(amp |b_J| (V/2n)^{J/2}), amp = C0 n^{-3/4} e^{sqrt(Vn)}:')
for n in (1600,1601):
    R=(-1)**n*(coef[n]-Mstar[n]); r=[]
    for J in range(1,4):
        x=(R-WJ(J,n))/(amp(n)*fabs(B[J])*(V/(2*n))**(mpf(J)/2)); r.append(x); okW=okW and (fabs(x)<mpf('1.3') or J==3)
    print('      n = %d, M = M* (arc integral): OE = %s, R = %s, R/amp = %s;  J = 1, 2, 3: %s'%(n,nstr(mpf(coef[n]),22),nstr(R,12),nstr(R/amp(n),8),'  '.join(nstr(x,4) for x in r)))
for n in (6400,6401):
    R=(-1)**n*(coef[n]-MJ(20,n)); r=[]
    for J in range(1,11):
        x=(R-WJ(J,n))/(amp(n)*fabs(B[J])*(V/(2*n))**(mpf(J)/2)); r.append(x); okW=okW and fabs(x)<mpf('1.3')
    print('      n = %d, M = M_20 (20 Bessel terms): R = %s, R/amp = %s;  J = 1..10: %s'%(n,nstr(R,14),nstr(R/amp(n),8),'  '.join(nstr(x,4) for x in r)))
    print('         (R - W_14)/amp = %s;  e^{0.912 sqrt n}/amp = %s'%(nstr((R-WJ(14,n))/amp(n),3),nstr(exp(mpf('0.912')*sqrt(mpf(n)))/amp(n),3)))
check('|R - W_J| < 1.3 amp |b_J| (V/2n)^{J/2}: J = 1, 2 at n = 1600, 1601 with the arc integral; J = 1, ..., 10 at n = 6400, 6401 with 20 Bessel terms for M',okW)
print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
