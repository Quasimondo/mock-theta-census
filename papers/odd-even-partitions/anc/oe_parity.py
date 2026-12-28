"""Checks for Sections 2 to 5, 7 and 9 of 'The number of odd-even partitions: a parity term governed by the volume of
the ideal tetrahedron', first order.   O(q) = sum_m q^{m(m+1)/2}/(q^2;q^2)_m = sum_n OE(n) q^n,  V = Cl_2(pi/3),
lambda = sqrt(15), t_n = sqrt(V/(4n)).
   Part 1: Lemma 2.1 (the integral formula).                    Part 2: Lemmas 3.1, 4.1 (the product; the circle away from +-1).
   Part 3: Lemma 5.1 (the inequalities for the exponents).      Part 4: Proposition 7.1 and Corollary 7.2, first order.
   Part 5: Theorems 9.1 and 9.2 (J = 1) against exact values of OE(n), with the arc integrals M*(n), W*(n).
python3 oe_parity.py     no arguments; about 6 minutes; mpmath, numpy; writes nothing"""
import time, math
import numpy as np
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, cos, sin, quad, linspace, clsin, polylog, nstr, fabs, re, im, arg
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
mp.dps=30
V=clsin(2,pi/3); LAM=sqrt(15)
def Oser(q):
    """O(q) by its series"""
    s=mpc(1); t=mpc(1); m=0; small=mpf(10)**(-mp.dps-8)
    while True:
        m+=1; t=t*q**m/(1-q**(2*m)); s+=t
        if fabs(t)<small*max(1,fabs(s)) and m>20: return s
def gser(c,tau):
    """g_c(tau) = sum_n c^n e^{-tau n(n+1)/2}/(Q;Q)_n, Q = e^{-2 tau}"""
    Q=exp(-2*tau); s=mpc(1); t=mpc(1); n=0; small=mpf(10)**(-mp.dps-8)
    while True:
        n+=1; t=t*c*exp(-tau*n)/(1-Q**n); s+=t
        if fabs(t)<small*max(1,fabs(s)) and n>20: return s
def qpinv(z,Q):
    p=mpc(1); zz=z
    while fabs(zz)>mpf(10)**(-mp.dps-5): p*=(1-zz); zz*=Q
    return 1/p

print('Part 1. Lemma 2.1: O(e^{-tau}) = (2 pi tau)^{-1/2} int e^{-u^2/(2 tau)}/(e^{-tau/2+iu}; e^{-2 tau})_inf du')
w=mpf(0)
for tau in (mpc('0.3','0.1'),mpc('0.2','-0.5')):
    Q=exp(-2*tau); wd=fabs(tau)/sqrt(re(tau))
    I=quad(lambda u: exp(-u*u/(2*tau))*qpinv(exp(-tau/2+1j*u),Q),linspace(-11*wd,11*wd,45))/sqrt(2*pi*tau)
    d=fabs(I-Oser(exp(-tau))); w=max(w,d); print('   tau = %s: difference %s'%(nstr(tau,3),nstr(d,2)))
check('the integral equals the series to 1e-25 at two points',w<mpf(10)**(-25))
tau=mpc('0.15','0.2'); a=Oser(-exp(-tau)); b=(1+1j)/2*gser(1j,tau)+(1-1j)/2*gser(-1j,tau)
check('O(-e^{-tau}) = (1+i)/2 g_i + (1-i)/2 g_{-i}',fabs(a-b)<mpf(10)**(-25))

print('Part 2. Lemmas 3.1 and 4.1  [%.0f s]'%(time.time()-T0))
mp.dps=20
def Smaj(t,phi_):
    s=mpf(0); m=0
    while True:
        m+=1; term=exp(-m*t/2)/(m*fabs(1-exp(-2*m*t+1j*m*phi_))); s+=term
        if m*t>90: return s
rng=np.random.default_rng(1); ok=True
for _ in range(40):
    t=mpf(float(rng.uniform(0.02,0.2))); ph=mpf(float(rng.uniform(-3.14,3.14))); u=mpf(float(rng.uniform(-3.14,3.14)))
    ok=ok and log(fabs(qpinv(exp(-t/2+1j*u),exp(-2*t+1j*ph))))<=Smaj(t,ph)+mpf(10)**(-12)
check('log |1/(z;Q)_inf| <= S(t, phi) at 40 random points with |z| = e^{-t/2}',ok)
print('   t,  max over the circle outside the two arcs |theta| <= lambda t, |theta - pi| <= lambda t (grid of 800 points) of  t S(t, 2 theta)  and of  t log|O(e^{-t+i theta})|;  pi^2/48 = %s, V/4 = %s'%(nstr(pi**2/48,6),nstr(V/4,6)))
okS=okO=True
for t in (mpf('0.05'),mpf('0.02'),mpf('0.01')):
    ths=[LAM*t+(pi-2*LAM*t)*mpf(i)/800 for i in range(801)]
    mS=max(t*Smaj(t,2*th) for th in ths[::4]); mO=max(t*log(fabs(Oser(exp(-t+1j*th)))) for th in ths)
    bound=pi**2/48+t**mpf('0.5')*(3+3*log(1/t))
    print('      %s   %s   %s    (pi^2/48 + t^{1/2}(3 + 3 log(1/t)) = %s)'%(nstr(t,3),nstr(mS,5),nstr(mO,5),nstr(bound,5)))
    okS=okS and mS<=bound; okO=okO and mO<V/4-mpf('0.05')
check('t S <= pi^2/48 + t^{1/2}(3 + 3 log(1/t)) on these grids',okS)
check('t log|O| stays below V/4 - 0.05 outside the two arcs',okO)
# the expansion of the product: R(z, tau) = log 1/(z;Q) - Li_2(z)/(2 tau) + log(1-z)/2
mp.dps=30; okR=True; rows=[]
for sg in (0,1,-3.8):
    for t in (mpf('0.04'),mpf('0.01')):
        tau=t*(1+1j*sg); Q=exp(-2*tau); mx=mpf(0); mx2=mpf(0)
        for k in range(1,60):
            x=2*pi*k/60; z=exp(-t/2+1j*x)
            R=log(qpinv(z,Q))-polylog(2,z)/(2*tau)+log(1-z)/2
            R=R-2j*pi*round(float(im(R)/(2*pi)))
            mx=max(mx,fabs(R)); mx2=max(mx2,fabs(R)*fabs(1-z)/fabs(tau))
        rows.append((sg,t,mx,mx2)); okR=okR and mx<1 and mx2<1
print('   R(z, tau) on |z| = e^{-t/2}, tau = t(1 + i sigma):  '+';  '.join('sigma = %s, t = %s: max |R| = %s, max |R||1-z|/|tau| = %s'%(sg,nstr(t,2),nstr(a,3),nstr(b,3)) for sg,t,a,b in rows))
check('|R| < 1 and |R| |1 - z| < |tau| at these points',okR)

print('Part 3. Lemma 5.1: the exponents  [%.0f s]'%(time.time()-T0))
Vf=float(V); us=np.linspace(-14,14,56001)
x=np.mod(us+np.pi/2,2*np.pi); ReP=-us**2/2+np.pi**2/12-x*(2*np.pi-x)/8
mp.dps=15
xs=np.linspace(0,2*np.pi,4001); clt=np.array([float(clsin(2,v)) for v in xs]); Cl=np.interp(x,xs,clt)
ImP=Cl/2
check('(a) Re Phi_i(u) <= -(3/8)(u + pi/6)^2 for real u, with equality on [-pi/2, 3 pi/2]',np.all(ReP<=-(3/8)*(us+np.pi/6)**2+1e-9) and np.max(np.abs((ReP+(3/8)*(us+np.pi/6)**2)[(us>-np.pi/2)&(us<1.5*np.pi)]))<1e-9)
check('(a) |Im Phi_i| <= V/2',np.max(np.abs(ImP))<=Vf/2+1e-9)
sup=max(np.max((ReP-s*ImP)/(1+s*s)) for s in np.linspace(0,float(LAM),200))
print('   (b) sup over u and 0 <= s <= lambda of (Re Phi_i - s Im Phi_i)/(1 + s^2) = %.4f;  V/8 = %.4f'%(sup,Vf/8))
check('(b) it is at most V/8',sup<=Vf/8+1e-9)
ph=(1+5**0.5)/2; L=math.log(ph); vs=np.linspace(-12,12,2401)
Li=np.array([complex(polylog(2,np.exp(1j*v)/ph)) for v in vs]); P1=-(vs+1j*L)**2/2+Li/2
okc=True; worst=-9
for s in np.linspace(-1,1,41):
    F=P1.real-s*P1.imag-np.pi**2/20
    bound=np.where(np.abs(vs)<=1,-0.14*vs**2,-0.24)
    okc=okc and np.all(F<=bound+1e-12)
check('(c) on the line Im u = log phi: Re Phi_1 - s Im Phi_1 <= pi^2/20 - 0.14 v^2 (|v| <= 1), <= pi^2/20 - 0.24 (|v| >= 1), for |s| <= 1',okc)
ur=np.linspace(-14,14,56001); xr=np.mod(ur,2*np.pi); Re1=-ur**2/2+np.pi**2/12-xr*(2*np.pi-xr)/8; Im1=np.interp(xr,xs,clt)/2
supd=max(np.max((Re1-s*Im1)/(1+s*s)) for s in np.linspace(1,float(LAM),200))
print('   (d) sup over real u and 1 <= s <= lambda of (Re Phi_1 - s Im Phi_1)/(1 + s^2) = %.4f'%supd)
check('(d) it is at most 0.482 < pi^2/20',supd<=0.482)

print('Part 4. Proposition 7.1: g_i and g_1 in the sector, and Corollary 7.2  [%.0f s]'%(time.time()-T0))
mp.dps=40
c2=sqrt(2/sqrt(mpf(3))); c5=sqrt(2/sqrt(mpf(5))); rows=[]; ok4=True
for sg in (0,0.5,1,2,3.8):
    for t in (mpf('0.04'),mpf('0.02'),mpf('0.01')):
        tau=t*(1+1j*sg); r=gser(1j,tau)*exp(-1j*V/(2*tau))/c2-1; rows.append((sg,t,r)); ok4=ok4 and fabs(r)<0.6*fabs(tau)
print('   g_i(tau) e^{-iV/(2 tau)}/sqrt(2/sqrt 3) - 1 at tau = t(1 + i sigma):')
for sg in (0,0.5,1,2,3.8): print('      sigma = %-4s '%sg+'   '.join('t = %s: %s'%(nstr(t,2),nstr(r,3)) for s_,t,r in rows if s_==sg))
check('it is below 0.6 |tau| in modulus (expected -(17 sqrt 3/216) i tau = -0.136 i tau)',ok4)
ok4b=True
for sg in (-0.5,-1,-2,-3.8):
    for t in (mpf('0.04'),mpf('0.01')):
        ok4b=ok4b and log(fabs(gser(1j,t*(1+1j*sg))))*t<V/8
check('|g_i(tau)| < e^{V/(8t)} for sigma = -0.5, -1, -2, -3.8 and t = 0.04, 0.01',ok4b)
ok4c=True; rows=[]
for sg in (0,0.5,1):
    for t in (mpf('0.04'),mpf('0.01')):
        tau=t*(1+1j*sg); r=Oser(exp(-tau))*exp(-pi**2/(20*tau))/c5-1; rows.append((sg,t,r)); ok4c=ok4c and fabs(r)<0.2*fabs(tau)
print('   O(e^{-tau}) e^{-pi^2/(20 tau)}/sqrt(2/sqrt 5) - 1: '+';  '.join('sigma = %s, t = %s: %s'%(sg,nstr(t,2),nstr(r,3)) for sg,t,r in rows))
check('it is below 0.2 |tau| in modulus (expected -(sqrt 5/40) tau = -0.056 tau)',ok4c)
rows=[]; ok4d=True
mp.dps=80          # the terms of the series are as large as e^{pi^2/(20t)}, the sum is of the size 1
for t in (mpf('0.04'),mpf('0.02'),mpf('0.01'),mpf('0.005')):
    d=Oser(-exp(-t))-2*mpf(3)**mpf('-0.25')*cos(V/(2*t)+pi/4); rows.append((t,d)); ok4d=ok4d and fabs(d)<0.3*t
print('   Corollary 7.2: sum (-1)^n OE(n) e^{-nt} - 2*3^{-1/4} cos(V/(2t) + pi/4): '+';  '.join('t = %s: %s'%(nstr(t,2),nstr(d,3)) for t,d in rows))
check('it is below 0.3 t',ok4d)
mp.dps=40
hh=lambda s_: 1+1j*s_+2/(s_-1j)
check('h(sigma) = 1 + i sigma + 2/(sigma - i): h(1) = 2 + 2i, h\'(1) = 0, h\'\'(1) = -1 + i (differences)',fabs(hh(mpf(1))-(2+2j))<1e-30 and fabs((hh(1+mpf('1e-10'))-hh(1-mpf('1e-10')))/mpf('2e-10'))<1e-15 and fabs((hh(1+mpf('1e-8'))-2*hh(mpf(1))+hh(1-mpf('1e-8')))/mpf('1e-16')-(-1+1j))<1e-6)

print('Part 5. Theorems 9.1 and 9.2 against exact values  [%.0f s]'%(time.time()-T0))
NMAX=1700
coef=[0]*(NMAX+1); P=[0]*(NMAX+1); P[0]=1; m=0
while m*(m+1)//2<=NMAX:
    if m>0:
        for j in range(2*m,NMAX+1): P[j]+=P[j-2*m]
    sh=m*(m+1)//2
    for j in range(sh,NMAX+1): coef[j]+=P[j-sh]
    m+=1
print('   OE(n), n = 0, ..., 15: %s'%coef[:16])
def count(n,least,par):
    # partitions of n into parts of alternating parity, written from the smallest part upwards
    if n==0: return 1
    return sum(count(n-p,p+1,1-par) for p in range(least,n+1) if p%2==par)
brute=[count(n,1,1) for n in range(31)]
check('they are the numbers of partitions of n into parts that alternate in parity with the smallest part odd, counted directly for n <= 30',coef[:31]==brute)
mp.dps=40
C0=c2/sqrt(2*pi)*(V/2)**mpf('0.25')
print('   C0 = sqrt(2/sqrt 3) (V/2)^{1/4}/sqrt(2 pi) = %s'%nstr(C0,12))
def arc(n,sign):
    t=sqrt(V/(4*n)); th=LAM*t; npc=max(8,int(n*2*th/(2*pi))+4)
    f=lambda x: Oser(sign*exp(-t+1j*x))*exp(n*(t-1j*x))
    return quad(f,linspace(-th,th,npc+1),method='gauss-legendre',maxdegree=4)/(2*pi)
okA=okB=okC=True
print('   n,  OE(n),  M(n) (arc at q = 1),  W*(n) (arc at q = -1),  OE - M - (-1)^n W*,  e^{0.9119 sqrt n},  [W*/(C0 n^{-3/4} e^{sqrt(Vn)}) - cos(sqrt(Vn) + 3 pi/8)] sqrt n,  [M 2 sqrt5 n^{3/4} e^{-pi sqrt(n/5)} - 1] sqrt n')
for n in (100,101,400,401,900,901,1600,1601):
    M=re(arc(n,1)); W=re(arc(n,-1)); rem=coef[n]-M-(-1)**n*W
    a=(W/(C0*mpf(n)**mpf('-0.75')*exp(sqrt(V*n)))-cos(sqrt(V*n)+3*pi/8))*sqrt(mpf(n))
    b=(M*2*sqrt(mpf(5))*mpf(n)**mpf('0.75')*exp(-pi*sqrt(mpf(n)/5))-1)*sqrt(mpf(n))
    print('      %5d  %s  %s  %s  %s  %s  %s  %s   [%.0f s]'%(n,nstr(mpf(coef[n]),12),nstr(M,12),nstr(W,10),nstr(rem,4),nstr(exp(mpf('0.9119')*sqrt(mpf(n))),3),nstr(a,4),nstr(b,4),time.time()-T0),flush=True)
    okA=okA and fabs(rem)<exp(mpf('0.9119')*sqrt(mpf(n))) and fabs(rem)<mpf('0.03' if n<400 else '0.001')*C0*mpf(n)**mpf('-0.75')*exp(sqrt(V*n))
    okB=okB and fabs(a)<1; okC=okC and fabs(b)<1
check('|OE - M - (-1)^n W*| < e^{0.9119 sqrt n}, and below 3 per cent of the amplitude C0 n^{-3/4} e^{sqrt(Vn)} at n = 100, 101, below 0.1 per cent from n = 400 on',okA)
check('W* = C0 n^{-3/4} e^{sqrt(Vn)} [cos(sqrt(Vn) + 3 pi/8) + r], |r| < n^{-1/2}',okB)
check('M = e^{pi sqrt(n/5)}/(2 sqrt5 n^{3/4}) (1 + r), |r| < n^{-1/2}',okC)
print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
