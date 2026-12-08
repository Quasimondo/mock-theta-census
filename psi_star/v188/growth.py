"""Addendum v188: the growth of the coefficients for d3711 = (3, -1, 3; +, +; d = e = -1), whose leading term at e(-1/N) is a
   pair of saddles in two variables (volume 1.414061).
   Part 1: the two power series (leading term, edge term of the Weeks rate) by one linear fit (values_d3711_large.json).
   Part 2: Observation M75: the coefficients of the leading series against the saddle of volume 0.
   Part 3: Observation M76: the coefficients of the edge series against the leading series.
   Part 4: Observation M77: the terms of rate 0 at N = 90, ..., 230.
python3 growth.py     about 3 minutes; python-flint, mpmath, numpy; reads values_d3711_large.json (data.py) and ../../census2/cands2.json;
                      imports fastphi.py and ../v184/partner.py; writes nothing"""
import sys, os, json, time
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','v184'))
import numpy as np
import partner
from partner import cands, saddles, saddles1, gauss, edge
from fastphi import fastphi, strs
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, fabs, matrix, re, im, gamma, log, polylog, findroot
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
x=cands[3711]
mp.dps=210
partner._SAD.clear(); partner._SAD1.clear()
S=saddles(x); lam=S[0]['lam']
sv=[s for s in S if fabs(re(s['lam']))<mpf(10)**(-30)]; lv=sv[0]['lam']; Gs=gauss(x,sv[0])[0]
e2=[u for u in saddles1(3,1) if re(u['lam'])>0][0]; lam2=e2['lam']
A=lam-(lv+1j*pi); AE=lam2-lam+1j*pi

print('Part 1. The two series of d3711 at e(-1/N)')
print('   exponents: lam = %s (two saddles, rho = (1, 1));  lam2 = %s (edge);  lam_sigma = %s (two saddles of volume 0, rho = (1, 0) and (0, 1), x = (%s, %s))'
      %(nstr(lam,15),nstr(lam2,15),nstr(lv,15),nstr(exp(sv[0]['lx']),8),nstr(exp(sv[0]['ly']),8)))
raw=json.load(open(os.path.join(HERE,'values_d3711_large.json')))
dat={int(k):mpc(mpf(v[0]),mpf(v[1])) for k,v in raw.items()}
Ns=sorted(dat); N0=mpf(Ns[0])
def joint(Kc,Kd):
    """phi/(N e^{lam N}) = sum_{k<Kc} c_k N^{-k} + e^{(lam2-lam)N} N^{-1/2} sum_{j<Kd} d_j N^{-j}, least squares in both"""
    M_=matrix(len(Ns),Kc+Kd); bb=matrix(len(Ns),1)
    for i,N in enumerate(Ns):
        r=N0/N; t=mpf(1)
        for k in range(Kc): M_[i,k]=t; t*=r
        t=exp((lam2-lam)*(N-N0))*sqrt(r)
        for j in range(Kd): M_[i,Kc+j]=t; t*=r
        bb[i]=dat[N]/(N*exp(lam*N))
    mp.dps=1000
    sol=mp.qr_solve(M_,bb)[0]
    mp.dps=210
    cf=[sol[k]*N0**k for k in range(Kc)]
    df=[sol[Kc+j]*N0**j*sqrt(N0)/exp((lam2-lam)*N0) for j in range(Kd)]
    res=max(fabs(sum(cf[k]/mpf(N)**k for k in range(Kc))+exp((lam2-lam)*N)/sqrt(mpf(N))*sum(df[j]/mpf(N)**j for j in range(Kd))-bb[i]) for i,N in enumerate(Ns))
    return cf,df,res
cf,df2,res1=joint(70,56)
print('   %d values, N = %d, ..., %d, both parities; 70 coefficients c_k and 56 coefficients d_j: largest residual %s  [%.0f s]'%(len(Ns),Ns[0],Ns[-1],nstr(res1,3),time.time()-T0),flush=True)
cf2,df,res2=joint(70,32)
print('   the same with 70 and 32 coefficients: largest residual %s  [%.0f s]'%(nstr(res2,3),time.time()-T0),flush=True)
mp.dps=60
cf=[mpc(c) for c in cf]; df=[mpc(d) for d in df]; cf2=[mpc(c) for c in cf2]; df2=[mpc(d) for d in df2]
partner._SAD.clear(); partner._SAD1.clear()
co=sum(edge(x,401,1,var,[u for u in saddles1(3,1) if re(u['lam'])>0][0]) for var in (0,1))/(sqrt(mpf(401))*exp(lam2*401))
G0=gauss(x,saddles(x)[0])[0]
print('   c0 = %s (2G = %s);  c1/c0 = %s;  d0 = %s (edge formula of v184, N = 401: %s);  d1/d0 = %s'%(nstr(cf[0],22),nstr(2*G0,22),nstr(cf[1]/cf[0],16),nstr(df[0],18),nstr(co,18),nstr(df[1]/df[0],12)))
agc=max(k for k in range(70) if all(fabs(cf[i]/cf2[i]-1)<1e-6 for i in range(k+1)))
agd=max(j for j in range(32) if all(fabs(df[i]/df2[i]-1)<1e-6 for i in range(j+1)))
print('   the two fits agree to 1e-6 for c_k up to k = %d and for d_j up to j = %d;  used below: c_k from the first fit (k < 50), d_j from the second (j < 23); the quotients of parts 2 and 3 show how far each is reliable'%(agc,agd))
check('one pair of series fits both parities: residual below 1e-140 (relative to the leading term)',res1<mpf(10)**(-140) and res2<mpf(10)**(-140))
check('c0 = 2G and d0 = the constant of the edge term of v184, to 25 and 15 digits',fabs(cf[0]/(2*G0)-1)<mpf(10)**(-25) and fabs(df[0]/co-1)<mpf(10)**(-15))
check('c1/c0 = -0.601105031 + 0.032017586 i (v184)',fabs(cf[1]/cf[0]-mpc('-0.601105031','0.032017586'))<2e-9)

print('Part 2. Observation M75: the leading series and the saddle of volume 0  [%.0f s]'%(time.time()-T0))
print('   A = lam - lam_sigma - i pi = %s, |A| = %s;  2 G_sigma = %s'%(nstr(A,15),nstr(fabs(A),10),nstr(2*Gs,15)))
rt=[(k,cf[k+1]/cf[k]*A-k) for k in (12,20,28,36,44,50)]
print('   c_{k+1} A/c_k - k: '+', '.join('%s (k = %d)'%(nstr(v,3),k) for k,v in rt))
check('c_{k+1} A/c_k - k tends to 0: modulus below 0.012 at k = 20 and below 0.005 at k = 44, 50 (so the power is Gamma(k), the term has the power N)',
      fabs(rt[1][1])<0.012 and fabs(rt[4][1])<0.005 and fabs(rt[5][1])<0.005)
def red(z): return z-2j*pi*round(float(im(z)/(2*pi)))
dE=fabs(red(lam-lam2-1j*pi)); dEc=fabs(red(lam-(-re(lam2)+1j*im(lam2))-1j*pi)); dC=2*re(lam)
print('   distances of other exponents from lam (modulo 2 pi i): the edge term, lam2 + i pi: %s;  the edge term with the opposite real part, -Re lam2 + i Im lam2 + i pi: %s;  the saddle with the opposite real part: %s'
      %(nstr(dE,6),nstr(dEc,6),nstr(dC,6)))
outX=[]
for klo,khi,nu in ((20,50,3),(24,50,4)):
    ks=list(range(klo,khi)); M_=matrix(len(ks),nu+1); b=matrix(len(ks),1)
    for i,k in enumerate(ks):
        g=mpf(1)
        for j in range(nu+1): M_[i,j]=g; g=g*A/(k-1-j)
        b[i]=cf[k]/(gamma(k)*A**(-k))
    X=mp.qr_solve(M_,b)[0]; rs=max(fabs((M_*X)[i]-b[i]) for i in range(len(ks)))
    outX.append((2j*pi*X[0]/(2*Gs),X[1]/X[0],rs))
    print('   c_k A^k/Gamma(k) = X (1 + u1 A/(k-1) + ... + u%d A^%d/((k-1)...(k-%d))), k = %d, ..., %d:  2 pi i X/(2 G_sigma) = %s,  u1 = %s,  largest residual %s (relative to X: %s)'
          %(nu,nu,nu,klo,khi-1,nstr(outX[-1][0],12),nstr(outX[-1][1],6),nstr(rs,3),nstr(rs/fabs(X[0]),3)))
u1=outX[1][1]
check('2 pi i X = 2 G_sigma to 5e-6 in both fits',all(fabs(o[0]-1)<5e-6 for o in outX))
print('   a second singularity at the distance D with the relative amplitude eps would add about eps (|A|/D)^k: (|A|/D)^49 = %s, %s, %s for D = %s, %s, %s'
      %(nstr((fabs(A)/dE)**49,3),nstr((fabs(A)/dEc)**49,3),nstr((fabs(A)/dC)**49,3),nstr(dE,4),nstr(dEc,4),nstr(dC,4)))
check('the fit with four corrections leaves a residual below 5e-8 of X for k = 24, ..., 49; so the edge term (distance 0.2228, nearer than A) is not a singularity of the leading series',
      outX[1][2]<5e-8*fabs(2*Gs/(2*pi)) and dE<fabs(A) and (fabs(A)/dE)**49>1e12)

print('Part 3. Observation M76: the edge series and the leading series  [%.0f s]'%(time.time()-T0))
print('   A_E = lam2 - lam + i pi = %s, |A_E| = %s'%(nstr(AE,15),nstr(fabs(AE),10)))
rd=[(j,df[j+1]/df[j]*AE-j) for j in (8,12,16,18,20)]
print('   d_{j+1} A_E/d_j - j: '+', '.join('%s (j = %d)'%(nstr(v,3),j) for j,v in rd))
check('d_{j+1} A_E/d_j - j tends to 1/2: within 0.03 at j = 16, 18, 20 (the leading term is larger than the edge term by N^{1/2})',all(fabs(v-0.5)<0.03 for j,v in rd[2:]))
SJ={}
for I in (1,2,4,8):
    SJ[I]=[2j*pi*df[j]/sum(cf[i]*gamma(j+mpf(1)/2-i)/AE**(j+mpf(1)/2-i) for i in range(I)) for j in (10,13,16,19,22)]
    print('   2 pi i d_j / sum_{i<%d} c_i Gamma(j+1/2-i)/A_E^{j+1/2-i} at j = 10, 13, 16, 19, 22: %s'%(I,', '.join(nstr(v,8) for v in SJ[I])))
check('the quotient is -1 to 1e-3 at j = 16, 19, 22 and to 2e-5 at j = 22 with four or eight terms of the leading series; with one term it is off by 6e-3 to 1e-2',
      all(fabs(v+1)<1e-3 for I in (4,8) for v in SJ[I][2:]) and all(fabs(SJ[I][4]+1)<2e-5 for I in (4,8)) and all(5e-3<fabs(v+1)<1.1e-2 for v in SJ[1][2:]))

print('Part 4. Observation M77: the terms of rate 0, N = 90, ..., 230  [%.0f s]'%(time.time()-T0))
mp.dps=80
def cut(co,N,kmax):
    t=[co[k]/mpf(N)**k for k in range(kmax)]
    ks=min(range(3,kmax),key=lambda k: fabs(t[k]))
    return sum(t[:ks]),fabs(t[ks])
T3={}; errG=errE=mpf(0)
for N in range(90,231):
    v=fastphi(x,-1,N,80); v=mpc(mpf(v.real.str(85,radius=False)),mpf(v.imag.str(85,radius=False)))
    g,ge=cut(cf,N,50); e_,ee=cut(df,N,21)
    T3[N]=complex(v-N*exp(lam*N)*g-sqrt(mpf(N))*exp(lam2*N)*e_)
    errG=max(errG,N*exp(re(lam)*N)*ge); errE=max(errE,sqrt(mpf(N))*exp(re(lam2)*N)*ee)
print('   T3 = phi - G - E with both series cut at their smallest term (50 and 21 coefficients); the smallest terms are below %s (G) and %s (E) in absolute value; |T3|/N is between %s and %s'
      %(nstr(errG,2),nstr(errE,2),nstr(mpf(min(abs(T3[N])/N for N in T3)),3),nstr(mpf(max(abs(T3[N])/N for N in T3)),3)))
ph=(1+5**0.5)/2; L=np.log(ph)
# the saddles on the lines arg x = 0 and arg x = -pi: x1 = x2 = phi and x1 = x2 = -1/phi
mp.dps=30
def expo(l,m): return 1j*(2*l*l+2*polylog(2,-exp(l))+pi**2/6-2j*pi*2*m*l)/(2*pi)
lg=expo(mpc(-log((1+sqrt(5))/2),-pi),-1); lp=expo(log((1+sqrt(5))/2),0)
print('   saddle x1 = x2 = -1/phi (l = -log phi - i pi, m = n = -1): lam = %s;  71 pi/60 = %s'%(nstr(lg,15),nstr(71*pi/60,15)))
print('   saddle x1 = x2 = phi (l = log phi, m = n = 0): lam = %s;  -pi/60 = %s'%(nstr(lp,15),nstr(-pi/60,15)))
check('their exponents are 71 pi i/60 and -i pi/60',fabs(lg-71j*pi/60)<1e-25 and fabs(lp+1j*pi/60)<1e-25)
Gg=2j*ph**3/np.sqrt((ph**2+1)*(ph**2+3)); Gp=-2j/(ph**3*np.sqrt((2-1/ph)*(4-1/ph)))
Cv182=np.pi*ph/np.sqrt((1+ph**-2)*(3+ph**-2))
yr=float(findroot(lambda t: t**3-t-1,1.32)); te=float((3*log(yr)**2/2+polylog(2,-yr)+pi**2/12)/(2*pi)); H1=3-yr/(1+yr)
Dr=2*yr**-0.5*np.sqrt(2)/(np.sqrt(1+yr)*np.sqrt(H1))*np.exp(-0.25j*np.pi)/(1-1/(2*yr))
G4=4*complex(Gs); lvf=float(im(lv))
print('   G(-1/phi) = 2 i phi^3/sqrt((phi^2+1)(phi^2+3)) = %s;  G(phi) = -2 i/(phi^3 sqrt((1+s)(3+s))) = %s, s = phi^-2;  4 G_sigma = %s'%(np.round(Gg,6),np.round(Gp,6),np.round(G4,6)))
print('   2 pi i G(phi) = %.9f;  4 C/phi^4 = %.9f with C = pi phi/sqrt((1+s)(3+s)) = %.9f, the constant of d1152 at q = 1 (v182)'%((2j*np.pi*Gp).real,4*Cv182/ph**4,Cv182))
check('2 pi i G(phi) = 4 C/phi^4',abs(2j*np.pi*Gp-4*Cv182/ph**4)<1e-12)
print('   real root y = %.10f of y^3 = y + 1: exponent i theta, theta = %.10f;  D = 2 y^{-1/2} sqrt2/(sqrt(1+y) sqrt(i H1) (1 - 1/(2y))) = %s'%(yr,te,np.round(Dr,5)))
tg=71*np.pi/60; t0=-np.pi/60
cols=[lambda N: N*np.exp(1j*tg*N), lambda N: np.exp(1j*tg*N), lambda N: N*np.exp(1j*lvf*N), lambda N: np.exp(1j*lvf*N), lambda N: N*np.exp(1j*t0*N), lambda N: np.exp(1j*t0*N),
      lambda N: np.sqrt(N)*np.exp(1j*te*N), lambda N: np.exp(1j*te*N)/np.sqrt(N), lambda N: 1.0+0*N]
names=['N e^{71 pi i N/60}','e^{71 pi i N/60}','N e^{lam_sigma N}','e^{lam_sigma N}','N e^{-i pi N/60}','e^{-i pi N/60}','N^{1/2} e^{i theta N}','N^{-1/2} e^{i theta N}','1']
ok1=ok2=ok3=ok4=ok5=ok6=True
for par in (0,1):
    for lo,hi in ((90,200),(100,220),(120,230)):
        NN=np.array([N for N in range(lo,hi+1) if N%2==par],dtype=float); yv=np.array([T3[int(N)] for N in NN])
        Mm=np.array([[c(N) for c in cols] for N in NN]); sol=np.linalg.lstsq(Mm,yv,rcond=None)[0]; r=yv-Mm@sol; mx=np.max(np.abs(r))
        print('   N %s, %d, ..., %d: largest residual %.3f;  '%('even' if par==0 else 'odd',NN[0],NN[-1],mx)+';  '.join('%s: %s'%(nm,np.round(s,4)) for nm,s in zip(names,sol)))
        ok1=ok1 and abs(sol[0]-Gg)<0.001
        ok2=ok2 and (abs(sol[2]-G4)<0.001 if par==1 else abs(sol[2])<0.001)
        ok3=ok3 and abs(sol[4]-Gp)<0.004
        ok4=ok4 and abs(sol[6]+(-1)**int(NN[0])*Dr)<0.25
        ok5=ok5 and mx<0.25
        if par==1: ok6=ok6 and abs(sol[3]/sol[2]-complex(u1))<0.03
check('the coefficient of N e^{71 pi i N/60} is G(-1/phi) to 0.001, at both parities',ok1)
check('the coefficient of N e^{lam_sigma N} is 4 G_sigma to 0.001 at odd N and below 0.001 at even N',ok2)
check('the coefficient of N e^{-i pi N/60} is G(phi) to 0.004, at both parities',ok3)
check('the coefficient of N^{1/2} e^{i theta N} is -(-1)^N D to 0.25 (D has the modulus 1.66)',ok4)
check('the nine terms leave a residual below 0.25 (T3 is of the size N)',ok5)
check('odd N: the first correction of the term of the saddle of volume 0 is 1 + u/N with u within 0.03 of the u1 = %s found from the growth of the c_k'%nstr(u1,4),ok6)
print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
