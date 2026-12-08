"""Addendum v185: the partner sums of v184 as the boundary values of one series; closed forms for the mirror of a saddle;
   the growth of the partner at e(-1/N); the term of d437 of rate 0 (Lemma P179, Lemma P180, Observations M67 to M69).
python3 onefunction.py     about 1.5 minutes; python-flint, mpmath; reads ../../census2/cands2.json and ../v184/partner.py; writes nothing

   Notation of v184.  A saddle sigma of the odd form has the data (m, n), rho = (rho1, rho2), lam, G.  Its summand is
       T(t1, t2; q) = (-1)^{d t1 + e t2} q^{a t1^2 + 2 b t1 t2 + c t2^2 - 2 m t1 - 2 n t2} / ((q;q^2)_{t1+rho1} (q;q^2)_{t2+rho2}),
   for all integers t1, t2, with 1/(q;q^2)_{-k} = (-1)^k q^{-k^2} (q;q^2)_k (k >= 0).
       F(q) = sum over t1, t2 >= 0 (the series Omega of v184);   N(q) = sum over t1, t2 <= -1 (terminates at a root of odd order)."""
import sys, os, math, time
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','v184'))
import partner
from partner import cands, KEYS, phi, tomp, saddles, saddles1, gauss, turns, bulk, edge, leading, poch, the126
from flint import arb, acb, ctx, fmpz_poly, fmpq_poly
from mpmath import mp, mpf, mpc, log, exp, pi, sqrt, nstr, re, im, fabs, arg, matrix, lu_solve, floor
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)

def Tneg(x,s,eta,h):
    """sum of T over t1, t2 <= -1 at a root eta of odd order h, from the continued products"""
    a,b,c,d,e=[x[k] for k in ('a','b','c','d','e')]; m2=int(round(2*s['m'])); n2=int(round(2*s['n'])); r1,r2=s['rho']
    Pq=poch(eta,h+2)
    inv=lambda u: 1/Pq[u] if u>=0 else (-1)**(-u)*eta**(-u*u)*Pq[-u]     # 1/(eta;eta^2)_u
    tot=mpc(0)
    for t1 in range(-1,-h-1,-1):
        for t2 in range(-1,-h-1,-1):
            tot+=(-1)**(d*t1+e*t2)*eta**(a*t1*t1+2*b*t1*t2+c*t2*t2-m2*t1-n2*t2)*inv(t1+r1)*inv(t2+r2)
    return tot

def F_disc(form,lin,sg,rho,num,h,t,T,prec):
    """F(q) at q = e(num/h) e^{-t}: sum over 0 <= t1, t2 < T of sg1^t1 sg2^t2 q^{a t1^2 + 2b t1 t2 + c t2^2 + lin.t}/((q;q^2)_{t1+rho1}(q;q^2)_{t2+rho2})"""
    ctx.prec=prec; a,b,c=form
    lq=acb(-t,2*arb.pi()*num/h); qp=lambda k: (lq*k).exp()
    P=[acb(1)]
    for j in range(T+2): P.append(P[-1]*(1-qp(2*j+1)))
    base2=[sg[1]**t2*qp(c*t2*t2+lin[1]*t2)/P[t2+rho[1]] for t2 in range(T)]
    tot=acb(0)
    for t1 in range(T):
        w=qp(2*b*t1); row=acb(0); pw=acb(1)
        for t2 in range(T):
            row+=base2[t2]*pw; pw*=w
        tot+=sg[0]**t1*qp(a*t1*t1+lin[0]*t1)/P[t1+rho[0]]*row
    return tot
def F_at(form,lin,sg,rho,num,h,ts):
    tf=float(ts); L=math.log(1/tf)
    if h==1 or h%2==0: T=int(60+(60/(min(form[0],form[2])*tf))**0.5); prec=1200
    else: T=int(40+L/(12*tf)+(60/(3*tf))**0.5); prec=int(300+2.2*L*L/(36*tf))
    ctx.prec=prec; t=arb(ts)
    v=F_disc(form,lin,sg,rho,num,h,t,T,prec)
    assert v.rad()<1e-25
    return mpc(mpf(v.real.str(30,radius=False)),mpf(v.imag.str(30,radius=False)))

if __name__=='__main__':
    mp.dps=30
    F=the126(); cls={}
    for x in F: cls.setdefault((x['a'],x['b'],x['c'],x['s1'],x['s2']),[]).append(x)
    print('Part 1. Lemma P179: the mirror of a saddle in closed form (all saddles found for the 12 classes, of every volume)')
    cnt=npos=nzero=0; ok=True; okG=True
    for k in sorted(cls):
        x=cls[k][0]; a,b,c=k[0],k[1],k[2]; so=saddles(x); sf=saddles(x,True)
        for s in so:
            t=[u for u in sf if fabs(u['lx']+s['lx']+2j*pi)<1e-15 and fabs(u['ly']+s['ly']+2j*pi)<1e-15]
            if len(t)!=1: ok=False; continue
            t=t[0]; cnt+=1; r1,r2=s['rho']; q1,q2=1-r1,1-r2
            npos+=re(s['lam'])>1e-9; nzero+=fabs(re(s['lam']))<=1e-9
            mm=-s['m']-(a*r1+b*r2)-((a-1)*q1+b*q2); nn=-s['n']-(b*r1+c*r2)-(b*q1+(c-1)*q2)
            K=a+2*b+c+2*s['m']+2*s['n']-q1-q2
            ok=ok and abs(t['m']-mm)<1e-9 and abs(t['n']-nn)<1e-9 and fabs(s['lam']-t['lam']+1j*pi*K)<1e-22 and t['rho']==(q1,q2)
            for y in cls[k][:3]:
                okG=okG and fabs(gauss(y,s)[0]/gauss(y,t,True)[0]-4*(-1)**(r1+r2))<1e-20
    print('   %d saddles: %d of positive, %d of zero, %d of negative volume'%(cnt,npos,nzero,cnt-npos-nzero))
    check('the mirrored saddle has (m\', n\') = -(m, n) - A rho - (A - 1)(1 - rho) and rho\' = 1 - rho; lam - lam_flat = -pi i K, K = a + 2b + c + 2m + 2n + rho1 + rho2 - 2',ok)
    check('G = 4 (-1)^{rho1+rho2} G_flat (three functions of each class)',okG)

    print('Part 2. Lemma P180: the sum over the negative quadrant, and one formula for both parities')
    ok=True; ok2=True; nn_=0
    for fid in (3711,3734,4201,429,694,3722,681,2829):
        x=cands[fid]; so=saddles(x); sf=saddles(x,True)
        for s in so:
            if re(s['lam'])<-1e-9: continue
            t=[u for u in sf if fabs(u['lx']+s['lx']+2j*pi)<1e-15 and fabs(u['ly']+s['ly']+2j*pi)<1e-15][0]
            r1,r2=s['rho']; K=x['a']+2*x['b']+x['c']+int(round(2*s['m']+2*s['n']))-(1-r1)-(1-r2)
            for h,p in ((1,2),(3,2),(3,4),(5,2),(5,6),(7,4),(9,2)):
                eta=exp(1j*pi*mpf(p)/h); X=mpf(p)/h
                lhs=Tneg(x,s,eta,h); rhs=(-1)**(r1+r2)*eta**K*turns(x,t,p,h,True); nn_+=1
                ok=ok and fabs(lhs-rhs)<1e-18*(1+fabs(rhs))
                ok2=ok2 and fabs(bulk(x,t,p,h)-X*exp(s['lam']*X)*gauss(x,s)[0]*lhs)<1e-18*(1+fabs(bulk(x,t,p,h)))
    print('   %d cases (8 functions, their saddles of volume >= 0, eta = e(p/2h) for (h, p) = (1,2), (3,2), (3,4), (5,2), (5,6), (7,4), (9,2))'%nn_)
    check('sum over t1, t2 <= -1 of T = (-1)^{rho1+rho2} eta^K Omega_flat(eta)',ok)
    check('the term of v184 for p even, 4 X e^{lam_flat X} G_flat Omega_flat(eta), equals X e^{lam X} G times the sum over the negative quadrant',ok2)

    print('Part 3. Observation M67: the series F of d3711 (saddle (m, n) = (-2, -1)) in the disc, q = eta e^{-t}  [%.0f s]'%(time.time()-T0))
    x=cands[3711]; s=[u for u in saddles(x) if (u['m'],u['n'])==(-2,-1)][0]
    form=(3,-1,3); lin=(4,2); sg=(-1,-1); rho=(1,1)
    def limit_table(name,num,h,target,tlist,form=form,lin=lin,sg=sg,rho=rho):
        vals=[F_at(form,lin,sg,rho,num,h,ts) for ts in tlist]
        print('   eta = %s, target %s:'%(name,nstr(target,12)))
        for ts,v in zip(tlist,vals): print('      t = %-9s F = %-34s F - target = %s'%(ts,nstr(v,10),nstr(v-target,4)))
        ex=2*vals[-1]-vals[-2]
        print('      linear extrapolation from the last two: %s, difference from the target %s'%(nstr(ex,10),nstr(fabs(ex-target),3)))
        return vals,ex
    v,ex=limit_table('1',0,1,Tneg(x,s,mpc(1),1),('0.04','0.02','0.01','0.005'))
    check('eta = 1: F -> 1 (the sum over the negative quadrant), extrapolated within 0.001',fabs(ex-1)<1e-3)
    tg=Tneg(x,s,exp(2j*pi/3),3)
    check('the sum over the negative quadrant at e(1/3) is (-7 - sqrt(-3))/2',fabs(tg-mpc(-3.5,-sqrt(mpf(3))/2))<1e-25)
    v,ex=limit_table('e(1/3)',1,3,tg,('0.04','0.02','0.01','0.005','0.0025','0.00125','0.000625'))
    check('e(1/3): the values for t >= 0.01 are far from the limit (differences above 1), for t <= 0.0025 the difference halves with t; extrapolated within 0.001',
          all(fabs(u-tg)>1 for u in v[:3]) and abs(fabs(v[5]-tg)/fabs(v[6]-tg)-2)<0.05 and fabs(ex-tg)<1e-3)
    for name,num,h in (('e(1/5)',1,5),('e(2/5)',2,5)):
        tg=Tneg(x,s,exp(2j*pi*mpf(num)/h),h)
        v,ex=limit_table(name,num,h,tg,('0.005','0.0025','0.00125'))
        check('%s: the differences decrease by more than 3 at each halving of t; the last one is below 1.5'%name,fabs(v[0]-tg)>3*fabs(v[1]-tg)>9*fabs(v[2]-tg) and fabs(v[2]-tg)<1.5)
    for name,num,h in (('-1',1,2),('i',1,4),('e(1/6)',1,6)):
        tg=4*turns(x,s,num,h//2)      # eta = e(num/h) = e(p/2h') with h' = h/2, p = num: the sum of the series at eta
        tl=('0.01','0.0025','0.000625','0.00015625','0.0000390625')
        vals=[F_at(form,lin,sg,rho,num,h,ts) for ts in tl]
        print('   eta = %s (even order), the sum of the series at eta is %s: F - sum = %s for t = %s'%(name,nstr(tg,10),', '.join(nstr(v-tg,3) for v in vals),', '.join(tl)))
        check('      the difference falls by 3.8 to 4 from the fourth to the fifth value (linear in t), and is below 0.01 at the end',3.8<fabs(vals[3]-tg)/fabs(vals[4]-tg)<4.05 and fabs(vals[4]-tg)<0.01)
    # a second function: d4201 = (3,1,3; +,+; -1,-1), saddle (m,n) = (-3,-3)
    y=cands[4201]; s2=[u for u in saddles(y) if (u['m'],u['n'])==(-3,-3)][0]
    v,ex=limit_table('1 (d4201)',0,1,Tneg(y,s2,mpc(1),1),('0.04','0.02','0.01','0.005'),form=(3,1,3),lin=(6,6))
    check('d4201, eta = 1: extrapolated within 0.01 of the sum over the negative quadrant',fabs(ex-Tneg(y,s2,mpc(1),1))<1e-2)

    print('Part 4. Observation M68: the partner of d3711 at eta = e(-1/N)  [%.0f s]'%(time.time()-T0))
    def psi_val(N):
        """sum over the positive quadrant (N even) or over the negative quadrant (N odd) at eta = e(-1/N), in ball arithmetic"""
        a,b,c=3,-1,3; ctx.prec=int(200+3.0*N)
        zp=[(acb(0,-2*k)*acb.pi()/N).exp() for k in range(N)]; E=lambda k_: zp[k_%N]
        if N%2==0:
            h=N//2; P=[acb(1)]
            for j in range(h+1): P.append(P[-1]*(1-E(2*j+1)))
            tot=acb(0)
            for t1 in range(h):
                row=acb(0)
                for t2 in range(h): row+=(-1)**t2*E(c*t2*t2+2*b*t1*t2+2*t2)/P[t2+1]
                tot+=(-1)**t1*E(a*t1*t1+4*t1)/P[t1+1]*row
            return 4*tot
        T=(N-1)//2; P=[acb(1)]
        for j in range(T+1): P.append(P[-1]*(1-E(2*j+1)))
        tot=acb(0)
        for t1 in range(T+1):
            row=acb(0)
            for t2 in range(T+1): row+=E((c-1)*t2*t2+2*b*t1*t2+2*t2)*P[t2]
            tot+=E((a-1)*t1*t1)*P[t1]*row
        return tot*E(-2)
    okp=True
    for N in (9,10,15):
        v=tomp(psi_val(N))
        if N%2: okp=okp and fabs(v-Tneg(x,s,exp(-2j*pi/N),N))<1e-20
        else: okp=okp and fabs(v-4*turns(x,s,-1,N//2))<1e-20
    check('the values agree with the sums of parts 2 and 3 at N = 9, 10, 15',okp)
    V3=mpf('1.0149416064096536250212025542745202860')
    for par in (0,1):
        Ns=[160+par,320+par,640+par]; ys=[log(fabs(tomp(psi_val(N)))) for N in Ns]
        A=matrix(3,3); bb=matrix(3,1)
        for i,N in enumerate(Ns): A[i,0]=N; A[i,1]=log(mpf(N)); A[i,2]=1; bb[i]=ys[i]
        c_,beta,g_=lu_solve(A,bb)
        print('   N = %s: log|psi(e(-1/N))| = c N + beta log N + g with 2 pi c = %s, beta = %s   (the volume of the regular ideal tetrahedron is %s)'%(Ns,nstr(2*pi*c_,8),nstr(beta,5),nstr(V3,10)))
        check('   2 pi c within 0.0002 of 1.0149416, beta within 0.02 of 1',fabs(2*pi*c_-V3)<2e-4 and fabs(beta-1)<0.02)

    print('Part 5. Observation M69 and Lemma P181: the term of rate 0 of d437  [%.0f s]'%(time.time()-T0))
    mp.dps=40
    x=cands[437]
    def ratio(N):
        v=tomp(phi(x,-1,N)); L,u=leading(x,N,1,0.1); return v/L,L
    Ns=[240,280,320,360,400,440]; A=matrix(len(Ns),5); bb=matrix(len(Ns),1)
    for i,N in enumerate(Ns):
        for k in range(5): A[i,k]=mpf(N)**(-k)
        bb[i]=ratio(N)[0]
    cf=lu_solve(A.H*A,A.H*bb); sm=lambda N: sum(cf[k]/mpf(N)**k for k in range(5))
    print('   smooth part of phi/leading from N = 240 ... 440: 1 + (%s)/N + (%s)/N^2 + ...'%(nstr(cf[1],6),nstr(cf[2],5)))
    lam1=[u for u in saddles1(3,1) if re(u['lam'])>0][0]['lam']
    rows={0:[],1:[]}
    for N in list(range(40,113,8))+list(range(41,114,8)):
        r,L=ratio(N); e_=r-sm(N); Z=e_*L*exp(-1j*pi*N/3)/mpf(N)**mpf('1.5')
        L0=leading(x,N,1,0.1501)[0]-L      # the two saddles in two variables of volume 0 (exponents 11 pi i/24, 35 pi i/24), by the formula of v184
        rows[N%2].append((N,e_,Z,Z-L0*exp(-1j*pi*N/3)/mpf(N)**mpf('1.5')))
    for par in (0,1):
        print('   N %s:  N, |phi/leading - smooth part|, the same times e^{Re(lam1) N}/N, Z = (phi - leading * smooth part) e^{-i pi N/3}/N^{3/2}, and Z without the two saddles of volume 0'%('even' if par==0 else 'odd'))
        for N,e_,Z,Z2 in rows[par]: print('      %4d   %-10s  %-8s  %-24s %s'%(N,nstr(fabs(e_),4),nstr(fabs(e_)*exp(re(lam1)*N)/N,4),nstr(Z,5),nstr(Z2,5)))
    ze=[r_[2] for r_ in rows[0][:8]]; zo=[r_[2] for r_ in rows[1][:8]]; ze2=[r_[3] for r_ in rows[0][:8]]; zo2=[r_[3] for r_ in rows[1][:8]]
    me=sum(ze)/8; mo=sum(zo)/8; me2=sum(ze2)/8; mo2=sum(zo2)/8; w=exp(1j*pi/4)
    print('   N <= 96, even N: mean of Z = %s, largest deviation %s; without the saddles of volume 0: mean %s, largest deviation %s;   -2 e^{i pi/4} = %s'%(nstr(me,5),nstr(max(fabs(z-me) for z in ze),3),nstr(me2,5),nstr(max(fabs(z-me2) for z in ze2),3),nstr(-2*w,5)))
    print('   N <= 97, odd N:  mean of Z = %s, largest deviation %s; without the saddles of volume 0: mean %s, largest deviation %s;   (2/3) e^{i pi/4} = %s'%(nstr(mo,5),nstr(max(fabs(z-mo) for z in zo),3),nstr(mo2,5),nstr(max(fabs(z-mo2) for z in zo2),3),nstr(2*w/3,5)))
    check('the remainder is Z N^{3/2} e^{i pi N/3}: for even N the mean of Z is within 0.05 of -2 e^{i pi/4}, for odd N within 0.05 of (2/3) e^{i pi/4}',fabs(me+2*w)<0.05 and fabs(mo-2*w/3)<0.05)
    v5=tomp(phi(x,-5,302)); X5=mpf(302)/5
    print('   h = 5, p = 302: (phi/leading - 1) X = %s with the leading term alone, %s with the two saddles of volume 0 added (large X: 1.90 - 1.97i)'%(nstr((v5/leading(x,302,5,0.1)[0]-1)*X5,4),nstr((v5/leading(x,302,5,0.1501)[0]-1)*X5,4)))
    # the exponent of the saddle x = -1/2 of the first variable (a = 1, sign -1, m = -1/2)
    l=mpc(-log(mpf(2)),-pi); from mpmath import polylog
    lamx=1j/(2*pi)*(l*l/2+polylog(2,mpf(1)/2)+pi**2/12-2j*pi*(-mpf(1)/2)*l)
    print('   the saddle x = -1/2 of the sum in the first variable (l = -log 2 - i pi, m = -1/2): lam = %s; i pi/3 = %s i'%(nstr(lamx,15),nstr(pi/3,15)))
    check('its exponent is i pi/3',fabs(lamx-1j*pi/3)<1e-30)
    # two more functions: d457 (the class of d437) and d681 (class (1, 1, 3; +, +), no sign; leading term also of the Weeks rate)
    print('   two more functions, h = 1: |phi/leading - smooth part| e^{Re(lam1) N}/N')
    def remainder(fid):
        y=cands[fid]
        def rat(N):
            v=tomp(phi(y,-1,N)); L,u=leading(y,N,1,0.1); return v/L,L
        A_=matrix(len(Ns),5); b_=matrix(len(Ns),1)
        for i,N in enumerate(Ns):
            for k in range(5): A_[i,k]=mpf(N)**(-k)
            b_[i]=rat(N)[0]
        c_=lu_solve(A_.H*A_,A_.H*b_); out={0:[],1:[]}
        for N in list(range(40,97,8))+list(range(41,98,8)):
            r,L=rat(N); e_=r-sum(c_[k]/mpf(N)**k for k in range(5))
            out[N%2].append((N,fabs(e_)*exp(re(lam1)*N)/N,e_*L*exp(-1j*pi*N/3)/mpf(N)**mpf('1.5'),fabs(e_)))
        return out
    o457=remainder(457); o681=remainder(681)
    for nm,o in (('d457 (1, -1, 3; -, +; d = e = 1)',o457),('d681 (1, 1, 3; +, +; d = 1, e = -1)',o681)):
        for par in (0,1):
            print('      %s, N %s: %s;  decay rate of the remainder between the first and the last N: %s'%(nm,'even' if par==0 else 'odd',', '.join('%s (N=%d)'%(nstr(t[1],3),t[0]) for t in o[par]),nstr(log(o[par][0][3]/o[par][-1][3])/(o[par][-1][0]-o[par][0][0]),3)))
    ze=sum(t[2] for t in o457[0])/8; zo=sum(t[2] for t in o457[1])/8
    print('      d457: mean of Z = (phi - leading * smooth part) e^{-i pi N/3}/N^{3/2}: %s (N even, largest deviation %s), %s (N odd, largest deviation %s)'%(nstr(ze,4),nstr(max(fabs(t[2]-ze) for t in o457[0]),3),nstr(zo,4),nstr(max(fabs(t[2]-zo) for t in o457[1]),3)))
    check('d457: the same kind of term as d437: the scaled remainder is between 1.2 and 1.7 at even N and between 0.35 and 0.6 at odd N',
          all(1.2<t[1]<1.7 for t in o457[0]) and all(0.35<t[1]<0.6 for t in o457[1]))
    check('d457: the means of Z are within 0.05 of 2 e^{i pi/4} (N even) and -(2/3) e^{i pi/4} (N odd), the opposite of d437',fabs(ze-2*w)<0.05 and fabs(zo+2*w/3)<0.05)
    check('d681, N even: a remainder of the same rate, scaled values between 0.15 and 0.35; N odd: the remainder decays more slowly (rate below 0.11), a correction of the saddle in two variables that is present at odd N only',
          all(0.15<t[1]<0.35 for t in o681[0]) and log(o681[1][0][3]/o681[1][-1][3])/(o681[1][-1][0]-o681[1][0][0])<0.11)
    # Lemma P181 as power series
    M=140
    def ser(c): return fmpq_poly(c)
    def trunc(p): return fmpq_poly([p[i] for i in range(min(M,p.length()))]) if p.length() else fmpq_poly([0])
    one=fmpq_poly([1]); q=fmpq_poly([0,1])
    def qpow(k): return fmpq_poly([0]*k+[1]) if k<M else fmpq_poly([0])
    def inv(p):
        # inverse of a power series with constant term 1, to q^M
        r=fmpq_poly([1])
        while True:
            r2=trunc(r*(fmpq_poly([2])-trunc(p*r)))
            if r2==r: return r
            r=r2
    Pm=[one]
    for k in range(1,M): Pm.append(trunc(Pm[-1]*(one+qpow(k))))
    invP=[inv(p) for p in Pm[:20]]
    f=fmpq_poly([0])
    for m_ in range(0,17):
        for n_ in range(0,12):
            ex_=(m_*m_+m_)//2-m_*n_+(3*n_*n_-n_)//2
            if 0<=ex_<M: f+=(-1)**m_*trunc(qpow(ex_)*trunc(invP[m_]*invP[n_]))
    # a term with m >= 17 has exponent (m^2+m)/2 - m n + (3n^2-n)/2 >= M for all n >= 0 ? minimum over n at n ~ m/3: m^2/3 + ... ; m = 17: 96 > ... checked below
    lowest=min((m_*m_+m_)//2-m_*n_+(3*n_*n_-n_)//2 for m_ in range(17,60) for n_ in range(0,60))
    lowest2=min((m_*m_+m_)//2-m_*n_+(3*n_*n_-n_)//2 for m_ in range(0,60) for n_ in range(12,60))
    Mc=min(lowest,lowest2,M)
    U=fmpq_poly([0])
    for j in range(0,M-1): U+=(-1)**j*trunc(qpow(j+1)*Pm[j])
    V0=one
    for n_ in range(1,13):
        if n_*n_<M: V0+=2*(-1)**n_*trunc(qpow(n_*n_)*inv(one+qpow(n_)))
    E_=fmpq_poly([0])
    for n_ in range(0,12):
        ex_=(3*n_*n_-n_)//2
        if ex_>=M: break
        # B_n = 1 - sum_{j<n} (-1)^j q^{j+1-n} (-q^{1-n};q)_j  (a Laurent polynomial; multiply by q^{n(n+1)/2} to clear the negative powers)
        sh=n_*(n_+1)//2
        Bn=qpow(sh)
        for j in range(n_):
            pr=one
            for i in range(1,j+1): pr=pr*(one+qpow(i-n_)) if i>=n_ else pr*(qpow(n_-i)+one)   # (1 + q^{i-n}) = q^{i-n}(q^{n-i} + 1)
            shift=sum(n_-i for i in range(1,j+1))
            Bn-=(-1)**j*trunc(qpow(sh+j+1-n_-shift)*pr)
        E_+=trunc(qpow(ex_-sh)*trunc(Bn*invP[n_]))        # ex_ - sh = n^2 - n >= 0
    rhs=E_-trunc(U*V0)
    agree=0
    while agree<Mc and f[agree]==rhs[agree]: agree+=1
    print('   d437 = E - U V0 as power series: agreement of the coefficients up to q^%d (computed to q^%d)'%(agree-1,Mc-1))
    check('Lemma P181 holds to q^100 at least',agree>=101)
    print('all checks passed: %s   (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
