"""Addendum v184: the limit values phi(-h/p) of the 126 census functions with two factors 1/(-q) and odd quadratic
   coefficients (Corollary 44 of v179), as p grows with h fixed: saddle terms whose coefficients are finite sums at the
   root of unity eta = e(p/2h) (Observations M63 to M66).
python3 partner.py     about 2.5 minutes; python-flint, mpmath; reads ../../census2/cands2.json and values_d3711.json
                       (written by values.py); writes nothing

   f = sum s1^m s2^n q^{(a m^2 + d m)/2 + b m n + (c n^2 + e n)/2} / ((-q)_m (-q)_n),  a, c, d, e odd.
   phi(h/N) is the radial limit of f at e(h/N):
     N odd  (Theorem 156 of v165):  pref * sum_{r,s<N} s1^r s2^s z^{Q(r,s)} / ((-z;z)_r (-z;z)_s),  pref = 1/((1-s1/2)(1-s2/2)),
     N even (Theorem 184 of v179):  4 * sum_{j,j'=1}^{N/2} s1^j s2^j' z^{Qf(j,j')} (-z;z)_{j-1} (-z;z)_{j'-1},
            Qf(j,j') = ((a-1) j^2 - (d-1) j)/2 + b j j' + ((c-1) j'^2 - (e-1) j')/2.

   X = p/h, z = e(-1/X), eta = e(X/2).  A saddle of the odd form: l1 = log x1, l2 = log x2 with -2 pi < Im l < 0,
       a l1 + b l2 - Log(1+x1) = 2 pi i m,   b l1 + c l2 - Log(1+x2) = 2 pi i n,     m in Z + (1-s1)/4, n in Z + (1-s2)/4,
       lam = (i/2 pi) (a l1^2/2 + b l1 l2 + c l2^2/2 + Li2(-x1) + Li2(-x2) + pi^2/6 - 2 pi i (m l1 + n l2)),
       rho_i = 1 if -Im l_i > pi, else 0,
       G = x1^{d/2} x2^{e/2} * 2 / (sqrt(1+x1) sqrt(1+x2) sqrt(mu1) sqrt(mu2)),  mu the eigenvalues of i H,
       H = [[a - x1/(1+x1), b], [b, c - x2/(1+x2)]],
       W(X) = sum_{t1,t2=0}^{h-1} (-1)^{d t1 + e t2} eta^{a t1^2 + 2 b t1 t2 + c t2^2 - 2 m t1 - 2 n t2}
                                   / ((eta;eta^2)_{t1+rho1} (eta;eta^2)_{t2+rho2}),
       term of phi(-h/p), p odd:   pref * X * e^{lam X} * G * W(X).
   Even form: a, c -> a-1, c-1, Log and Li2 with the opposite sign, G = x1^{-(d-1)/2} x2^{-(e-1)/2} / (2 sqrt(1+x1) ...),
       W(X) = sum_{t_i=0}^{(h-1)/2-rho_i} eta^{(a-1) t1^2 + 2 b t1 t2 + (c-1) t2^2 - 2 m t1 - 2 n t2} (eta;eta^2)_{t1+rho1} (eta;eta^2)_{t2+rho2},
       term of phi(-h/p), p even:  4 * X * e^{lam X} * G * W(X).
   Edge terms (one variable stays bounded, the other has a saddle in one variable): function edge below."""
import json, os, sys, cmath, math, time
from flint import arb, acb, ctx
from mpmath import mp, mpf, mpc, log, exp, pi, polylog, sqrt, nstr, floor, re, im, fabs, arg, matrix, lu_solve
T0=time.time()
HERE=os.path.dirname(os.path.abspath(__file__))
cands={x['id']:x for x in json.load(open(os.path.join(HERE,'..','..','census2','cands2.json')))}
CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
KEYS=('a','b','c','d','e','s1','s2')
def the126():
    return sorted((x for x in cands.values() if x.get('f1')=='1/(-q)' and x.get('f2')=='1/(-q)' and x.get('cp','')==''
                   and x['a']%2==1 and x['c']%2==1),key=lambda x:x['id'])

# ---------------------------------------------------------------- exact values
def phi(x,h,N):
    """the limit value at e(h/N), ball arithmetic"""
    a,b,c,d,e,s1,s2=[x[k] for k in KEYS]
    h%=N; ctx.prec=int(128+2.4*N)
    zp=[(acb(0,2*h*k)*acb.pi()/N).exp() for k in range(N)]
    if N%2==1:
        P=[acb(1)]
        for r in range(1,N): P.append(P[-1]*(1+zp[r]))
        A=[s1**r/P[r] for r in range(N)]; B=[s2**s/P[s] for s in range(N)]
        tot=acb(0)
        for r in range(N):
            row=acb(0)
            for s in range(N): row+=B[s]*zp[((c*s*s+e*s)//2+b*r*s)%N]
            tot+=A[r]*zp[((a*r*r+d*r)//2)%N]*row
        return tot/((1-arb(s1)/2)*(1-arb(s2)/2))
    M=N//2; P=[acb(1)]
    for j in range(1,M): P.append(P[-1]*(1+zp[j]))
    tot=acb(0)
    for j in range(1,M+1):
        row=acb(0)
        for jp in range(1,M+1): row+=s2**jp*zp[(b*j*jp+((c-1)*jp*jp-(e-1)*jp)//2)%N]*P[jp-1]
        tot+=s1**j*zp[(((a-1)*j*j-(d-1)*j)//2)%N]*P[j-1]*row
    return 4*tot
def tomp(v):
    assert v.rad()<abs(v).mid()*arb(10)**(-30)
    return mpc(mpf(v.real.str(40,radius=False)),mpf(v.imag.str(40,radius=False)))

# ---------------------------------------------------------------- saddles
_SAD={}
def saddles(x,flat=False):
    """saddles in two variables of the class of x (odd form, or even form if flat), sorted by Re lam"""
    a,b,c,s1,s2=x['a'],x['b'],x['c'],x['s1'],x['s2']
    key=(a,b,c,s1,s2,flat)
    if key in _SAD: return _SAD[key]
    sg=-1 if flat else 1; A_,C_=(a-1,c-1) if flat else (a,c)
    def newton(lx,ly,m,n,ex,lg,PI,steps,tol=1e-13):
        for _ in range(steps):
            X=ex(lx);Y=ex(ly)
            f1=A_*lx+b*ly-sg*lg(1+X)-2j*PI*m; f2=b*lx+C_*ly-sg*lg(1+Y)-2j*PI*n
            j11=A_-sg*X/(1+X); j22=C_-sg*Y/(1+Y); det=j11*j22-b*b
            dx=(f1*j22-b*f2)/det; dy=(j11*f2-b*f1)/det
            lx-=dx; ly-=dy
            if abs(dx)+abs(dy)<tol: return lx,ly,True
            if abs(lx)+abs(ly)>80: break
        return lx,ly,tol==0
    hm=0.5 if s1==-1 else 0.0; hn=0.5 if s2==-1 else 0.0
    found={}
    for mi in range(-5,6):
      for ni in range(-5,6):
        m=mi+hm; n=ni+hn
        for i in range(10):
          for j in range(10):
            for iu in (-0.8,0,0.8):
              for iv in (-0.8,0,0.8):
                try: lx,ly,ok=newton(complex(iu,-0.31-0.6*i),complex(iv,-0.31-0.6*j),m,n,cmath.exp,cmath.log,math.pi,50)
                except (ZeroDivisionError,OverflowError,ValueError): continue
                if not ok: continue
                if not (-2*math.pi+1e-7<lx.imag<-1e-7 and -2*math.pi+1e-7<ly.imag<-1e-7): continue
                if abs(lx.imag+math.pi)<1e-7 or abs(ly.imag+math.pi)<1e-7: continue
                found[(m,n,round(lx.real,6),round(lx.imag,6),round(ly.real,6),round(ly.imag,6))]=(lx,ly)
    out=[]
    for (m,n,*_),(lx,ly) in found.items():
        lx,ly,_=newton(mpc(lx),mpc(ly),m,n,exp,log,pi,6,0)
        X=exp(lx);Y=exp(ly)
        Phi=A_*lx**2/2+b*lx*ly+C_*ly**2/2+sg*(polylog(2,-X)+polylog(2,-Y)+pi**2/6)-2j*pi*(m*lx+n*ly)
        out.append(dict(m=m,n=n,lx=lx,ly=ly,lam=1j*Phi/(2*pi),rho=(1 if -im(lx)>pi else 0,1 if -im(ly)>pi else 0)))
    out.sort(key=lambda s:(-float(re(s['lam'])),float(im(s['lx']))))
    _SAD[key]=out
    return out
def gauss(x,s,flat=False):
    """G of the header, and the real parts of the eigenvalues of i H"""
    a,b,c,d,e=x['a'],x['b'],x['c'],x['d'],x['e']
    lx,ly=s['lx'],s['ly']; X=exp(lx);Y=exp(ly)
    if not flat:
        H=matrix([[a-X/(1+X),b],[b,c-Y/(1+Y)]]); g=exp(d*lx/2+e*ly/2)*2/(sqrt(1+X)*sqrt(1+Y))
    else:
        H=matrix([[a-1+X/(1+X),b],[b,c-1+Y/(1+Y)]]); g=exp(-(d-1)*lx/2-(e-1)*ly/2)/(2*sqrt(1+X)*sqrt(1+Y))
    tr=1j*(H[0,0]+H[1,1]); dt=-(H[0,0]*H[1,1]-H[0,1]*H[1,0]); w=sqrt(tr*tr-4*dt)   # eigenvalues of i H
    ev=[(tr+w)/2,(tr-w)/2]
    return g/(sqrt(ev[0])*sqrt(ev[1])), [re(v) for v in ev]
def poch(eta,n):
    """[(eta;eta^2)_0, ..., (eta;eta^2)_n]"""
    P=[mpc(1)]
    for j in range(n): P.append(P[-1]*(1-eta**(2*j+1)))
    return P
def turns(x,s,p,h,flat=False):
    """W(X) of the header"""
    a,b,c,d,e=x['a'],x['b'],x['c'],x['d'],x['e']
    eta=exp(1j*pi*mpf(p)/h); m2=int(round(2*s['m'])); n2=int(round(2*s['n'])); r1,r2=s['rho']
    if not flat:
        Pq=poch(eta,h+1)
        return sum((-1)**(d*t1+e*t2)*eta**(a*t1*t1+2*b*t1*t2+c*t2*t2-m2*t1-n2*t2)/(Pq[t1+r1]*Pq[t2+r2])
                   for t1 in range(h) for t2 in range(h))
    T=(h-1)//2; Pq=poch(eta,T+2)
    return sum((eta**((a-1)*t1*t1+2*b*t1*t2+(c-1)*t2*t2-m2*t1-n2*t2)*Pq[t1+r1]*Pq[t2+r2]
                for t1 in range(T+1-r1) for t2 in range(T+1-r2)),mpc(0))
def bulk(x,s,p,h):
    """the term of the saddle s (of the form that belongs to the parity of p) in phi(-h/p)"""
    X=mpf(p)/h
    if p%2==1: return X*exp(s['lam']*X)*gauss(x,s)[0]*turns(x,s,p,h)/((1-mpf(x['s1'])/2)*(1-mpf(x['s2'])/2))
    return 4*X*exp(s['lam']*X)*gauss(x,s,True)[0]*turns(x,s,p,h,True)

_SAD1={}
def saddles1(coef,sgn,flat=False):
    """saddles of the sum in one variable: coef l - Log(1+y) = 2 pi i n (odd form), (coef-1) l + Log(1+y) = 2 pi i n (even form)"""
    key=(coef,sgn,flat)
    if key in _SAD1: return _SAD1[key]
    sg=-1 if flat else 1; C_=coef-1 if flat else coef
    hn=0.5 if sgn==-1 else 0.0; found={}
    for ni in range(-6,7):
        n=ni+hn
        for j in range(25):
            for iv in (-1.2,-0.6,0,0.6,1.2):
                ly=complex(iv,-0.13-0.25*j); ok=False
                try:
                    for _ in range(80):
                        Y=cmath.exp(ly); dy=(C_*ly-sg*cmath.log(1+Y)-2j*math.pi*n)/(C_-sg*Y/(1+Y)); ly-=dy
                        if abs(dy)<1e-13: ok=True; break
                        if abs(ly)>80: break
                except (ZeroDivisionError,OverflowError,ValueError): continue
                if not ok or not (-2*math.pi+1e-7<ly.imag<-1e-7) or abs(ly.imag+math.pi)<1e-7: continue
                found[(n,round(ly.real,6),round(ly.imag,6))]=ly
    out=[]
    for (n,*_),ly in found.items():
        ly=mpc(ly)
        for _ in range(7):
            Y=exp(ly); ly-=(C_*ly-sg*log(1+Y)-2j*pi*n)/(C_-sg*Y/(1+Y))
        Y=exp(ly); Phi=C_*ly**2/2+sg*(polylog(2,-Y)+pi**2/12)-2j*pi*n*ly
        out.append(dict(n=n,ly=ly,lam=1j*Phi/(2*pi),rho=1 if -im(ly)>pi else 0))
    out.sort(key=lambda s:-float(re(s['lam'])))
    _SAD1[key]=out
    return out
def edge(x,p,h,var,s):
    """the term of phi(-h/p) from the edge where the other variable stays bounded; var = 1: the saddle s is in the second
       variable, var = 0: in the first.
       p odd:  X^{1/2} e^{lam X} * y^{e/2} sqrt2/(sqrt(1+y) sqrt(i H1)) * W1 / ((1 - s_var/2) (1 - s_other y^b/2)),
               H1 = c - y/(1+y),  W1 = sum_{t<h} (-1)^{e t} eta^{c t^2 - 2 n t} / (eta;eta^2)_{t+rho}
       p even: 4 * (s_other y^b/(1 - 2 s_other y^b)) * X^{1/2} e^{lam X} * y^{-(e-1)/2}/(sqrt(2(1+y)) sqrt(i H1)) * W1,
               H1 = c-1 + y/(1+y), W1 = sum_{t<=(h-1)/2-rho} eta^{(c-1) t^2 - 2 n t} (eta;eta^2)_{t+rho}"""
    a,b,c,d,e,s1,s2=[x[k] for k in KEYS]
    if var==0: a,c,d,e,s1,s2=c,a,e,d,s2,s1
    X=mpf(p)/h; ly=s['ly']; Y=exp(ly); eta=exp(1j*pi*X); n2=int(round(2*s['n'])); r=s['rho']; yb=exp(b*ly)
    if p%2==1:
        H=c-Y/(1+Y); g=exp(e*ly/2)*sqrt(2)/sqrt(1+Y); Pq=poch(eta,h+1)
        W=sum((-1)**(e*t)*eta**(c*t*t-n2*t)/Pq[t+r] for t in range(h))
        return sqrt(X)*exp(s['lam']*X)*g/sqrt(1j*H)*W/((1-mpf(s2)/2)*(1-s1*yb/2))
    H=c-1+Y/(1+Y); g=exp(-(e-1)*ly/2)/sqrt(2*(1+Y)); T=(h-1)//2; Pq=poch(eta,T+2)
    W=sum((eta**((c-1)*t*t-n2*t)*Pq[t+r] for t in range(T+1-r)),mpc(0))
    return 4*s1*yb/(1-2*s1*yb)*sqrt(X)*exp(s['lam']*X)*g/sqrt(1j*H)*W
def leading(x,p,h,window=0.1):
    """sum of the bulk and edge terms whose Re lam is within the window of the largest; returns (sum, list of terms used)"""
    flat=(p%2==0); terms=[]
    for s in saddles(x,flat): terms.append((re(s['lam']),'bulk',None,s))
    for var in (0,1):
        coef=x['c'] if var==1 else x['a']; sgn=x['s2'] if var==1 else x['s1']
        for s in saddles1(coef,sgn,flat): terms.append((re(s['lam']),'edge',var,s))
    top=max(t[0] for t in terms); tot=mpc(0); used=[]
    for (r,kind,var,s) in terms:
        if top-r<window:
            tot+=bulk(x,s,p,h) if kind=='bulk' else edge(x,p,h,var,s)
            used.append((kind,r))
    return tot,used

if __name__=='__main__':
    mp.dps=30
    F=the126()
    cls={}
    for x in F: cls.setdefault((x['a'],x['b'],x['c'],x['s1'],x['s2']),[]).append(x)
    print('Part 1. The 12 classes: saddles of the two forms, and which term leads')
    check('126 functions in 12 classes',len(F)==126 and len(cls)==12)
    WEEKS=mpf('0.94270736277692772092129960309221164759')
    nb=ne=nw=0; leadkind={}
    for k in sorted(cls):
        x=cls[k][0]; so=saddles(x); sf=saddles(x,True)
        pos=[s for s in so if re(s['lam'])>1e-9]; posf=[s for s in sf if re(s['lam'])>1e-9]
        e1=max([re(s['lam']) for var in (0,1) for s in saddles1(k[2] if var else k[0],k[4] if var else k[3])]+[mpf(0)])
        e1f=max([re(s['lam']) for var in (0,1) for s in saddles1(k[2] if var else k[0],k[4] if var else k[3],True)]+[mpf(0)])
        vb=2*pi*pos[0]['lam'].real if pos else mpf(0)
        kind='bulk' if vb>2*pi*e1 else 'edge'; leadkind[k]=kind
        if kind=='bulk': nb+=len(cls[k])
        else: ne+=len(cls[k])
        print('  class (a,b,c;s1,s2) = %s, %d functions: volumes of the saddles in two variables %s; largest volume in one variable %s; leading: %s'
              %(k,len(cls[k]),[nstr(2*pi*re(s['lam']),9)+('' if s['rho']==(1,1) else ' rho=%s'%(s['rho'],)) for s in pos],nstr(2*pi*e1,10),kind))
        # mirror: every saddle of positive volume of the odd form is a saddle of the even form with x -> 1/x
        ok=len(pos)==len(posf) and fabs(e1-e1f)<1e-20
        for s in pos:
            best=None
            for t in posf:
                if fabs(t['lx']+s['lx']+2j*pi)<1e-15 and fabs(t['ly']+s['ly']+2j*pi)<1e-15: best=t
            if best is None: ok=False; continue
            k_=(s['lam']-best['lam'])/(1j*pi)
            r=gauss(x,s)[0]/gauss(x,best,True)[0]
            ok=ok and fabs(k_-round(float(re(k_))))<1e-18 and fabs(fabs(r)-4)<1e-18 and min(fabs(r-4),fabs(r+4))<1e-18
            ok=ok and tuple(1-t_ for t_ in s['rho'])==best['rho']
            if s['rho']==(1,1): ok=ok and min(gauss(x,s)[1])>0 and min(gauss(x,best,True)[1])>0
        check('   mirror: the saddles of positive volume of the two forms correspond by x -> 1/x, with lam_odd - lam_even in pi i Z, G_odd = +-4 G_even, regions exchanged; largest edge volume the same',ok)
        if kind=='edge':
            if k==(3,1,1,-1,1): check('   the leading edge volume is 0.7915833303 (x^3 + x + 1 = 0, the cubic field of discriminant -31)',fabs(2*pi*e1-mpf('0.791583330312406'))<1e-14)
            else: nw+=len(cls[k]); check('   the leading edge volume is the volume of the Weeks manifold, 0.9427073628',fabs(2*pi*e1-WEEKS)<1e-25)
    check('the term of a saddle in two variables leads for 86 functions (8 classes), an edge term for 40 functions (4 classes), 32 of them with the volume of the Weeks manifold',(nb,ne,nw)==(86,40,32))

    print('Part 1b. The product (-z;z)_r, z = e(-h/p), against exp(-(i X/2 pi)(Li2(-x) + pi^2/12)) sqrt((1+x)/2) (eta;eta^2)_J, x = z^r')
    worst=0
    for p,h in ((1009,1),(1009,2),(1009,3),(1009,5),(2017,4),(1010,3),(2018,5)):
        X=mpf(p)/h; z=exp(-2j*pi/X); eta=exp(1j*pi*X); Pq=poch(eta,h+1); P=mpc(1); marks={int(p*(j+f)/h) for j in range(h) for f in (0.2,0.4,0.6,0.8)}
        for r in range(1,p if p%2 else p//2):
            P*=1+z**r
            if r in marks:
                th=2*pi*h*r/p; J=int(floor((th+pi)/(2*pi))); thb=th-2*pi*floor(th/(2*pi)); xx=exp(-1j*thb)
                approx=exp(-1j*X/(2*pi)*(polylog(2,-xx)+pi**2/12))*sqrt((1+xx)/2)*Pq[J]
                worst=max(worst,fabs(P/approx-1)*X)
    print('   positions at 0.2, 0.4, 0.6, 0.8 of every turn for (p, h) = (1009, 1), (1009, 2), (1009, 3), (1009, 5), (2017, 4), and for (1010, 3), (2018, 5) up to r < p/2: largest |product/formula - 1| X = %s'%nstr(worst,3))
    check('the product agrees with the formula up to 1/X (relative difference below 1/X)',worst<1)
    print('Part 2. d3711 = (3,-1,3; +,+; d = e = -1) at high precision  [%.0f s]'%(time.time()-T0))
    mp.dps=60; _SAD.clear(); _SAD1.clear()
    x=cands[3711]; so=saddles(x); sf=saddles(x,True)
    D=json.load(open(os.path.join(HERE,'values_d3711.json')))
    val=lambda k: mpc(mpf(D[k][0]),mpf(D[k][1]))
    ok=True
    for (h,p) in ((1,97),(1,250),(1,333),(2,201),(3,200),(3,307),(4,255),(2,77),(1,128),(3,110)):
        ok=ok and fabs(tomp(phi(x,-h,p))-val('%d/%d'%(h,p)))<mpf(10)**(-30)*fabs(val('%d/%d'%(h,p)))
    check('ten values of values_d3711.json recomputed',ok)
    top=[s for s in so if re(so[0]['lam'])-re(s['lam'])<1e-20]
    lam=top[0]['lam']
    s1d=saddles1(3,1)[0]; lam2=s1d['lam']
    print('   lam = %s (two saddles, exchanged by the symmetry of the form), 2 pi Re lam = %s'%(nstr(lam,25),nstr(2*pi*re(lam),20)))
    print('   lam2 = %s (saddle in one variable, y^3 = 1 + y), 2 pi Re lam2 = %s'%(nstr(lam2,25),nstr(2*pi*re(lam2),20)))
    check('2 pi Re lam2 is the volume of the Weeks manifold to 30 digits',fabs(2*pi*re(lam2)-WEEKS)<mpf(10)**(-30))
    def fit(data,K,L):
        """least squares: value e^{-lam X}/X = sum_{k<=K} c_k X^-k + e^{(lam2-lam) X} X^{-1/2} sum_{k<=L} d_k X^-k"""
        n=K+L+2; A=matrix(len(data),n); b=matrix(len(data),1)
        for i,(X,Hv) in enumerate(data):
            for k in range(K+1): A[i,k]=X**(-k)
            ee=exp((lam2-lam)*X)/sqrt(X)
            for k in range(L+1): A[i,K+1+k]=ee*X**(-k)
            b[i]=Hv*exp(-lam*X)/X
        AH=A.H; sol=lu_solve(AH*A,AH*b)
        return sol,max(fabs((A*sol-b)[i]) for i in range(len(data)))
    def series(h,mod,res,Xmin):
        out=[]
        for k in D:
            hh,p=[int(t) for t in k.split('/')]
            if hh==h and p%mod==res and mpf(p)/h>=Xmin: out.append((mpf(p)/h,val(k)))
        return sorted(out,key=lambda t:t[0])
    se,re_=fit(series(1,2,0,150),6,3); sod,ro=fit(series(1,2,1,150),6,3)
    print('   N even, 150 <= N <= 600: c0 = %s, c1/c0 = %s, c2/c0 = %s, d0 = %s (residual %s)'%(nstr(se[0],16),nstr(se[1]/se[0],11),nstr(se[2]/se[0],7),nstr(se[7],8),nstr(re_,2)))
    print('   N odd , 150 <= N <= 600: c0 = %s, c1/c0 = %s, c2/c0 = %s, d0 = %s (residual %s)'%(nstr(sod[0],16),nstr(sod[1]/sod[0],11),nstr(sod[2]/sod[0],7),nstr(sod[7],8),nstr(ro,2)))
    check('even and odd N: c0 agree to 1e-12, c1/c0 to 1e-8, c2/c0 to 1e-5, c3/c0 to 1e-2, d0 to 1e-4 (relative)',
          fabs(se[0]/sod[0]-1)<1e-12 and fabs(se[1]/se[0]-sod[1]/sod[0])<1e-8 and fabs(se[2]/se[0]-sod[2]/sod[0])<1e-5
          and fabs(se[3]/se[0]-sod[3]/sod[0])<1e-2 and fabs(se[7]/sod[7]-1)<1e-4)
    # what a fit by a power series alone gives, and the rate of the alternating part
    g1={int(t[0]):t[1]*exp(-lam*t[0])/t[0] for t in series(1,1,0,12)}
    for K in (4,6,8):
        cs=[]
        for par in (0,1):
            Ns=[300-(i*100)//(K+1) for i in range(K+1)]; Ns=[n-((n-par)%2) for n in Ns]
            A=matrix(K+1,K+1); b=matrix(K+1,1)
            for i,N in enumerate(Ns):
                for k in range(K+1): A[i,k]=mpf(N)**(-k)
                b[i]=g1[N]
            cs.append(lu_solve(A,b)[0])
        print('   power series alone, %d terms through %d values of N in [200, 300]: c0 = %s (N even), %s (N odd)'%(K+1,K+1,nstr(cs[0],8),nstr(cs[1],8)))
        if K==8: check('a power series alone does not fit: with 9 terms the two values of c0 differ by more than 0.1',fabs(cs[0]-cs[1])>0.1)
    alt=lambda N: (g1[N-2]-4*g1[N-1]+6*g1[N]-4*g1[N+1]+g1[N+2])/16
    rate=lambda N: log(fabs(alt(N+1))/fabs(alt(N-1)))/2
    r1,r2_=rate(125),rate(250); kap=2*r2_-r1
    print('   alternating part (fourth difference) of phi(-1/N) e^{-lam N}/N: logarithmic rate %s at N = 125, %s at N = 250, extrapolated %s; Re(lam2 - lam) = %s'%(nstr(r1,5),nstr(r2_,5),nstr(kap,5),nstr(re(lam2-lam),5)))
    check('the extrapolated rate of the alternating part is Re(lam2 - lam) within 0.001',fabs(kap-re(lam2-lam))<0.001)
    c0pred=sum(bulk(x,s,301,1) for s in top)*exp(-lam*301)/301
    c0pred_e=sum(bulk(x,s,300,1) for s in sf[:2])*exp(-lam*300)/300
    print('   predicted c0: odd form %s, even form %s'%(nstr(c0pred,16),nstr(c0pred_e,16)))
    check('c0 is the sum of the two saddle terms, in both forms, to 1e-12',fabs(c0pred/sod[0]-1)<1e-12 and fabs(c0pred_e/se[0]-1)<1e-12)
    d0pred=sum(edge(x,301,1,var,s1d) for var in (0,1))*exp(-lam2*301)/sqrt(mpf(301))
    d0pred_e=sum(edge(x,300,1,var,saddles1(3,1,True)[0]) for var in (0,1))*exp(-lam2*300)/sqrt(mpf(300))
    print('   predicted d0: odd form %s, even form %s'%(nstr(d0pred,12),nstr(d0pred_e,12)))
    check('d0 from the two edges, both forms, to 2e-5 (relative)',fabs(d0pred/sod[7]-1)<2e-5 and fabs(d0pred_e/se[7]-1)<2e-5)
    print('   other numerators: C = lim phi(-h/p) e^{-lam X}/(X c0), by classes of p mod 4h, against the sums W')
    worst={}
    for h,mod,Xmin,K,L,tol in ((2,8,100,6,3,2e-7),(3,12,70,5,2,2e-4),(4,16,60,4,2,5e-4)):
        for res in range(mod):
            data=series(h,mod,res,Xmin)
            if len(data)<12: continue
            sol,r=fit(data,K,L); C=sol[0]/sod[0]
            p=res
            if p%2==1: Cpred=sum(bulk(x,s,p+4*mod,h) for s in top)*exp(-lam*mpf(p+4*mod)/h)/(mpf(p+4*mod)/h)/c0pred
            else: Cpred=sum(bulk(x,s,p+4*mod,h) for s in sf[:2])*exp(-lam*mpf(p+4*mod)/h)/(mpf(p+4*mod)/h)/c0pred
            print('     h=%d, p = %2d mod %2d: fitted C = %s, sums W give %s, c1/c0 = %s'%(h,res,mod,nstr(C,10),nstr(Cpred,12),nstr(sol[1]/sol[0],5)))
            worst[h]=max(worst.get(h,0),fabs(C/Cpred-1)); ok_=fabs(C/Cpred-1)<tol
            CHECKS.append(bool(ok_))
            if not ok_: print('       FAILED')
    print('   largest relative difference of C: %s'%({h:nstr(v,2) for h,v in worst.items()}))
    eta=lambda t: exp(2j*pi*t)
    Cq=lambda p,h: sum(bulk(x,s,p,h) for s in (top if p%2 else sf[:2]))*exp(-lam*mpf(p)/h)/(mpf(p)/h)/c0pred
    check('C(1/2) = -1+2i, C(3/2) = -1-2i; C(1/3) = e(-1/3), C(5/3) = e(1/3); C(2/3) = (-7-sqrt(-3))/2, C(4/3) = (-7+sqrt(-3))/2',
          fabs(Cq(1,2)-mpc(-1,2))<1e-40 and fabs(Cq(3,2)-mpc(-1,-2))<1e-40 and fabs(Cq(1,3)-eta(-mpf(1)/3))<1e-40 and fabs(Cq(5,3)-eta(mpf(1)/3))<1e-40
          and fabs(Cq(2,3)-mpc(-3.5,-sqrt(mpf(3))/2))<1e-40 and fabs(Cq(4,3)-mpc(-3.5,sqrt(mpf(3))/2))<1e-40)
    r2=sqrt(mpf(2))
    check('C(1/4) = -(4+3 sqrt2) - (1+4 sqrt2) i, C(3/4) = (3 sqrt2-4) - (4 sqrt2-1) i, C(5/4), C(7/4) their conjugates; C(X+2) = C(X) for these X',
          fabs(Cq(1,4)-mpc(-(4+3*r2),-(1+4*r2)))<1e-40 and fabs(Cq(3,4)-mpc(3*r2-4,-(4*r2-1)))<1e-40 and fabs(Cq(5,4)-mpc(3*r2-4,4*r2-1))<1e-40
          and fabs(Cq(7,4)-mpc(-(4+3*r2),1+4*r2))<1e-40 and all(fabs(Cq(p_+2*h_,h_)-Cq(p_,h_))<1e-40 for p_,h_ in ((1,2),(1,3),(2,3),(1,4),(3,4))))
    check('C(1/2) is not phi(1/2)/phi(0) = -1; 4 C(X) e(X/2) = phi(X/2) for X = 1, 2, 1/2, 3/2, but not for X = 1/3 (4 e(-1/6) against 8 + 20 sqrt(-3))',
          fabs(Cq(1,2)+1)>1 and all(fabs(4*Cq(p_,h_)*exp(1j*pi*mpf(p_)/h_)-tomp(phi(x,p_,2*h_)))<1e-28 for p_,h_ in ((1,1),(2,1),(1,2),(3,2)))
          and fabs(4*Cq(1,3)*exp(1j*pi/3)-4*exp(-1j*pi/3))<1e-40 and fabs(tomp(phi(x,1,6))-mpc(8,20*sqrt(mpf(3))))<1e-28)

    print('Part 3. Leading terms against exact values at X near 150, ten functions, h <= 5  [%.0f s]'%(time.time()-T0))
    mp.dps=30; _SAD.clear(); _SAD1.clear()
    for fid,single in ((3711,True),(3734,True),(4201,True),(429,True),(694,True),(3722,False),(681,True),(437,True),(2829,False),(4526,False)):
        x=cands[fid]; rows=[]
        for h,ps in ((1,(150,151)),(2,(301,303)),(3,(451,452)),(4,(601,603)),(5,(751,752))):
            for p in ps:
                v=tomp(phi(x,-h,p)); L,used=leading(x,p,h); X=mpf(p)/h
                rows.append((h,p,(v/L-1)*X,used))
        kinds=sorted(set(k for r in rows for (k,_) in r[3]))
        print('   d%d %s: terms used %s; (phi/leading - 1) X = %s'%(fid,tuple(x[k] for k in KEYS),kinds,', '.join('%s (h=%d, p=%d)'%(nstr(r[2],4),r[0],r[1]) for r in rows)))
        print('      largest difference of (phi/leading - 1) X among the ten values: %s'%nstr(max(fabs(r[2]-q[2]) for r in rows for q in rows),3))
        bound=15 if fid==2829 else 4
        check('      |phi/leading - 1| < %d/X for the ten values'%bound+(', and (phi/leading - 1) X is the same within 0.005 for all h and both parities (one power series)' if single else ''),
              all(fabs(r[2])<bound for r in rows) and (not single or max(fabs(r[2]-q[2]) for r in rows for q in rows)<0.005))

    print('   further values:')
    def Rv(fid,h,p):
        x_=cands[fid]; v=tomp(phi(x_,-h,p)); L,_u=leading(x_,p,h); return (v/L-1)*mpf(p)/h
    rr=[Rv(2829,1,400),Rv(2829,1,401),Rv(2829,3,601),Rv(2829,3,602)]
    print('   d2829 at larger X: (phi/leading - 1) X = %s (h=1, p=400), %s (p=401), %s (h=3, p=601), %s (p=602)'%tuple(nstr(t,4) for t in rr))
    check('      the four values agree within 0.3',max(fabs(u-v) for u in rr for v in rr)<0.3)
    ra,rb=Rv(437,5,302),Rv(437,5,602)
    print('   d437 at h = 5: (phi/leading - 1) X = %s at p = 302 (X = 60.4), %s at p = 602'%(nstr(ra,4),nstr(rb,4)))
    check('      at X = 60 a further term of about 6 per cent is present; at X = 120 the value is that of the table within 0.15',fabs(ra-rb)/mpf('60.4')>0.04 and fabs(rb-mpc('1.903','-1.974'))<0.15)
    rc=Rv(2901,3,200); rd=Rv(681,3,201)/67
    print('   small X: d2901 at h = 3, p = 200 (X = 66.7): |phi/leading - 1| = %s; p not prime to h: d681 at h = 3, p = 201 (the root e(-1/67)): |phi/leading - 1| = %s'%(nstr(fabs(rc)/(mpf(200)/3),3),nstr(fabs(rd),3)))
    check('      both are above 0.3',fabs(rc)/(mpf(200)/3)>0.3 and fabs(rd)>0.3)
    print('Part 4. All 126 functions: phi(-h/p) against the sum of the leading terms at X near 133: h = 1 (p = 133, 134) and h = 3 (p = 400, 401)  [%.0f s]'%(time.time()-T0))
    R={}
    for x in F:
        R[x['id']]=[]
        for h,p in ((1,133),(1,134),(3,400),(3,401)):
            v=tomp(phi(x,-h,p)); L,used=leading(x,p,h); R[x['id']].append((v/L-1)*mpf(p)/h)
    spread={}
    for k in sorted(cls):
        ids=[x['id'] for x in cls[k]]
        spread[k]=max(max(fabs(u-v) for u in R[i] for v in R[i]) for i in ids)
        print('   class %s: largest |phi/leading - 1| = %s; largest difference of (phi/leading - 1) X among the four values of a function: %s'
              %(k,nstr(max(max(fabs(t) for t in R[i]) for i in ids)/133,3),nstr(spread[k],3)))
    check('504 values: |phi/leading - 1| < 0.2',max(max(fabs(t) for t in r) for r in R.values())<0.2*133)
    mixed=[(3,-1,3,-1,1),(3,1,1,-1,1),(3,1,3,-1,1),(3,2,3,-1,1),(3,2,3,1,1)]
    check('seven classes (60 functions) with one leading rate: the first correction is the same at h = 1 and h = 3, even and odd p, within 0.04',
          all(spread[k]<0.04 for k in cls if k not in mixed) and sum(len(cls[k]) for k in cls if k not in mixed)==60)
    check('five classes (66 functions) with several terms of nearby rates: the four values differ by less than 6',all(spread[k]<6 for k in mixed))

    print('Part 5. Even and odd N: the constants of the two forms at h = 1  [%.0f s]'%(time.time()-T0))
    ok=True
    for k in sorted(cls):
        x=cls[k][0]; so=saddles(x); sf=saddles(x,True)
        for s in so:
            if re(s['lam'])<1e-9 or s['rho']!=(1,1): continue
            t=[u for u in sf if fabs(u['lx']+s['lx']+2j*pi)<1e-15 and fabs(u['ly']+s['ly']+2j*pi)<1e-15][0]
            r=(bulk(x,t,400,1)*exp(-t['lam']*400)/400)/(bulk(x,s,401,1)*exp(-s['lam']*401)/401)
            kk=(s['lam']-t['lam'])/(1j*pi); want=(2-k[3])*(2-k[4])
            print('   class %s, saddle of volume %s: constant at even N / constant at odd N = %s, (lam_odd - lam_even)/(pi i) = %s'%(k,nstr(2*pi*re(s['lam']),7),nstr(r,10),nstr(re(kk),4)))
            ok=ok and fabs(r-want)<1e-20 and (int(round(float(re(kk))))-(k[3]==-1)-(k[4]==-1))%2==0
    check('for every saddle with both arguments beyond pi: the quotient is (2 - s1)(2 - s2), and (lam_odd - lam_even)/(pi i) is odd exactly when one sign is -1',ok)
    for fid in (681,437,2829,4526,3711):
        x=cands[fid]; k=(x['a'],x['b'],x['c'],x['s1'],x['s2'])
        tm=[]
        for var in (0,1):
            for s,t in zip(saddles1(k[2] if var else k[0],k[4] if var else k[3]),saddles1(k[2] if var else k[0],k[4] if var else k[3],True)):
                if re(s['lam'])>1e-9: tm.append((re(s['lam']),var,s,t))
        tm.sort(key=lambda u:-u[0]); _,var,s,t=tm[0]
        r=(edge(x,400,1,var,t)*exp(-t['lam']*400))/(edge(x,401,1,var,s)*exp(-s['lam']*401))*sqrt(mpf(401)/400)
        print('   d%d, edge term of volume %s: constant at even N / at odd N = %s, (lam_odd - lam_even)/(pi i) = %s'%(fid,nstr(2*pi*tm[0][0],7),nstr(r,10),nstr(re((s['lam']-t['lam'])/(1j*pi)),4)))
    x=cands[694]; v0=tomp(phi(x,-1,400)); v1=tomp(phi(x,-1,401)); l0=re(saddles(x)[0]['lam'])
    q=(fabs(v0)*exp(-l0*400)/400)/(fabs(v1)*exp(-l0*401)/401)
    print('   d694 (s1 = -1), exact values: |phi(-1/400)| e^{-400 Re lam}/400 divided by the same at N = 401: %s'%nstr(q,8))
    check('this quotient is 3 within 0.001',fabs(q-3)<0.001)

    print('Part 6. The partner sums of d3711: Omega at eta with eta^h = -1, its mirror at eta of odd order; the series Omega in the disc for t >= 0.01 (smaller t: v185)  [%.0f s]'%(time.time()-T0))
    x=cands[3711]; so=saddles(x); sf=saddles(x,True); s=[u for u in so if (u['m'],u['n'])==(-2,-1)][0]
    ok=True
    for h,p in ((2,1),(4,3),(6,5),(3,1),(5,7)):
        eta=exp(1j*pi*mpf(p)/h); Pq=poch(eta,3*h+2)
        full=sum((-1)**(t1+t2)*eta**(3*t1*t1-2*t1*t2+3*t2*t2+4*t1+2*t2)/(Pq[(t1%h)+1]*2**(t1//h)*Pq[(t2%h)+1]*2**(t2//h)) for t1 in range(60*h) for t2 in range(60*h)) if h<=3 else None
        if full is not None: ok=ok and fabs(full-4*turns(x,s,p,h))<1e-15
    check('p odd: (eta;eta^2)_{t+h} = 2 (eta;eta^2)_t, and the series Omega converges at eta to 4 W (h = 2, 3; 60 periods)',ok)
    def Om(num,h,t,T):
        ctx.prec=400; lq=acb(-t,2*arb.pi()*num/h); qp=lambda k_: (lq*k_).exp()
        P=[acb(1)]
        for j in range(T+2): P.append(P[-1]*(1-qp(2*j+1)))
        tot=acb(0)
        for t1 in range(T):
            row=acb(0)
            for t2 in range(T): row+=(-1)**t2*qp(3*t2*t2-2*t1*t2+2*t2)/P[t2+1]
            tot+=(-1)**t1*qp(3*t1*t1+4*t1)/P[t1+1]*row
        return tot
    v1=[Om(0,1,arb(tt),int(90+11/float(tt)**0.5)) for tt in ('0.04','0.02','0.01')]
    v3=[Om(1,3,arb(tt),int(90+11/float(tt)**0.5)) for tt in ('0.04','0.02','0.01')]
    print('   Omega(e^{-t}), t = 0.04, 0.02, 0.01: %s (the terminating sum at eta = 1 is 1)'%', '.join(nstr(tomp(v).real,6) for v in v1))
    print('   Omega(e(1/3) e^{-t}), t = 0.04, 0.02, 0.01: %s (the terminating sum at e(1/3) is 1 + 2 sqrt(-3))'%', '.join(nstr(tomp(v),5) for v in v3))
    check('at eta = 1 the values approach 1 (differences halve); at e(1/3) they have not settled for t >= 0.01 (they do for t <= 0.0025: v185)',
          abs(float(v1[2].real.mid())-1)<0.05 and abs((float(v1[1].real.mid())-1)/(float(v1[2].real.mid())-1)-2)<0.2 and abs(v3[2]-v3[1]).mid()>5)
    print('all checks passed: %s   (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
