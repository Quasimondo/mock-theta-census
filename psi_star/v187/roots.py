"""Addendum v187: the values of the four functions (1, -1, 3; -, +; d = 1, e) of the class of d437 at every root of unity as
   sums over the negative indices of the single sum of Theorem 192 (Lemma P183, Theorems 193 and 194), the size of the
   term Delta at the roots of even order (Observation M72), the terms of rate 0 at e(-1/N) for both parities (Observation M73),
   and the growth of the coefficients of the leading series, which reproduces these terms (Observation M74).
python3 roots.py     about 1 minute; python-flint, mpmath; reads ../../census2/cands2.json, imports ../v184/partner.py; writes nothing

   a_m = (-1)^m q^{m(m+1)/2}/(-q;q)_m,  c_n(e) = (-1)^n q^{n^2 + (e+1) n/2}/(1 + q^n),  V_e^{(m)} = 1 + 2 sum_{n=1}^m c_n(e),
   continued to negative indices by a_m = -a_{m-1} q^m/(1 + q^m) and V^{(m)} - V^{(m-1)} = 2 c_m:
       a_{-1-i} = -2 (-1)^i (-q;q)_i,     V_e^{(-1-i)} = 1 - V_{-e}^{(i)}.
   N odd:  phi = sum_{m=-N}^{-1} a_m V_e^{(m)} + 4 Psi0 V0,   Psi0 = (2/3) sum_{m<N} a_m,  V0 = 1 + sum_{r=1}^N c_r(e)     (Theorem 193)
   N = 2M: phi = - sum_{m=-M}^{-1} a_m V_e^{(m)} + Delta,     Delta = 4 (-1)^{M+(e-1)/2} (-zeta;zeta)_{M-1} sum_{i<M} (-zeta;zeta)_i   (Theorem 194)"""
import sys, os, time
from math import gcd
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','v184'))
import partner
from partner import cands, phi, tomp, saddles, saddles1, bulk
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, fabs, matrix, lu_solve, re, im
T0=time.time(); CHECKS=[]
def check(name,ok):
    CHECKS.append(bool(ok)); print('   [%s] %s'%('ok' if ok else 'FAILED',name),flush=True)
FOUR=((437,-1),(457,1),(477,3),(497,5))
def E(x): return exp(2j*pi*x)

# ---------------------------------------------------------------- the sequences at a number q, on the integers
def seq(q,e,lo,hi):
    """a_m and V_e^{(m)} for lo <= m <= hi (lo <= 0 <= hi) from the two recurrences, started at a_0 = 1, V^{(0)} = 1"""
    c=lambda n: (-1)**n*q**(n*n+(e+1)*n//2)/(1+q**n)
    a={0:mpc(1)}; V={0:mpc(1)}
    for m in range(1,hi+1): a[m]=-a[m-1]*q**m/(1+q**m); V[m]=V[m-1]+2*c(m)
    for m in range(0,lo,-1): a[m-1]=-a[m]*(1+q**m)/q**m; V[m-1]=V[m]-2*c(m)
    return a,V
def table(h,N,e):
    """at zeta = e(h/N): P(i) = (-zeta;zeta)_i (i < N), c_n(e), c_n(-e) for 1 <= n <= N (None at a pole)"""
    z=[E(mpf(h*k%N)/N) for k in range(N)]
    P=[mpc(1)]
    for i in range(1,N): P.append(P[-1]*(1+z[i]))
    def c(n,ee):
        if N%2==0 and n%N==N//2: return None
        return (-1)**n*z[(n*n+(ee+1)*n//2)%N]/(1+z[n%N])
    return z,P,[None]+[c(n,e) for n in range(1,N+1)],[None]+[c(n,-e) for n in range(1,N+1)]
def odd_values(h,N,e):
    z,P,ce,cm=table(h,N,e)
    a=[(-1)**m*z[(m*(m+1)//2)%N]/P[m] for m in range(N)]
    Ve=[mpc(1)]; Vm=[mpc(1)]
    for m in range(1,N+1): Ve.append(Ve[-1]+2*ce[m]); Vm.append(Vm[-1]+2*cm[m])
    Psi0=sum(a)*2/3; V0=(Ve[N]+1)/2; V0m=(Vm[N]+1)/2
    plus=sum(a[m]*Ve[m] for m in range(N))                               # sum over 0 <= m < N
    minus=2*sum((-1)**i*P[i]*(Vm[i]-1) for i in range(N))                # sum over -N <= m < 0
    rho=[Psi0]
    for m in range(N): rho.append(rho[-1]-a[m])
    third=2*Psi0+4*sum(ce[s]*rho[s] for s in range(1,N))
    return dict(Psi0=Psi0,V0=V0,V0m=V0m,plus=plus,minus=minus,third=third,a=a,P=P,Ve=Ve,Vm=Vm,z=z)
def even_values(h,N,e):
    z,P,ce,cm=table(h,N,e); M=N//2
    Vm=[mpc(1)]
    for m in range(1,M): Vm.append(Vm[-1]+2*cm[m])
    neg=2*sum((-1)**i*P[i]*(Vm[i]-1) for i in range(M))                  # sum over -M <= m < 0
    Kp=sum(P[:M]); Delta=4*(-1)**(M+(e-1)//2)*P[M-1]*Kp
    return dict(neg=neg,Delta=Delta,Kp=Kp,PM=P[M-1],K=sum((-1)**i*P[i] for i in range(M)),P=P,z=z)

if __name__=='__main__':
    mp.dps=40
    print('Part 1. Lemma P183: the two sequences at negative indices, and their periods at the roots of unity')
    q=mpc('0.3','0.2'); ok1=ok2=True
    for e in (-5,-3,-1,1,3,5):
        a,V=seq(q,e,-9,9); am,Vmm=seq(q,-e,-9,9)
        Pq=[mpc(1)]
        for i in range(1,9): Pq.append(Pq[-1]*(1+q**i))
        for i in range(9):
            ok1=ok1 and fabs(a[-1-i]+2*(-1)**i*Pq[i])<1e-30*fabs(Pq[i])
            ok2=ok2 and fabs(V[-1-i]-(1-Vmm[i]))<1e-30
    check('a_{-1-i} = -2 (-1)^i (-q)_i for i <= 8 at q = 0.3 + 0.2i',ok1)
    check('V_e^{(-1-i)} = 1 - V_{-e}^{(i)} for i <= 8, e = -5, ..., 5',ok2)
    ok3=ok4=ok5=ok6=True; worst=mpf(0)
    for N in (5,7,9,15,41):
        for h in range(1,N):
            if gcd(h,N)>1: continue
            if N==41 and h not in (1,3,40): continue
            for e in (-1,1,3,5):
                o=odd_values(h,N,e); zt=o['z'][1]
                a,V=seq(zt,e,-2*N,2*N)
                ok3=ok3 and all(fabs(a[m+N]+a[m]/2)<1e-24*max(1,fabs(a[m])) for m in range(-2*N,N+1))
                ok4=ok4 and all(fabs((V[m+N]-o['V0'])+(V[m]-o['V0']))<1e-24*max(1,fabs(V[m])) for m in range(-2*N,N+1))
                ok5=ok5 and fabs(o['V0']+o['V0m']-1)<1e-30 and fabs(o['P'][N-1]-1)<1e-30
                ok6=ok6 and all(fabs(a[N-1-i]-(-1)**i*o['P'][i])<1e-24*max(1,fabs(o['P'][i])) for i in range(N))
    check('N odd (5, 7, 9, 15, 41; all four e): a_{m+N} = -a_m/2 for -2N <= m <= N',ok3)
    check('N odd: V^{(m+N)} - V0 = -(V^{(m)} - V0) for -2N <= m <= N',ok4)
    check('N odd: V_e0 + V_{-e}0 = 1 and (-zeta;zeta)_{N-1} = 1',ok5)
    check('N odd: a_{N-1-i} = (-1)^i (-zeta;zeta)_i',ok6)
    ok7=ok8=True
    for N in (4,6,8,10,20,34,100):
        M=N//2
        for h in (1,N-1,3 if gcd(3,N)==1 else 1):
            o=even_values(h,N,-1)
            ok7=ok7 and fabs(fabs(o['PM'])**2-M)<1e-25*M
            if h==N-1: ok8=ok8 and fabs(o['PM']-sqrt(mpf(M))*E(-mpf(M-1)/8))<1e-25*M
    check('N = 2M even: |(-zeta;zeta)_{M-1}|^2 = M',ok7)
    check('N = 2M, zeta = e(-1/N): (-zeta;zeta)_{M-1} = sqrt(M) e(-(M-1)/8)',ok8)
    oo=odd_values(-1,41,-1); hh=20
    check('N = 41, zeta = e(-1/N): a_{(N-1)/2} = (-1)^h e(-(N^2-1)/(16N)), of modulus 1',fabs(oo['a'][hh]-(-1)**hh*E(-mpf(41*41-1)/(16*41)))<1e-30)

    print('Part 2. Theorem 193: the roots of odd order  [%.0f s]'%(time.time()-T0))
    w1=w2=w3=mpf(0); n=0
    for fid,e in FOUR:
        x=cands[fid]
        for N,hs in ((1,(0,)),(3,(1,2)),(5,(1,2,3,4)),(7,(1,2,3,6)),(9,(1,2,4,8)),(15,(1,2,7,14)),(41,(1,3,40)),(99,(1,98))):
            for h in hs:
                v=tomp(phi(x,h,N)); o=odd_values(h,N,e); n+=1
                w1=max(w1,fabs(v-(-2*o['Psi0']*o['V0']+2*o['plus']))/fabs(v))
                w2=max(w2,fabs(v-(o['minus']+4*o['Psi0']*o['V0']))/fabs(v))
                w3=max(w3,fabs(v-o['third'])/fabs(v))
    print('   %d values (four functions; N = 1, 3, 5, 7, 9, 15, 41, 99; several h): largest relative differences %s, %s, %s'%(n,nstr(w1,3),nstr(w2,3),nstr(w3,3)))
    check('phi = -2 Psi0 V0 + 2 sum_{0<=m<N} a_m V^{(m)}  (the formula of Observation M70 of v186)',w1<1e-28)
    check('phi = sum_{-N<=m<0} a_m V^{(m)} + 4 Psi0 V0',w2<1e-28)
    check('phi = 2 Psi0 + 4 sum_{s=1}^{N-1} c_s(e) rho_s, rho_s = Psi0 - sum_{m<s} a_m',w3<1e-28)
    # the finite analogue of Lemma P182
    okl=True
    for N,h in ((7,1),(15,2),(41,40)):
        o=odd_values(h,N,-1); z=o['z']; rho=o['Psi0']
        for nn in range(1,N):
            rho-=o['a'][nn-1]
            al=sum(o['a'][r]*z[(-r*nn)%N] for r in range(N))
            okl=okl and fabs(al-3*(-1)**nn*z[(-nn*(nn-1)//2)%N]*o['P'][nn-1]*rho)<1e-25*max(1,fabs(al))
    check('sum_{r<N} a_r zeta^{-rn} = 3 (-1)^n zeta^{-n(n-1)/2} (-zeta;zeta)_{n-1} rho_n for 1 <= n < N',okl)

    print('Part 3. Theorem 194: the roots of even order  [%.0f s]'%(time.time()-T0))
    w=mpf(0); n=0; wa=mpf(0)
    for fid,e in FOUR:
        x=cands[fid]
        for N,hs in ((2,(1,)),(4,(1,3)),(6,(1,5)),(8,(1,3,7)),(10,(1,3,9)),(12,(1,5,11)),(20,(1,7,19)),(34,(1,33)),(100,(1,99))):
            for h in hs:
                v=tomp(phi(x,h,N)); o=even_values(h,N,e); n+=1
                w=max(w,fabs(v-(-o['neg']+o['Delta']))/fabs(v))
                wa=max(wa,fabs(o['Delta']+even_values(h,N,-e)['Delta'])/fabs(o['Delta']))
    print('   %d values (four functions; N = 2, 4, 6, 8, 10, 12, 20, 34, 100; several h): largest relative difference %s'%(n,nstr(w,3)))
    check('phi = -sum_{-M<=m<0} a_m V^{(m)} + Delta',w<1e-28)
    check('Delta_{-e} = -Delta_e',wa<1e-30)
    okk=True
    for N,h in ((8,1),(20,7),(34,33)):
        o=even_values(h,N,-1); z=o['z']; M=N//2; P=o['P']
        for k in range(M):
            kap=sum((-1)**i*z[(-i*k)%N]*P[i] for i in range(M)); R=sum((-1)**i*P[i] for i in range(k,M))
            okk=okk and fabs(kap-(-1)**k*z[k]*R/P[k])<1e-25*max(1,fabs(kap))
    check('sum_{i<M} (-1)^i zeta^{-ik} (-zeta;zeta)_i = (-1)^k zeta^k R_k/(-zeta;zeta)_k for 0 <= k < M',okk)
    x=cands[437]
    print('   d437 at e(-1/N):  N, |phi|, |Delta|, |Delta/phi|')
    for N in (40,100,200,400):
        v=tomp(phi(x,-1,N)); o=even_values(-1,N,-1)
        print('      %4d  %-10s %-10s %s'%(N,nstr(fabs(v),4),nstr(fabs(o['Delta']),4),nstr(fabs(o['Delta']/v),3)))

    print('Part 4. Observation M72: the size of Delta at e(-1/N)  [%.0f s]'%(time.time()-T0))
    rows=[]
    for N in (40,42,100,102,400,402,1600,1602,6400,6402):
        mp.dps=int(0.075*N)+40
        M=N//2; zt=E(-mpf(1)/N); zk=mpc(1); P=mpc(1); Kp=mpc(1); K=mpc(1)
        for i in range(1,M):
            zk*=zt; P*=1+zk; Kp+=P; K+=(-1)**i*P
        D=4*(-1)**(M-1)*P*Kp
        rows.append((N,D*exp(-1j*pi*N/3)/mpf(N)**mpf('1.5'),Kp*exp(-1j*pi*N/3)*E(-mpf(M-1)/8)*(-1)**(M-1)/N,K*exp(-1j*pi*N/3)/sqrt(mpf(N))))
        mp.dps=40
    print('   N,  Delta_{-1} e^{-i pi N/3}/N^{3/2},  (-1)^{M-1} e(-(M-1)/8) e^{-i pi N/3} sum_{i<M} (-zeta;zeta)_i / N,  sum_{i<M} (-1)^i (-zeta;zeta)_i e^{-i pi N/3}/N^{1/2}')
    for N,d,k,kk in rows: print('      %5d  %-26s %-26s %s'%(N,nstr(d,6),nstr(k,6),nstr(kk,6)))
    w2_=exp(1j*pi/4)
    check('Delta_{-1} e^{-i pi N/3}/N^{3/2} is within 0.004 of -2 e^{i pi/4} at N = 6400, 6402, and within 0.12 from N = 40 on',
          all(fabs(d+2*w2_)<0.004 for N,d,k,kk in rows if N>=6400) and all(fabs(d+2*w2_)<0.12 for N,d,k,kk in rows))
    check('sum_{i<M} (-1)^i (-zeta;zeta)_i e^{-i pi N/3}/N^{1/2} is within 0.03 of -(1/2) e^{i pi/4} at N >= 1600',
          all(fabs(kk+w2_/2)<0.03 for N,d,k,kk in rows if N>=1600))

    # the radial limit of the false theta function Psi = sum_n q^{n(3n+1)/2}(1 - q^{2n+1}) at roots of even order
    def Psi(qq):
        s_=mpc(0); n_=0; aq=fabs(qq)
        while aq**(n_*(3*n_+1)//2)>mpf(10)**(-45):
            s_+=qq**(n_*(3*n_+1)//2)*(1-qq**(2*n_+1)); n_+=1
        return s_
    wp=mpf(0); out=[]
    for N,h in ((2,1),(4,1),(4,3),(6,1),(8,3),(10,3),(12,5)):
        zt=E(mpf(h)/N); ts=[mpf('0.02')/N**2/2**k for k in range(8)]
        T_=[Psi(zt*exp(-t)) for t in ts]
        for j in range(1,8): T_=[(2**j*T_[i+1]-T_[i])/(2**j-1) for i in range(len(T_)-1)]
        K=even_values(h,N,-1)['K']; wp=max(wp,fabs(T_[0]-2*K)); out.append('%s (%d/%d)'%(nstr(fabs(T_[0]-2*K),2),h,N))
    print('   Psi at roots of even order: |limit of Psi(zeta e^{-t}) (t = 0.02/N^2, ..., halved seven times, extrapolated) - 2 sum_{i<M} (-1)^i (-zeta;zeta)_i|: '+', '.join(out))
    check('the radial limit of Psi at e(h/N), N = 2M = 2, ..., 12, is 2 sum_{i<M} (-1)^i (-zeta;zeta)_i to 1e-12',wp<1e-12)

    print('Part 5. Observation M73: the terms of rate 0 at e(-1/N), N odd  [%.0f s]'%(time.time()-T0))
    mp.dps=120
    partner._SAD1.clear(); partner._SAD.clear()
    lam1=[u for u in saddles1(3,1) if re(u['lam'])>0][0]['lam']
    def fast(N,e):
        z=[E(-mpf(k)/N) for k in range(N)]
        V=mpc(1); P=mpc(1); S=mpc(0); A_=mpc(0)
        for m in range(N):
            if m>0: P*=1+z[m]; V+=2*(-1)**m*z[(m*m+(e+1)*m//2)%N]/(1+z[m])
            a=(-1)**m*z[(m*(m+1)//2)%N]/P; S+=a*V; A_+=a
        V0=V/2; Psi0=A_*2/3            # V^{(N)} = V^{(N-1)} - 1 = 2 V0 - 1
        return -2*Psi0*V0+2*S,Psi0,V0
    KF=26; NF=list(range(1001,3502,50)); COEF={}
    for fid,e in FOUR:
        A=matrix(len(NF),KF); bb=matrix(len(NF),1)
        for i,N in enumerate(NF):
            for k in range(KF): A[i,k]=(mpf(NF[0])/N)**k
            bb[i]=fast(N,e)[0]/(sqrt(mpf(N))*exp(lam1*N))
        mp.dps=400
        cf=mp.qr_solve(A,bb)[0]
        mp.dps=120
        cf=[cf[k]*mpf(NF[0])**k for k in range(KF)]
        res=max(fabs(sum(cf[k]/mpf(N)**k for k in range(KF))-bb[i]) for i,N in enumerate(NF))
        COEF[fid]=cf
        print('   d%d: phi/(N^{1/2} e^{lam1 N}) = c0 (1 + c1/N + ...) fitted with %d coefficients at N = %d, %d, ..., %d: c0 = %s, c1/c0 = %s, residual %s; |c_{k+1}/((k+1) c_k)| for k = 8, ..., 20: %s  [%.0f s]'
              %(fid,KF,NF[0],NF[1],NF[-1],nstr(cf[0],12),nstr(cf[1]/cf[0],10),nstr(res,2),' '.join(nstr(fabs(cf[k+1]/cf[k])/(k+1),3) for k in range(8,21)),time.time()-T0),flush=True)
    s35=[s for s in saddles(cands[437]) if s['rho']==(0,1)][0]['lam']
    print('   lam1 = %s;  the saddle of volume 0 with rho = (0, 1): lam = %s = 35 pi i/24;  1/|lam1 - 35 pi i/24| = %s'%(nstr(lam1,12),nstr(s35,12),nstr(1/fabs(lam1-35j*pi/24),4)))
    check('the coefficients grow like k!/|lam1 - 35 pi i/24|^k: the mean of |c_{k+1}/((k+1) c_k)| over k = 8, ..., 20 is within 10 percent of 4.15 for the four functions',
          all(fabs(sum(fabs(COEF[f][k+1]/COEF[f][k])/(k+1) for k in range(8,21))/13-1/fabs(lam1-35j*pi/24))<0.415 for f,e in FOUR))
    mp.dps=50
    partner._SAD1.clear(); partner._SAD.clear()
    def grow(fid,N):
        t=[COEF[fid][k]/mpf(N)**k for k in range(24)]
        ks=min(range(4,24),key=lambda k: fabs(t[k]))
        sc=sqrt(mpf(N))*exp(lam1*N)
        return sc*sum(t[:ks]),fabs(t[ks]*sc)
    def dft(vals,Ns):
        A=matrix(24,24); b=matrix(24,1)
        for i,N in enumerate(Ns):
            for j in range(24): A[i,j]=E(mpf(j*N)/48)
            b[i]=vals[i]
        return lu_solve(A,b)
    sgn={437:1,457:-1,477:1,497:-1}
    okA=okB=okC=okD=okE=True
    for fid,e in FOUR:
        x=cands[fid]; sB=[s for s in saddles(x) if s['rho']==(0,1)][0]; sA=[s for s in saddles(x) if s['rho']==(1,0)][0]
        R={}
        for N in range(97,241,2):
            ph,Psi0,V0=fast(N,e); G,err=grow(fid,N)
            R[N]=(ph-G,err,Psi0,V0,bulk(x,sB,N,1),bulk(x,sA,N,1))
        eps=R[97][4]*mpf(3)/2/97/E(mpf(11*97)/48)
        print('   d%d (e = %d): T = phi - G;  the largest error of G (its smallest term) over N = 97, ..., 239 is %s N^{1/2};  the term of the saddle rho = (0, 1) by the formula of v184 is %s N e(11N/48), that of rho = (1, 0) is %s N e(11N/48)'
              %(fid,e,nstr(max(R[N][1]/sqrt(mpf(N)) for N in R),2),nstr(R[97][4]/97/E(mpf(11*97)/48),6),nstr(R[97][5]/97/E(mpf(11*97)/48),6)))
        for N0 in (97,145,193):
            Ns=list(range(N0,N0+48,2))
            c1=dft([(R[N][0]-4*R[N][2]*R[N][3])/N for N in Ns],Ns)
            r=[R[N][0]-4*R[N][3]*(R[N][2]-mpf(2)/3)-mpf(3)/2*R[N][4] for N in Ns]
            c2=dft([r[i]/sqrt(mpf(N)) for i,N in enumerate(Ns)],Ns)
            mx=max(fabs(r[i])/sqrt(mpf(N)) for i,N in enumerate(Ns))
            q4=[R[N][0]/(4*R[N][2]*R[N][3]) for N in Ns]
            print('      N = %d, ..., %d: (T - 4 Psi0 V0)/N = sum_j A_j e(jN/48) with A_0 = %s, A_3 = %s, A_8 = %s, A_9 = %s, A_11 = %s, the others below %s'
                  %(N0,N0+46,nstr(c1[0],4),nstr(c1[3],3),nstr(c1[8],3),nstr(c1[9],2),nstr(c1[11],4),nstr(max(fabs(c1[j]) for j in range(24) if j not in (0,3,8,11)),2)))
            print('         r = T - 4 V0 (Psi0 - 2/3) - (3/2) (term of the saddle rho = (0, 1)): max |r|/N^{1/2} = %s; its part with e(8N/48) = e^{i pi N/3}: %s N^{1/2};   T/(4 Psi0 V0) between %s and %s in modulus'
                  %(nstr(mx,3),nstr(c2[8],4),nstr(min(fabs(t) for t in q4),3),nstr(max(fabs(t) for t in q4),3)))
            if N0>=145:
                okA=okA and fabs(c1[0]+sgn[fid]*mpf(8)/3*(-mpf(1)/2))<0.07
                okB=okB and fabs(c1[11]-eps)<0.06
                okC=okC and max(fabs(c1[j]) for j in range(24) if j not in (0,3,8,11))<0.02
                okD=okD and mx<2.0
                okE=okE and fabs(c2[8]-w2_/2)<0.06
    check('four functions, N = 145, ..., 239: the mean of (T - 4 Psi0 V0)/N is within 0.07 of -(8/3) V0/N = +-4/3',okA)
    check('its part with e(11N/48) is within 0.06 of 3/2 times the term of the saddle rho = (0, 1), a number of modulus 1; the saddle rho = (1, 0) does not appear',okB)
    check('no other frequency above 0.02 except 3 (from V0) and 8 (from Psi0); in particular none at 9, the frequency of a_{(N-1)/2}',okC)
    check('|T - 4 V0 (Psi0 - 2/3) - (3/2) (term of the saddle)| < 2 N^{1/2}',okD)
    check('the remainder contains (1/2) e^{i pi/4} N^{1/2} e^{i pi N/3} to 0.06',okE)
    print('   the same at even N: T = phi - G with the same coefficients (fitted at odd N); Delta of Theorem 194  [%.0f s]'%(time.time()-T0))
    def even_fast(N,e):
        M=N//2; z=[E(-mpf(k)/N) for k in range(N)]
        P=mpc(1); V=mpc(1); S=mpc(0); Kp=mpc(1); K=mpc(1)
        for i in range(1,M):
            P*=1+z[i]; V+=2*(-1)**i*z[(i*i+(1-e)*i//2)%N]/(1+z[i])
            S+=(-1)**i*P*(V-1); Kp+=P; K+=(-1)**i*P
        return -2*S+4*(-1)**(M+(e-1)//2)*P*Kp,4*(-1)**(M+(e-1)//2)*P*Kp,K
    x=cands[437]; v=tomp(phi(x,-1,40))
    check('the sum of Theorem 194 computed in one pass equals phi at N = 40 (d437)',fabs(v-even_fast(40,-1)[0])<1e-30*fabs(v))
    okF=okG=okH=okI=True
    for fid,e in FOUR:
        tau2=exp(1j*pi*e/4); R={}
        for N in range(96,240,2):
            ph,Dl,K=even_fast(N,e); G,err=grow(fid,N); R[N]=(ph-G,Dl,err,K)
        for N0 in (96,144,192):
            Ns=list(range(N0,N0+48,2))
            c1=dft([(R[N][0]-R[N][1])/N for N in Ns],Ns)
            r=[R[N][0]-R[N][1]-tau2*N*E(mpf(35*N)/48) for N in Ns]
            mx=max(fabs(r[i])/sqrt(mpf(N)) for i,N in enumerate(Ns))
            c3=dft([R[N][1]/(4*N*R[N][3]) for N in Ns],Ns)
            qd=[fabs(R[N][0]/R[N][1]) for N in Ns]
            print('      d%d, N = %d, ..., %d: (T - Delta)/N = sum_j A_j e(jN/48) with A_0 = %s, A_8 = %s, A_9 = %s, A_11 = %s (e^{i pi e/4} = %s), the others below %s;  max |T - Delta - e^{i pi e/4} N e^{35 pi i N/24}|/N^{1/2} = %s;  |T/Delta| between %s and %s;  Delta/(2 N Psi(zeta)): mean %s, part with e(16N/48) = e(N/3): %s'
                  %(fid,N0,N0+46,nstr(c1[0],3),nstr(c1[8],3),nstr(c1[9],3),nstr(c1[11],4),nstr(tau2,4),nstr(max(fabs(c1[j]) for j in range(24) if j not in (0,8,9,11)),2),nstr(mx,3),nstr(min(qd),3),nstr(max(qd),3),nstr(c3[0],6),nstr(c3[16],3)))
            if N0>=144:
                okF=okF and fabs(c1[11]-tau2)<0.08
                okG=okG and max(fabs(c1[j]) for j in range(24) if j not in (0,8,9,11))<0.02 and fabs(c1[0])<0.09 and fabs(c1[9])<0.25
                okH=okH and mx<5
                okI=okI and fabs(c3[0]-(-1)**((e+1)//2))<0.002
    check('four functions, N = 144, ..., 238 even: the part of (T - Delta)/N with e(11N/48) = e^{35 pi i N/24} is within 0.08 of e^{i pi e/4}, the same term as at odd N',okF)
    check('the mean of (T - Delta)/N is below 0.09, the part with e(9N/48) below 0.25 (it decays like N^{-1/2}), all other frequencies except 8 below 0.02',okG)
    check('|T - Delta - e^{i pi e/4} N e^{35 pi i N/24}| < 5 N^{1/2}',okH)
    check('Delta_e = (-1)^{(e+1)/2} 2 N Psi(zeta) (1 + ...): the mean of the quotient is within 0.002 of the sign; Psi(zeta) = 2 sum_{i<M} (-1)^i (-zeta;zeta)_i',okI)

    print('Part 6. Observation M74: the growth of the coefficients c_k and the two terms of rate 0  [%.0f s]'%(time.time()-T0))
    from mpmath import gamma
    A1=lam1-4j*pi/3; A2=lam1-35j*pi/24
    print('   A1 = lam1 - 4 pi i/3 = %s (modulus %s),  A2 = lam1 - 35 pi i/24 = %s (modulus %s)'%(nstr(A1,8),nstr(fabs(A1),6),nstr(A2,8),nstr(fabs(A2),6)))
    okJ=okK=okL=True
    for fid,e in FOUR:
        cf=COEF[fid]; tau1=-2*w2_*(-1)**((e+1)//2); tau2=exp(1j*pi*e/4); out=[]
        for k0 in (10,12,14,16,18):
            M_=matrix(2,2); b=matrix(2,1)
            for i,k in enumerate((k0,k0+1)):
                M_[i,0]=gamma(k+1)*A1**(-1-k); M_[i,1]=gamma(k+mpf(1)/2)*A2**(-mpf(1)/2-k); b[i]=cf[k]
            X=lu_solve(M_,b); out.append((k0,2j*pi*X[0]/tau1,2j*pi*X[1]/tau2))
            okJ=okJ and fabs(2j*pi*X[0]/tau1-1)<0.01
            okK=okK and fabs(2j*pi*X[1]/tau2+1)<0.3
        ks=list(range(8,20)); M_=matrix(len(ks),4); b=matrix(len(ks),1)
        for i,k in enumerate(ks):
            g1=gamma(k+1)*A1**(-1-k); g2=gamma(k+mpf(1)/2)*A2**(-mpf(1)/2-k)
            M_[i,0]=g1; M_[i,1]=g1*A1/k; M_[i,2]=g2; M_[i,3]=g2*A2/(k-mpf(1)/2); b[i]=cf[k]
        X=mp.qr_solve(M_,b)[0]
        okL=okL and fabs(2j*pi*X[0]/tau1-1)<0.02 and fabs(2j*pi*X[2]/tau2+1)<0.15
        ce=partner.leading(cands[fid],400,1,0.1)[0]/(sqrt(mpf(400))*exp(lam1*400)); co=partner.leading(cands[fid],401,1,0.1)[0]/(sqrt(mpf(401))*exp(lam1*401))
        okL=okL and fabs(ce/co-1)<1e-30 and fabs(cf[0]/co-1)<1e-30
        print('   d%d: c_k = X1 Gamma(k+1)/A1^{k+1} + X2 Gamma(k+1/2)/A2^{k+1/2} solved from k, k+1:  (2 pi i X1/tau1, 2 pi i X2/tau2) = %s;  with corrections 1/k, least squares over k = 8, ..., 19: %s, %s;  tau1 = %s, tau2 = %s;  c0 by the formula of v184 at N = 400 over that at N = 401: 1 + %s'
              %(fid,', '.join('(%s, %s) at k = %d'%(nstr(a_,5),nstr(b_,4),k0) for k0,a_,b_ in out),nstr(2j*pi*X[0]/tau1,5),nstr(2j*pi*X[2]/tau2,4),nstr(tau1,5),nstr(tau2,5),nstr(fabs(ce/co-1),2)))
    check('2 pi i X1 = tau1 to 1 percent for k = 10, ..., 19, where tau1 N^{3/2} e^{4 pi i N/3} is the leading form of Delta_e (N even) and three times that of 4 Psi0 V0 (N odd)',okJ)
    check('2 pi i X2 = -tau2 to 30 percent for k = 10, ..., 19 (d437 and d457: to 3 percent), where tau2 N e^{35 pi i N/24} is the term of the saddle of volume 0',okK)
    check('with the corrections 1/k: 2 pi i X1/tau1 = 1 to 2 percent, 2 pi i X2/tau2 = -1 to 15 percent; the constant c0 is the same at even and odd N',okL)
    print('all checks passed: %s  (%d checks, %.0f s)'%(all(CHECKS),len(CHECKS),time.time()-T0))
