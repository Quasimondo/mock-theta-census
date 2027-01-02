# Draft check, stage 2 of the paper on the tenth-order mock theta functions phi, psi modulo 4 and 8:
# Section 3 (the double sums, the cone of x^2 - 5y^2 = 4M) and Section 4 (the classification modulo 4).
# Exact integers. Python 3, no packages. Run without arguments.
import time
t0=time.time()
res=[]
def chk(name,ok,extra=''):
    res.append(bool(ok)); print(('PASS  ' if ok else 'FAIL  ')+name+('   ['+extra+']' if extra else ''))
def sgn(n): return -1 if n%2 else 1
def isq(n):
    if n<0: return None
    r=int(n**0.5)
    while r*r>n: r-=1
    while (r+1)**2<=n: r+=1
    return r if r*r==n else None
def series(N,sh,mod=None):
    # sum_{n>=0} q^{(n+sh)(n+sh+1)/2}/(q;q^2)_{n+1}, coefficients below N (exact, or modulo mod)
    tot=[0]*N; n=0
    den=[0]*N; den[0]=1          # 1/(q;q^2)_{n+1}
    while (n+sh)*(n+sh+1)//2<N:
        st=2*n+1
        for i in range(st,N):
            den[i]+=den[i-st]
            if mod: den[i]%=mod
        e=(n+sh)*(n+sh+1)//2
        for i in range(N-e):
            tot[i+e]+=den[i]
        if mod: tot=[x%mod for x in tot]
        n+=1
    return tot
# ---------- exact part ----------
N1=3000
phi=series(N1,0); psi=series(N1,1)
def mul_theta4(a):
    b=a[:]; k=1
    while k*k<len(a):
        s=2*sgn(k)
        for i in range(k*k,len(a)): b[i]+=s*a[i-k*k]
        k+=1
    return b
t4phi=mul_theta4(phi); t4psi=mul_theta4(psi)
def dsum(f,c0,N,s0):
    # s0 * (sum_{r,s>=0} - sum_{r,s<0}) (-1)^{r+s} q^{f(r,s)+c0}
    a=[0]*N
    B=int((2*N)**0.5)+3
    for r in range(0,B):
        for s in range(0,B):
            e=f(r,s)+c0
            if e<N: a[e]+=s0*sgn(r+s)
    for r in range(-B,0):
        for s in range(-B,0):
            e=f(r,s)+c0
            if 0<=e<N: a[e]-=s0*sgn(r+s)
    return a
chk('theta_4 phi = (sum_{r,s>=0} - sum_{r,s<0}) (-1)^(r+s) q^(r^2+3rs+s^2+r+s), to q^%d'%(N1-1), t4phi==dsum(lambda r,s:r*r+3*r*s+s*s+r+s,0,N1,1))
chk('theta_4 psi = -(sum - sum) (-1)^(r+s) q^(r^2+3rs+s^2+3r+3s+2)  (the printed form)', t4psi==dsum(lambda r,s:r*r+3*r*s+s*s+3*r+3*s,2,N1,-1))
chk('... = q (sum - sum) (-1)^(r+s) q^(r^2+3rs+s^2+2r+2s)  (the form of addendum v245)', t4psi==dsum(lambda r,s:r*r+3*r*s+s*s+2*r+2*s,1,N1,1))
def cone(M):
    # (x,y) with x^2 - 5y^2 = 4M, x > 0, 5|y| < x
    out=[]; y=0
    while True:
        x=isq(4*M+5*y*y)
        if 16*M < 20*y*y*4 and y*y*20>4*M: break   # 5|y| < x  <=>  25y^2 < 4M + 5y^2  <=>  20y^2 < 4M
        if x is not None and x>0 and 5*y<x:
            out.append((x,y))
            if y: out.append((x,-y))
        y+=1
    return out
ok1=all(t4phi[n]==sum(sgn(x//5) for x,y in cone(5*n+1)) for n in range(N1))
ok2=all(t4psi[n]==sum(sgn(x//5) for x,y in cone(5*n-1)) for n in range(1,N1)) and t4psi[0]==0
chk('Lemma 3.1: theta_4 phi, theta_4 psi are the sums of (-1)^[x/5] over the cone of x^2 - 5y^2 = 4M, n < %d'%N1, ok1 and ok2)
ok=all((x%5 in (2,3)) and (x-y)%2==0 for n in range(400) for x,y in cone(5*n+1)) and all((x%5 in (1,4)) and (x-y)%2==0 for n in range(1,400) for x,y in cone(5*n-1))
chk('in the cone x = +-2 (mod 5) for M = 5n+1, x = +-1 (mod 5) for M = 5n-1, and x = y (mod 2)', ok)
# ---------- ideals ----------
def fac(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def chi5(d): return (0,1,-1,-1,1)[d%5]
def chim4(d): return 0 if d%2==0 else (1 if d%4==1 else -1)
def rplus(M):   # sum_{d|M} (d/5)
    r=1
    for p,e in fac(M).items():
        c=chi5(p); r*= (e+1) if c==1 else ((1 if e%2==0 else 0) if c==-1 else 1)
    return r
def rminus(M):  # sum_{d|M} (-20/d)
    r=1
    for p,e in fac(M).items():
        if p==2 or p==5: continue
        c=chi5(p)*chim4(p); r*= (e+1) if c==1 else (1 if e%2==0 else 0)
    return r
def divs(M): return [d for d in range(1,M+1) if M%d==0]
ok=all(rplus(M)==sum(chi5(d) for d in divs(M)) and rminus(M)==sum(chi5(d)*chim4(d) for d in divs(M)) for M in range(1,3000) if M%5 in (1,4))
chk('r_+(M) = sum_{d|M} (d/5), r_-(M) = sum_{d|M} (-20/d) as products of local factors, M < 3000', ok)
def rep5(M):    # number of (s,k) in Z^2 with s^2 + 5k^2 = M
    c=0; k=0
    while 5*k*k<=M:
        s=isq(M-5*k*k)
        if s is not None: c+=(1 if s==0 else 2)*(1 if k==0 else 2)
        k+=1
    return c
MM=[M for M in range(1,15000) if M%5 in (1,4)]
chk('#cone(M) = r_+(M) for M = +-1 (mod 5), M < 15000', all(len(cone(M))==rplus(M) for M in MM), '%d values'%len(MM))
chk('#{(s,k) in Z^2: s^2 + 5k^2 = M} = 2 r_-(M) for M = +-1 (mod 5), M < 15000 (every ideal of norm M in Z[sqrt(-5)] is principal)', all(rep5(M)==2*rminus(M) for M in MM))
ok=all((rep5(N)>0) != (rep5(2*N)>0) or rminus(N)==0 for N in range(1,6000) if N%5) and all((rep5(N)>0)==(chi5(N)==1) for N in range(1,6000) if N%5 and rminus(N)>0)
chk('an integer N prime to 5 that is a norm of an ideal of Z[sqrt(-5)] is of the form s^2 + 5k^2 iff (N/5) = +1, and else 2N is, N < 6000', ok)
# ---------- modulo 4 ----------
N2=30001
ph=series(N2,0,8); ps=series(N2,1,8)
def eps(x): return sgn(x//5)
def master(M):
    s=isq(M)
    return (rplus(M)+rminus(M)-(eps(2*s) if s is not None else 0))%4
chk('Proposition 4.3: c(f;n) = r_+(M) + r_-(M) - [M = s^2] (-1)^[2s/5] (mod 4), n <= 30000', all(ph[n]%4==master(5*n+1) for n in range(N2)) and all(ps[n]%4==master(5*n-1) for n in range(1,N2)))
def pred(M):
    s=isq(M)
    if s is not None:
        so=s
        while so%2==0: so//=2
        return (eps(2*s)*(1 if so%4==1 else -1))%4
    mo=M
    while mo%2==0: mo//=2
    odd=[(p,e) for p,e in fac(mo).items() if e%2]
    return 2 if (len(odd)==1 and odd[0][0]%4==3 and odd[0][1]%4==1) else 0
cnt={0:0,1:0,2:0,3:0}; ok=True
for n in range(N2):
    v=ph[n]%4; cnt[v]+=1; ok&=(v==pred(5*n+1))
for n in range(1,N2):
    v=ps[n]%4; cnt[v]+=1; ok&=(v==pred(5*n-1))
chk('Theorem 2.1 directly against the coefficients modulo 4, n <= 30000 (60001 values)', ok, 'odd: %d, 2 mod 4: %d, 0 mod 4: %d'%(cnt[1]+cnt[3],cnt[2],cnt[0]))
ok=all((ph[n]%2==1)==(isq(5*n+1) is not None) for n in range(N2)) and all((ps[n]%2==1)==(isq(5*n-1) is not None) for n in range(1,N2))
kk=set(5*k*k+2*k for k in range(-90,91)); kk2=set(5*k*k+4*k+1 for k in range(-90,91))
ok&=all((ph[n]%2==1)==(n in kk) for n in range(N2)) and all((ps[n]%2==1)==(n in kk2) for n in range(N2))
chk("the parity (Wang's Theorem 9.1): odd iff M is a square, iff n = 5k^2 + 2k (phi), n = 5k^2 + 4k + 1 (psi)", ok)
# Corollary 2.2
hits={'a':0,'b':0,'c':0}; ok=True
for f,sg in ((ph,1),(ps,-1)):
    for n in range(1 if sg<0 else 0,N2):
        M=5*n+sg; mo=M
        while mo%2==0: mo//=2
        F=fac(mo)
        a=any(p%4==1 and e==1 for p,e in F.items())
        b=any(p%4==3 and e%4==3 for p,e in F.items())
        c=sum(1 for p,e in F.items() if e%2)>=2
        if a: hits['a']+=1; ok&=(f[n]%4==0)
        if b: hits['b']+=1; ok&=(f[n]%4==0)
        if c: hits['c']+=1; ok&=(f[n]%4==0)
chk('Corollary 2.2 (a), (b), (c), n <= 30000', ok, 'cases: %s'%hits)
def classes(p,sg):
    return [r for r in range(p*p) if (5*r+sg)%p==0 and (5*r+sg)%(p*p)!=0]
ok=True; info=[]
for p in (13,17,29,37):
    for f,sg in ((ph,1),(ps,-1)):
        cl=classes(p,sg); ok&=(len(cl)==p-1)
        ok&=all(f[n]%4==0 for r in cl for n in range(r,N2,p*p))
    info.append('%d: %d'%(p,p-1))
chk('Corollary 2.2 (a) on progressions: p - 1 classes modulo p^2 for each of phi, psi, all coefficients 0 mod 4', ok, 'p: classes  '+', '.join(info))
chk('the first of them: c(phi; 169k + r) = 0 (mod 4) for r = 5 (mod 13), r != 135; c(psi; 169k + r) = 0 for r = 8 (mod 13), r != 34',
    classes(13,1)==[r for r in range(169) if r%13==5 and r!=135] and classes(13,-1)==[r for r in range(169) if r%13==8 and r!=34])
X=5*N2
nz=cnt[1]+cnt[2]+cnt[3]
print('      not divisible by 4: %d of %d coefficients with n <= 30000 (%.2f%%); among n <= 3000: %d of 6001'%(nz,2*N2-1,100.0*nz/(2*N2-1),sum(1 for n in range(3001) if ph[n]%4)+sum(1 for n in range(1,3001) if ps[n]%4)))
print('first coefficients: phi',phi[:12],' psi',psi[:12])
print('\n%d checks, %d passed, %d failed; %d s'%(len(res),sum(res),len(res)-sum(res),time.time()-t0))
