# Compare as power series to O(q^N): psi0, psi1 definitions; Andrews (6.3), (6.7) as printed; Wang (5.10), (5.15); v244 Lemma P329.
N=400
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i):
                if b[j]: c[i+j]+=x*b[j]
    return c
def poch_inf(sign):  # prod (1 + sign*q^k), k>=1
    p=[0]*N; p[0]=1
    for k in range(1,N):
        p=[p[i]+(sign*p[i-k] if i>=k else 0) for i in range(N)]
    return p
def inv(a):
    b=[0]*N; b[0]=1  # a[0]=1
    for n in range(1,N): b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))
    return b
qm=poch_inf(-1); qp=poch_inf(1); R=mul(qp,inv(qm))   # (-q)_inf/(q)_inf
theta4=mul(qm,inv(qp))
def psi(shift):  # psi0: q^{(n+1)(n+2)/2}(-q)_n ; psi1: q^{n(n+1)/2}(-q)_n
    s=[0]*N; p=[0]*N; p[0]=1; n=0
    while True:
        e=(n+1)*(n+2)//2 if shift==0 else n*(n+1)//2
        if e>=N: break
        for i in range(N-e): s[i+e]+=p[i]
        n+=1; p=[p[i]+(p[i-n] if i>=n else 0) for i in range(N)]
    return s
psi0,psi1=psi(0),psi(1)
def add(s,e,c):
    if 0<=e<N: s[e]+=c
# Andrews (6.3) bracket, |j|<n
br=[0]*N; br[0]=1
for n in range(1,40):
    add(br,2*n*n+n,2*(-1)**n)
    for j in range(-n+1,n):
        e=n*(5*n-1)//2-j*(3*j+1)//2
        add(br,e,-2*(-1)**abs(j)); add(br,e+n,2*(-1)**abs(j))
lhs=[2*x for x in psi0]; lhs[0]+=1
A63=mul(R,br); print('Andrews (6.3) as printed:', lhs==A63, [i for i in range(N) if lhs[i]!=A63[i]][:5])
# Andrews (6.7) / Wang (5.15)
s=[0]*N
for n in range(0,40):
    for j in range(-n,n+1):
        e=n*(5*n+3)//2-j*(3*j+1)//2
        add(s,e,(-1)**abs(j)); add(s,e+2*n+1,-(-1)**abs(j))
print('Andrews (6.7) = Wang (5.15):', mul(R,s)==psi1)
# Wang (5.10)
s=[0]*N
for n in range(1,40):
    for j in range(-n,n):
        e=n*(5*n-1)//2-j*(3*j+1)//2
        add(s,e,-(-1)**abs(j)); add(s,e+n,(-1)**abs(j))
W=mul(R,s); print('Wang (5.10) as printed:', W==psi0, [ (i,W[i],psi0[i]) for i in range(N) if W[i]!=psi0[i]][:5])
# v244 P329
def P329(c,lin):
    s=[0]*N
    for r in range(-40,40):
        for t in range(-60,60):
            if 3*abs(10*r+c)>5*abs(6*t+1):
                e2=5*r*r+lin*r-3*t*t-t
                assert e2%2==0
                add(s,e2//2,(1 if 10*r+c>0 else -1)*(-1)**abs(t))
    return s
print('P329 psi0:', P329(1,1)==mul(theta4,psi0), ' P329 psi1:', P329(3,3)==mul(theta4,psi1))
s=[0]*N
for n in range(0,40):
    for j in range(-n,n+1):
        e=n*(5*n+3)//2-j*(3*j+1)//2
        add(s,e,(-1)**abs(j)); add(s,e+2*n+1,-(-1)**abs(j))
X=mul(R,s); print('6.7 diffs', [(i,X[i],psi1[i]) for i in range(N) if X[i]!=psi1[i]][:6]); print(psi1[:12], X[:12])
print('theta4*psi1 vs s', [(i, mul(theta4,psi1)[i], s[i]) for i in range(30) if mul(theta4,psi1)[i]!=s[i]][:8])
for name,ex in [('2n^2+n (printed)',lambda n:2*n*n+n),('n^2+n',lambda n:n*n+n)]:
    br=[0]*N; br[0]=1
    for n in range(1,40):
        add(br,ex(n),2*(-1)**n)
        for j in range(-n+1,n):
            e=n*(5*n-1)//2-j*(3*j+1)//2
            add(br,e,-2*(-1)**abs(j)); add(br,e+n,2*(-1)**abs(j))
    X=mul(R,br); print('(6.3) with', name, ':', X==lhs, 'first diffs', [(i,X[i],lhs[i]) for i in range(N) if X[i]!=lhs[i]][:3])
# LHS of (6.3) from Andrews's own definition sum (-1;q)_n q^{n(n+1)/2}
s=[0]*N; p=[0]*N; p[0]=1; n=0
while n*(n+1)//2<N:
    e=n*(n+1)//2
    for i in range(N-e): s[i+e]+=p[i]
    # multiply p by (1+q^n) : (-1;q)_{n+1} = (-1;q)_n (1+q^n)
    p=[p[i]+(p[i-n] if i>=n else 0) for i in range(N)]; n+=1
print('Andrews LHS of (6.3) = 1+2psi0:', s==lhs)
