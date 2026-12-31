# Independent check of Andrews, Trans. AMS 293 (1986), Theorem 9, (6.3) as printed on p. 125, integer series to q^N.
N=120
def mul(a,b):
    c=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j]+=x*b[j]
    return c
def poch_series(sign,start):  # prod_{k>=start} (1 + sign*q^k)
    p=[1]+[0]*N
    for k in range(start,N+1):
        f=[0]*(N+1); f[0]=1; f[k]=sign; p=mul(p,f)
    return p
def inv(a):
    b=[0]*(N+1); b[0]=1
    for n in range(1,N+1): b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))
    return b
# left: sum (-1;q)_n q^{n(n+1)/2}
L=[0]*(N+1)
for n in range(0,N):
    e=n*(n+1)//2
    if e>N: break
    p=[1]+[0]*N
    for k in range(n):
        f=[0]*(N+1); f[0]=1; f[k]+=1; p=mul(p,f)
    for i in range(N+1-e): L[e+i]+=p[i]
pref=mul(poch_series(1,1),inv(poch_series(-1,1)))   # (-q)_inf/(q)_inf
def bracket(c):   # c(n) = exponent of the first sum
    B=[0]*(N+1); B[0]=1
    for n in range(1,N):
        e=c(n)
        if e<=N: B[e]+=2*(-1)**n
    for n in range(1,N):
        for j in range(-n+1,n):
            e=n*(5*n-1)//2-j*(3*j+1)//2
            for ee,s in ((e,1),(e+n,-1)):
                if 0<=ee<=N: B[ee]+=-2*(-1)**j*s
    return B
for name,c in (("printed 2n^2+n",lambda n:2*n*n+n),("n^2+n",lambda n:n*n+n)):
    R=mul(pref,bracket(c)); d=[k for k in range(N+1) if R[k]!=L[k]]
    print(name, "first differences at", d[:5] if d else "none, exact to q^%d"%N)
print("left:",L[:8])
# Wang (5.10): psi0 = -(-q)_inf/(q)_inf * S, S = sum_{n>=1} sum_{j=-n}^{n-1} (-1)^j (1-q^n) q^{n(5n-1)/2-j(3j+1)/2}
S=[0]*(N+1)
for n in range(1,N):
    for j in range(-n,n):
        e=n*(5*n-1)//2-j*(3*j+1)//2
        for ee,s in ((e,1),(e+n,-1)):
            if 0<=ee<=N: S[ee]+=(-1)**j*s
W=[-x for x in mul(pref,S)]
psi0=[(L[k]-(1 if k==0 else 0))//2 for k in range(N+1)]
d=[k for k in range(N+1) if W[k]!=psi0[k]]
print("Wang (5.10):", d[:5] if d else "exact to q^%d"%N)
# Andrews's bracket with j<n (|j|<n) vs Wang's range j=-n..n-1
