# Wang JNT 2021 p. 82 (5.22)-(5.24) as printed (from AB Lost Notebook V Entries 3.4.4, 3.4.8, 3.4.9, 3.4.11); exact to q^N.
N=300
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): c[i+j]+=x*b[j]
    return c
def inv(a):
    b=[0]*N; b[0]=1
    for n in range(1,N): b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))
    return b
def series(term):  # sum_n term(n) where term returns (exponent, poly-num list, poly-den list) via builder
    pass
def qpoch(a_exp,a_sign,step,n):  # prod_{k<n} (1 + a_sign q^{a_exp+k*step})
    p=[0]*N; p[0]=1
    for k in range(n):
        e=a_exp+k*step
        p=[p[i]+(a_sign*p[i-e] if i>=e else 0) for i in range(N)]
    return p
def shift(p,e): return [0]*e+p[:N-e] if e>=0 else None
def S(f, nmax=40):
    s=[0]*N
    for n in range(nmax):
        t=f(n)
        if t is None: continue
        s=[s[i]+t[i] for i in range(N)]
    return s
def sub(p,m):  # p(q^m)
    r=[0]*N
    for i,x in enumerate(p):
        if i*m<N: r[i*m]+=x
    return r
psi0=S(lambda n: shift(qpoch(1,1,1,n),(n+1)*(n+2)//2) if (n+1)*(n+2)//2<N else None)
psi1=S(lambda n: shift(qpoch(1,1,1,n),n*(n+1)//2) if n*(n+1)//2<N else None)
F0=S(lambda n: shift(inv(qpoch(1,-1,2,n)),2*n*n) if 2*n*n<N else None)
F1=S(lambda n: shift(inv(qpoch(1,-1,2,n+1)),2*n*n+2*n) if 2*n*n+2*n<N else None)
phi0=S(lambda n: shift(qpoch(1,1,2,n),n*n) if n*n<N else None)
phi1=S(lambda n: shift(qpoch(1,1,2,n),(n+1)**2) if (n+1)**2<N else None)
chi0=S(lambda n: shift(inv(qpoch(n+1,-1,1,n)),n) if n<N else None, 300)
chi1=S(lambda n: shift(inv(qpoch(n+1,-1,1,n+1)),n) if n<N else None, 300)
G=S(lambda n: shift(inv(qpoch(1,-1,1,n)),n*n) if n*n<N else None)
H=S(lambda n: shift(inv(qpoch(1,-1,1,n)),n*n+n) if n*n+n<N else None)
psi=[0]*N
for n in range(40):
    if n*(n+1)//2<N: psi[n*(n+1)//2]+=1
neg=lambda p:[x*(-1)**i for i,x in enumerate(p)]
l=psi0[:]; F02=sub(F0,2); l=[l[i]-F02[i] for i in range(N)]; l[0]+=1
r=shift(mul(sub(psi,2),sub(H,4)),1); print('(5.22):', l==r)
F12=shift(sub(F1,2),1); l=[psi1[i]-F12[i] for i in range(N)]; print('(5.23):', l==mul(sub(psi,2),sub(G,4)))
p0=neg(phi0); print('(5.24a) chi0 = 2F0 - phi0(-q):', chi0[:N-5]==[2*F0[i]-p0[i] for i in range(N)][:N-5])
p1=neg(phi1)  # q^{-1} phi1(-q): phi1 starts at q^1
p1s=p1[1:]+[0]; print('(5.24b) chi1 = 2F1 + q^-1 phi1(-q):', chi1[:N-5]==[2*F1[i]+p1s[i] for i in range(N)][:N-5])
