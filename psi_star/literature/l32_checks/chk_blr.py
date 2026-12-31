# BLR (1.4) definitions of F1(1,1;q), F3(1,1;q) (k=1: H_n = 1) vs (3.8) at k=l=1, exact to q^N.
N=300
def add(s,e,c):
    if 0<=e<N: s[e]+=c
def defn(shift):  # F1: sum_{n>=0} (q)_n (-1)^n q^{n(n+1)/2};  F3: sum_{n>=1} (q)_{n-1} (-1)^n q^{n(n+1)/2}
    s=[0]*N; p=[0]*N; p[0]=1   # p = (q)_m
    m=0
    for n in range(0 if shift==0 else 1, 40):
        target = n if shift==0 else n-1
        while m<target:
            m+=1; p=[p[i]-(p[i-m] if i>=m else 0) for i in range(N)]
        e=n*(n+1)//2
        if e>=N: break
        for i in range(N-e): s[i+e]+=(-1)**n*p[i]
    return s
k=l=1
F1=[0]*N; F3=[0]*N
for n in range(0,60):
    for v in range(-n,n+1):
        num=2*((k+1)*n*n+k*n+n*(n+1)//2)-((2*k+1)*v*v+(2*k-(2*l-1))*v); assert num%2==0; e=num//2
        add(F1,e,(-1)**abs(n+v)); add(F1,e+2*n+1,-(-1)**abs(n+v))
for n in range(1,60):
    for v in range(-n,n):
        num=2*((k+1)*n*n+n*(n-1)//2)-((2*k+1)*v*v+(2*k-(2*l-1))*v); assert num%2==0; e=num//2
        add(F3,e,-(-1)**abs(n+v)); add(F3,e+n,-(-1)**abs(n+v))
print('F1(1,1): (3.8) = (1.4):', F1==defn(0)); print('F3(1,1): (3.8) = (1.4):', F3==defn(1)); print(defn(0)[:12], defn(1)[:12])
