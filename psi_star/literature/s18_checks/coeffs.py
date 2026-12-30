# first coefficients of u(r), v(r) (S18 objects) in r, and in q=r^2 where integral
N=40
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N-i]): c[i+j]+=x*y
    return c
def ser(shift):
    tot=[0]*N; P=[1]+[0]*(N-1); n=0
    while n*n+shift*n<N:
        e=n*n+shift*n
        for i in range(N-e): tot[e+i]+=(-1)**n*P[i]
        f=[0]*N; f[0]=1
        if 2*n+1<N: f[2*n+1]=1   # (1+r^{2n+1})
        P=mul(P,f); n+=1
    return tot
u=ser(1); v=ser(3)
print('u:',u); print('v:',v)
