# F_j(1/q) for the seventh-order functions, from the defining series rewritten exactly (Q=1/q):
# F0(1/q)=sum (-1)^n q^{n(n+1)/2}/(q^{n+1})_n, F1(1/q)=sum_{n>=1} (-1)^n q^{n(n-1)/2}/(q^n)_n, F2(1/q)=-q*sum (-1)^n q^{n(n+3)/2}/(q^{n+1})_{n+1}
K=60
def mul(a,b):
    c=[0]*K
    for i,x in enumerate(a):
        if x:
            for j in range(K-i): c[i+j]+=x*b[j]
    return c
def inv1(k):  # 1/(1-q^k)
    return [1 if (i%k==0) else 0 for i in range(K)]
def invpoch(start,length):
    s=[1]+[0]*(K-1)
    for k in range(start,start+length): s=mul(s,inv1(k))
    return s
def add(acc,ser,shift,sgn):
    for i in range(K-shift): acc[i+shift]+=sgn*ser[i]
F0=[0]*K;F1=[0]*K;F2=[0]*K
for n in range(0,15):
    e=n*(n+1)//2
    if e<K: add(F0,invpoch(n+1,n),e,(-1)**n)
    e=n*(n+3)//2
    if e+1<K: add(F2,invpoch(n+1,n+1),e+1,-(-1)**n)
for n in range(1,15):
    e=n*(n-1)//2
    if e<K: add(F1,invpoch(n,n),e,(-1)**n)
def psi(a,n,P=84):
    r=n%P; return 1 if r==a%P else (-1 if r==(-a)%P else 0)
def theta(chi,r):  # sum_n>0 chi(n) q^{(n^2-r^2)/168}
    s=[0]*K
    for n in range(1,800):
        if (n*n-r*r)%168==0:
            e=(n*n-r*r)//168
            if 0<=e<K: s[e]+=chi(n)
    return s
hik=[lambda n: psi(1,n)-psi(13,n)-psi(29,n)+psi(41,n),
     lambda n: -psi(5,n)-psi(19,n)-psi(23,n)-psi(37,n),
     lambda n: -psi(11,n)-psi(17,n)-psi(25,n)-psi(31,n)]
def v287chi(j):
    p=7;a=[6*j-p,7*p-6*j,6*j+p,5*p-6*j]
    return lambda n: sum(psi(x,n) for x in a)
H=[theta(hik[0],1),theta(hik[1],5),theta(hik[2],11)]
V=[[-x for x in theta(v287chi(1),1)],[-x for x in theta(v287chi(2),5)],[0]+[-x for x in theta(v287chi(3),11)][:K-1]]
H[2]=[0]+H[2][:K-1]   # F2(1/q)=q*F2*
for j,F in enumerate((F0,F1,F2)):
    print('F%d(1/q):'%j,F[:16]); print('   Hikami Prop 9 equal:',F==H[j],'  v287 Thm 334 equal:',F==V[j])
    if F!=H[j]: print('   first diff Hikami at q^',[i for i in range(K) if F[i]!=H[j][i]][:3])
print('v287 a_r for j=1..3:',[[6*j-7,49-6*j,6*j+7,35-6*j] for j in (1,2,3)])
