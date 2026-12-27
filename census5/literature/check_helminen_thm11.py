# fast checks of hexagon:2612.06784: D(z)+D(1-z)=0; Thm 1.1(i) as q^(1/2)-series (exponents doubled, integer arithmetic)
from mpmath import mp, polylog, log, arg, fabs, im, mpc, exp, pi
import itertools
mp.dps=30
D=lambda z: im(polylog(2,z))+arg(1-z)*log(fabs(z))
for z in [mpc('0.3','0.7'), mpc('-1.2','0.4'), exp(1j*pi/3)]: print('D(z)+D(1-z) =', mp.nstr(D(z)+D(1-z),5))
print('D(e^{i pi/3}) =', D(exp(1j*pi/3)))
K=80  # coefficients in t=q^(1/2), i.e. q-exponent < 40
def mul(a,b):
    c=[0]*K
    for i,x in enumerate(a):
        if x:
            for j in range(K-i): c[i+j]+=x*b[j]
    return c
def inv_poch(n,step=2):  # 1/(q;q)_n in t
    s=[1]+[0]*(K-1)
    for j in range(1,n+1):
        g=[1 if k%(2*j)==0 else 0 for k in range(K)]; s=mul(s,g)
    return s
IP=[inv_poch(n) for n in range(13)]
N2=[[3,2,-2],[2,4,-3],[-2,-3,4]]; b2=[1,2,-2]   # 2*b
S=[0]*K
for n in itertools.product(range(13),repeat=3):
    e=sum(n[i]*N2[i][j]*n[j] for i in range(3) for j in range(3))+sum(x*y for x,y in zip(b2,n))  # = 2*(Q/2+b.n)
    if 0<=e<K:
        t=mul(mul(IP[n[0]],IP[n[1]]),IP[n[2]])
        for k in range(K-e): S[e+k]+=t[k]
psi=[0]*K
for k in range(20):
    if k*(k+1)<K: psi[k*(k+1)]+=1
G=[0]*K
for k in range(8):
    if 2*k*k<K:
        t=IP[k]
        for j in range(K-2*k*k): G[2*k*k+j]+=t[j]
qi=inv_poch(K//2)
R=mul(mul(psi,G),qi)
print('Thm 1.1(i), first 40 q-coefficients equal:', S==R, S[:12:2])
