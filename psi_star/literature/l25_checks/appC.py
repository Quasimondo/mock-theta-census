from mpmath import *
mp.dps=25
N=120
def poch(a,q,n):
    p=mpf(1)
    for k in range(n): p*=1-a*q**k
    return p
psi0=lambda q: sum(q**((n+1)*(n+2)//2)*poch(-q,q,n) for n in range(N))
psi1=lambda q: sum(q**(n*(n+1)//2)*poch(-q,q,n) for n in range(N))
f0=lambda q: sum(q**(n*n)/poch(-q,q,n) for n in range(N))
f1=lambda q: sum(q**(n*n+n)/poch(-q,q,n) for n in range(N))
phi0=lambda q: sum(q**(n*n)*poch(-q,q*q,n) for n in range(N))
phi1=lambda q: sum(q**((n+1)**2)*poch(-q,q*q,n) for n in range(N))
chi0=lambda q: sum(q**n/poch(q**(n+1),q,n) for n in range(N))
chi1=lambda q: sum(q**n/poch(q**(n+1),q,n+1) for n in range(N))
def L(r,a): return quad(lambda x: exp(-1.5*a*x*x)*(cosh((3*r-2)*a*x)+cosh((3*r-1)*a*x))/cosh(1.5*a*x),[0,inf])
s5=sqrt(5); M=[[2/s5*sin(pi/5),2/s5*sin(2*pi/5)],[2/s5*sin(2*pi/5),-2/s5*sin(pi/5)]]
cands={'(9) chi':lambda Q:(2-chi0(Q),-Q*chi1(Q)),
 '(67)':lambda Q:(-3*psi0(-sqrt(Q)),3*sqrt(Q)*psi1(-sqrt(Q))),
 '(68)':lambda Q:(1.5*f0(-sqrt(Q)),-1.5*sqrt(Q)*f1(-sqrt(Q))),
 '(69)':lambda Q:(1.5*(phi0(-Q)-psi0(sqrt(Q))),-1.5*(phi1(-Q)+sqrt(Q)*psi1(sqrt(Q))))}
for al in [mpf('0.8'),mpf('1.3')]:
    Q=exp(-2*al); Q1=exp(-2*pi**2/al)
    Lv=[sqrt(135*al/pi)*L(mpf(1)/5,10*al), sqrt(135*al/pi)*L(mpf(2)/5,10*al)]
    for k,f in cands.items():
        K=f(Q); K1=f(Q1)
        a=[Q**(-mpf(1)/120)*K[0],Q**(-mpf(49)/120)*K[1]]; b=[Q1**(-mpf(1)/120)*K1[0],Q1**(-mpf(49)/120)*K1[1]]
        R=[a[j]+sqrt(pi/al)*(M[j][0]*b[0]+M[j][1]*b[1]) for j in range(2)]
        print(al,k,[nstr(Lv[j]-R[j],4) for j in range(2)])
