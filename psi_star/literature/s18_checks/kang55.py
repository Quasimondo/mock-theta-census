# Kang, Compos. Math. 145 (2009), arXiv:0806.1878 p.11 (5.5): K'(w) = (q;q^2)/(q^2;q^2) {1+(1-w)(1-1/w) sum_{n>=1} (1+q^{2n})q^{2n^2+n}/((1-q^{2n}/w)(1-wq^{2n}))}
# with K'(w) = sum (-1)^n q^{n^2}(q;q^2)_n/((wq^2;q^2)_n (q^2/w;q^2)_n) (p.4, Thm 1.5). At w=-1, K'=mu(q) and (5.5) is the project's (AL).
from mpmath import mp, mpf, mpc, nsum
mp.dps=30
def poch(a,q,n):
    p=mpf(1)
    for k in range(n): p*=(1-a*q**k)
    return p
def Kp(w,q): return nsum(lambda n:(-1)**int(n)*q**(n*n)*poch(q,q*q,int(n))/(poch(w*q*q,q*q,int(n))*poch(q*q/w,q*q,int(n))),[0,150])
def rhs(w,q):
    pre=poch(q,q*q,300)/poch(q*q,q*q,300)
    return pre*(1+(1-w)*(1-1/w)*nsum(lambda n:(1+q**(2*n))*q**(2*n*n+n)/((1-q**(2*n)/w)*(1-w*q**(2*n))),[1,150]))
for w,q in [(mpf(-1),mpf('0.4')),(mpc(0.3,0.8),mpf('0.35')),(mpf(-1),mpc(0.1,0.5)),(mpc(-2,0.5),mpc(0.2,0.3))]:
    print(w,q,abs(Kp(w,q)-rhs(w,q)))
