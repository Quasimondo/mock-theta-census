# L31: Hikami math-ph/0604007 (12) and (14) as printed, against -m(1,q^2,q)/(2q) (Hickerson-Mortenson m);
# and the Lambert series (G) phi(-q)^2 = 1 + 4 sum (-1)^n q^{n(n+1)/2}/(1+q^n).
from mpmath import mp, mpf, mpc, nsum, inf, qp
mp.dps = 40
def poch(a,q,n):
    p=mpf(1)
    for k in range(n): p*=1-a*q**k
    return p
def h1_12(q,N=400):   # (12): sum (-q;q)_{2n} q^n / (q;q^2)_{n+1}^2
    return sum(poch(-q,q,2*n)*q**n/poch(q,q**2,n+1)**2 for n in range(N))
def h1_14(q,R=60):    # (14): 1/2 (-q)_inf/(q)_inf sum_Z (-1)^n q^{n(n+2)}/(1-q^{2n+1})
    s=sum((-1)**n*q**(n*(n+2))/(1-q**(2*n+1)) for n in range(-R,R))
    return s*qp(-q,q)/qp(q,q)/2
def j(x,q): return qp(x,q)*qp(q/x,q)*qp(q,q)
def m(x,q,z,R=60):    # Hickerson-Mortenson (0.2)
    return sum((-1)**r*q**(r*(r-1)/mpf(2))*z**r/(1-q**(r-1)*x*z) for r in range(-R,R))/j(z,q)
for q in [mpf('0.3'), mpc('0.2','0.35'), mpc('-0.4','0.1')]:
    a,b,c=h1_12(q),h1_14(q),-m(1,q**2,q)/(2*q)
    th=nsum(lambda n:(-1)**int(n)*q**(n*n),[-inf,inf])
    G=1+4*sum((-1)**n*q**(n*(n+1)/2)/(1+q**n) for n in range(1,400))
    print(q, 'h1(12)-h1(14):', mp.nstr(abs(a-b),3), ' h1(14)+m/(2q):', mp.nstr(abs(b-c),3), ' (G):', mp.nstr(abs(th**2-G),3))
