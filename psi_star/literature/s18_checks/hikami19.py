# Hikami, math-ph/0604007, Theorem 1 (19), p.3, read from the page image:
# int_{-inf}^{inf} e^{-a x^2}/cosh(a x) dx = -4 sqrt(pi/a) q^{3/4} h1(q) + (pi/a) q1^{-1/4} ( h2(q1^2) - 1/2 (q1^2;q1^2)^5/(q1^4;q1^4)^4 ),
# q=e^{-a}, q1=e^{-pi^2/a}; h1 = sum (-q)_{2n} q^n/(q;q^2)_{n+1}^2 (12); h2 = sum (-1)^n (q;q^2)_n q^{n^2}/(-q^2;q^2)_n^2 (13) = mu(q).
# Also: the bracket equals 2*frak_m(q1^2) with frak_m(q) = mu/2 - (q;q)^5/(4 (q^2;q^2)^4) (S18 notation).
from mpmath import mp, mpf, quad, exp, cosh, sqrt, pi, inf, nsum
mp.dps=30
def poch(a,q,n):
    p=mpf(1)
    for k in range(n): p*=(1-a*q**k)
    return p
def h1(q): return nsum(lambda n: poch(-q,q,2*int(n))*q**n/poch(q,q*q,int(n)+1)**2,[0,400])
def h2(q): return nsum(lambda n:(-1)**int(n)*poch(q,q*q,int(n))*q**(n*n)/poch(-q*q,q*q,int(n))**2,[0,100])
def P(q,N=2000): return poch(q,q,N)
for a in [mpf('0.8'), mpf('1.3'), mpf('2.5')]:
    q=exp(-a); q1=exp(-pi**2/a)
    lhs=quad(lambda x: exp(-a*x*x)/cosh(a*x),[-inf,inf])
    br=h2(q1**2)-mpf(1)/2*P(q1**2)**5/P(q1**4)**4
    rhs=-4*sqrt(pi/a)*q**(mpf(3)/4)*h1(q)+(pi/a)*q1**(-mpf(1)/4)*br
    m=h2(q1**2)/2-P(q1**2)**5/(4*P(q1**4)**4)
    print('a',a,'|lhs-rhs|',abs(lhs-rhs),' |br-2m|',abs(br-2*m))
