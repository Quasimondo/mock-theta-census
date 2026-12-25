# Allen-Osburn (arXiv:2408.09789v2): Theorem 2.2 (= Mortenson, Hecke-type false theta, D<0) and (1.9), (1.10), (1.12)/(1.13) base case.
from mpmath import mp, mpf, mpc, binomial as B, exp, pi
mp.dps = 30
N = 60
def sg(r): return 1 if r >= 0 else -1
def Theta(x, q):  # (x)_inf (q/x)_inf (q)_inf = sum (-1)^n q^{n(n-1)/2} x^n
    return sum((-1)**n * q**(n*(n-1)//2) * x**n for n in range(-N, N+1))
def f(a, b, c, x, y, q):
    s = 0
    for r in range(-N, N):
        for t in range(-N, N):
            w = (sg(r)+sg(t))//2
            if w: s += w*(-1)**(r+t)*x**r*y**t*q**(a*r*(r-1)//2 + b*r*t + c*t*(t-1)//2)
    return s
def thm22(a, b, c, x, y, q):
    D = b*b - a*c; assert D < 0
    s = 0
    for i in range(a):
        base = q**(a*B(b+1,2) - c*B(a+1,2) - i*D) * (-y)**a / (-x)**b
        s += (-y)**i*q**(c*B(i,2))*Theta(q**(b*i)*x, q**a)*sum(sg(r)*base**r*q**(-a*D*B(r+1,2)) for r in range(-N, N))
    for i in range(c):
        base = q**(c*B(b+1,2) - a*B(c+1,2) - i*D) * (-x)**c / (-y)**b
        s += (-x)**i*q**(a*B(i,2))*Theta(q**(b*i)*y, q**c)*sum(sg(r)*base**r*q**(-c*D*B(r+1,2)) for r in range(-N, N))
    return s/2
q = mpc(0.3, 0.2); x = mpc(0.7, 0.4); y = mpc(-0.5, 0.9)
ok = True
for (a, b, c) in [(1,1,2), (2,1,1), (1,1,3), (2,1,3), (3,2,2), (2,2,3)]:
    L, R = f(a,b,c,x,y,q), thm22(a,b,c,x,y,q); e = abs(L-R)
    print("Thm 2.2", (a,b,c), "D=%d" % (b*b-a*c), "err %.1e" % e); ok &= e < 1e-20
# (1.9): U(-x;q) = (1+x) sum x^{3n} q^{n(3n+1)/2}(1-x^2q^{2n+1}) - (1+x)(q)_inf/Theta(-x;q) sum (-1)^n x^{2n+1} q^{n(n+1)/2}
def poch(a, q, n):
    p = 1
    for k in range(n): p *= 1 - a*q**k
    return p
def U(x, q): return sum(q**n/(poch(x*q, q, n)*poch(q/x, q, n)) for n in range(N))
qinf = poch(q, q, 200)
xx = mpc(0.6, -0.3)
lhs = U(-xx, q)
rhs = (1+xx)*sum(xx**(3*n)*q**(n*(3*n+1)//2)*(1-xx**2*q**(2*n+1)) for n in range(N)) - (1+xx)*qinf/Theta(-xx, q)*sum((-1)**n*xx**(2*n+1)*q**(n*(n+1)//2) for n in range(N))
print("(1.9) err %.1e" % abs(lhs-rhs)); ok &= abs(lhs-rhs) < 1e-20
# (1.10): U(x;q) = (1-x)/(q)^2 [sum_{r,s>=0} - sum_{r,s<0}] (-1)^{r+s} q^{r^2/2+2rs+s^2/2+3r/2+s/2}/(1-xq^r)
def g(t, m, x, q):
    s = 0
    for r in range(-N, N):
        for u in range(-N, N):
            w = (sg(r)+sg(u))//2
            if w: s += w*(-1)**(r+u)*q**(mpf(r*r)/2+2*t*r*u+mpf(u*u)/2+mpf(t+1+m)/2*r+mpf(t+1-m)/2*u)/(1-x*q**r)
    return s
rhs = (1-xx)/qinf**2*g(1, 1, xx, q)
print("(1.10)-(1.12) err %.1e" % abs(U(xx, q)-rhs)); ok &= abs(U(xx, q)-rhs) < 1e-20
print("ALL PASS" if ok else "FAIL")
