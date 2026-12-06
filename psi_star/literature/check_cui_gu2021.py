"""Numerical check of Cui-Gu, Some new mock theta functions, Adv. Appl. Math.
131 (2021) 102267: Theorems 1.3-1.9 and Corollary 1.10, and the census entries
2773, 3319 (cands.json) that are E3/(1-q), E2/(1-q).  Opus, 6 Dec 2026."""
from mpmath import mp, mpf, mpc, sqrt
mp.dps = 30
def qp(a, q, n):
    p = mpf(1)
    for i in range(n): p *= 1 - a*q**i
    return p
def j(x, q, N=200): return qp(x, q, N)*qp(q/x, q, N)*qp(q, q, N)
def mHM(x, q, z, R=40):
    return sum((-1)**r*q**(r*(r-1)//2)*z**r/(1 - q**(r-1)*x*z) for r in range(-R, R+1))/j(z, q)
def f(a, b, c, x, y, q, R=40):  # Hickerson-Mortenson f_{a,b,c}
    s = 0
    for r in range(-R, R):
        for t in range(-R, R):
            if (r >= 0) == (t >= 0):
                s += (1 if r >= 0 else -1)*(-1)**(r+t)*x**r*y**t*q**(a*r*(r-1)//2 + b*r*t + c*t*(t-1)//2)
    return s
def ser(term, N=120): return sum(term(n) for n in range(N))
out = []
def rep(name, a, b): out.append(f"{name}: value={mp.nstr(a,12)}  rel.err={mp.nstr(abs(a-b)/abs(a),3)}")
q = mpf('0.29')
for x in [mpc('0.41', '0.23'), mpf('-0.6')]:
    U1 = (1+x)*(1+x*q)*(1+q/x)*ser(lambda n: qp(-1, q, 2*n)*q**(3*n)/(qp(x*q, q**2, n+1)*qp(q/x, q**2, n+1)))
    rep(f"Thm 1.3 x={x}", U1, -2*x/q*(1-q)*mHM(x, q**2, q) - 2*(1+x)*mHM(-q, q**2, q))
    U2 = (1+q)*(1+x*q)*(1+q/x)*ser(lambda n: qp(-1, q**2, n)*qp(-q**3, q**2, n)*q**n/(qp(x*q, q**2, n+1)*qp(q/x, q**2, n+1)))
    rep(f"Thm 1.4 x={x}", U2, -2*(1+x)*mHM(x, q**2, q) + 2*(1-q)*mHM(-q, q**2, q))
    U3 = (1+q)*(1-x*q)*(1-q/x)*ser(lambda n: qp(q, q**2, n)*qp(-q**3, q**2, n)*(-1)**n*q**(2*n+1)/(qp(x*q**2, q**2, n+1)*qp(q**2/x, q**2, n+1)))
    rep(f"Thm 1.5 x={x}", U3, 2*(1-x)*mHM(-x, q**2, -1) - 2*(1-q)*mHM(-q, q**2, -1))
out.append(f"m(-q,q^2,q) = {mp.nstr(mHM(-q, q**2, q),15)}, m(-q,q^2,-1) = {mp.nstr(mHM(-q, q**2, -1),15)}")
E1 = ser(lambda n: q**(n*n)/qp(q, q**2, n+1)); E2 = ser(lambda n: (1-q)*q**(n*n+2*n)/qp(-q**2, q**2, n)); E3 = ser(lambda n: (1-q)*q**(n*n+n)/qp(-q, q**2, n))
psi = ser(lambda n: q**((n+1)**2)/qp(q, q**2, n+1)); phi = ser(lambda n: q**(n*n)/qp(-q**2, q**2, n)); nu = ser(lambda n: q**(n*n+n)/qp(-q, q**2, n+1))
J14 = j(q, q**4); J24 = j(q**2, q**4); I = mpc(0, 1)
rep("Thm 1.6", E1-1, -2*q**5/J14*f(1, 2, 1, q**9, q**11, q**4))
rep("Thm 1.7", E2-2, -f(1, 2, 1, I*q, -I*q, q)/J14)
rep("Thm 1.8", E3-1, -q/J24*f(1, 2, 1, I*q**1.5, -I*q**1.5, q))
out.append(f"Thm 1.9: E1-2psi-1 = {mp.nstr(E1-2*psi-1,3)}, E2+phi-2 = {mp.nstr(E2+phi-2,3)}, E3+q*nu-1 = {mp.nstr(E3+q*nu-1,3)}")
c2773 = ser(lambda n: q**(n*n+n)/qp(-q, q**2, n)); c3319 = ser(lambda n: q**(n*n+2*n)/qp(-q**2, q**2, n))
out.append(f"census 2773 = E3/(1-q): {mp.nstr(c2773 - E3/(1-q),3)};  census 3319 = E2/(1-q): {mp.nstr(c3319 - E2/(1-q),3)}")
print("\n".join(out))
