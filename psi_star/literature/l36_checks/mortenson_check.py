# L36 item 1: Mortenson arXiv:1609.04974v2, (1.1), (1.6), (1.7), (3.3), (3.4), (3.7), (3.8) as read on the page images,
# and Fable's double sums for theta4*phi, theta4*psi (L36 item 2b), evaluated numerically at several real and complex q.
from mpmath import mp, mpf, mpc, nsum, inf, exp, pi
mp.dps = 40
def poch(a, q, n):
    p = mpf(1)
    for i in range(n): p *= (1 - a*q**i)
    return p
def pinf(a, q, N=400):
    p = mpf(1)
    for i in range(N): p *= (1 - a*q**i)
    return p
def j(x, q): return pinf(x, q)*pinf(q/x, q)*pinf(q, q)
def J(a, m, q): return j(q**a, q**m)
def Jb(a, m, q): return j(-q**a, q**m)
def phi(q, N=200): return sum(q**((n+1)*n//2)/poch(q, q**2, n+1) for n in range(N))
def psi(q, N=200): return sum(q**((n+2)*(n+1)//2)/poch(q, q**2, n+1) for n in range(N))
def X(q, N=200): return sum((-1)**n*q**(n*n)/poch(-q, q, 2*n) for n in range(N))
def chi(q, N=200): return sum((-1)**n*q**((n+1)**2)/poch(-q, q, 2*n+1) for n in range(N))
def m(x, q, z, R=60): return sum((-1)**r*q**(r*(r-1)//2)*z**r/(1 - q**(r-1)*x*z) for r in range(-R, R+1))/j(z, q)
def f232(x, y, q, R=60):
    s = 0
    for r in range(R):
        for t in range(R):
            s += (-1)**(r+t)*x**r*y**t*q**(r*(r-1)+3*r*t+t*(t-1))
    for r in range(-R, 0):
        for t in range(-R, 0):
            s -= (-1)**(r+t)*x**r*y**t*q**(r*(r-1)+3*r*t+t*(t-1))
    return s
def hecke(q, e1, R=60):   # (sum_{a,b>=0} - sum_{a,b<0}) (-1)^{a+b} q^{a^2+3ab+b^2+e1(a+b)}
    s = 0
    for a in range(R):
        for b in range(R): s += (-1)**(a+b)*q**(a*a+3*a*b+b*b+e1*(a+b))
    for a in range(-R, 0):
        for b in range(-R, 0): s -= (-1)**(a+b)*q**(a*a+3*a*b+b*b+e1*(a+b))
    return s
def theta4(q): return 1 + 2*sum((-1)**n*q**(n*n) for n in range(1, 80))
worst = {}
def rec(name, v):
    worst[name] = max(worst.get(name, 0), abs(v))
for q in (mpf('0.2'), mpf('0.35'), mpc('0.1', '0.25'), mpc('-0.3', '0.1')):
    rec('(1.6)', phi(q) - psi(-q**4)/q + chi(q**8)/q**2 - Jb(1,2,q)*j(-q**2, -q**10)/J(2,8,q))
    rec('(1.7)', psi(q) + q*phi(-q**4) + X(q**8) - Jb(1,2,q)*j(-q**6, -q**10)/J(2,8,q))
    rec('(3.3)', J(1,2,q)*phi(q) - f232(q**2, q**2, q))
    rec('(3.4)', J(1,2,q)*psi(q) + q**2*f232(q**4, q**4, q))
    rec('(3.7)', phi(q) + m(q, q**10, q)/q + m(q, q**10, q**2)/q)
    rec('(3.8)', psi(q) + m(q**3, q**10, q) + m(q**3, q**10, q**3))
    rec('Fable theta4*phi', theta4(q)*phi(q) - hecke(q, 1))
    rec('Fable theta4*psi', theta4(q)*psi(q) - q*hecke(q, 2))
    rec('J_{1,2} = theta4', J(1,2,q) - theta4(q))
for k, v in worst.items(): print(f'{k:20s} max |difference| over 4 values of q: {mp.nstr(v, 3)}')
