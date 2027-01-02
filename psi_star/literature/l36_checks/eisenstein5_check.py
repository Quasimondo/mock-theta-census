# L36 item 6: (q;q)^5/(q^5;q^5) = 1 - 5 sum (n/5) n q^n/(1-q^n); q R'/R = (1/5)(q;q)^5/(q^5;q^5);
# and Andrews-Berndt, Lost Notebook I, (14.4.2) (p. 323) as printed vs. with the factor 1/(5q) on the right.
from mpmath import mp, mpf, diff, log
mp.dps = 30
def f(q): # f(-q) = (q;q)_inf
    p = mpf(1)
    for k in range(1, 3000): p *= 1 - q**k
    return p
def leg5(n): return [0, 1, -1, -1, 1][n % 5]
def R(q):
    p = q**(mpf(1)/5)
    for n in range(0, 600): p *= (1-q**(5*n+1))*(1-q**(5*n+4))/((1-q**(5*n+2))*(1-q**(5*n+3)))
    return p
for q in (mpf('0.1'), mpf('0.3'), mpf('0.5')):
    lhs = f(q)**5/f(q**5)
    e1 = lhs - (1 - 5*sum(leg5(n)*n*q**n/(1-q**n) for n in range(1, 3000)))
    e2 = q*diff(lambda t: log(R(t)), q)/ (lhs/5) - 1
    s = 1/(5*q) - sum((5*n+1)*q**(5*n)/(1-q**(5*n+1)) + (5*n+4)*q**(5*n+3)/(1-q**(5*n+4)) - (5*n+2)*q**(5*n+1)/(1-q**(5*n+2)) - (5*n+3)*q**(5*n+2)/(1-q**(5*n+3)) for n in range(0, 800))
    print(f'q={q}: identity 1: {mp.nstr(e1,3)}; qR\'/R vs (1/5)quotient, rel. err: {mp.nstr(e2,3)}; (14.4.2) LHS = {mp.nstr(s,12)}, printed RHS f^5/f = {mp.nstr(lhs,12)}, RHS/(5q) = {mp.nstr(lhs/(5*q),12)}')
