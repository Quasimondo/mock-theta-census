# L18: v282 Theorem 324 (non-alternating unary-theta forms) and
# Andrews-Berndt LN Part I Entry 1.3.1, (1.3.1)-(1.3.2) (alternating), from page images p. 19.
from mpmath import mp, mpf, mpc, qp, nsum, inf
mp.dps = 40
def poch(a, q, n):
    p = mpf(1)
    for k in range(n): p *= 1 - a*q**k
    return p
def f0(q, N=60):  return sum(q**(n*n)/poch(-q, q, n) for n in range(N))
def f1(q, N=60):  return sum(q**(n*n+n)/poch(-q, q, n) for n in range(N))
def psi0(q, N=120): return sum(q**((n+1)*(n+2)//2)*poch(-q, q, n) for n in range(N))
def psi1(q, N=120): return sum(q**(n*(n+1)//2)*poch(-q, q, n) for n in range(N))
def E(q): return qp(q)
def uni(q, s, alt):
    return sum((-1)**(n if alt else 0)*(10*n+s)*q**(n*(5*n+s)//2) for n in range(-60, 61))
def R(q):  # R(q) = q^{1/5} (q,q^4;q^5)/(q^2,q^3;q^5), q real positive here
    return q**(mpf(1)/5)*qp(q, q**5)*qp(q**4, q**5)/(qp(q**2, q**5)*qp(q**3, q**5))
worst = 0
for q in [mpf('0.3'), mpf('-0.45'), mpc('0.2', '0.5'), mpf('0.7')]:
    pre = E(q**2)/E(q)**3
    r1 = abs(f0(q) + 2*psi0(q) - pre*uni(q, 1, False))
    r3 = abs(f1(q) + 2*psi1(q) - pre*uni(q, 3, False))
    print('v282 Thm 324  q=%s  s=1: %.2e  s=3: %.2e' % (mp.nstr(q, 4), r1, r3))
    worst = max(worst, r1, r3)
for q in [mpf('0.3'), mpf('0.55'), mpf('0.8')]:
    Rq, F5 = R(q), E(q**5)**3
    a = abs(uni(q, 3, True) - (3/Rq**2 + Rq**3)*q**(mpf(2)/5)*F5)
    b = abs(uni(q, 1, True) - (1/Rq**3 - 3*Rq**2)*q**(mpf(3)/5)*F5)
    print('LN I (1.3.1) [10n+3]: %.2e   (1.3.2) [10n+1]: %.2e   q=%s' % (a, b, q))
    worst = max(worst, a, b)
    # swapped assignment, to make sure the labels matter
    print('   swapped s (should fail): %.2e' % abs(uni(q, 1, True) - (3/Rq**2 + Rq**3)*q**(mpf(2)/5)*F5))
# are the two kinds of sums related by q -> -q?  (they should not be)
q = mpf('0.3')
print('non-alt(q) vs alt(-q), s=1: %.3e' % abs(uni(q, 1, False) - uni(-q, 1, True)))
print('PASS' if worst < 1e-25 else 'FAIL', worst)
