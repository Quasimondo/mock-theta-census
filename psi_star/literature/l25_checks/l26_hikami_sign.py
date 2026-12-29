# L26: sign of Hikami math-ph/0506073 (3.4) and the left side of Proposition 1 (3.6). mpmath, ~2 s.
from mpmath import mp, mpf, qp, nsum, inf
mp.dps = 30
def chi1(q): return nsum(lambda n: q**n/qp(q**(n+1), q, n+1), [0, inf])
def S(q): return nsum(lambda n: (-1)**n*q**(mpf(3)/2*n*(n+1))/qp(q**(n+1), q, n+1), [0, inf])
for q in (mpf(2), mpf(3)):
    print('q =', q, ' q^-1 chi1(1/q) =', chi1(1/q)/q, '  sum of (3.4) =', S(q))
def psi(a, n): r = n % 60; return (1 if r == a else 0) - (1 if r == (60-a) % 60 else 0)
chi = lambda n: sum(psi(a, n) for a in (7, 13, 17, 23))
q = mpf('0.3')
print('|q| < 1: sum of (3.4) =', S(q), '  right side of (3.6) =', sum(chi(n)*q**(mpf(n*n-49)/120) for n in range(3000)))
