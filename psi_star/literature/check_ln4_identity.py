"""L15 part 1: Andrews, Lost Notebook IV (Adv. Math. 53 (1984)), (1.10)_R, (1.11)_R, (4.1)_R
= KKSW (10) = our v3(q) = v1(-q) + 2P(q). Read from page images pp. 57, 64-66, 70."""
from mpmath import mp, mpf, mpc, qp, nsum, inf
mp.dps = 40
def poch(a, q, n):
    r = mpf(1)
    for j in range(n): r *= 1 - a*q**j
    return r
def S(f, N=120): return sum(f(n) for n in range(N))
def check(q):
    lhs0 = qp(q, q)/qp(-q, q) * S(lambda m: q**(m*(m+1)//2)/poch(q**2, q**2, m))
    v3 = S(lambda n: (-1)**n*q**(n*(n+1)//2)/poch(-q, q, n)**2)
    v1m = S(lambda n: (-q)**(n*(n+1)//2)/poch(-q**2, q**2, n))
    P = S(lambda m: (-1)**(m-1)*q**(2*m*m)/poch(-q, q**2, 2*m) if m >= 1 else 0)
    v4 = S(lambda n: (-1)**n*q**(2*n*n)/poch(-q, q**2, 2*n))
    r110 = lhs0 + v3 - 2*v1m            # (1.10)_R
    r111 = lhs0 - v3 + 4*P              # (1.11)_R: = -4 sum (-1)^{n-1} q^{2n^2}/(-q;q^2)_{2n}
    r41 = v3 - v1m - 2*P                # (4.1)_R, our statement
    r10 = v3 - (v1m - 2*v4 + 2)         # KKSW (10)
    return [abs(x) for x in (r110, r111, r41, r10)]
for q in (mpf('0.3'), mpf('-0.55'), mpc('0.4', '0.5'), mpf('0.8')):
    print(q, ['%.1e' % x for x in check(q)])
