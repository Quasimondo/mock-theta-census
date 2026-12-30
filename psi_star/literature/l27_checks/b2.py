# The pair alpha_n = (-1)^n q^{n(3n+1)/2}(1-q^{2n+1})/(1-q), beta_n = 1/(q)_n relative to a = q:
# (i) Bailey pair (1.1); (ii) inserted into the weak Bailey lemma (x = a = q) it gives H(q) = sum q^{n^2+n}/(q)_n = 1/((q^2;q^5)(q^3;q^5)).
from mpmath import mp, mpf, qp, nsum, inf
mp.dps = 40
def poch(a, b, n):
    r = mpf(1)
    for k in range(n): r *= 1 - a*b**k
    return r
q = mpf('0.43'); a = q
al = lambda n: (-1)**n*q**(n*(3*n+1)//2)*(1-q**(2*n+1))/(1-q)
print('Bailey pair, max error n<=9:', mp.nstr(max(abs(1/poch(q, q, n) - sum(al(k)/(poch(q, q, n-k)*poch(a*q, q, n+k)) for k in range(n+1))) for n in range(10)), 3))
lhs = nsum(lambda n: q**(n*n+n)/qp(q, q, int(n)), [0, inf])
rhs = nsum(lambda n: q**(n*n+n)*al(int(n)), [0, inf])/qp(q**2, q)
H = 1/(qp(q**2, q**5)*qp(q**3, q**5))
print('sum a^n q^{n^2} beta_n =', mp.nstr(lhs, 25), ' (1/(aq)_inf) sum a^n q^{n^2} alpha_n =', mp.nstr(rhs, 25), ' H =', mp.nstr(H, 25))
