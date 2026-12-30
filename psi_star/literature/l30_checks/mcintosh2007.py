"""L30 item 1: McIntosh, Second order mock theta functions, Canad. Math. Bull. 50 (2007) 284-290, as printed (page images):
p. 285: A, B, mu (definitions); the three transformation formulas quoted from [1] = Andrews, LNM 899 (unnumbered);
J, K Mordell integrals.  p. 288 (9): 4 alpha(q) = (-q;q^2)^5 (q^2;q^2) - mu(-q), 'Equation (3.28) of [1] is equivalent to';
alpha(q) as read off line 1 of (8), p. 287: 4 alpha(q) = 4 sum q^{n+1}(-q^2;q^2)_n/(q;q^2)_{n+1} (the second form of A(q), p. 285).
q = e^{-a}, q1 = e^{-b}, ab = pi^2.  Written by Claude Opus 5.5 (research session), 30 Dec 2026."""
from mpmath import mp, mpf, mpc, qp, nsum, inf, exp, pi, sqrt, quad, cosh
mp.dps = 30
def A(q): return nsum(lambda n: q**(n+1)*qp(-q*q, q*q, int(n))/qp(q, q*q, int(n)+1), [0, inf])
def A1(q): return nsum(lambda n: q**((n+1)**2)*qp(-q, q*q, int(n))/qp(q, q*q, int(n)+1)**2, [0, inf])
def B(q): return nsum(lambda n: q**n*qp(-q, q*q, int(n))/qp(q, q*q, int(n)+1), [0, inf])
def B1(q): return nsum(lambda n: q**(n*(n+1))*qp(-q*q, q*q, int(n))/qp(q, q*q, int(n)+1)**2, [0, inf])
def mu(q): return nsum(lambda n: (-1)**int(n)*q**(n*n)*qp(q, q*q, int(n))/qp(-q*q, q*q, int(n))**2, [0, inf])
def J(a): return quad(lambda x: exp(-a*x*x)/cosh(a*x), [0, inf])
def K(a): return quad(lambda x: exp(-a*x*x/2)*cosh(a*x/2)/cosh(a*x), [0, inf])
w = {}
def rec(k, v): w[k] = max(w.get(k, 0), abs(v))
for a in [mpf(1), mpf('2.5'), mpf('0.7'), mpc('1.3', '0.6')]:
    b = pi**2/a; q, q1 = exp(-a), exp(-b)
    rec('A: two series equal', A(q) - A1(q)); rec('B: two series equal', B(q) - B1(q))
    rec('first  (= our L1)', q**(-mpf(1)/8)*mu(q) - sqrt(8*pi/a)*q1**(mpf(1)/2)*B(q1) - sqrt(2*a/pi)*J(a/2))
    rec('second (= our L)',  q**(-mpf(1)/8)*A(q) - sqrt(pi/(16*a))*q1**(-mpf(1)/8)*mu(-q1) + sqrt(a/(2*pi))*K(a))
    rec('third  (= our L3)', q**(-mpf(1)/8)*A(-q) - sqrt(pi/(2*a))*q1**(mpf(1)/2)*B(-q1) + sqrt(a/(8*pi))*J(a/2))
    rec('J(a) = sqrt(pi^3/a^3) J(b)', J(a) - sqrt(pi**3/a**3)*J(b)); rec('K(a) = sqrt(pi^3/a^3) K(b)', K(a) - sqrt(pi**3/a**3)*K(b))
for q in [mpf('0.3'), mpf('-0.45'), mpc('0.2', '0.4')]:
    rec('(9) with alpha = A', 4*A(q) - qp(-q, q*q)**5*qp(q*q, q*q) + mu(-q))
for k, v in w.items(): print('%-30s max |diff| = %.1e' % (k, v))
