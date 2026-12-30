"""Andrews-Berndt, Ramanujan's Lost Notebook Part I (2005), Entry 12.2.1 (lost notebook p. 1), (12.2.6), book p. 264,
as printed (300 dpi image), for general c; and its case c = 1 against mu (definition) and our (AL).
Written by Claude Opus 5.5 (research session), 30 Dec 2026."""
from mpmath import mp, mpf, mpc, qp, nsum, inf
mp.dps = 30
def lhs(c, q): return qp(q, q*q)/qp(q*q, q*q)*nsum(lambda n: q**(2*n*n+n)/(1+c*q**(2*n)), [-inf, inf])
def rhs(c, q): return nsum(lambda n: (-1)**int(n)*qp(q, q*q, int(n))*q**(n*n)/(qp(-c, q*q, int(n)+1)*qp(-q*q/c, q*q, int(n))), [0, inf])
def mu(q): return nsum(lambda n: (-1)**int(n)*q**(n*n)*qp(q, q*q, int(n))/qp(-q*q, q*q, int(n))**2, [0, inf])
def AL(q): return qp(q, q*q)/qp(q*q, q*q)*(1+4*nsum(lambda k: q**(2*k*k+k)/(1+q**(2*k)), [1, inf]))
w1 = w2 = 0
for c in [mpf('0.7'), mpc('-0.4', '1.1'), mpf('3.2'), mpf(1)]:
    for q in [mpf('0.3'), mpc('0.15', '0.4'), mpf('-0.5')]:
        w1 = max(w1, abs(lhs(c, q) - rhs(c, q)))
for q in [mpf('0.3'), mpc('0.15', '0.4'), mpf('-0.5')]:
    w2 = max(w2, abs(2*lhs(1, q) - mu(q)), abs(AL(q) - mu(q)))
print('Entry 12.2.1 as printed, general c: max |L - R| = %.1e' % w1)
print('c = 1: 2*LHS = mu = (AL): max diff = %.1e' % w2)
