"""L30 item 6: Dixit-Kumar, arXiv:2411.06412v1, (1.1), p. 1, as printed (seen at 300 dpi), checked numerically.
(q^{1/4} taken as the principal power.) Written by Claude Opus 5.5 (research session), 30 Dec 2026."""
from mpmath import mp, mpf, mpc, qp, nsum, inf
mp.dps = 35
def check(a, b, q):
    q4 = lambda e: q**(mpf(e)/4)
    L = nsum(lambda m: a**(-2*m)*q**(m*m)/qp(b*q, q, int(m)), [0, inf]) * nsum(lambda n: a**n*b**n*q4(n*n)/qp(q, q, int(n)), [0, inf]) \
      + nsum(lambda m: a**(-2*m-1)*q**(m*m+m)/qp(b*q, q, int(m)), [0, inf]) * nsum(lambda n: a**n*b**n*q4((n+1)**2)/qp(q, q, int(n)), [0, inf])
    R = nsum(lambda n: a**n*q4(n*n), [-inf, inf]) / qp(b*q, q) \
      - (1-b)*nsum(lambda n: a**n*q4(n*n)*nsum(lambda l: b**l/qp(q, q, int(l)), [0, n-1]), [1, inf])
    return abs(L - R)
w = 0
for a, b, q in [(mpf('0.7'), mpf('0.4'), mpf('0.3')), (mpc('1.2', '0.3'), mpc('-0.5', '0.2'), mpf('0.25')), (mpf(1), mpf(1), mpf('0.4')), (mpf(-1), mpf(-1), mpf('0.35'))]:
    d = check(a, b, q); w = max(w, d); print(a, b, q, '%.2e' % d)
print('(1.1) as printed, max |L - R| = %.2e' % w)
