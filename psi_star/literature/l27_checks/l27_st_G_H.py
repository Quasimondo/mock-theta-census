# L27: Shibukawa-Tsuchimi arXiv:2603.03693v2 p. 3: 'G(q) = theta(q) f0(1/q), H(q) = theta(q^2) f0(1)' read literally.
# theta(x) = (x, q/x)_inf (p. 1); f0(w) = 0phi1(-;0;q;w q^2)/theta(w q) (p. 3); 0phi1(-;0;q;z) = sum q^{n(n-1)} z^n/(q)_n (p. 1 convention).
# theta(q) = theta(q^2) = 0 and f0 has poles there; the limits x -> 1 give -G and -H/q.
from mpmath import mp, mpf, qp, nsum, inf
mp.dps = 30; q = mpf('0.3')
th = lambda x: qp(x, q)*qp(q/x, q)
phi01 = lambda z: nsum(lambda n: q**(n*(n-1))*z**n/qp(q, q, n), [0, inf])
f0 = lambda w: phi01(w*q**2)/th(w*q)
G = nsum(lambda n: q**(n*n)/qp(q, q, n), [0, inf]); H = nsum(lambda n: q**(n*n+n)/qp(q, q, n), [0, inf])
x = 1 + mpf('1e-15')
print('lim theta(xq) f0(x/q) =', th(x*q)*f0(x/q), '  G =', G)
print('lim theta(xq^2) f0(x) =', th(x*q**2)*f0(x), '  -H/q =', -H/q)
