"""L30 item 3 (secondary): Kang, Korean J. Math. 25 (2017) 87-97, (2.1), (2.5) p. 89, (2.6), (2.7) p. 90, as printed (page images).
(2.5) K(q^4) + 2qB(q) = (q^2;q^2)(q^4;q^4)^3(q^8;q^8) / ((q)^2 (q^16;q^16)^2)   [cited as Gordon-McIntosh survey eq. (5.2)]
(2.6) K(q) + 4A(-q) = (q)^5/(q^2;q^2)^4;  (2.7) (B(q)+B(-q))/2 = (q^4;q^4)^5/(q^2;q^2)^4.   K = mu.
Exact series in Z[[q]] to q^N. Written by Claude Opus 5.5 (research session), 30 Dec 2026."""
from fractions import Fraction
N = 160
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
def inv(a):
    b = [0]*(N+1); b[0] = Fraction(1, a[0])
    for n in range(1, N+1): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))/a[0]
    return b
def sub(a, k):   # a(q^k)
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if i*k <= N: c[i*k] = x
    return c
def neg(a): return [x*(-1)**i for i, x in enumerate(a)]
def prod(sign, step, start, n=None):   # prod_{j<n} (1 + sign q^{start+step j})
    p = [0]*(N+1); p[0] = 1; j = 0
    while (n is None or j < n) and start+step*j <= N:
        e = start+step*j; f = [0]*(N+1); f[0] = 1; f[e] += sign; p = mul(p, f); j += 1
    return p
def series(term, nmax):
    s = [0]*(N+1)
    for n in range(nmax):
        e, t = term(n)
        if e > N: break
        for i in range(N+1-e): s[i+e] += t[i]
    return s
A = series(lambda n: ((n+1)**2, mul(prod(1, 2, 1, n), inv(mul(prod(-1, 2, 1, n+1), prod(-1, 2, 1, n+1))))), 20)
B = series(lambda n: (n*(n+1), mul(prod(1, 2, 2, n), inv(mul(prod(-1, 2, 1, n+1), prod(-1, 2, 1, n+1))))), 20)
K = series(lambda n: (n*n, [x*(-1)**n for x in mul(prod(-1, 2, 1, n), inv(mul(prod(1, 2, 2, n), prod(1, 2, 2, n))))]), 20)
e = {k: prod(-1, k, k) for k in (1, 2, 4, 8, 16)}
lhs5 = [a + 2*b for a, b in zip(sub(K, 4), [0]+B[:N])]
rhs5 = mul(mul(e[2], mul(e[4], mul(e[4], mul(e[4], e[8])))), inv(mul(mul(e[1], e[1]), mul(e[16], e[16]))))
rhs5_den = mul(mul(e[2], mul(e[4], mul(e[4], e[4]))), inv(mul(mul(e[1], e[1]), mul(e[16], mul(e[16], e[8])))))
print('(2.5) as printed ((q^8;q^8) in the numerator), to q^%d:' % N, lhs5 == rhs5)
print('(2.5) with (q^8;q^8) in the denominator (v63 page-reader reading):', lhs5 == rhs5_den)
p5 = mul(e[1], mul(e[1], mul(e[1], mul(e[1], e[1])))); d4 = inv(mul(e[2], mul(e[2], mul(e[2], e[2]))))
print('(2.6):', [a + 4*b for a, b in zip(K, neg(A))] == mul(p5, d4))
print('(2.7):', [Fraction(a + b, 2) for a, b in zip(B, neg(B))] == mul(sub(p5, 4), d4))
