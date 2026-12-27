"""L20 question 3: v288 Theorem 335 (3) against Berndt, Ramanujan's Notebooks III.

Identity:  (3 theta4(q^9) - theta4(q))/2 = (q^2;q^2) (-q;q^3) (-q^2;q^3).
Ramanujan's notation (Berndt III, Ch. 16 Entry 22): phi(q) = sum q^{n^2},
psi(q) = sum q^{n(n+1)/2}, chi(q) = (-q;q^2), f(-q) = (q;q).

Derivation from printed statements (page images, Berndt III p. 345,
Chapter 20 Entry 1, v := q^{1/3} chi(-q)/chi^3(-q^3)):
  (ii), 2nd eq.:  2v = 1 - phi(-q^{1/3})/phi(-q^3)
  (i),  2nd eq.:  1 + 1/v = psi(q^{1/3})/(q^{1/3} psi(q^3))
  products:       phi(-x) = chi^3(-x) psi(x)
=> (3 phi(-q^3) - phi(-q^{1/3}))/2 = phi(-q^3)(1+v) = chi(-q) psi(q^{1/3}),
   and q -> q^3:  3 phi(-q^9) - phi(-q) = 2 psi(q) chi(-q^3).
Companion printed as Entry 2(ii), p. 349: psi(q) - 3q psi(q^9) = phi(-q)/chi(-q^3).
"""
from mpmath import mp, mpf, nsum, inf, qp

mp.dps = 40
phi = lambda x: nsum(lambda n: x**(n*n), [-inf, inf])
psi = lambda x: nsum(lambda n: x**(n*(n+1)/2), [0, inf])
chi = lambda x: qp(-x, x**2)
ok = True
for q in [mpf('0.3'), mpf('-0.41'), mpf('0.77'), mpf('0.05')]:
    v3 = q*chi(-q**3)/chi(-q**9)**3                      # v with q -> q^3
    checks = {
        'v288 Thm 335 (3)': (3*phi(-q**9) - phi(-q))/2 - qp(q**2, q**2)*qp(-q, q**3)*qp(-q**2, q**3),
        'Entry 1(ii) 2nd (q->q^3)': 2*v3 - (1 - phi(-q)/phi(-q**9)),
        'Entry 1(i) 2nd (q->q^3)': 1 + 1/v3 - psi(q)/(q*psi(q**9)),
        'phi(-x) = chi^3(-x) psi(x)': phi(-q) - chi(-q)**3*psi(q),
        'compact form': 3*phi(-q**9) - phi(-q) - 2*psi(q)*chi(-q**3),
        'Entry 2(ii)': psi(q) - 3*q*psi(q**9) - phi(-q)/chi(-q**3),
    }
    for k, d in checks.items():
        good = abs(d) < mpf(10)**-30
        ok &= good
        print(f'q={float(q):+.2f}  {k:30s} {mp.nstr(d, 3):>10s}  {good}')
print('ALL PASS' if ok else 'FAILURE')
