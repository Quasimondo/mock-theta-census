"""L30 item 5: Hickerson-Mortenson, arXiv:1208.1421v1, as printed (seen on the page images):
  Definition 0.1 (0.2), p. 2:  m(x,q,z) = 1/j(z;q) * sum_r (-1)^r q^{r(r-1)/2} z^r / (1 - q^{r-1} x z)
  p. 2 (notation): j(x;q) = (x)_inf (q/x)_inf (q)_inf,  J_m = J_{m,3m}, J_{a,m} = j(q^a;q^m)
  Theorem 2.3 (2.7), p. 12:  m(x,q,z1) - m(x,q,z0) = z0 J1^3 j(z1/z0;q) j(x z0 z1;q) / (j(z0;q) j(z1;q) j(x z0;q) j(x z1;q))
  (4.1)-(4.3), p. 21:  A(q) = -m(q,q^4,q^2),  B(q) = -q^{-1} m(1,q^4,q^3),
     mu(q) = 2m(-q,q^4,-1) + 2m(-q,q^4,q) = 4m(-q,q^4,-1) - J_{2,4}^4 / J_1^3
Against ours: frak m(q) = m(1,q,-1) (v58, v64); Theorem 48 of v64: frak m = mu/2 - (q;q)^5/(4(q^2;q^2)^4) = mu/4 - A(-q);
Lemma P22 of v65: m(1,q,zeta) = frak m(q) + [P(zeta) - P(-1)]/(q;q)^3 with P of v64 (89).
Written by Claude Opus 5.5 (research session), 30 Dec 2026."""
from mpmath import mp, mpf, mpc, qp, nsum, inf, exp, pi
mp.dps = 40
def j(x, q): return qp(x, q) * qp(q/x, q) * qp(q, q)
def m(x, q, z):
    s = nsum(lambda r: (-1)**int(r) * q**(r*(r-1)/2) * z**r / (1 - q**(r-1)*x*z), [-inf, inf])
    return s / j(z, q)
def J(mm, q): return qp(q**mm, q**mm)
def Jam(a, mm, q): return j(q**a, q**mm)
def mu_def(q): return nsum(lambda n: (-1)**int(n) * q**(n*n) * qp(q, q*q, int(n)) / qp(-q*q, q*q, int(n))**2, [0, inf])
def A_def(q): return nsum(lambda n: q**(n+1) * qp(-q*q, q*q, int(n)) / qp(q, q*q, int(n)+1), [0, inf])
def B_def(q): return nsum(lambda n: q**n * qp(-q, q*q, int(n)) / qp(q, q*q, int(n)+1), [0, inf])
def P(z, q): return -nsum(lambda k: z*q**k/(1 - z*q**k)**2, [0, inf]) - nsum(lambda k: (q**k/z)/(1 - q**k/z)**2, [1, inf])
worst = {}
def rec(name, v):
    worst[name] = max(worst.get(name, 0), abs(v))
for q in [mpf('0.23'), mpf('-0.31'), mpc('0.2', '0.35'), mpc('-0.1', '0.5')]:
    rec('(4.1) A', A_def(q) + m(q, q**4, q**2))
    rec('(4.2) B', B_def(q) + m(1, q**4, q**3)/q)
    rec('(4.3) mu first', mu_def(q) - 2*m(-q, q**4, -1) - 2*m(-q, q**4, q))
    rec('(4.3) mu second', mu_def(q) - 4*m(-q, q**4, -1) + Jam(2, 4, q)**4 / J(1, q)**3)
    fm = m(1, q, -1)
    rec('Thm 48: fm = mu/2 - (q)^5/(4(q^2)^4)', fm - mu_def(q)/2 + qp(q)**5/(4*qp(q*q, q*q)**4))
    rec('Thm 48: fm = mu/4 - A(-q)', fm - mu_def(q)/4 + A_def(-q))
    rec('Andrews relation mu + 4A(-q) = (q)^5/(q^2)^4', mu_def(q) + 4*A_def(-q) - qp(q)**5/qp(q*q, q*q)**4)
    for z in [mpc('0.3', '0.8'), mpf('2.7'), mpc('-1.4', '0.2')]:
        z0, z1, x = mpc(-1), z, mpf(1)
        hm = z0 * J(1, q)**3 * j(z1/z0, q) * j(x*z0*z1, q) / (j(z0, q)*j(z1, q)*j(x*z0, q)*j(x*z1, q))
        rec('(2.7) at x=1, z0=-1', m(1, q, z1) - m(1, q, z0) - hm)
        rec('Lemma P22 = (2.7) at x=1, z0=-1', (P(z, q) - P(-1, q))/qp(q)**3 - hm)
    for z1, z0, x in [(mpc('0.3', '0.8'), mpc('1.7', '-0.4'), mpc('0.6', '0.2'))]:
        hm = z0 * J(1, q)**3 * j(z1/z0, q) * j(x*z0*z1, q) / (j(z0, q)*j(z1, q)*j(x*z0, q)*j(x*z1, q))
        rec('(2.7) general x', m(x, q, z1) - m(x, q, z0) - hm)
for k, v in worst.items(): print('%-48s max |diff| = %.2e' % (k, v))
print('m(1,q,-1) first value at q=0.23:', mp.nstr(m(1, mpf('0.23'), -1), 20))
