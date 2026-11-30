"""Mortenson, arXiv:2209.13472v3, (1.7), (2.1)-(2.3) (PDF from Mario; Claude Opus, 30 Nov 2026), checked numerically
against the defining series of McIntosh's second-order A, B, mu (as in v58):
  m(x, z; q) = (1/Theta(z; q)) sum_r (-1)^r q^{r(r-1)/2} z^r/(1 - q^{r-1} x z),  Theta(x; q) = (x)_inf (q/x)_inf (q)_inf,
  A2(q) = -m(q, q^2; q^4),  B2(q) = -q^{-1} m(1, q^3; q^4),
  mu2(q) = 2m(-q, -1; q^4) + 2m(-q, q; q^4) = 4m(-q, -1; q^4) - Theta(q^2; q^4)^4/(q;q)^3_inf.
Hence for y(q) = mu(-q)/4 - A(q) of v58: y(q) = m(q, -1; q^4) + m(q, q^2; q^4) - [Theta(q^2; q^4)^4/(q;q)^3_inf](-q)/4."""
import mpmath as mp
mp.mp.dps = 30
def qp(a, q, M=3000):
    p = mp.mpc(1); t = mp.mpc(a)
    for _ in range(M):
        p *= 1 - t; t *= q
        if abs(t) < mp.mpf(10)**-35: break
    return p
def Th(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def m(x, z, q, R=80): return mp.fsum((-1)**r*q**(r*(r - 1)//2)*z**r/(1 - q**(r - 1)*x*z) for r in range(-R, R + 1))/Th(z, q)
def poch(a, q, n, s=1):
    p = mp.mpc(1)
    for j in range(n): p *= 1 + s*a*q**j
    return p
def A2(q): return mp.fsum(q**((n + 1)**2)*poch(q, q*q, n)/poch(q, q*q, n + 1, -1)**2 for n in range(120))
def B2(q): return mp.fsum(q**n*poch(q, q*q, n)/poch(q, q*q, n + 1, -1) for n in range(400))
def mu2(q): return mp.fsum((-1)**n*q**(n*n)*poch(q, q*q, n, -1)/poch(q*q, q*q, n)**2 for n in range(120))
for q in (mp.mpc(0.3, 0.4), mp.mpc(-0.5, 0.2), mp.mpc(0.1, -0.6)):
    q4 = q**4; th = Th(q*q, q4)**4/qp(q, q)**3
    e1 = abs(A2(q) + m(q, q*q, q4)); e2 = abs(B2(q) + m(1, q**3, q4)/q)
    e3 = abs(mu2(q) - 2*m(-q, -1, q4) - 2*m(-q, q, q4)); e4 = abs(mu2(q) - 4*m(-q, -1, q4) + th)
    qm = -q; thm = Th(qm*qm, qm**4)**4/qp(qm, qm)**3
    y = mu2(-q)/4 - A2(q); e5 = abs(y - m(q, -1, q4) - m(q, q*q, q4) + thm/4)
    print(f'q = {mp.nstr(q, 3)}: (2.1) {mp.nstr(e1, 3)}; (2.2) {mp.nstr(e2, 3)}; (2.3) {mp.nstr(e3, 3)}, {mp.nstr(e4, 3)}; y as Appell sums {mp.nstr(e5, 3)}')
