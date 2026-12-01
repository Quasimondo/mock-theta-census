#!/usr/bin/env python3
"""Addendum v79: q-Borel sums of the two divergent series on the other side.

  python3 qborel.py        (mpmath, 40 digits; Q = 0.2; 40 seconds)

 1  the sums from infinity: f_mu(z) = H_mu(1/z)/z, H_mu the q-Borel-Laplace sum (base 1/Q) of sum h_n x^n in the direction mu:
    the functional equation at general z; on the lattice z = -Q^i the components (a, b) in Psi + a nu + b Upsilon:
    b = 0 and a = -m(1, Q, mu), i.e. (a + m)/c = T(-mu)^2  (Theorem 77)
 2  the mean of the directions +-Q^(1/2) is the canonical solution (a = c^ - m); the direction -1 is the product candidate
 3  the generating function of Theorem 77 (c) in product form, and Lemma P48
 4  the sums from zero (base 1/Q^2, direction moving with the lattice): b(lambda) = T(-lambda); b = 0 at lambda = -1, -Q
    with (a + m)/c = -1, +1  (Remark; numerical only)
"""
from mpmath import mp, mpf, mpc, qp, nstr, sqrt
mp.dps = 40
Q = mpf('0.2')
mq = qp(-Q, Q); J1 = qp(Q, Q)
ip = [1/qp(Q, Q, j) for j in range(0, 400)]
def j(x, q=None):
    q = Q if q is None else q
    return qp(x, q)*qp(q/x, q)*qp(q, q)
T = lambda z: j(z)/j(-z)
def m1(z): return -z/j(z)*sum((-1)**r*Q**(r*(r + 1)//2)*z**r/(1 - z*Q**r) for r in range(-90, 91))     # m(1, Q, z) of v64
psi = qp(Q*Q, Q*Q)/qp(Q, Q*Q)
mm = (1 + 4*sum(Q**(n*(n + 1)//2)/(1 + Q**n) for n in range(1, 60)))/(4*psi)
c = J1**3/(4*psi**2)
s = sqrt(Q); chat = J1*(qp(s, Q)**8 + qp(-s, Q)**8)/8
def w(n, sign):
    if n >= 0: return sum(sign**k*Q**(-mpf(k*(k + 1))/2) for k in range(n + 1))
    if n == -1: return mpf(0)
    return (-sign)*w(-n - 2, sign) if sign == 1 else w(-n - 2, sign)
def N(i, weight): return sum((-1)**jj*Q**(jj*jj + i*jj)*weight(jj)/qp(Q, Q, jj) for jj in range(0, 60))
nu = [N(i, lambda jj: 1) for i in (0, 1)]; Ups = [N(i, lambda jj: w(jj + i - 1, 1)) for i in (0, 1)]; Psi = [N(i, lambda jj: w(jj + i - 1, -1)) for i in (0, 1)]
def comps(g0, gm1):                # (a, b) from G_0, G_{-1}
    d0 = -2*mq*g0 - Psi[0]; d1 = 2*mq*gm1/Q - Psi[1]
    det = nu[0]*Ups[1] - nu[1]*Ups[0]
    return (d0*Ups[1] - d1*Ups[0])/det, (nu[0]*d1 - nu[1]*d0)/det
# ---- sums from infinity, base 1/Q
def phi_inf(xi): return -sum(Q**(jj*(jj + 1)//2)*ip[jj]/(1 - xi*Q**(jj - 1)) for jj in range(0, 60))/(2*mq)
def th1(x): return sum(Q**(mpf(n*(n - 1))/2)*x**n for n in range(-60, 61))
def H(x, mu): return sum(phi_inf(mu*Q**(-n))*Q**(mpf(n*(n + 1))/2)*(x/mu)**n for n in range(-45, 46))/th1(mu/x)
def f(z, mu): return H(1/z, mu)/z
print("1. sums from infinity")
mu = mpc('0.37', '0.52'); z = mpc('-0.8', '0.45')
print("   f_mu(z) = 1 + (z/Q) f_mu(z/Q) + (z/Q^2) f_mu(z/Q^2) at z = -0.8 + 0.45i, mu = 0.37 + 0.52i: %s" % nstr(abs(f(z, mu) - 1 - z/Q*f(z/Q, mu) - z/Q**2*f(z/Q**2, mu)), 3))
for mu in (mpc('0.37', '0.52'), mpc('0.37', '0.52')*Q, mpc('-0.9', '0.3'), 1j, mpc('0.7', '0.1')):
    a, b = comps(f(mpf(-1), mu), f(-1/Q, mu))
    print("   mu = %-16s |b| = %-9s |a + m(1,Q,mu)| = %-9s |(a + m)/c - T(-mu)^2| = %s" % (nstr(mu, 4), nstr(abs(b), 2), nstr(abs(a + m1(mu)), 2), nstr(abs((a + mm)/c - T(-mu)**2), 2)))
print("2. special directions")
ap, _ = comps(f(mpf(-1), s), f(-1/Q, s)); am, _ = comps(f(mpf(-1), -s), f(-1/Q, -s)); a1, _ = comps(f(mpf(-1), mpf(-1)), f(-1/Q, mpf(-1)))
print("   mu = +Q^(1/2): (a+m)/c = %s;  mu = -Q^(1/2): %s;  their mean - c^/c = %s  (c^/c = %s)" % (nstr((ap + mm)/c, 12), nstr((am + mm)/c, 12), nstr(abs((ap + am)/2 + mm - chat)/c, 3), nstr(chat/c, 12)))
print("   mu = -1: |a + m| = %s (the product candidate)" % nstr(abs(a1 + mm), 3))
print("3. Lemma P48 and the product form")
mu = mpc('0.37', '0.52'); z = mpc('0.5', '-0.3')
lhs = m1(-z) - m1(mu); rhs = mu*J1**3*j(-z*mu)*j(-z/mu)/(j(-z)**2*j(mu)**2)
print("   m(1,Q,-z) - m(1,Q,mu) = mu J1^3 j(-z mu) j(-z/mu)/(j(-z)^2 j(mu)^2) = c [T(-mu)^2 - T(z)^2]: %s, %s" % (nstr(abs(lhs - rhs), 3), nstr(abs(lhs - c*(T(-mu)**2 - T(z)**2)), 3)))
kr = sum((-z)**r/(1 - mu*Q**r) for r in range(-300, 301))
print("   sum_r x^r/(1 - y Q^r) = J1^3 j(xy)/(j(x) j(y)) at x = -z, y = mu: %s" % nstr(abs(kr - J1**3*j(-z*mu)/(j(-z)*j(mu))), 3))
# ---- sums from zero, base 1/Q^2, direction lam Q^i at the point -Q^i
def phi0(xi): return mq*sum((-1)**jj*Q**jj*ip[jj]/(1 - xi*Q**(jj - 2)) for jj in range(0, 400))
def th2(x): return sum(Q**(n*(n - 1))*x**n for n in range(-40, 41))
def G0(i, lam): return sum(phi0(lam*Q**(i - 2*n))*Q**(n*(n + 1))*(-lam)**(-n) for n in range(-30, 31))/th2(-lam)
print("4. sums from zero")
lam = mpc('0.37', '0.52')
print("   (R) at i = -3, -1, 0, 2: %s" % ", ".join(nstr(abs(G0(i + 2, lam) + Q**(i + 1)*G0(i + 1, lam) + Q**i*G0(i, lam) - 1), 2) for i in (-3, -1, 0, 2)))
for lam in (mpc('0.37', '0.52'), 1j, 1j*s, s, mpc('0.7', '0.1')):
    a, b = comps(G0(0, lam), G0(-1, lam))
    print("   lambda = %-16s |b - T(-lambda)| = %s" % (nstr(lam, 4), nstr(abs(b - T(-lam)), 2)))
for lam in (mpf(-1), -Q):
    a, b = comps(G0(0, lam), G0(-1, lam))
    print("   lambda = %-6s |b| = %s, (a + m)/c = %s" % (nstr(lam, 3), nstr(abs(b), 2), nstr((a + mm)/c, 14)))
