"""Addendum v49: Proposition K', the exact dual formula at q = 1, and the two state integrals as the two Galois-conjugate saddles.
   With Im x > 0, q = e^(pi i x), p = e^(-pi i/x), P = p^2, u_k = b/2 + k/(2b), J_k = e^(pi i u_k^2/2) I(u_k)/c (Proposition J, v43):
       O(q)   = E_2(p) J_0 + O_0(p) J_2,          G(-1; q) = O_2(p) J_0 + E_0(p) J_2,
       E_2 = sum_(n even) i^n p^(n^2/2)/(p^2;p^2)_n = A(P),        O_2 = sum_(n odd) i^n p^(n^2/2)/(p^2;p^2)_n,
       E_0 = sum_(n even) i^n p^(n(n+2)/2)/(p^2;p^2)_n,             O_0 = sum_(n odd) i^n p^(n(n+2)/2)/(p^2;p^2)_n = i P^(3/4) B(P).
   Here q = e^(-w), x = i w/pi, p = e^(-pi^2/w)  (fractional powers of p are e^(-pi^2 alpha/w), not principal powers).
   Printed: the two identities, and  J_0/(c0 e^(pi^2/(20w)) S(w)),  J_2/(c0 e^(-pi^2/(20w)) S^sigma(w))  with the series to w^10.
   The quadrature of ../v12/common.py with its default line is used. At w = 0.12 e^(-i) that line gives J_2 wrong by 0.9 % (the second identity
   shows it; the first does not see J_2 there, O_0 being 10^-29), so that point is left out.
Usage: python3 k2_dual1.py"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v12")); sys.path.insert(0, os.path.join(here, "..", "v48"))
from mpmath import mp, mpf, mpc, exp, pi, nstr, sqrt
from common import Setup, I
import roots
roots.ctx.prec = 600
mp.dps = 25
Ec, cc = roots.expansion(0, 1, 10)[0]
d = [roots.tomp(x, 25).real for x in cc]; c0 = d[0]; d = [x/c0 for x in d]; dsg = [x*(-1)**k for k, x in enumerate(d)]
def part(lp, expo, parity):
    """sum over n of the given parity of i^n p^(expo(n))/(p^2;p^2)_n, with log p = lp"""
    tot = mpc(0); poch = mpc(1); n = 0
    while n < 80:
        if n % 2 == parity: tot += I**n*exp(expo(n)*lp)/poch
        n += 1; poch *= 1 - exp(2*n*lp)
    return tot
def G(q, s):
    tot = mpc(0); n = 0; poch = mpc(1)
    while True:
        t = s**n*q**(n*(n + 1)//2)/poch; tot += t; n += 1; poch *= 1 - q**(2*n)
        if n > 6 and abs(t) < mpf(10)**(-32): return tot
print("w, |p|, error of O(q) = E_2 J_0 + O_0 J_2, error of G(-1;q) = O_2 J_0 + E_0 J_2, J_0/(golden saddle), J_2/(conjugate saddle)")
for w in (mpf("0.2"), mpf("0.2")*exp(0.5j), mpf("0.2")*exp(-0.5j), mpf("0.12")*exp(1.0j), mpf("1.5")*exp(0.3j), mpf(4), mpf(3)*exp(-0.6j)):
    x = I*w/pi
    S = Setup(x); b = S.b; c = S.cconst(); q = exp(pi*I*x); lp = -pi*I/x
    J = {}
    for k in (0, 2):
        u = b/2 + k/(2*b); J[k] = exp(pi*I*u*u/2)*S.Iu(u)/c
    E2 = part(lp, lambda n: mpf(n*n)/2, 0); O2 = part(lp, lambda n: mpf(n*n)/2, 1)
    E0 = part(lp, lambda n: mpf(n*(n + 2))/2, 0); O0 = part(lp, lambda n: mpf(n*(n + 2))/2, 1)
    e1 = abs(G(q, 1) - (E2*J[0] + O0*J[2]))/abs(G(q, 1)); e2 = abs(G(q, -1) - (O2*J[0] + E0*J[2]))/abs(G(q, -1))
    T1 = c0*exp(pi**2/(20*w))*sum(d[j]*w**j for j in range(11)); T2 = c0*exp(-pi**2/(20*w))*sum(dsg[j]*w**j for j in range(11))
    tail = f"{nstr(J[0]/T1, 12)};  {nstr(J[2]/T2, 12)}" if abs(w) < 0.25 else "(|w| too large for the series)"
    print(f"   w = {nstr(w, 4)}: |p| = {nstr(abs(exp(lp)), 3)};  {nstr(e1, 3)};  {nstr(e2, 3)};  {tail}", flush=True)
