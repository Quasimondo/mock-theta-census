#!/usr/bin/env python3
"""
Addendum v226, remark 2 of section 4: the combinations K_+, K_- as integrals (numerical, one point tau = 0.35 e^{70 deg i}).
  integrand of g_i: e^{-u^2/(2 tau)} e^{iu/2}/(i e^{iu}; Q)_inf on the line Im u = t/2, Q = e^{-2 tau};  zt = e^{-pi(u + pi/2)/tau},  p = e^{-pi^2/tau}
  times (zt p^2; p^2)_inf: K_+ = e_2 G(i; q) + o_2 G(-i; q);   times i zt (zt p^2; p^2)_inf: K_- = o_1 G(i; q) + e_1 G(-i; q)
Trapezoidal rule with the step 1/250 on |Re u| <= 16.  Usage: python3 integrals.py   (a few seconds; python-flint)
"""
import math
from flint import acb, arb, ctx
ctx.prec = 200
PI = arb.pi(); I = acb(0, 1)
tau = acb(arb(35)/100)*(I*arb(70)*PI/180).exp(); p = (-PI*PI/tau).exp(); Q = (-2*tau).exp(); t = float(tau.real.mid())
def qp(x, q, K):
    out = acb(1); qk = acb(1)
    for k in range(K): out *= 1 - x*qk; qk *= q
    return out
def parts(shift, N=120):
    e = acb(0); o = acb(0); poch = acb(1); n = 0
    while n*(n + 1)//2 + shift*n <= N:
        term = I**n*p**(n*(n + 1)//2 + shift*n)/poch
        if n % 2 == 0: e += term
        else: o += term
        n += 1; poch *= 1 - p**(2*n)
    return e, o
e1, o1 = parts(0); e2, o2 = parts(1)
def G(s):
    tot = acb(0); poch = acb(1); Qm = acb(1); sm = acb(1)
    for m in range(400):
        tot += sm*(-tau*(m*(m + 1)//2)).exp()/poch; Qm *= Q; poch *= 1 - Qm; sm *= s
    return tot
gi = G(I); gm = G(-I)
h = arb(1)/250; N = 4000
S = [acb(0)]*3
for k in range(-N, N + 1):
    u = acb(h*k, arb(t)/2)
    z = I*(I*u).exp(); zt = (-PI*(u + PI/2)/tau).exp()
    base = (-u*u/(2*tau)).exp()*(I*u/2).exp()/qp(z, Q, 500)
    left = qp(zt*p*p, p*p, 12)
    S[0] += base; S[1] += base*left; S[2] += base*I*zt*left
pref = (2*PI*tau).sqrt()**(-1)*(tau/8).exp()*h
c = lambda x: float(abs(x).mid())
print("integral of the integrand of g_i / G(i; q) - 1:", c(pref*S[0]/gi - 1))
print("integral with (zt p^2; p^2) / K_+ - 1:", c(pref*S[1]/(e2*gi + o2*gm) - 1))
print("integral with i zt (zt p^2; p^2) / K_- - 1:", c(pref*S[2]/(o1*gi + e1*gm) - 1))
print("|p| =", c(p), " |K_-/K_+| =", c((o1*gi + e1*gm)/(e2*gi + o2*gm)))
