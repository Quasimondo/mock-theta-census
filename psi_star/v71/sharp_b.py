#!/usr/bin/env python3
"""Later remark to addendum v71 (after round 8 of the stress test): Theorem 62 (b) is not sharp.

In Lemma P35 (iii), W(R) = rho_+ (-P;P^2) m(-P) + s0(R) + (-R;R^2) R^(1/8) N2(u) at R = e^(-eps), u = i eps/pi,
the last two terms are each of size e^(pi^2/(24 eps)) and their sum stays bounded:
    c(eps) = s0(R) + (-R;R^2) R^(1/8) N2(u)  oscillates between about -0.8 and 0.8,
so W(e^(-eps)) = rho_+/4 + c(eps) + O(rho_+ P) and delta = W/(rho_+/4) - 1 is of the size of 1/rho_+.

  python3 sharp_b.py        (60 digits; 20 seconds)

The Mordell integral N2 is taken over [-48, 48]: at u = i eps/pi with small eps the Gaussian factor does not help,
and the range [-6, 6] of radial_rates.py (used there only for Im u >= 0.35) would give 9 digits.
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, cosh, linspace, nstr
mp.dps = 60
EPS = mpf(10)**(-70)
def qp(a, q):
    s = mpc(1); x = mpc(a)
    while abs(x) > EPS: s *= 1 - x; x *= q
    return s
def s0(R):                                   # s0 of v57 (signs + + - -), as in radial_rates.py
    sign = (1, 1, -1, -1); terms = []; m = 0; den = mpc(1)
    while m < 6 or abs(R)**(m*(m + 1)//2) > EPS:
        terms.append(R**(m*m)/den); m += 1; den *= 1 - R**(2*m)
    tail = [mpc(0)]*(len(terms) + 1)
    for i in range(len(terms) - 1, -1, -1): tail[i] = tail[i + 1] + terms[i]
    return -sum(sign[n % 4]*R**(-(n*(n + 1)//2))*tail[n + 1] for n in range(len(terms) - 1))
def N2(u): return sqrt(2)*quad(lambda x: exp(2j*pi*u*x*x)*cosh(pi*x)/cosh(2*pi*x), linspace(-48, 48, 97))
print("eps     s0(R)             c(eps) = s0 + (-R;R^2) R^(1/8) N2     |c/(rho_+/4)|   -sqrt2 s0 e^(-pi^2/(24 eps))")
for e in ("0.4", "0.2", "0.12", "0.1", "0.08", "0.05", "0.04", "0.03", "0.025", "0.02", "0.015"):
    eps = mpf(e); R = exp(-eps); u = 1j*eps/pi
    rho = -sqrt(pi/eps)*exp(-eps/6)*exp(pi**2/(6*eps))
    a = s0(R); T = qp(-R, R*R)*R**(mpf(1)/8)*N2(u); c = (a + T).real
    print("%-6s  %-16s  %-36s  %-14s  %s" % (e, nstr(a.real, 10), nstr(c, 12), nstr(abs(c/(rho/4)), 4), nstr(-a.real*sqrt(2)*exp(-pi**2/(24*eps)), 7)))
