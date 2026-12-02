#!/usr/bin/env python3
"""Addendum v89, the two corollaries of Theorem 91 without derivatives (mpmath, 30 digits; 1 minute):
 1  the image of the flat solution:  -(2 pi i/x) N K#[n_(P^2)] = J_(P^2) n_Q/(x^2 J_Q)
 2  the constant of the direction-free law:  S_Q(mu) - S_(P^2)(nu)/x^2 = i/(2 pi x),  nu = e^(2 pi i al/x)
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("v56", "v55", "v38"): sys.path.insert(0, os.path.join(here, "..", d))
_a = sys.argv; sys.argv = [_a[0], "none"]
from k1_below import Below
sys.argv = _a
from mpmath import mp, mpf, mpc, exp, pi, qp, nstr
I = mpc(0, 1); H = mpf(1)/2
mp.dps = 30
def nfl(z, B): return sum((-1)**k*B**(k*k)/z**k/qp(B, B, k) for k in range(70))/(qp(-z, B)*qp(-B/z, B)*qp(B, B))
def S(nu, B): return sum(nu*B**n/(1 - nu*B**n)**2 for n in range(-300, 301))
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    Bl = Below(x); P = Bl.P; Q = Bl.Q; b = Bl.b; out = []
    for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05'), mpc('0.45', '0.2')):
        T = exp(pi*I*(2*a - 1)/x); z = exp(2*pi*I*a); a1 = a - H
        N1 = I*qp(P*P, P*P)*exp(-pi*I*a + pi*I/(4*x) - pi*I*a/x)/(b*exp(pi*I*x/4))/(-2*pi*I*qp(Q, Q))
        Ksh = T/P*Bl.I_formula(a1 - 1)*nfl(-T/P**2, P*P) - T*T/P**4*Bl.I_formula(a1)*nfl(-T/P**4, P*P)
        rhs = qp(P*P, P*P)*nfl(z, Q)/(x*x*qp(Q, Q))
        out.append(abs(-(2*pi*I/x)*N1*Ksh - rhs)/abs(rhs))
    o2 = [abs(S(exp(2*pi*I*al), Q) - S(exp(2*pi*I*al/x), P*P)/(x*x) - I/(2*pi*x)) for al in (mpc('0.2', '0.1'), mpc('-0.33', '0.27'))]
    print("x = %s:  1. flat solution, relative, three a: %s;   2. constant: %s" % (nstr(x, 3), ", ".join(nstr(v, 2) for v in out), ", ".join(nstr(v, 2) for v in o2)))
