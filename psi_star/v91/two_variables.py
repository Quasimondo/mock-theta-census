#!/usr/bin/env python3
"""Addendum v91: the direction as a second variable for the whole family (a second proof of the main step of Theorem 89).

  python3 two_variables.py        (mpmath, 25 digits; 1 minute)

Notation of v88: point (a, c0, x), Im x < 0; member (Q, E), dual member (P^2, -wt P); nu_y, i0, i1; n_Q, n_P the flat solutions.
 1  the residue of the sum in the direction: (mu - 1) f_mu(z) -> n_Q(z)/(-E;Q)_inf as mu -> 1
 2  Corollary of Theorem 89: K_y[n_P] = kappa_y n_Q with kappa_y = (wt P; P^2)_inf/(x (-E;Q)_inf); at c0 = 0: kappa_0 = (P;P^2)_inf/(2x (-Q;Q)_inf),
    against the constant of Lemma P50 of v83 (kappa_+ of Theorem 64)
 3  why the pole at mu in Q^Z cannot be dropped in Lemma P67: for |E| > 1 and any C, a solution of L_E u = 0 with simple poles on C Q^Z only
    (U = sum_k r_k/(z - z_k), r_k = z_k (r_(k-1) + E r_(k-2)), sum r_k = 0)
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("v56", "v55", "v38"): sys.path.insert(0, os.path.join(here, "..", d))
_a = sys.argv; sys.argv = [_a[0], "none"]
from y1_below import BelowY
sys.argv = _a
from k1_below import Below
from mpmath import mp, mpf, mpc, exp, pi, qp, nstr, sqrt
I = mpc(0, 1); H = mpf(1)/2
mp.dps = 25
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def nflat(z, B, s): return sum(s**j*B**(j*j)/z**j/qp(B, B, j) for j in range(60))/jj(-z, B)
def fsum(z, mu, B, s):
    pref = -1/qp(-s, B); co = [B**(mpf(j*(j + 1))/2)*s**j/qp(B, B, j) for j in range(80)]
    phi = lambda xi: pref*sum(co[j]/(1 - xi*B**(j - 1)) for j in range(80))
    th = sum(B**(mpf(n*(n - 1))/2)*(mu*z)**n for n in range(-60, 61))
    return sum(phi(mu*B**(-n))*B**(mpf(n*(n + 1))/2)*(z*mu)**(-n) for n in range(-50, 51))/(z*th)
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    Bl = Below(x); P = Bl.P; Q = Bl.Q; b = Bl.b
    kap83 = x*(-(I*x)**(-H)*exp(-2*pi*I*x*mpf(5)/24)*exp(-pi*I/(6*x)))*qp(-Q, Q)*qp(Q, Q)**3/(qp(P, P*P)*qp(P*P, P*P)**3)
    print("x = %s" % nstr(x, 3))
    for c0 in (mpc('0.13', '0.1'), mpc('-0.21', '0.05'), mpc(0), -x/2):
        By = BelowY(x, c0); wt = By.wt; E = exp(2*pi*I*c0)
        Ph = qp(P*wt, P*P)/qp(-E, Q)
        nu = lambda a: I*Ph*exp(-pi*I*a + pi*I*c0*c0/x - 2*pi*I*a*c0/x)/(b*exp(pi*I*x/4))
        T_ = lambda a: exp(pi*I*(2*a - 1)/x)
        i0 = lambda a: -nu(a)*wt*Bl.I_formula(a - c0 - 1)
        i1 = lambda a: nu(a)*wt*T_(a)/P*Bl.I_formula(a - c0)
        kc = qp(wt*P, P*P)/(x*qp(-E, Q)); o1 = []; o2 = []
        for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05')):
            z = exp(2*pi*I*a); T = T_(a); e = mpf(10)**(-10)
            o1.append(abs(e*fsum(z, 1 + e, Q, E) - nflat(z, Q, E)/qp(-E, Q)))
            o2.append(abs((i0(a)*nflat(-T, P*P, -wt*P) + i1(a)*nflat(-T/P**2, P*P, -wt*P))/nflat(z, Q, E) - kc)/abs(kc))
        extra = ";   kappa_0 against Lemma P50: %s" % nstr(abs(kc - kap83)/abs(kc), 2) if c0 == 0 else ""
        print("   c0 = %-16s 1. residue at mu = 1 (step 1e-10): %s;   2. kappa_y against the closed form, relative: %s%s" % (nstr(c0, 3), nstr(max(o1), 2), nstr(max(o2), 2), extra), flush=True)
print("3. a solution with poles on one spiral")
Q = mpc('0.25', '0.2'); E = mpc('1.4', '0.9'); C = mpc('0.8', '-0.5'); K = 60
zk = lambda k: C*Q**k
def seq(r0, r1):          # r_(-1) = r0, r_0 = r1
    r = {-1: r0, 0: r1}
    for k in range(1, K): r[k] = zk(k)*(r[k - 1] + E*r[k - 2])
    for k in range(0, -4*K, -1): r[k - 2] = (r[k]/zk(k) - r[k - 1])/E
    return r
ra = seq(mpc(1), mpc(0)); rb = seq(mpc(0), mpc(1)); sa = sum(ra.values()); sb = sum(rb.values())
r = {k: sb*ra[k] - sa*rb[k] for k in ra}
U = lambda z: sum(r[k]/(z - zk(k)) for k in r)
for z in (mpc('0.7', '-0.4'), mpc('-1.3', '0.6')):
    print("   |E| = %s, z = %s:  U = %s,  L_E U = %s,  sum r_k = %s" % (nstr(abs(E), 3), nstr(z, 3), nstr(U(z), 8), nstr(abs(U(z) - (z/Q)*U(z/Q) - E*(z/Q**2)*U(z/Q**2)), 2), nstr(abs(sum(r.values())), 2)))
