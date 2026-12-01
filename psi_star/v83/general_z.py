#!/usr/bin/env python3
"""Addendum v83: the steps of the proof of the duality at general z (Theorem 82). Numerical checks, 30 digits, 3 minutes.

Im x < 0; j0(a) = c_a J(a/b), i0(a) = -c_a I((a-1)/b), i1(a) = c_a P^-1 T I(a/b), T = P^-1 e^(2 pi i a/x), z = e^(2 pi i a).
 1  the relations of the integrals (Proposition Q (i) of v30) in this normalisation:
      j0(a) = 1 + (z/Q) j0(a+x) + (z/Q^2) j0(a+2x), the same without the 1 for i0, i1;
      j0(a+1) + i0(a+1) = j0(a),  -T i0(a+1) + i1(a+1) = i0(a),  (T/P) i0(a+1) = i1(a)
 2  Lemma P50: K_fl(a) := i0(a) n_P(-T) + i1(a) n_P(-T/P^2) = kappa n_Q(z),
      n_Q(z) = rho(1/z)/j(-z;Q), n_P(w) = rho_R(1/w)/j(-w;R^2), kappa = x kappa_+ (-Q;Q) J_Q^3/(Pi(R) J_B^3)
 3  kappa e_P(-T) = e_Q(z) for the pairs of directions (1,2) and (1,3)   (e_P, e_Q: the elliptic factors of g_nu1 - g_nu2, f_mu1 - f_mu2)
 4  f_mu1 - f_mu2 = e_Q n_Q at a general z
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v72"))
_a = sys.argv; sys.argv = [_a[0], "none"]
import cusp1
from cusp1 import Pt
sys.argv = _a
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp
from k1_below import Below
mp.dps = 30
I = mpc(0, 1); H = mpf(1)/2
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
class Sum:
    def __init__(self, B, s):
        self.B = B; self.s = s
        self.pref = -1/qp(-s, B)
        self.co = [B**(mpf(j*(j + 1))/2)*s**j/qp(B, B, j) for j in range(0, 80)]
    def phi(self, xi): return self.pref*sum(self.co[j]/(1 - xi*self.B**(j - 1)) for j in range(0, 80))
    def th1(self, x): return sum(self.B**(mpf(n*(n - 1))/2)*x**n for n in range(-60, 61))
    def H(self, x, mu): return sum(self.phi(mu*self.B**(-n))*self.B**(mpf(n*(n + 1))/2)*(x/mu)**n for n in range(-50, 51))/self.th1(mu/x)
    def f(self, z, mu): return self.H(1/z, mu)/z

for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    p = Pt(x); P = p.P; Q = p.Q; R = -P; B = R*R; Bl = Below(x)
    Pf = p.Qp(mpf(1)/6)*p.Pp(mpf(1)/24)/(sqrt(2)*p.b)
    c_ = lambda a: I*Pf*exp(-pi*I*a)
    T_ = lambda a: exp(2*pi*I*a/x)/P
    j0 = lambda a: c_(a)*Bl.J_formula(a)
    i0 = lambda a: -c_(a)*Bl.I_formula(a - 1)
    i1 = lambda a: c_(a)*T_(a)/P*Bl.I_formula(a)
    print("x = %s" % nstr(x, 3))
    out = []
    for a in (mpc('0.45', '-0.1'), mpc('0.62', '0.08')):
        z = exp(2*pi*I*a); T = T_(a)
        e = [abs(j0(a) - 1 - z/Q*j0(a + x) - z/Q**2*j0(a + 2*x))/abs(j0(a)),
             abs(i0(a) - z/Q*i0(a + x) - z/Q**2*i0(a + 2*x))/abs(i0(a)),
             abs(i1(a) - z/Q*i1(a + x) - z/Q**2*i1(a + 2*x))/abs(i1(a)),
             abs(j0(a + 1) + i0(a + 1) - j0(a))/abs(j0(a)),
             abs(-T*i0(a + 1) + i1(a + 1) - i0(a))/abs(i0(a)),
             abs(T/P*i0(a + 1) - i1(a))/abs(i1(a))]
        out.append(", ".join(nstr(t, 2) for t in e))
    print("1. the six relations at a = 0.45 - 0.1i and 0.62 + 0.08i:  " + "  |  ".join(out))
    JQ = qp(Q, Q); JB = qp(B, B); Pi_ = qp(-R, B)
    rho = lambda y: sum(Q**(n*n)*y**n/qp(Q, Q, n) for n in range(0, 40))
    rhoR = lambda y: sum(R**n*B**(n*n)*y**n/qp(B, B, n) for n in range(0, 40))
    nQ = lambda z: rho(1/z)/jj(-z, Q)
    nP = lambda w: rhoR(1/w)/jj(-w, B)
    kappa = x*p.kp*qp(-Q, Q)*JQ**3/(Pi_*JB**3)
    out = []
    alist = (mpc('0.45', '-0.1'), mpc('0.62', '0.08'), mpc('0.3', '0.0'))
    for a in alist:
        z = exp(2*pi*I*a); T = T_(a)
        K = i0(a)*nP(-T) + i1(a)*nP(-T/P**2)
        out.append(nstr(abs(K - kappa*nQ(z))/abs(K), 2))
    print("2. Lemma P50 (relative): " + ", ".join(out))
    sQ = p.Qp(H)
    mus = (sQ, -sQ, mpf(-1)); nus = (mpf(-1), R, -R)
    def eQ(z, m1, m2): return m2*JQ**3*jj(m1/m2, Q)*jj(-m1*m2*z, Q)*jj(-z, Q)/(2*qp(-Q, Q)*jj(-m1*z, Q)*jj(-m2*z, Q)*jj(m1, Q)*jj(m2, Q))
    def eP(w, n1, n2): return n2*JB**3*jj(n1/n2, B)*jj(-n1*n2*w, B)*jj(-w, B)/(Pi_*jj(-n1*w, B)*jj(-n2*w, B)*jj(n1, B)*jj(n2, B))
    out = []
    for (k, l) in ((0, 1), (0, 2)):
        for a in alist[:2]:
            z = exp(2*pi*I*a); T = T_(a)
            out.append(nstr(abs(kappa*eP(-T, nus[k], nus[l]) - eQ(z, mus[k], mus[l]))/abs(eQ(z, mus[k], mus[l])), 2))
    print("3. kappa e_P(-T) = e_Q(z), pairs (1,2) and (1,3), two a each (relative): " + ", ".join(out))
    F1 = Sum(Q, mpf(1)); z = mpc('-0.8', '0.45')
    print("4. f_mu1 - f_mu2 = e_Q n_Q at z = -0.8 + 0.45i: %s, %s" % (
        nstr(abs(F1.f(z, mus[0]) - F1.f(z, mus[1]) - eQ(z, mus[0], mus[1])*nQ(z)), 2), nstr(abs(F1.f(z, mus[0]) - F1.f(z, mus[2]) - eQ(z, mus[0], mus[2])*nQ(z)), 2)))
