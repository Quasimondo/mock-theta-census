#!/usr/bin/env python3
"""Addendum v82: proofs for v81. Numerical checks of the statements used (mpmath, 30 digits; 2 minutes).

 1  Theorem 79 (a): sum_n z^n (-1)^n (-s;B) H_nu(-B^n) = nu (sB/z;B) J^3 j(-z nu) j(-z/nu)/(j(-z) j(nu)^2), general (B, s)
 2  Theorem 79 (b): f_mu(z) = -(1/(z (-s;B))) sum_j B^(j(j+1)/2) s^j/(B;B)_j m(-B^j/z, B, -mu z), general z
 3  Theorem 80: for the pair, eps(nu) = Pi^6 J/8 - c_B T_B(-nu)^2/Pi^2 (four nu, two x); s^h = J (2a^8 - b^8)/b^2
 4  Theorem 81: eps(nu) kappa_+ = (Q;Q^2)^2 [c^ - c_Q T_Q(-mu)^2]/2 for the three pairs
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v72")); sys.path.insert(0, os.path.join(here, "..", "v81"))
_a = sys.argv; sys.argv = [_a[0], "none"]
import cusp1
from cusp1 import Pt, Vp, Vm
sys.argv = _a
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp
mp.dps = 30
I = mpc(0, 1); H = mpf(1)/2
class Sum:
    def __init__(self, B, s):
        self.B = B; self.s = s
        self.pref = -1/qp(-s, B)
        self.co = [B**(mpf(j*(j + 1))/2)*s**j/qp(B, B, j) for j in range(0, 80)]
    def phi(self, xi): return self.pref*sum(self.co[j]/(1 - xi*self.B**(j - 1)) for j in range(0, 80))
    def th1(self, x): return sum(self.B**(mpf(n*(n - 1))/2)*x**n for n in range(-60, 61))
    def H(self, x, mu): return sum(self.phi(mu*self.B**(-n))*self.B**(mpf(n*(n + 1))/2)*(x/mu)**n for n in range(-50, 51))/self.th1(mu/x)
    def f(self, z, mu): return self.H(1/z, mu)/z
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def m(X, q, Z): return -Z/jj(Z, q)*sum((-1)**r*q**(mpf(r*(r + 1))/2)*Z**r/(1 - X*Z*q**r) for r in range(-70, 71))    # m(x, q, z) of v64
T = lambda z, q: jj(z, q)/jj(-z, q)

print("1, 2. general (B, s)")
for B, s in ((mpf('0.2'), mpf(1)), (mpc('0.1', '0.15'), mpc('0.3', '-0.4')), (mpc('0.05', '-0.02')**2, mpc('0.05', '-0.02'))):
    S = Sum(B, s); nu = mpc('0.37', '0.52'); z = mpc('0.5', '-0.3') if abs(B) < 0.25 and abs(B) < abs(mpc('0.5', '-0.3')) else mpc('0.5', '-0.3')
    lhs = sum(z**n*(-1)**n*qp(-s, B)*S.H(-B**n, nu) for n in range(-40, 90))
    rhs = nu*qp(s*B/z, B)*qp(B, B)**3*jj(-z*nu, B)*jj(-z/nu, B)/(jj(-z, B)*jj(nu, B)**2)
    zz = mpc('-0.8', '0.45')
    rep = -sum(S.co[j]*m(-B**j/zz, B, -nu*zz) for j in range(0, 60))/(zz*qp(-s, B))
    print("   B = %s, s = %s: generating function %s;  f as a sum with Appell-Lerch weights %s" % (nstr(B, 3), nstr(s, 3), nstr(abs(lhs - rhs)/abs(rhs), 2), nstr(abs(S.f(zz, nu) - rep)/abs(rep), 2)))

for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    p = Pt(x); P = p.P; Q = p.Q; R = -P
    D = Sum(R*R, R); G = p.G; V = Vp(R); W_ = Vm(R); det = V[0]*W_[1] - V[1]*W_[0]
    def eps(nu):
        d0 = D.f(mpf(-1), nu) - G[0]; d1 = D.f(-1/R**2, nu) - G[1]
        return (d0*W_[1] - d1*W_[0])/det
    B = R*R; J = qp(B, B); a_ = qp(R, B); b_ = qp(-R, B); cB = J*a_**4*b_**4/4
    form = lambda nu: b_**6*J/8 - cB*T(-nu, B)**2/b_**2
    print("x = %s" % nstr(x, 3))
    print("3. eps(nu) against Pi^6 J/8 - c_B T_B(-nu)^2/Pi^2: %s" % ", ".join(nstr(abs(eps(nu) - form(nu)), 2) for nu in (mpf(-1), R, -R, mpc('0.37', '0.52'))))
    phiR = sum(R**(n*n) for n in range(-80, 81))
    sh = phiR*(qp(R, B)**8 - 16*R*qp(-B, B)**8)/qp(-R, B)**4
    print("   s^h - J (2a^8 - b^8)/b^2: %s;  c_B - J^3/(4 psi(B)^2): %s" % (nstr(abs(sh - J*(2*a_**8 - b_**8)/b_**2), 2), nstr(abs(cB - J**3/(4*(qp(B*B, B*B)/qp(B, B*B))**2)), 2)))
    sQ = p.Qp(H); JQ = qp(Q, Q); aQ = qp(sQ, Q); bQ = qp(-sQ, Q); cQ = JQ*aQ**4*bQ**4/4; chat = JQ*(aQ**8 + bQ**8)/8
    out = []
    for mu, nu in ((sQ, mpf(-1)), (-sQ, R), (mpf(-1), -R)):
        tq = 0 if mu == -1 else T(-mu, Q)**2
        out.append(nstr(abs(form(nu)*p.kp - qp(Q, Q*Q)**2*(chat - cQ*tq)/2)/abs(form(nu)*p.kp), 2))
    print("4. eps(nu) kappa_+ = (Q;Q^2)^2 [c^ - c_Q T_Q(-mu)^2]/2 for the three pairs (relative): %s" % ", ".join(out))
