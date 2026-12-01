#!/usr/bin/env python3
"""Addendum v81: q-Borel sums for the dual pair and the duality through the integrals at general z.

  python3 duality.py        (mpmath, 30 digits; 3 minutes)

The equation with a parameter:  F(z) = 1 + (z/B) F(z/B) + s (z/B^2) F(z/B^2).
  F of the census at 1/q:      base B = Q,   s = 1;      sums f_mu
  the pair U of v39 at 1/r:    base B = R^2, s = R = -P; sums g_nu     (U(z) = sum z^n r^(n(n+1)) (-r;r^2)_n, r = 1/R)
 1  Theorem 78: the sum from infinity solves the equation (three values of s, general z)
 2  the pair: g_nu - G is a multiple eps(nu) of V_+ on the lattice; G = (g_{-1} + g_R)/2; eps(-R) = -s^h(R)/8
 3  the duality: f_mu(z) = c_a [J(a/b) - I((a-1)/b) g_nu(-T) + P^-1 T I(a/b) g_nu(-T/P^2)] at general a
    for (mu, nu) = (Q^(1/2), -1), (-Q^(1/2), R), (-1, -R); and for the means; control: a general pair of directions
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v72"))
_a = sys.argv; sys.argv = [_a[0], "none"]
import cusp1
from cusp1 import Pt, Vp, Vm
sys.argv = _a
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp
from k1_below import Below
mp.dps = 30
I = mpc(0, 1); H = mpf(1)/2

class Sum:
    """q-Borel-Laplace sum from infinity (base 1/B) for F(z) = 1 + (z/B) F(z/B) + s (z/B^2) F(z/B^2)"""
    def __init__(self, B, s):
        self.B = B; self.s = s
        self.pref = -1/qp(-s, B)
        self.co = [B**(mpf(j*(j + 1))/2)*s**j/qp(B, B, j) for j in range(0, 80)]
    def phi(self, xi): return self.pref*sum(self.co[j]/(1 - xi*self.B**(j - 1)) for j in range(0, 80))
    def th1(self, x): return sum(self.B**(mpf(n*(n - 1))/2)*x**n for n in range(-60, 61))
    def H(self, x, mu): return sum(self.phi(mu*self.B**(-n))*self.B**(mpf(n*(n + 1))/2)*(x/mu)**n for n in range(-50, 51))/self.th1(mu/x)
    def f(self, z, mu): return self.H(1/z, mu)/z

print("1. Theorem 78: defect of the equation for the sum, z = -0.8 + 0.45i, direction 0.37 + 0.52i")
z = mpc('-0.8', '0.45'); mu = mpc('0.37', '0.52')
for B, s in ((mpf('0.2'), mpf(1)), (mpc('0.1', '0.15'), mpc('0.3', '-0.4')), (mpc('0.05', '-0.02')**2, mpc('0.05', '-0.02'))):
    S = Sum(B, s)
    print("   B = %s, s = %s: %s" % (nstr(B, 3), nstr(s, 3), nstr(abs(S.f(z, mu) - 1 - z/B*S.f(z/B, mu) - s*z/B**2*S.f(z/B**2, mu)), 3)))

def sh(R):          # s^h of v67
    phiR = sum(R**(n*n) for n in range(-80, 81))
    return phiR*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4

for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    p = Pt(x); P = p.P; Q = p.Q; R = -P; Bl = Below(x)
    Pf = p.Qp(mpf(1)/6)*p.Pp(mpf(1)/24)/(sqrt(2)*p.b)
    F1 = Sum(Q, mpf(1)); D = Sum(R*R, R)
    sQ = p.Qp(H); G = p.G; V = Vp(R); W_ = Vm(R)
    det = V[0]*W_[1] - V[1]*W_[0]
    def eps(nu):
        d0 = D.f(mpf(-1), nu) - G[0]; d1 = D.f(-1/R**2, nu) - G[1]
        return (d0*W_[1] - d1*W_[0])/det, (V[0]*d1 - V[1]*d0)/det
    print("x = %s:  |Q| = %s, |P| = %s" % (nstr(x, 3), nstr(abs(Q), 3), nstr(abs(P), 3)))
    print("2. the pair on the lattice: (g_nu(-1), g_nu(-1/R^2)) - G = eps(nu) V_+ + eta(nu) V_-")
    e = {}
    for name, nu in (("-1", mpf(-1)), ("R", R), ("-R", -R), ("0.37+0.52i", mpc('0.37', '0.52'))):
        e[name], eta = eps(nu)
        print("   nu = %-11s eps = %-40s |eta| = %s" % (name, nstr(e[name], 15), nstr(abs(eta), 2)))
    print("   |eps(-1) + eps(R)| = %s (so G is the mean of the directions -1 and R);  |eps(-R) + s^h(R)/8| = %s" % (nstr(abs(e["-1"] + e["R"]), 3), nstr(abs(e["-R"] + sh(R)/8), 3)))
    print("3. the duality at general a (relative differences)")
    alist = [mpc('0.5', '0.05'), mpc('0.45', '-0.1'), mpc('0.62', '0.08'), mpc('0.3', '0.0'), mpc('0.8', '-0.3')]
    def rhs(a, g):
        c = I*Pf*exp(-pi*I*a); T = exp(2*pi*I*a/x)/P
        return c*(Bl.J_formula(a) - Bl.I_formula(a - 1)*g(-T) + T/P*Bl.I_formula(a)*g(-T/P**2))
    pairs = (("Q^(1/2)", sQ, "-1", mpf(-1)), ("-Q^(1/2)", -sQ, "R", R), ("-1", mpf(-1), "-R", -R))
    for nm, m_, nn, n_ in pairs:
        out = []
        for a in alist:
            zz = exp(2*pi*I*mpc(a)); l = F1.f(zz, m_); r = rhs(mpc(a), lambda w: D.f(w, n_))
            out.append(nstr(abs(l - r)/abs(l), 2))
        print("   mu = %-9s nu = %-3s: %s" % (nm, nn, ", ".join(out)))
    out = []
    for a in alist:
        zz = exp(2*pi*I*mpc(a)); l = (F1.f(zz, sQ) + F1.f(zz, -sQ))/2
        r = rhs(mpc(a), lambda w: (D.f(w, mpf(-1)) + D.f(w, R))/2)
        out.append(nstr(abs(l - r)/abs(l), 2))
    print("   the means (F° and U°): %s" % ", ".join(out))
    u = mpc('0.2', '0.1'); m_ = exp(2*pi*I*u); n_ = exp(2*pi*I*u/(-x))
    out = []
    for a in alist[:3]:
        zz = exp(2*pi*I*mpc(a)); l = F1.f(zz, m_); r = rhs(mpc(a), lambda w: D.f(w, n_))
        out.append(nstr(abs(l - r)/abs(l), 2))
    print("   control, mu = e^(2 pi i u), nu = e^(-2 pi i u/x), u = 0.2 + 0.1i: %s" % ", ".join(out))
