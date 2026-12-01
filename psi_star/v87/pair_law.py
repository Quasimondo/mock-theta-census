#!/usr/bin/env python3
"""Addendum v87: the law of the pair off the lattice, with q-Borel sums on both sides (Theorem 88), and the sign of the pairing.

  python3 pair_law.py        (mpmath, 25 digits; 3 minutes)

Im x < 0; Q = e^(-2 pi i x), R = Q^(1/2) = e^(-pi i x), P = e^(pi i/x); z = e^(2 pi i a), T = e^(pi i (2a-1)/x), a1 = a + x/2.
g^R_mu: the sum of v81 for (B, s) = (R^2, R) in the direction mu;  g^P_nu: the same for (P^2, P).
j0(a) = nu J(a1/b; -1),  i0(a) = nu I((a1-1)/b),  i1(a) = -nu P^-1 T I(a1/b),  nu = i Phi_b(0)/b,  Phi_b(0) = (-P;P^2)/(-R;R^2).
Phi[g](a) = j0 + i0 g(-T) + i1 g(-T/P^2).
 1  Theorem 88: g^R_mu(z) = Phi[g^P_nu](a) for mu = e^(2 pi i al), nu = e^(2 pi i al/x); control with nu = e^(-2 pi i al/x)
 2  Lemma P54: the relations of j0, i0, i1 under a -> a + x and a -> a + 1
 3  Lemma P55: i0 n_P(-T) + i1 n_P(-T/P^2) = kappa n_R(z),  kappa = x rho_+ Pi_R J_Q^3/(Pi_P J_(P^2)^3)
 4  the elliptic factors: kappa e_P(-T) = e_R(z);  g_mu - g_mu' = e n
 5  the lattice: Phi[G(P)] = G(R) at a = 1/2, 1/2 + x with the canonical solutions of v58-v67; the rows of M on V_+
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("v56", "v55", "v38", "v72"): sys.path.insert(0, os.path.join(here, "..", d))
_a = sys.argv; sys.argv = [_a[0], "none"]
from y1_below import BelowY
from cusp1 import Vp, pair
sys.argv = _a
from k1_below import Below
from mpmath import mp, mpf, mpc, exp, pi, qp, nstr
I = mpc(0, 1); H = mpf(1)/2
mp.dps = 25
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
class Sum:
    """q-Borel-Laplace sum from infinity for F(z) = 1 + (z/B) F(z/B) + s (z/B^2) F(z/B^2); its flat solution n; the factor e"""
    def __init__(self, B, s):
        self.B = B; self.s = s
        self.pref = -1/qp(-s, B)
        self.co = [B**(mpf(j*(j + 1))/2)*s**j/qp(B, B, j) for j in range(0, 80)]
        self.rc = [s**j*B**(j*j)/qp(B, B, j) for j in range(0, 60)]
    def phi(self, xi): return self.pref*sum(self.co[j]/(1 - xi*self.B**(j - 1)) for j in range(0, 80))
    def th1(self, x): return sum(self.B**(mpf(n*(n - 1))/2)*x**n for n in range(-60, 61))
    def Hf(self, x, mu): return sum(self.phi(mu*self.B**(-n))*self.B**(mpf(n*(n + 1))/2)*(x/mu)**n for n in range(-50, 51))/self.th1(mu/x)
    def f(self, z, mu): return self.Hf(1/z, mu)/z
    def n(self, z): return sum(c/z**j for j, c in enumerate(self.rc))/jj(-z, self.B)
    def e(self, z, mu, mu2):
        B = self.B
        return mu2*qp(B, B)**3*jj(mu/mu2, B)*jj(-mu*mu2*z, B)*jj(-z, B)/(qp(-self.s, B)*jj(-mu*z, B)*jj(-mu2*z, B)*jj(mu, B)*jj(mu2, B))
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    c0 = -x/2
    Bl = Below(x); By = BelowY(x, c0); P = Bl.P; Q = Bl.Q; b = Bl.b
    R = exp(-pi*I*x)
    SR = Sum(Q, R); SP = Sum(P*P, P)
    nu = I*qp(-P, P*P)/qp(-R, Q)/b
    T_ = lambda a: exp(pi*I*(2*a - 1)/x)
    j0 = lambda a: nu*By.Jy_formula(a)
    i0 = lambda a: nu*Bl.I_formula(a - c0 - 1)
    i1 = lambda a: -nu*T_(a)/P*Bl.I_formula(a - c0)
    Phi = lambda a, g: j0(a) + i0(a)*g(-T_(a)) + i1(a)*g(-T_(a)/P**2)
    print("x = %s:  |R| = %s, |P| = %s" % (nstr(x, 3), nstr(abs(R), 3), nstr(abs(P), 3)))
    print("1. Theorem 88, relative differences; for each a: al = 0.2 + 0.1i, -0.33 + 0.27i, 0.71 - 0.05i, 1/2, each with nu = e^(+2 pi i al/x) and e^(-2 pi i al/x)")
    for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05'), mpc('0.45', '0.2'), H, H + x):
        z = exp(2*pi*I*a); out = []
        for al in (mpc('0.2', '0.1'), mpc('-0.33', '0.27'), mpc('0.71', '-0.05'), H):
            lhs = SR.f(z, exp(2*pi*I*al))
            out.append("%s, %s" % tuple(nstr(abs(lhs - Phi(a, lambda w: SP.f(w, exp(sg*2*pi*I*al/x))))/abs(lhs), 2) for sg in (1, -1)))
        print("   a = %-14s %s" % (nstr(a, 3), ";  ".join(out)), flush=True)
    out = []
    for a in (mpc('0.45', '-0.1'), mpc('0.62', '0.08')):
        z = exp(2*pi*I*a); T = T_(a)
        L = lambda f, one: f(a) - (z/Q)*f(a + x) - R*(z/Q**2)*f(a + 2*x) - one
        out.append(", ".join(nstr(abs(v), 2) for v in (L(j0, 1), L(i0, 0), L(i1, 0), j0(a + 1) + i0(a + 1) - j0(a), -T*i0(a + 1) + i1(a + 1) - i0(a), -(T/P)*i0(a + 1) - i1(a))))
    print("2. Lemma P54, the six relations at a = 0.45 - 0.1i and 0.62 + 0.08i:  " + "  |  ".join(out), flush=True)
    u = -x; rho = -(-I*u)**(-H)*exp(I*pi*u/6)/exp(-I*pi/(6*u))
    kap = x*rho*qp(-R, Q)*qp(Q, Q)**3/(qp(-P, P*P)*qp(P*P, P*P)**3)
    out = []
    for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05'), mpc('0.45', '0.2')):
        z = exp(2*pi*I*a); T = T_(a)
        out.append(nstr(abs(i0(a)*SP.n(-T) + i1(a)*SP.n(-T/P**2) - kap*SR.n(z))/abs(kap*SR.n(z)), 2))
    zz = mpc('0.7', '-0.4')
    print("3. Lemma P55 (relative): %s;   n_R solves the homogeneous equation: %s" % (", ".join(out), nstr(abs(SR.n(zz) - (zz/Q)*SR.n(zz/Q) - R*(zz/Q**2)*SR.n(zz/Q**2)), 2)), flush=True)
    al, al2 = mpc('0.2', '0.1'), mpc('-0.33', '0.27')
    mu, mu2 = exp(2*pi*I*al), exp(2*pi*I*al2); n1, n2 = exp(2*pi*I*al/x), exp(2*pi*I*al2/x)
    out = []; out2 = []
    for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05')):
        z = exp(2*pi*I*a); T = T_(a)
        out.append(nstr(abs(kap*SP.e(-T, n1, n2) - SR.e(z, mu, mu2))/abs(SR.e(z, mu, mu2)), 2))
        out2.append(nstr(abs(SR.f(z, mu) - SR.f(z, mu2) - SR.e(z, mu, mu2)*SR.n(z)), 2))
    print("4. kappa e_P(-T) = e_R(z) (relative): %s;   g_mu - g_mu' = e_R n_R: %s" % (", ".join(out), ", ".join(out2)), flush=True)
    GR = pair(R)[0]; GP = pair(P)[0]; VR = Vp(R); VP = Vp(P)
    out = []
    for k, a in enumerate((H, H + x)):
        out.append(nstr(abs(j0(a) + i0(a)*GP[0] + i1(a)*GP[1] - GR[k]), 2))
        out.append(nstr(abs(i0(a)*VP[0] + i1(a)*VP[1] - rho*VR[k]), 2))
    print("5. lattice, a = 1/2 and 1/2 + x: |Phi[G(P)] - G(R)|, |row of M on V_+(P) - rho_+ V_+(R)|: %s" % ", ".join(out), flush=True)
