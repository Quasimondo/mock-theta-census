#!/usr/bin/env python3
"""Addendum v84: the q-Borel sums in every direction; why the canonical solution is a mean. Numerical checks, 30 digits.

  python3 directions.py        (mpmath; 4 minutes)

S_B(nu) = sum over n in Z of nu B^n/(1 - nu B^n)^2  (elliptic in nu -> nu B, double pole on B^Z).
 1  Theorem 83: f_mu(z) = c_a [J(a/b) - I((a-1)/b) g_nu(-T) + P^-1 T I(a/b) g_nu(-T/P^2)] for mu = e^(2 pi i al), nu = e^(2 pi i al/x),
    general al and a; control with the inverse direction nu = e^(-2 pi i al/x) (this was the control of v81)
 2  the constants: the pair: eps(nu) = [S_B(-1)/2 + S_B(R)/2 - S_B(nu)]/(Pi^2 J_B^3), against the Borel sums and against Theorem 80;
    F: chat - c T_Q(-mu)^2 = [S_Q(Q^(1/2))/2 + S_Q(-Q^(1/2))/2 - S_Q(mu)]/J_Q^3;  S_B(nu) - S_B(nu') = x^2 [S_Q(mu) - S_Q(mu')];
    kappa_+ x^2/(Pi^2 J_B^3) = (Q;Q^2)^2/(2 J_Q^3)
 3  Theorem 84: the law of the pair in every direction: eps[be](u) = rho_+ eps[be/u](-1/u), with eps from the Borel sums and the
    canonical solutions at the nomes R = e^(pi i u) and e^(-pi i/u);  e(R) = -rho_+ e(P) for e = Pi^6 J/8
 4  Theorem 85: at the cusp 1 (u = 1 - 1/w, p = e^(pi i w)): Pi^6 J/s^h = f2(w)^8/(f(w)^8 + f1(w)^8) = 8p(1 + O(p^2));
    s^h against its leading term lead = R^(1/6) e^(-pi i/6) (-iw)^(1/2) p^(-5/12); the sizes of Pi^6 J/4 and s^h/4
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v72"))
_a = sys.argv; sys.argv = [_a[0], "none"]
import cusp1
from cusp1 import Pt, Vp, Vm, pair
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

def S(nu, B): return sum(nu*B**n/(1 - nu*B**n)**2 for n in range(-120, 121))
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def sh(R):
    phiR = sum(R**(n*n) for n in range(-80, 81))
    return phiR*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
def eps_sums(D, R, G, nu):                      # component of (g_nu(-1), g_nu(-1/R^2)) - G along V_+ (and along V_-)
    V = Vp(R); W_ = Vm(R); det = V[0]*W_[1] - V[1]*W_[0]
    d0 = D.f(mpf(-1), nu) - G[0]; d1 = D.f(-1/R**2, nu) - G[1]
    return (d0*W_[1] - d1*W_[0])/det, (V[0]*d1 - V[1]*d0)/det
def eps_S(R, nu):
    B = R*R
    return (S(mpf(-1), B)/2 + S(R, B)/2 - S(nu, B))/(qp(-R, B)**2*qp(B, B)**3)

for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    p = Pt(x); P = p.P; Q = p.Q; R = -P; Bl = Below(x); B = R*R
    Pf = p.Qp(mpf(1)/6)*p.Pp(mpf(1)/24)/(sqrt(2)*p.b)
    F1 = Sum(Q, mpf(1)); D = Sum(B, R); sQ = p.Qp(H)
    def rhs(a, g):
        c = I*Pf*exp(-pi*I*a); T = exp(2*pi*I*a/x)/P
        return c*(Bl.J_formula(a) - Bl.I_formula(a - 1)*g(-T) + T/P*Bl.I_formula(a)*g(-T/P**2))
    print("x = %s:  |Q| = %s, |P| = %s" % (nstr(x, 3), nstr(abs(Q), 3), nstr(abs(P), 3)))
    print("1. Theorem 83, relative differences at a = 0.5 + 0.05i, 0.45 - 0.1i, 0.62 + 0.08i")
    als = (mpc('0.2', '0.1'), mpc('-0.33', '0.27'), mpc('0.71', '-0.05'))
    for al in als:
        for sg, nm in ((1, "nu = e^(2 pi i al/x) "), (-1, "nu = e^(-2 pi i al/x)")):
            m_ = exp(2*pi*I*al); n_ = exp(sg*2*pi*I*al/x); out = []
            for a in (mpc('0.5', '0.05'), mpc('0.45', '-0.1'), mpc('0.62', '0.08')):
                zz = exp(2*pi*I*a); l = F1.f(zz, m_); r = rhs(a, lambda w: D.f(w, n_))
                out.append(nstr(abs(l - r)/abs(l), 2))
            print("   al = %-15s %s: %s" % (nstr(al, 3), nm, ", ".join(out)), flush=True)
    print("2. the constants")
    Pi_ = qp(-R, B); JB = qp(B, B); aa = qp(R, B); G = p.G
    cB = JB*aa**4*Pi_**4/4
    out = []; out2 = []; out3 = []
    for al in als:
        nu = exp(2*pi*I*al/x); mu = exp(2*pi*I*al)
        e1, eta = eps_sums(D, R, G, nu); e2 = eps_S(R, nu)
        e3 = Pi_**6*JB/8 - cB*(jj(-nu, B)/jj(nu, B))**2/Pi_**2
        out.append("%s, %s, %s" % (nstr(abs(e1 - e2)/abs(e2), 2), nstr(abs(e3 - e2)/abs(e2), 2), nstr(abs(eta), 2)))
        J1 = qp(Q, Q); psi = sum(Q**(n*(n + 1)//2) for n in range(0, 60))
        ph = lambda t: sum(t**(n*n) for n in range(-60, 61))
        chat = (ph(sQ)**4 + ph(-sQ)**4)/2/(4*J1**3); c = J1**3/(4*psi**2)
        lF = chat - c*(jj(-mu, Q)/jj(mu, Q))**2; rF = (S(sQ, Q)/2 + S(-sQ, Q)/2 - S(mu, Q))/J1**3
        out2.append(nstr(abs(lF - rF)/abs(rF), 2))
        out3.append(nstr(abs(S(nu, B) - S(mpf(-1), B) - x*x*(S(mu, Q) - S(sQ, Q)))/abs(S(nu, B)), 2))
    print("   pair: eps from the sums against the S-form; Theorem 80 against the S-form; |V_- component|:  " + ";  ".join(out))
    print("   F: chat - c T_Q(-mu)^2 against the S-form: " + ", ".join(out2))
    print("   S_B(nu) - S_B(-1) = x^2 [S_Q(mu) - S_Q(Q^(1/2))]: " + ", ".join(out3))
    print("   kappa_+ x^2/(Pi^2 J_B^3) = (Q;Q^2)^2/(2 J_Q^3): %s" % nstr(abs(p.kp*x*x/(Pi_**2*JB**3) - qp(Q, Q*Q)**2/(2*qp(Q, Q)**3))/abs(p.kp), 2), flush=True)

print("3. Theorem 84: the law of the pair in every direction")
for u in (mpc('0.3', '0.8'), mpc('-0.6', '0.9')):
    R = exp(pi*I*u); Pn = exp(-pi*I/u)
    rho = -(-I*u)**(-H)*exp(I*pi*u/6)/exp(-I*pi/(6*u))
    G1 = pair(R)[0]; G2 = pair(Pn)[0]; D1 = Sum(R*R, R); D2 = Sum(Pn*Pn, Pn)
    e_ = lambda t: qp(-t, t*t)**6*qp(t*t, t*t)/8
    out = []
    for be in (mpc('0.23', '0.11'), mpc('-0.4', '0.3'), H, u/2, H + u/2):
        nu = exp(2*pi*I*be); nu2 = exp(2*pi*I*be/u)
        a1, eta1 = eps_sums(D1, R, G1, nu); a2, eta2 = eps_sums(D2, Pn, G2, nu2)
        out.append("%s (%s)" % (nstr(abs(a1 - rho*a2)/abs(a1), 2), nstr(abs(eps_S(R, nu) - rho*eps_S(Pn, nu2))/abs(a1), 2)))
    print("   u = %s, |R| = %s, |P| = %s; be = 0.23 + 0.11i, -0.4 + 0.3i, 1/2, u/2, 1/2 + u/2:" % (nstr(u, 3), nstr(abs(R), 3), nstr(abs(Pn), 3)))
    print("     |eps[be](u) - rho_+ eps[be/u](-1/u)|/|eps|, from the sums (from the S-form): " + ", ".join(out))
    print("     |e(R) + rho_+ e(P)|/|e| = %s;  |s^h(R) - rho_+ s^h(P)|/|s^h| = %s" % (nstr(abs(e_(R) + rho*e_(Pn))/abs(e_(R)), 2), nstr(abs(sh(R) - rho*sh(Pn))/abs(sh(R)), 2)), flush=True)

print("4. the cusp 1: u = 1 - 1/w")
for w in (mpc('0', '1.5'), mpc('0.3', '2'), mpc('-0.45', '2.5'), mpc('0', '3')):
    u = 1 - 1/w; R = exp(pi*I*u)
    PJ = qp(-R, R*R)**6*qp(R*R, R*R); s_ = sh(R)
    pw = exp(pi*I*w); lead = exp(pi*I*u/6)*exp(-pi*I/6)*(-I*w)**H*exp(-5*pi*I*w/12)
    f8 = pw**(-mpf(1)/3)*qp(-pw, pw*pw)**8; f18 = pw**(-mpf(1)/3)*qp(pw, pw*pw)**8; f28 = 16*pw**(mpf(2)/3)*qp(-pw*pw, pw*pw)**8
    print("   w = %-14s Pi^6 J/(8 p s^h) = %-22s s^h/lead = %-22s |Pi^6 J/s^h - f2^8/(f^8 + f1^8)(w)| = %s;  |Pi^6 J/4| = %s, |s^h/4| = %s"
          % (nstr(w, 3), nstr(PJ/(8*pw*s_), 9), nstr(s_/lead, 9), nstr(abs(PJ/s_ - f28/(f8 + f18)), 2), nstr(abs(PJ)/4, 3), nstr(abs(s_)/4, 3)))
