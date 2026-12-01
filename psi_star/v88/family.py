#!/usr/bin/env python3
"""Addendum v88: the duality of q-Borel sums through the integrals for every member y of the family (Theorem 89).

  python3 family.py        (mpmath, 25 digits; 6 minutes)

Im x < 0; Q = e^(-2 pi i x), P = e^(pi i/x); a point (a, c0): y = -q e^(2 pi i c0), E = e^(2 pi i c0), wt = e^(2 pi i c0/x),
a1 = a - c0, z = e^(2 pi i a), T = e^(pi i (2a-1)/x), kappa-hat = Im(c0 + x/2)/Im x in (-1/2, 3/2).
Member on this side: (B, s) = (Q, E), sums f_mu;  on the dual side: (P^2, -wt P), sums g_nu.
nu(a) = i Phi e^(-pi i a + pi i c0^2/x - 2 pi i a c0/x)/(b q^(1/8)),  Phi = (P wt; P^2)/(-E; Q).
j0 = nu J(a1/b; wt),  i0 = -nu wt I((a1-1)/b),  i1 = nu wt P^-1 T I(a1/b);  Phi[g] = j0 + i0 g(-T) + i1 g(-T/P^2).
 1  Theorem 89: f_mu(z) = Phi[g_nu](a), mu = e^(2 pi i al), nu = e^(2 pi i al/x), at seven c0: three generic, 0 (y = -q), -x/2 (y = -q^(1/2)),
    1/2 - x/2 (y = q^(1/2)), 1 (y = -q again, with the dual member (P^2, -P^3)); control nu -> 1/nu
 2  Lemma P57 (a), (b) [printed as (A)]: L j0 = 1, L i0 = L i1 = 0 (L y = y(a) - (z/Q) y(a+x) - E (z/Q^2) y(a+2x)), and the three relations under a -> a + 1
 3  Lemma P59 [printed as (B)]: i0 n_P(-T) + i1 n_P(-T/P^2) = kappa n_Q(z) with kappa constant in a, and
        kappa = kappa_0 nu(a) wt j(T1;P^2) j(-z;Q)/(c_(a1) j(T;P^2) j(-z1;Q)),  kappa_0 of Lemma P50 (c0 = 0),
        and kappa = kappa_0 (P wt;P^2)(-1;Q)/((P;P^2)(-E;Q))
 4  lambda = 1: kappa e_P(-T) = e_Q(z)
 5  Lemma P58 (the turn of the line): the integrals J, I by quadrature along the line through a point between the kernel
    poles s_(-1), s_0, turned by theta = 0.15 against the direction of L* (a line of v35), against the formulas of Theorems 37, 38
 6  Lemma P56 (the shift of the line by i b): on the lines of v56 at the heights eta and eta + 1, nu (J_0 - J_1) = 1 (one kernel pole,
    no pole of 1/Phi_b), and J_1 = e^(pi i x) (z/E) [J_0(v + b) + e^(pi i x) J_0(v + 2b)]
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("v56", "v55", "v38"): sys.path.insert(0, os.path.join(here, "..", d))
_a = sys.argv; sys.argv = [_a[0], "none"]
from y1_below import BelowY
sys.argv = _a
from k1_below import Below
from mpmath import mp, mpf, mpc, exp, pi, qp, nstr, sqrt, quad
I = mpc(0, 1); H = mpf(1)/2
mp.dps = 25
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
class Sum:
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
    Bl = Below(x); P = Bl.P; Q = Bl.Q; b = Bl.b
    Pf = exp(-2*pi*I*x/6)*exp(pi*I/(24*x))/(sqrt(2)*b)
    kap0 = x*(-(I*x)**(-H)*exp(-2*pi*I*x*mpf(5)/24)*exp(-pi*I/(6*x)))*qp(-Q, Q)*qp(Q, Q)**3/(qp(P, P*P)*qp(P*P, P*P)**3)
    print("x = %s:  |Q| = %s, |P| = %s" % (nstr(x, 3), nstr(abs(Q), 3), nstr(abs(P), 3)))
    for c0 in (mpc('0.13', '0.1'), mpc('-0.21', '0.05'), mpc('0.4', '-0.1'), mpc(0), -x/2, H - x/2, mpc(1)):
        By = BelowY(x, c0); wt = By.wt; E = exp(2*pi*I*c0); sP = -wt*P
        SQ = Sum(Q, E); SP = Sum(P*P, sP)
        Ph = qp(P*wt, P*P)/qp(-E, Q)
        nu = lambda a: I*Ph*exp(-pi*I*a + pi*I*c0*c0/x - 2*pi*I*a*c0/x)/(b*exp(pi*I*x/4))
        T_ = lambda a: exp(pi*I*(2*a - 1)/x)
        j0 = lambda a: nu(a)*By.Jy_formula(a)
        i0 = lambda a: -nu(a)*wt*Bl.I_formula(a - c0 - 1)
        i1 = lambda a: nu(a)*wt*T_(a)/P*Bl.I_formula(a - c0)
        out = []
        for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05')):
            z = exp(2*pi*I*a); T = T_(a); J0 = j0(a); I0 = i0(a); I1 = i1(a)
            for al in (mpc('0.2', '0.1'), mpc('-0.33', '0.27')):
                lhs = SQ.f(z, exp(2*pi*I*al))
                out.append("/".join(nstr(abs(lhs - (J0 + I0*SP.f(-T, exp(sg*2*pi*I*al/x)) + I1*SP.f(-T/P**2, exp(sg*2*pi*I*al/x))))/abs(lhs), 2) for sg in (1, -1)))
        print("   c0 = %-16s (kappa-hat %s)" % (nstr(c0, 3), nstr(By.kh, 3)))
        print("     1. Theorem 89, relative, pairing +/-:  " + ",  ".join(out), flush=True)
        rel = []
        for a in (mpc('0.45', '-0.1'), mpc('0.62', '0.08')):
            z = exp(2*pi*I*a); T = T_(a)
            L = lambda f, one: f(a) - (z/Q)*f(a + x) - E*(z/Q**2)*f(a + 2*x) - one
            rel += [abs(v) for v in (L(j0, 1), L(i0, 0), L(i1, 0), j0(a + 1) + i0(a + 1) - j0(a), -T*i0(a + 1) + i1(a + 1) - i0(a), (wt*T/P)*i0(a + 1) - i1(a))]
        ks = []; kf = []
        for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05'), mpc('0.45', '0.2')):
            z = exp(2*pi*I*a); T = T_(a); a1 = a - c0; z1 = z/E; T1 = T/wt
            ks.append((i0(a)*SP.n(-T) + i1(a)*SP.n(-T/P**2))/SQ.n(z))
            kf.append(kap0*nu(a)*wt*jj(T1, P*P)*jj(-z, Q)/(I*Pf*exp(-pi*I*a1)*jj(T, P*P)*jj(-z1, Q)))
        al, al2 = mpc('0.2', '0.1'), mpc('-0.33', '0.27'); a = mpc('0.37', '0.1'); z = exp(2*pi*I*a); T = T_(a)
        lam = ks[0]*SP.e(-T, exp(2*pi*I*al/x), exp(2*pi*I*al2/x))/SQ.e(z, exp(2*pi*I*al), exp(2*pi*I*al2))
        kc = kap0*qp(P*wt, P*P)*qp(-1, Q)/(qp(P, P*P)*qp(-E, Q))
        print("     2. (A), largest of 12 residuals: %s;   3. (B): kappa = %s, spread over a %s, against the two formulas %s, %s;   4. lambda - 1 = %s"
              % (nstr(max(rel), 2), nstr(ks[0], 10), nstr(max(abs(k - ks[0]) for k in ks)/abs(ks[0]), 2), nstr(max(abs(k - ks[0]) for k in kf)/abs(ks[0]), 2),
                 nstr(abs(kc - ks[0])/abs(ks[0]), 2), nstr(abs(lam - 1), 2)), flush=True)
        a = mpc('0.37', '0.1'); a1 = a - c0; qh = Bl.Qp(H); th = mpf('0.15'); dr = Bl.sh*exp(I*th)
        p0 = I*c0/x + I*(By.eta - By.kh + H)                       # on the line of the kernel poles, at the height eta
        fI = lambda s: exp(-pi*I*x*s*s + 2*pi*a1*s)*qp(-qh*exp(2*pi*x*s), Q)/qp(-P*exp(2*pi*s), P*P)
        fJ = lambda s: fI(s)/(1 + exp(2*pi*s)/wt)
        pts = [-14, -10, -7, -5, -3, -2, -1, -0.5, 0, 0.5, 1, 2, 3, 5, 7, 10, 14]
        Jq = b*quad(lambda r: fJ(p0 + r*dr)*dr, pts); Iq = b*quad(lambda r: fI(p0 + r*dr)*dr, pts)
        print("     5. turned line (theta = 0.15) against the formulas: J %s, I %s (relative)"
              % (nstr(abs(Jq - By.Jy_formula(a))/abs(Jq), 2), nstr(abs(Iq - Bl.I_formula(a1))/abs(Iq), 2)), flush=True)
        def Jl(a1_, eta):
            f = lambda s: exp(-pi*I*x*s*s + 2*pi*a1_*s)*qp(-qh*exp(2*pi*x*s), Q)/(qp(-P*exp(2*pi*s), P*P)*(1 + exp(2*pi*s)/wt))
            return b*quad(lambda t: f(I*eta + t*Bl.sh)*Bl.sh, pts)
        Ja = Jl(a1, By.eta); Jb = Jl(a1, By.eta + 1); z = exp(2*pi*I*a)
        rhs = (z/E)*exp(pi*I*x)*(Jl(a1 + x, By.eta) + exp(pi*I*x)*Jl(a1 + 2*x, By.eta))
        print("     6. the shift by i b: nu (J_0 - J_1) - 1 = %s;  J_1 against the two shifted integrals %s (relative)"
              % (nstr(abs(nu(a)*(Ja - Jb) - 1), 2), nstr(abs(Jb - rhs)/abs(Jb), 2)), flush=True)
