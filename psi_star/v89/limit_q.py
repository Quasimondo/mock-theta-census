#!/usr/bin/env python3
"""Addendum v89: the member y = q below the axis as the limit c0 -> 1/2 of Theorem 89.

  python3 limit_q.py        (mpmath, 30 digits; 22 minutes)

Base B, 0 < |B| < 1.  Family (B, E): f^E_mu = sum of Theorem 78.  K(z; mu, E) = (-E;B)_inf f^E_mu(z) is regular at E = -1.
  R_mu = K(E = -1)/(B;B)_inf       (solves the equation of the member y = q at the base B without the 1)
  K1   = dK/dE(E = -1)/(B;B)_inf
  lam(t) = t d/dt log j(t; B)
  Gt_mu = K1 - (z d_z - mu d_mu + lam(-z)) R_mu                       (the regularised sum; poles on the lattice z in -B^Z)
  U_mu  = K1 - (z d_z + lam(-mu z) - lam(mu) + 1/2) R_mu              (simple poles on -mu^-1 B^Z)
 1  Lemma P61 (contiguity of the sums) at generic (B, s)
 2  R_mu, Gt_mu, U_mu and the equation; the finite part of the family; U_mu has simple poles
 3  Theorem 90: Gt_mu - Gt_mu' = [S(mu') - S(mu)] n/J;  Gt_mu = Gt_(1/mu);  U_mu - Gt_mu = [lam(-z) - lam(-mu z) + lam(mu) - 1/2] R_mu - mu d_mu R_mu
 4  Theorem 91: R^Q_mu = -2 pi i N K#[R^P_nu] and U^Q_mu = L[U^P_nu], Gt^Q_mu = L[Gt^P_nu], nu = e^(2 pi i al/x); control nu -> 1/nu
    (B0'(1/2) by the trapezoidal rule on a circle around c0 = 1/2, integrals by Theorems 37, 38)
 5  Observation M7: Ghat_d of v86 = U_mu + tau(d) R_mu, mu = d^2 Q^(1/2), tau(d) = lam_(Q^(1/2))(d) - 1/2 - lam_Q(mu);
    the three sets C1, C2, C3 of v86: Ghat^(k) = U_(mu_k)
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("v56", "v55", "v38"): sys.path.insert(0, os.path.join(here, "..", d))
_a = sys.argv; sys.argv = [_a[0], "none"]
from y1_below import BelowY
sys.argv = _a
from k1_below import Below
from mpmath import mp, mpf, mpc, exp, pi, qp, nstr, log
I = mpc(0, 1); H = mpf(1)/2
mp.dps = 30

def lamq(t, q):   # t d/dt log j(t; q)
    return -sum(t*q**k/(1 - t*q**k) for k in range(0, 500)) + sum((q**k/t)/(1 - q**k/t) for k in range(1, 500))

class Reg:
    """the sums of the family (B, E) and their regular parts at E = -1"""
    def __init__(self, B, JJ=90, NN=60):
        self.B = B; self.JJ = JJ; self.NN = NN; self.po = qp(B, B)
        self.c0 = [B**(mpf(j*(j + 1))/2)*(-1)**j/qp(B, B, j) for j in range(JJ)]
        self.c1 = [j*B**(mpf(j*(j + 1))/2)*(-1)**(j - 1)/qp(B, B, j) for j in range(JJ)]
        self.cc1 = sum(B**k/(1 - B**k) for k in range(1, 500))
    def jj(self, t): return qp(t, self.B)*qp(self.B/t, self.B)*self.po
    def lam(self, t): return lamq(t, self.B)
    def th1(self, x): return sum(self.B**(mpf(n*(n - 1))/2)*x**n for n in range(-self.NN, self.NN + 1))
    def _sum(self, z, mu, co, mode=0):       # mode 0: phi; 1: xi phi'(xi)
        B = self.B; tot = 0
        for n in range(-self.NN + 5, self.NN - 4):
            xi = mu*B**(-n)
            if mode == 1: ph = -sum(co[j]*xi*B**(j - 1)/(1 - xi*B**(j - 1))**2 for j in range(self.JJ))
            else: ph = -sum(co[j]/(1 - xi*B**(j - 1)) for j in range(self.JJ))
            tot += ph*B**(mpf(n*(n + 1))/2)*(z*mu)**(-n)
        return tot/(z*self.th1(mu*z))
    def fam(self, z, mu, E):
        B = self.B
        return self._sum(z, mu, [B**(mpf(j*(j + 1))/2)*E**j/qp(B, B, j) for j in range(self.JJ)])/qp(-E, B)
    def R(self, z, mu): return self._sum(z, mu, self.c0)/self.po
    def K1(self, z, mu): return self._sum(z, mu, self.c1)/self.po
    def mdR(self, z, mu):                    # (z d_z - mu d_mu) R
        return -self.R(z, mu) - self._sum(z, mu, self.c0, 1)/self.po
    def zdR(self, z, mu, h=mpf(10)**(-10)):  # z d_z R (five-point quotient in log z)
        f = lambda t: self.R(z*exp(t), mu)
        return (f(-2*h) - 8*f(-h) + 8*f(h) - f(2*h))/(12*h)
    def Gt(self, z, mu): return self.K1(z, mu) - self.mdR(z, mu) - self.lam(-z)*self.R(z, mu)
    def U(self, z, mu):
        # z d_z R = (z d_z - mu d_mu) R + mu d_mu R, and mu d_mu R = -mu J^5 j(-mu^2 z) j(-z) n(z)/(j(-mu z)^2 j(mu)^2)  (Theorem 90 (c))
        return self.K1(z, mu) - self.mdR(z, mu) - self.mudR(z, mu) - (self.lam(-mu*z) - self.lam(mu) + H)*self.R(z, mu)
    def nfl(self, z): return sum((-1)**k*self.B**(k*k)/z**k/qp(self.B, self.B, k) for k in range(70))/self.jj(-z)
    def mudR(self, z, mu): return -mu*self.po**5*self.jj(-mu*mu*z)*self.jj(-z)*self.nfl(z)/(self.jj(-mu*z)**2*self.jj(mu)**2)
    def S(self, nu): return sum(nu*self.B**n/(1 - nu*self.B**n)**2 for n in range(-300, 301))

class Side:
    """Ghat_d of v86 (Theorem 86 with the Appell-Lerch sums of Theorem 87), base Q = e^lq; z = -zeta^2, zeta = e^lz, d = e^ld"""
    def __init__(self, lq, NN=60):
        self.lq = lq; self.NN = NN; self.lb = lq/2; self.RR = 3*NN
        Q = exp(lq); self.poch = qp(Q, Q)
        self.ipo = [1/qp(Q, Q, n) for n in range(NN + 2)]
        terms = [(-1)**j*exp(lq*(j*(j + 1)//2))*self.ipo[j] for j in range(NN + 1)]
        self.tail = [mpc(0)]*(NN + 1); s = mpc(0)
        for n in range(NN, -1, -1):
            self.tail[n] = s; s += terms[n]
    def Hi(self, sg, lz): return sum((-sg)**n*exp(n*lz + self.lq*mpf(n*n + 2*n)/4)*self.ipo[n] for n in range(self.NN))
    def Tt(self, sg, lz): return sum(sg**n*exp(n*lz - self.lq*mpf(n*n + 2*n)/4)*self.tail[n] for n in range(self.NN))
    def m(self, lx, ld):
        lb = self.lb; rr = range(-self.RR, self.RR + 1)
        jd = sum((-1)**n*exp(lb*(n*(n - 1)//2) + n*ld) for n in rr)
        return sum((-1)**r*exp(lb*(r*(r - 1)//2) + r*ld)/(1 - exp(lb*(r - 1) + lx + ld)) for r in rr)/jd
    def That(self, sg, lz, ld): return self.poch*self.m(lz - self.lb/2 + (I*pi if sg == 1 else 0), ld) - self.Tt(sg, lz)
    def Ghat(self, z, dirs):
        lz = (log(z) - I*pi)/2
        return sum((self.Hi(-1, lz)*self.That(1, lz, ld) + self.Hi(1, lz)*self.That(-1, lz, ld))/2 for ld in dirs)/len(dirs)

# ---------------------------------------------------------------- 1
print("1. Lemma P61: g^s_nu(z) = 1 + (1 + s/B) (z/B) g^(s/B)_nu(z/B)")
B = mpc('0.3', '0.25'); Rg = Reg(B)
for s, nu, z in ((mpc('0.7', '-0.4'), mpc('-0.6', '1.1'), mpc('1.3', '0.4')), (mpc('-0.2', '0.9'), mpc('1.7', '0.3'), mpc('-0.5', '-0.8'))):
    print("   s = %s: %s" % (nstr(s, 3), nstr(abs(Rg.fam(z, nu, s) - 1 - (1 + s/B)*(z/B)*Rg.fam(z/B, nu, s/B)), 2)))

# ---------------------------------------------------------------- 2, 3
print("2., 3. the regular parts at E = -1 (base Q = e^(-2 pi i x))")
als = (mpc('0.2', '0.1'), mpc('-0.33', '0.27'), mpc('0.05', '-0.4'))
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    Q = exp(-2*pi*I*x); Rg = Reg(Q); J = Rg.po
    Leq = lambda f, z: f(z) - (z/Q)*f(z/Q) + (z/Q**2)*f(z/Q**2)
    r = {k: 0 for k in "abcdefghi"}
    for al in als:
        mu = exp(2*pi*I*al)
        for z in (mpc('0.7', '-0.4'), mpc('1.07', '0.73')):
            r["a"] = max(r["a"], abs(Leq(lambda w: Rg.R(w, mu), z)))
            r["b"] = max(r["b"], abs(Leq(lambda w: Rg.Gt(w, mu), z) - 1))
            r["c"] = max(r["c"], abs(Leq(lambda w: Rg.U(w, mu), z) - 1))
            e = mpf(10)**(-10)
            r["d"] = max(r["d"], abs((Rg.fam(z, mu, -1 + e) + Rg.fam(z, mu, -1 - e))/2 - (Rg.K1(z, mu) - Rg.cc1*Rg.R(z, mu))))
            r["e"] = max(r["e"], abs(Rg.Gt(z, mu) - Rg.Gt(z, 1/mu)))
            mu2 = exp(2*pi*I*als[0]) if al != als[0] else exp(2*pi*I*als[1])
            r["f"] = max(r["f"], abs(Rg.Gt(z, mu) - Rg.Gt(z, mu2) - (Rg.S(mu2) - Rg.S(mu))*Rg.nfl(z)/J))
            r["g"] = max(r["g"], abs(Rg.zdR(z, mu) - Rg.mdR(z, mu) - Rg.mudR(z, mu)))
        z0 = -1/mu; ee = [mpf(10)**(-8), mpf(10)**(-9)]
        v = [Rg.U(z0*(1 + t), mu)*t for t in ee]
        r["h"] = max(r["h"], abs(v[0] - v[1])/abs(v[0]))
        v = [Rg.Gt(z0*(1 + t), mu)*t for t in ee]
        r["i"] = max(r["i"], abs(v[0]))
    print("   x = %s:  L R = %s;  L Gt - 1 = %s;  L U - 1 = %s;  finite part of the family - (K1 - c1 R) = %s (step 1e-10)" % (nstr(x, 3), nstr(r["a"], 2), nstr(r["b"], 2), nstr(r["c"], 2), nstr(r["d"], 2)))
    print("      Gt_mu - Gt_(1/mu) = %s;  Gt_mu - Gt_mu' - [S(mu') - S(mu)] n/J = %s;  z d_z R - (z d_z - mu d_mu) R - [closed form of mu d_mu R] = %s (quotient)" % (nstr(r["e"], 2), nstr(r["f"], 2), nstr(r["g"], 2)))
    print("      at z0 = -1/mu: t U(z0(1+t)) at t = 1e-8, 1e-9 differ by %s (relative: a simple pole);  t Gt(z0(1+t)) at t = 1e-8: %s (no pole)" % (nstr(r["h"], 2), nstr(r["i"], 2)), flush=True)

# ---------------------------------------------------------------- 4
print("4. Theorem 91:  L[g] = N { B0'(1/2) - (2 pi i/x) K#[g] },  K#[g] = P^-1 T I((a1-1)/b) g(-T/P^2) - P^-4 T^2 I(a1/b) g(-T/P^4),  a1 = a - 1/2")
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    Bl = Below(x); P = Bl.P; Q = Bl.Q; b = Bl.b
    RQ = Reg(Q); RP = Reg(P*P)
    print("   x = %s: |Q| = %s, |P^2| = %s" % (nstr(x, 3), nstr(abs(Q), 3), nstr(abs(P*P), 3)))
    for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05')):
        T = exp(pi*I*(2*a - 1)/x); z = exp(2*pi*I*a); a1 = a - H
        def B0(c0):
            By = BelowY(x, c0); a1_ = a - c0
            return By.Jy_formula(a) - By.wt*Bl.I_formula(a1_ - 1) + By.wt/P*T*Bl.I_formula(a1_)
        nn = 24; rr = mpf('0.12')
        der = sum(B0(H + rr*exp(2*pi*I*k/nn))*exp(-2*pi*I*k/nn) for k in range(nn))/(nn*rr)
        I1 = Bl.I_formula(a1 - 1); I0 = Bl.I_formula(a1)
        N1 = I*qp(P*P, P*P)*exp(-pi*I*a + pi*I/(4*x) - pi*I*a/x)/(b*exp(pi*I*x/4))/(-2*pi*I*qp(Q, Q))
        w1 = -T/P**2; w2 = -T/P**4
        Ksh = lambda g: T/P*I1*g(w1) - T*T/P**4*I0*g(w2)
        Law = lambda g: N1*(der - (2*pi*I/x)*Ksh(g))
        print("     a = %s:  |B0(1/2)| = %s" % (nstr(a, 3), nstr(abs(B0(H)), 2)))
        for al in als[:2]:
            mu = exp(2*pi*I*al); nu = exp(2*pi*I*al/x)
            hom = [abs(RQ.R(z, mu) + 2*pi*I*N1*Ksh(lambda w: RP.R(w, n_)))/abs(RQ.R(z, mu)) for n_ in (nu, 1/nu)]
            lu = [abs(RQ.U(z, mu) - Law(lambda w: RP.U(w, n_))) for n_ in (nu, 1/nu)]
            lg = abs(RQ.Gt(z, mu) - Law(lambda w: RP.Gt(w, nu)))
            print("        al = %-14s R (relative), pairing +/-: %s/%s;   U: %s/%s  (|U| = %s);   Gt: %s"
                  % (nstr(al, 3), nstr(hom[0], 2), nstr(hom[1], 2), nstr(lu[0], 2), nstr(lu[1], 2), nstr(abs(RQ.U(z, mu)), 2), nstr(lg, 2)), flush=True)

# ---------------------------------------------------------------- 5
print("5. Observation M7:  Ghat_d = U_mu + tau(d) R_mu,  mu = d^2 Q^(1/2),  tau(d) = lam_B(d) - 1/2 - lam_Q(mu),  B = Q^(1/2)")
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    lQ = -2*pi*I*x; Q = exp(lQ); Bq = exp(lQ/2); RQ = Reg(Q); SQ = Side(lQ)
    out = []
    for ld in (log(mpc('0.4', '0.9')), log(mpc('-1.3', '0.2')), log(mpc('0.4', '0.9')) + I*pi):
        d = exp(ld); mu = exp(2*ld + lQ/2); tau = lamq(d, Bq) - H - lamq(mu, Q)
        out.append(max(abs(SQ.Ghat(z, [ld]) - RQ.U(z, mu) - tau*RQ.R(z, mu)) for z in (mpc('0.7', '-0.4'), mpc('1.07', '0.73'))))
    sets = {1: ([I*pi/2, -I*pi/2], -exp(lQ/2)), 2: ([I*pi], exp(lQ/2)), 3: ([I*pi/2 + lQ/4, -I*pi/2 - lQ/4], mpf(-1))}
    o3 = [max(abs(SQ.Ghat(z, sets[k][0]) - RQ.U(z, sets[k][1])) for z in (mpc('0.7', '-0.4'), mpc('1.07', '0.73'))) for k in (1, 2, 3)]
    o4 = [abs(lamq(exp(ld), Bq) - H - lamq(exp(2*ld + lQ/2), Q)) for ld in (I*pi, I*pi/2, -I*pi/2)]
    print("   x = %s:  three generic d: %s;   Ghat^(k) - U_(mu_k), k = 1, 2, 3: %s;   tau at d = -1, i, -i: %s"
          % (nstr(x, 3), ", ".join(nstr(v, 2) for v in out), ", ".join(nstr(v, 2) for v in o3), ", ".join(nstr(v, 2) for v in o4)), flush=True)
