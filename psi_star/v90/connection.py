#!/usr/bin/env python3
"""Addendum v90: the proof of Observation M7 of v89 (Theorem 92); the steps, numerically.

  python3 connection.py        (mpmath, 30 digits; 2 minutes)

Base Q, r = Q^(1/2), z = -zeta^2.  R_mu, K1 as in v89 (the parts of the sums at E = -1); Ghat_d as in v86.
 1  (classical) sum_n (-1)^n q^(n(n+1)/2)/(1 - q^n x) = J^3/j(x; q);  the residue of m(x, q, d) at d = 1 is 1/j(x; q)
 2  Lemma P64: R_mu(z) = -mu Psi(mu, mu z)/(theta_1(mu z) (mu;Q)_inf),  Psi(mu, w) = sum_m (mu;Q)_m Q^(m(m+1)/2) w^m (bilateral)
 3  Lemma P65: R_(Q^(1/2))(z) = (1/2) J_Q [Hi(-zeta)/j_r(-zeta Q^(-1/4)) + Hi(zeta)/j_r(zeta Q^(-1/4))]
 4  the poles in the direction: (mu - 1) R_mu -> n/J and (mu - 1) K1 -> (z d_z + lam(-z)) n/J as mu -> 1
 5  D(d, z) = Ghat_d - K1 + (z d_z + lam_Q(-mu z) - lam_r(d) + 1) R_mu, mu = d^2 r:  D near d = 1 and near mu = 1 (bounded), D(rd, z) = D(d, z), and D itself
 6  Corollary: [lam_r(d) - lam_r(-d)] R_mu = Ghat_d - Ghat_(-d)
"""
from mpmath import mp, mpf, mpc, exp, pi, qp, nstr, log
I = mpc(0, 1); H = mpf(1)/2
mp.dps = 30
def lamq(t, q): return -sum(t*q**k/(1 - t*q**k) for k in range(0, 500)) + sum((q**k/t)/(1 - q**k/t) for k in range(1, 500))
def jq(t, q): return qp(t, q)*qp(q/t, q)*qp(q, q)

class Reg:
    def __init__(self, B, JJ=90, NN=60):
        self.B = B; self.JJ = JJ; self.NN = NN; self.po = qp(B, B)
        self.c0 = [B**(mpf(j*(j + 1))/2)*(-1)**j/qp(B, B, j) for j in range(JJ)]
        self.c1 = [j*B**(mpf(j*(j + 1))/2)*(-1)**(j - 1)/qp(B, B, j) for j in range(JJ)]
    def th1(self, x): return sum(self.B**(mpf(n*(n - 1))/2)*x**n for n in range(-self.NN, self.NN + 1))
    def _sum(self, z, mu, co):
        B = self.B; tot = 0
        for n in range(-self.NN + 5, self.NN - 4):
            xi = mu*B**(-n)
            tot += -sum(co[j]/(1 - xi*B**(j - 1)) for j in range(self.JJ))*B**(mpf(n*(n + 1))/2)*(z*mu)**(-n)
        return tot/(z*self.th1(mu*z))
    def R(self, z, mu): return self._sum(z, mu, self.c0)/self.po
    def K1(self, z, mu): return self._sum(z, mu, self.c1)/self.po
    def zd(self, f, z, h=mpf(10)**(-7)):
        return (f(z*exp(-2*h)) - 8*f(z*exp(-h)) + 8*f(z*exp(h)) - f(z*exp(2*h)))/(12*h)
    def nfl(self, z): return sum((-1)**k*self.B**(k*k)/z**k/qp(self.B, self.B, k) for k in range(70))/jq(-z, self.B)

class Side:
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
    def Ghat(self, z, ld):
        lz = (log(z) - I*pi)/2
        return (self.Hi(-1, lz)*self.That(1, lz, ld) + self.Hi(1, lz)*self.That(-1, lz, ld))/2

for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    lQ = -2*pi*I*x; Q = exp(lQ); r = exp(lQ/2); Rg = Reg(Q); SQ = Side(lQ); J = Rg.po
    print("x = %s (Q = e^(-2 pi i x))" % nstr(x, 3))
    # 1
    xx = mpc('0.6', '0.35'); pf = sum((-1)**n*r**(mpf(n*(n + 1))/2)/(1 - r**n*xx) for n in range(-80, 81))
    e = mpf(10)**(-12); res = SQ.m(log(xx), log(1 + e))*e
    print("   1. partial fractions: %s;   residue of m at d = 1 against 1/j: %s (step 1e-12)" % (nstr(abs(pf - qp(r, r)**3/jq(xx, r)), 2), nstr(abs(res - 1/jq(xx, r)), 2)))
    zs = (mpc('0.7', '-0.4'), mpc('1.07', '0.73'))
    # 2
    def Psi(mu, w):
        pm = qp(mu, Q)
        return sum(pm/qp(mu*Q**m, Q)*Q**(mpf(m*(m + 1))/2)*w**m for m in range(-60, 61))
    o2 = []
    for al in (mpc('0.2', '0.1'), mpc('-0.33', '0.27')):
        mu = exp(2*pi*I*al)
        o2 += [abs(Rg.R(z, mu) + mu*Psi(mu, mu*z)/(Rg.th1(mu*z)*qp(mu, Q))) for z in zs]
    # 3
    def calH(z):
        lz = (log(z) - I*pi)/2; ze = exp(lz)
        return J*(SQ.Hi(-1, lz)/jq(-ze*Q**(-mpf(1)/4), r) + SQ.Hi(1, lz)/jq(ze*Q**(-mpf(1)/4), r))/2
    o3 = [abs(Rg.R(z, r) - calH(z)) for z in zs]
    print("   2. Lemma P64: %s;   3. Lemma P65: %s" % (nstr(max(o2), 2), nstr(max(o3), 2)), flush=True)
    # 4
    lam = lambda t: lamq(t, Q)
    o4 = []
    for z in zs:
        e = mpf(10)**(-10); mu = 1 + e
        o4.append((abs(e*Rg.R(z, mu) - Rg.nfl(z)/J), abs(e*Rg.K1(z, mu) - (Rg.zd(Rg.nfl, z) + lam(-z)*Rg.nfl(z))/J)))
    print("   4. mu -> 1 (step 1e-10): (mu - 1) R_mu - n/J: %s;   (mu - 1) K1 - (z d_z + lam(-z)) n/J: %s" % (nstr(max(v[0] for v in o4), 2), nstr(max(v[1] for v in o4), 2)), flush=True)
    # 5
    def D(ld, z):
        d = exp(ld); mu = exp(2*ld + lQ/2)
        zdR = Rg.zd(lambda w: Rg.R(w, mu), z)
        return SQ.Ghat(z, ld) - Rg.K1(z, mu) + zdR + (lam(-mu*z) - lamq(d, r) + 1)*Rg.R(z, mu)
    z = zs[0]
    gen = [abs(D(ld, z)) for ld in (log(mpc('0.4', '0.9')), log(mpc('-1.3', '0.2')))]
    per = abs(D(log(mpc('0.4', '0.9')) + lQ/2, z) - D(log(mpc('0.4', '0.9')), z))
    near1 = [abs(D(log(1 + t), z)) for t in (mpf(10)**(-6), mpf(10)**(-8))]
    nearm = [abs(D(-lQ/4 + log(1 + t), z)) for t in (mpf(10)**(-6), mpf(10)**(-8))]
    size = (abs(SQ.Ghat(z, log(1 + mpf(10)**(-8)))), abs(Rg.K1(z, exp(2*log(1 + mpf(10)**(-8))))))
    print("   5. D at two generic d: %s, %s;   D(rd) - D(d): %s;   |D| at d = 1 + 1e-6, 1 + 1e-8: %s, %s (|Ghat_d| there: %s);   at d = r^(-1/2)(1 + 1e-6), (1 + 1e-8): %s, %s (|K1| there: %s)"
          % (nstr(gen[0], 2), nstr(gen[1], 2), nstr(per, 2), nstr(near1[0], 2), nstr(near1[1], 2), nstr(size[0], 2), nstr(nearm[0], 2), nstr(nearm[1], 2), nstr(size[1], 2)), flush=True)
    # 6
    o6 = []
    for ld in (log(mpc('0.4', '0.9')), log(mpc('-1.3', '0.2'))):
        d = exp(ld); mu = exp(2*ld + lQ/2)
        o6 += [abs((lamq(d, r) - lamq(-d, r))*Rg.R(z, mu) - SQ.Ghat(z, ld) + SQ.Ghat(z, ld + I*pi)) for z in zs]
    print("   6. corollary: %s" % nstr(max(o6), 2), flush=True)
