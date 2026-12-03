"""Addendum v110: the integral of Observation M17 (v109), proved, and the same integral with the family of k = 1 inserted.

x in the upper half plane, b^2 = x, Q = e(x), Qd = e(-1/x), c_b = i(b + 1/b)/2, lattice Lam = i(b Z + Z/b),
    Phi_b(y) = (-Q^{1/2} e^{2 pi b y}; Q)_inf / (-Qd^{1/2} e^{2 pi y/b}; Qd)_inf,     F(y) = Phi_b(y) e^{-pi i y^2/2 + 2 pi i u y}.
Contour Gamma(d1, d2): the boundary of the cone y0 + i(b R+ + R+/b), y0 = c_b - i(d1 b + d2/b), from the direction ib to the direction i/b.
The three solutions Ghat^(k) (k = 1, 2, 3) of v86 of  u(z) = 1 + (z/Q)u(z/Q) - (z/Q^2)u(z/Q^2);  G_k(y) = Ghat^(k)(z(y)), z(y) = -e^{-2 pi b (y - c_b)}.
 1. the inversion relation Phi_b(y) Phi_b(-y) = Phi_b(0)^2 e^{pi i y^2} (classical; used in Lemma P90)
 2. Lemma P90 (i): |(v;q)_inf| >= delta^2 |q|^{1/2} (|q|;|q|)_inf^2 exp((log^+|v|)^2/(2 log(1/|q|))),  delta = min(1, min_n |1 - v q^n|)
 3. Theorem 120 (Observation M17): the integral over Gamma(1/4, 1/4) and over two rays at the angles pi/7, 6 pi/7 = 2 pi i (sum of residues) = closed form
 4. the three solutions: equal to u_{-m} at z = -Q^{-m}; the equation off the lattice
 5. the residues of Ghat_d (formula of section 3) against a contour integral around the pole
 6. Theorem 121: int_Gamma F G_k dy = rule term + correction, for k = 1, 2, 3 and three cases of (x, u, d1, d2)

python3 family.py        (mpmath, 30 digits; 21 minutes)
"""
import mpmath as mp, sys, time
mp.mp.dps = 30
I = mp.mpc(0, 1); H = mp.mpf(1)/2
class Setup:
    def __init__(self, x, NN=45, RR=18):
        self.x = x; self.b = mp.sqrt(x); self.lq = 2*mp.pi*I*x; self.Q = mp.exp(self.lq); self.Qd = mp.exp(-2*mp.pi*I/x)
        self.cb = I*(self.b + 1/self.b)/2; self.NN = NN; self.RR = RR
        Q = self.Q; self.J = mp.qp(Q); self.Jd = mp.qp(self.Qd); self.absQ = abs(Q)
        self.ipo = [1/mp.qp(Q, Q, n) for n in range(NN + 2)]
        self.q4 = [mp.exp(self.lq*mp.mpf(n*n + 2*n)/4) for n in range(NN + 1)]
        terms = [(-1)**j*mp.exp(self.lq*(j*(j + 1)//2))*self.ipo[j] for j in range(NN + 1)]
        self.tail = [mp.mpc(0)]*(NN + 1); s = mp.mpc(0)
        for n in range(NN, -1, -1):
            self.tail[n] = s; s += terms[n]
        self.lb = self.lq/2                                   # log of B = Q^{1/2}
        self.Bp = {r: mp.exp(self.lb*(r - 1)) for r in range(-RR, RR + 1)}
        self.dirs = {}
        # the three sets of directions of v86 (logarithms of d): C1 = {i, -i}, C2 = {-1}, C3 = {i Q^{1/4}, -i Q^{-1/4}}
        self.sets = {1: (I*mp.pi/2, -I*mp.pi/2), 2: (I*mp.pi,), 3: (I*mp.pi/2 + self.lq/4, -I*mp.pi/2 - self.lq/4)}
    def dircoef(self, ld):
        if ld not in self.dirs:
            c = {r: (-1)**r*mp.exp(self.lb*(r*(r - 1)//2) + r*ld) for r in range(-self.RR, self.RR + 1)}
            self.dirs[ld] = (c, sum(c.values()), mp.exp(ld))          # the coefficients, j(d; B), d
        return self.dirs[ld]
    def m(self, X, ld):                                               # the Appell-Lerch sum m(X, B, d)
        c, jd, d = self.dircoef(ld)
        return sum(c[r]/(1 - self.Bp[r]*X*d) for r in c)/jd
    def Hi(self, ze): return sum((-ze)**n*self.q4[n]*self.ipo[n] for n in range(self.NN))     # = omega(-ze Q^{1/2}; Q)
    def Tt(self, ze): return sum(ze**n/self.q4[n]*self.tail[n] for n in range(self.NN))
    def That(self, ze, ld): return self.J*self.m(-ze*mp.exp(-self.lq/4), ld) - self.Tt(ze)
    def Gd_direct(self, z, ld):
        ze = mp.exp((mp.log(z) - I*mp.pi)/2)                          # z = -ze^2
        return (self.Hi(-ze)*self.That(ze, ld) + self.Hi(ze)*self.That(-ze, ld))/2
    def G_direct(self, z, k):
        ds = self.sets[k]
        return sum(self.Gd_direct(z, ld) for ld in ds)/len(ds)
    def G(self, z, k):
        """Ghat^(k)(z); outside |Q|^(1/2) <= |z| < |Q|^(-1/2) through the equation, in its stable direction"""
        Q = self.Q
        n = int(mp.floor(mp.log(abs(z))/(-mp.log(self.absQ)) + H))
        if n == 0: return self.G_direct(z, k)
        if n > 0:                                                     # u(W) = Q u(QW) - (u(Q^2 W) - 1)/W
            a = self.G_direct(z*Q**(n + 1), k); c = self.G_direct(z*Q**n, k)
            for j in range(n - 1, -1, -1): a, c = c, Q*c - (a - 1)/(z*Q**j)
            return c
        n = -n                                                        # u(w) = 1 + (w/Q)u(w/Q) - (w/Q^2)u(w/Q^2)
        a = self.G_direct(z/Q**(n + 1), k); c = self.G_direct(z/Q**n, k)
        for j in range(n - 1, -1, -1):
            w = z/Q**j
            a, c = c, 1 + (w/Q)*c - (w/Q**2)*a
        return c
    def Phi(self, y):
        b = self.b
        return mp.qp(-mp.exp(mp.pi*I*b*b + 2*mp.pi*b*y), self.Q)/mp.qp(-mp.exp(-mp.pi*I/(b*b) + 2*mp.pi*y/b), self.Qd)
    def zy(self, y): return -mp.exp(-2*mp.pi*self.b*(y - self.cb))
    def F(self, y, u): return self.Phi(y)*mp.exp(-mp.pi*I*y*y/2 + 2*mp.pi*I*u*y)
    def lattice_values(self, M):
        """u_0 from the double sum of v92, u_{-1} = -Q N^-_{(1,1)} from the cone sum of k = 1 (v96), then u_{-k-2} = Q^{k+2}(u_{-k} - 1) + Q u_{-k-1}"""
        Q = self.Q
        u0 = self.J/2*sum(Q**(a*c)/mp.qp(Q, Q, a + c - 1) for a in range(1, 60) for c in range(1, 60) if a*c < 60)
        N = mp.mpc(0)
        for n in range(-12, 13):
            X = 10*n + 1
            for nu in range(-20, 21):
                Y = 6*nu + 1
                if abs(X) <= abs(Y):
                    e = (5*Y*Y - 3*X*X - 2)//120
                    N += (H if abs(X) == abs(Y) else 1)*(-1)**(n + nu)*Q**e
        us = [u0, -Q*N]
        for kap in range(0, M - 1): us.append(Q**(kap + 2)*(us[kap] - 1) + Q*us[kap + 1])
        return us
    def resz(self, ld, t):
        """the residue of Ghat_d in z at z = -Q^(1/2-t)/d^2 (section 3)"""
        c, jd, d = self.dircoef(ld)
        return -self.J*mp.exp(self.lq/2)*(-1)**t*mp.exp(self.lb*mp.mpf(t*(t - 3))/2 + (t - 1)*ld)*self.Hi(mp.exp(self.lq/4 - t*self.lb - ld))/jd
    def resy(self, k, m):
        """the residue of G_k in y at c_b + om_k + i(m b + n/b) (the same for all n)"""
        if k == 2: zp = -mp.exp(-(m + H)*self.lq); R = self.resz(I*mp.pi, m + 1)
        if k == 1: zp = mp.exp(-(m + H)*self.lq); R = (self.resz(I*mp.pi/2, m + 1) + self.resz(-I*mp.pi/2, m + 1))/2
        if k == 3: zp = mp.exp(-m*self.lq); R = (self.resz(I*mp.pi/2 + self.lq/4, m) + self.resz(-I*mp.pi/2 - self.lq/4, m + 1))/2
        return R/(-2*mp.pi*self.b*zp)
OM = {1: (H, H), 2: (H, 0), 3: (0, H)}                                 # the half periods om_k in the coordinates (b, 1/b), times i
def Zgamma(S, u, k, d1, d2, L=10):
    b = S.b; y0 = S.cb - I*(d1*b + d2/b)
    g = (lambda y: 1) if k == 0 else (lambda y: S.G(S.zy(y), k))
    f = lambda y: S.F(y, u)*g(y)
    pts = [mp.mpf(j)/2 for j in range(0, 2*L + 1)]
    return mp.quad(lambda s: f(y0 + I*s/b)*I/b, pts) - mp.quad(lambda s: f(y0 + I*b*s)*I*b, pts)
def Zrays(S, u, phi, L=9):
    f = lambda y: S.F(y, u)
    pts = mp.linspace(0, L, 19)
    return mp.quad(lambda s: f(s*mp.exp(I*phi))*mp.exp(I*phi), pts) + mp.quad(lambda s: f(-s*mp.exp(-I*phi))*mp.exp(-I*phi), pts)
def Zphi(S, u, us, M=14):
    """2 pi i (sum of the residues at the poles of Phi_b), with u_{-m} inserted (us = None: without)"""
    b, Q, Qd = S.b, S.Q, S.Qd; tot = mp.mpc(0)
    for m in range(M):
        pm = mp.qp(Q, Q, m)
        for n in range(M + 6):
            y = S.cb + I*(m*b + n/b)
            res = -(b/(2*mp.pi))*S.J/(pm*S.Jd)*(-1)**n*Qd**(mp.mpf(n*(n + 1))/2)/mp.qp(Qd, Qd, n)
            tot += res*mp.exp(-mp.pi*I*y*y/2 + 2*mp.pi*I*u*y)*(1 if us is None else us[m])
    return 2*mp.pi*I*tot
def parts(Y, q, quarter):
    E = O = mp.mpc(0)
    for s in range(0, 60):
        t = quarter**(s*s)*Y**s/mp.qp(q, q, s)
        if s % 2 == 0: E += t
        else: O += t
    return E, O
def Zclosed(S, u):
    b, q, qd, cb = S.b, S.Q, S.Qd, S.cb
    q4 = mp.exp(mp.pi*I*b*b/2); qd4 = mp.exp(-mp.pi*I/(2*b*b))
    E, O = parts(I*q4*mp.exp(-2*mp.pi*u*b), q, q4); Ed, Od = parts(-I*qd4*mp.exp(-2*mp.pi*u/b), qd, qd4)
    return -I*b*mp.exp(-mp.pi*I*cb*cb/2 + 2*mp.pi*I*u*cb)*S.J/S.Jd*(E*Ed + E*Od + O*Ed - O*Od)
def Zcorr(S, u, k, d1, d2, M=13):
    """2 pi i (sum over the poles p of G_k inside the cone of F(p) Res G_k)"""
    b = S.b; om = OM[k]
    m0 = int(mp.ceil(-d1 - om[0])); n0 = int(mp.ceil(-d2 - om[1])); tot = mp.mpc(0)
    for m in range(m0, m0 + M):
        r = S.resy(k, m)
        for n in range(n0, n0 + M + 6): tot += S.F(S.cb + I*((m + om[0])*b + (n + om[1])/b), u)*r
    return 2*mp.pi*I*tot
def resG(S, k, p, rad, N=72):
    return sum(S.G(S.zy(p + rad*mp.exp(2*mp.pi*I*j/N)), k)*rad*mp.exp(2*mp.pi*I*j/N) for j in range(N))/N

ok = True
T0 = time.time()
S = Setup(mp.mpc(0.9, 0.5))
print("1. the inversion relation Phi_b(y) Phi_b(-y) = Phi_b(0)^2 e^{pi i y^2}")
e = max(abs(S.Phi(y)*S.Phi(-y)/(S.Phi(0)**2*mp.exp(mp.pi*I*y*y)) - 1) for y in (mp.mpc(0.3, 0.2), mp.mpc(-1.1, 0.7), mp.mpc(0.4, -1.3), mp.mpc(2.0, 0.1)))
ok = ok and e < mp.mpf(10)**(-25); print("   four points, relative error: %s" % mp.nstr(e, 3))

print("2. Lemma P90 (i): the lower bound for |(v;q)_inf|")
import random
random.seed(1); worst = mp.inf
for trial in range(400):
    q = mp.mpf(random.uniform(0.05, 0.9))*mp.exp(2*mp.pi*I*random.random()); v = mp.exp(random.uniform(-3, 9))*mp.exp(2*mp.pi*I*random.random())
    aq = abs(q); delta = min(1, min(abs(1 - v*q**n) for n in range(0, 400)))
    bound = delta**2*mp.sqrt(aq)*mp.qp(aq)**2*mp.exp(max(mp.log(abs(v)), 0)**2/(2*mp.log(1/aq)))
    worst = min(worst, abs(mp.qp(v, q))/bound)
ok = ok and worst >= 1; print("   400 random (v, q): the least value of |(v;q)_inf|/bound is %s (must be >= 1)" % mp.nstr(worst, 5))

print("3. Theorem 120 (Observation M17)")
for x, u in ((mp.mpc(0.9, 0.5), mp.mpc(0.2, 0.1)), (mp.mpc(0.3, 0.8), mp.mpc(-0.15, 0.25))):
    S = Setup(x)
    zg, zr, zs, zc = Zgamma(S, u, 0, H/2, H/2), Zrays(S, u, mp.pi/7), Zphi(S, u, None), Zclosed(S, u)
    e1, e2, e3 = abs(zg - zs), abs(zr - zs), abs(zs - zc)
    ok = ok and max(e1, e2) < mp.mpf(10)**(-18) and e3 < mp.mpf(10)**(-25)
    print("   x = %s, u = %s (arg b = %s): |Z| = %s; Gamma - residues: %s; rays - residues: %s; residues - closed form: %s"
          % (mp.nstr(x, 3), mp.nstr(u, 3), mp.nstr(mp.arg(S.b), 3), mp.nstr(abs(zs), 5), mp.nstr(e1, 3), mp.nstr(e2, 3), mp.nstr(e3, 3)), flush=True)

cases = ((mp.mpc(0.9, 0.5), mp.mpc(0.2, 0.1), H/2, H/2), (mp.mpc(0.9, 0.5), mp.mpc(0.2, 0.1), 3*H/2, 3*H/2), (mp.mpc(0.3, 0.8), mp.mpc(-0.15, 0.25), H/2, H/2))
for ci, (x, u, d1, d2) in enumerate(cases):
    S = Setup(x); us = S.lattice_values(22); Q = S.Q
    if ci != 1:
        print("x = %s:" % mp.nstr(x, 3))
        print("4. the three solutions on the lattice and the equation")
        e4 = max(abs(S.G(-Q**(-m), k) - us[m]) for k in (1, 2, 3) for m in range(0, 9))
        z = mp.mpc(0.7, -0.4); e5 = max(abs(S.G_direct(z, k) - 1 - (z/Q)*S.G_direct(z/Q, k) + (z/Q**2)*S.G_direct(z/Q**2, k)) for k in (1, 2, 3))
        e6 = max(abs(S.G(z*Q**j, k) - S.G_direct(z*Q**j, k)) for k in (1, 2, 3) for j in (-3, 3))
        ok = ok and max(e4, e5, e6) < mp.mpf(10)**(-24)
        print("   |Ghat^(k)(-Q^(-m)) - u_(-m)|, k = 1, 2, 3, m <= 8: %s (u_0 = %s);  the equation at z = 0.7 - 0.4i: %s;  recursion against direct evaluation at z Q^(+-3): %s" % (mp.nstr(e4, 3), mp.nstr(us[0], 8), mp.nstr(e5, 3), mp.nstr(e6, 3)))
        print("5. the residues of G_k against a contour integral (72 points on a circle)")
        rad = min(abs(S.b), 1/abs(S.b))/5; e7 = 0; sz = 0
        for k in (1, 2, 3):
            for m in (-2, -1, 0, 1, 3):
                num = resG(S, k, S.cb + I*((m + OM[k][0])*S.b + OM[k][1]/S.b), rad); e7 = max(e7, abs(num - S.resy(k, m))/abs(num)); sz = max(sz, abs(num))
        ok = ok and e7 < mp.mpf(10)**(-20); print("   k = 1, 2, 3, m = -2, -1, 0, 1, 3: relative difference at most %s (residues up to %s)" % (mp.nstr(e7, 3), mp.nstr(sz, 3)), flush=True)
        print("6. Theorem 121")
    rule = Zphi(S, u, us)
    print("   x = %s, u = %s, Gamma(%s, %s): rule term %s" % (mp.nstr(x, 3), mp.nstr(u, 3), mp.nstr(d1, 3), mp.nstr(d2, 3), mp.nstr(rule, 10)))
    for k in (1, 2, 3):
        t = time.time(); zi = Zgamma(S, u, k, d1, d2); co = Zcorr(S, u, k, d1, d2); e = abs(zi - rule - co)
        ok = ok and e < mp.mpf(10)**(-17) and abs(co) > mp.mpf(10)**(-5)
        print("      k = %d: integral %s; integral - rule %s; correction %s; integral - rule - correction: %s   (%.0f s)" % (k, mp.nstr(zi, 10), mp.nstr(zi - rule, 8), mp.nstr(co, 8), mp.nstr(e, 3), time.time() - t), flush=True)
print("as stated" if ok else "FAILURE", "(%.0f s)" % (time.time() - T0))
