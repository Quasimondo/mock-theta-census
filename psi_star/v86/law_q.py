#!/usr/bin/env python3
"""Addendum v86: the member y = q on the other side for general z; its law through the integrals.

  python3 law_q.py           (mpmath; parts 1-6, about 12 minutes)
  python3 law_q.py up        (part 3 alone; it uses the modules of ../v35, the other parts those of ../v38, ../v55, ../v56)
  python3 law_q.py long      (also the radial limits at Q -> -1; 500 digits, 20 minutes)

Q-side: |Q| < 1, B = Q^(1/2); Hi, Tt as in v85; m(x, B, d) the Appell-Lerch sum;
  Theta_d(zeta) = m(-zeta Q^(-1/4), Q^(1/2), d);   Ghat_D(z) = mean over d in D of (1/2)[Hi(-zeta) That_d(zeta) + Hi(zeta) That_d(-zeta)],
  That_d = (Q;Q)_inf Theta_d - Tt,  z = -zeta^2.   Three sets:  C1 = {i, -i},  C2 = {-1},  C3 = {i Q^(1/4), -i Q^(-1/4)}.
 1  Theorem 87: properties of m; Theta_d solves its first-order equation; the reflection; the lattice values; the equation of Ghat_d
    at general z; That_d as a Nahm sum with Appell-Lerch weights
 2  x -> x + 1 exchanges Ghat^(1), Ghat^(2) and fixes Ghat^(3)
 3  the law above the axis (the limit c0 -> 1/2 of Theorem Y)
 4  the law below the axis: C1 -> C1, C2 -> C3, C3 -> C2; controls
 5  Q -> 1 at general z: Ghat^(2) against the finite sums; the sizes of Ghat^(1), Ghat^(3)
 6  z = 1: the size of the member on circles |q| = e^(-eps)
"""
import sys, os, math, cmath, subprocess
here = os.path.dirname(os.path.abspath(__file__))
from mpmath import mp, mpf, mpc, exp, pi, nstr, log, qp, sqrt
I = mpc(0, 1); H = mpf(1)/2
MODE = sys.argv[1] if len(sys.argv) > 1 else "all"

class Side:
    """the other side of the member y = q in the variable Q = e^lq; zeta = e^lz, z = -zeta^2; directions d = e^ld"""
    def __init__(self, lq, NN):
        self.lq = lq; self.Q = exp(lq); self.NN = NN
        ipo = [mpc(1)]; po = mpc(1)
        for n in range(1, NN+2):
            po *= (1 - exp(lq*n)); ipo.append(1/po)
        self.ipo = ipo
        terms = [(-1)**j*exp(lq*(j*(j+1)//2))*ipo[j] for j in range(NN+1)]
        tail = [mpc(0)]*(NN+1); s = mpc(0)
        for n in range(NN, -1, -1):
            tail[n] = s; s += terms[n]
        self.tail = tail
        pp = mpc(1)
        for n in range(1, 6*NN): pp *= (1 - exp(lq*n))
        self.poch = pp
        self.lb = lq/2; self.RR = 3*NN
    def Hi(self, sg, lz): return sum((-sg)**n*exp(n*lz + self.lq*mpf(n*n + 2*n)/4)*self.ipo[n] for n in range(self.NN))
    def Tt(self, sg, lz): return sum(sg**n*exp(n*lz - self.lq*mpf(n*n + 2*n)/4)*self.tail[n] for n in range(self.NN))
    def jB(self, ld): return sum((-1)**n*exp(self.lb*(n*(n-1)//2) + n*ld) for n in range(-self.RR, self.RR+1))
    def m(self, lx, ld):       # m(x, B, d) = (1/j(d;B)) sum_r (-1)^r B^(r(r-1)/2) d^r/(1 - B^(r-1) x d)
        lb = self.lb
        return sum((-1)**r*exp(lb*(r*(r-1)//2) + r*ld)/(1 - exp(lb*(r-1) + lx + ld)) for r in range(-self.RR, self.RR+1))/self.jB(ld)
    def Th(self, sg, lz, ld):  # Theta_d(sg zeta)
        return self.m(lz - self.lb/2 + (I*pi if sg == 1 else 0), ld)
    def That(self, sg, lz, ld): return self.poch*self.Th(sg, lz, ld) - self.Tt(sg, lz)
    def Ghat(self, lz, dirs):
        return sum((self.Hi(-1, lz)*self.That(1, lz, ld) + self.Hi(1, lz)*self.That(-1, lz, ld))/2 for ld in dirs)/len(dirs)
def confs(lq):
    return {1: [I*pi/2, -I*pi/2], 2: [I*pi], 3: [I*pi/2 + lq/4, -I*pi/2 - lq/4]}
def Gfin(zq, z):
    tot = mpc(0); po = mpc(1); n = 0
    while abs(po) > mpf(10)**(-20) and n < 600:
        tot += z**n*zq**(n*(n+1)//2)*po; n += 1; po *= (1 - zq**n)
    return tot
def neville(xs, ys):
    T = ys[:]; n = len(xs)
    for k in range(1, n):
        for i in range(n - k):
            T[i] = (xs[i+k]*T[i] - xs[i]*T[i+1])/(xs[i+k] - xs[i])
    return T[0]

def part_up():
    sys.path.insert(0, os.path.join(here, "..", "v35"))
    from geny import Pt, FF
    from lines import Jk, Ifree, choose
    mp.dps = 20
    print("3. the law above the axis:  G(z;q) = nu0 { B0'(1/2) + (2 pi i/x) [ -p T I((a1-1)/b) G(-p^2 T; p^2) + p^4 T^2 I(a1/b) G(-p^4 T; p^2) ] },  a1 = a - 1/2")
    for x, a in ((mpc('0.25', '0.9'), mpc('0.37', '0.1')), (mpc('-0.2', '1.1'), mpc('0.6', '-0.05')), (mpc('0.3', '0.45'), mpc('0.45', '0.15'))):
        P0 = Pt(a, H, x); ln = choose(P0, 0); d = ln[0]; b = P0.b; p = P0.p; T = P0.T; q = P0.q
        def B0(c0):
            P = Pt(a, c0, x); a1 = a - c0
            return Jk(P, a1/b, 0, ln) - P.wt*Ifree(P, (a1 - 1)/b, d) + P.wt*P.p*P.T*Ifree(P, a1/b, d)
        h = mpf('0.004'); f = {k: B0(H + k*h) for k in (-2, -1, 1, 2)}
        der = (f[-2] - 8*f[-1] + 8*f[1] - f[2])/(12*h)
        a1 = a - H; I1 = Ifree(P0, (a1 - 1)/b, d); I0 = Ifree(P0, a1/b, d)
        nu0 = I*qp(q, q)*exp(-pi*I*a + pi*I/(4*x) - pi*I*a/x)/(b*P0.S.qpow(mpf(1)/8))*(-x/(2*pi*I*qp(p*p, p*p)))
        G = lambda z, qq: FF(z, qq, qq)
        rhs = nu0*(der + (2*pi*I/x)*(-p*T*I1*G(-p*p*T, p*p) + p**4*T*T*I0*G(-p**4*T, p*p)))
        lhs = G(P0.z, q)
        print("   x = %s, a = %s: |B0(1/2)| = %s;  G(z;q) - 1 = %s;  |G - law| = %s" % (nstr(x, 3), nstr(a, 3), nstr(abs(B0(H)), 2), nstr(lhs - 1, 8), nstr(abs(lhs - rhs), 2)), flush=True)

if MODE == "up":
    part_up(); sys.exit(0)

# ---------------------------------------------------------------- 1
mp.dps = 30
lq = log(mpc('0.21', '0.13')); S = Side(lq, 90); Q = S.Q; lb = S.lb
lx = log(mpc('0.3', '0.2')); ld = log(mpc('-0.7', '0.4'))
print("1. Q = 0.21 + 0.13i")
print("   m(Bx, B, d) - 1 + x m(x, B, d): %s;   m(x, B, d) - m(1/x, B, 1/d)/x: %s;   m(x, B, dB) - m(x, B, d): %s"
      % (nstr(abs(S.m(lb + lx, ld) - 1 + exp(lx)*S.m(lx, ld)), 2), nstr(abs(S.m(lx, ld) - S.m(-lx, -ld)/exp(lx)), 2), nstr(abs(S.m(lx, ld) - S.m(lx, ld + lb)), 2)))
lz = log(mpc('0.6', '0.35')); z = -exp(2*lz)
out = []
for ld in (I*pi, log(mpc('0.4', '0.9')), I*pi/2 + lq/4):
    r1 = S.Th(1, lz, ld) - exp(lz - 3*lq/4)*S.Th(1, lz - lq/2, ld) - 1
    r2 = S.Th(1, lz, ld) + exp(-lz + lq/4) + exp(-2*lz)*S.Th(1, -lz, -ld)
    eq = S.Ghat(lz, [ld]) - 1 - (z/Q)*S.Ghat(lz - lq/2, [ld]) + (z/Q**2)*S.Ghat(lz - lq, [ld])
    nal = sum((-1)**j*exp(j*lz + lq*mpf(j*j)/4)*S.ipo[j]*S.m(lz - lq*mpf(2*j + 1)/4 + I*pi, ld) for j in range(60))
    v1 = (S.Th(1, mpf(0), ld) + S.Th(1, mpf(0), -ld))/2 + exp(lq/4)/2; v2 = (S.Th(-1, mpf(0), ld) + S.Th(-1, mpf(0), -ld))/2 - exp(lq/4)/2
    out.append("   d = %-22s (a) %s  (b) %s  equation of Ghat_d %s  (c) %s  lattice: %s, %s" % (nstr(exp(ld), 3), nstr(abs(r1), 2), nstr(abs(r2), 2), nstr(abs(eq), 2), nstr(abs(nal - S.That(1, lz, ld)), 2), nstr(abs(v1), 2), nstr(abs(v2), 2)))
print("\n".join(out))
g = {k: S.Ghat(mpf(0), confs(lq)[k]) for k in (1, 2, 3)}
print("   at z = -1: |Ghat^(1) - Ghat^(2)| = %s, |Ghat^(3) - Ghat^(2)| = %s" % (nstr(abs(g[1] - g[2]), 2), nstr(abs(g[3] - g[2]), 2)), flush=True)

# ---------------------------------------------------------------- 2
print("2. x -> x + 1 (log Q -> log Q - 2 pi i): |Ghat^(j)(x+1) - Ghat^(k)(x)|, rows j = 1, 2, 3, columns k = 1, 2, 3")
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    lq0 = -2*pi*I*x; S0 = Side(lq0, 80); S1 = Side(lq0 - 2*pi*I, 80)
    for zz in (mpc('0.7', '-0.4'), mpc('1.07', '0.734')):
        lzz = log(-zz)/2
        g0 = {k: S0.Ghat(lzz, confs(lq0)[k]) for k in (1, 2, 3)}; g1 = {k: S1.Ghat(lzz, confs(lq0 - 2*pi*I)[k]) for k in (1, 2, 3)}
        print("   x = %s, z = %s: %s" % (nstr(x, 3), nstr(zz, 3), "; ".join(", ".join(nstr(abs(g1[j] - g0[k]), 2) for k in (1, 2, 3)) for j in (1, 2, 3))), flush=True)

# ---------------------------------------------------------------- 3
sys.stdout.flush()
subprocess.run([sys.executable, os.path.abspath(__file__), "up"])

# ---------------------------------------------------------------- 4
sys.path.insert(0, os.path.join(here, "..", "v56")); sys.path.insert(0, os.path.join(here, "..", "v55")); sys.path.insert(0, os.path.join(here, "..", "v38"))
_a = sys.argv; sys.argv = [_a[0], "none"]
from y1_below import BelowY
sys.argv = _a
from k1_below import Below
mp.dps = 22
print("4. the law below the axis:  L[g] = nu0 { B0'(1/2) + (2 pi i/x) [ -P^-1 T I((a1-1)/b) g(-T/P^2) + P^-4 T^2 I(a1/b) g(-T/P^4) ] },  g at the nome P^2")
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    Bl = Below(x); P = Bl.P; Qx = Bl.Q; b = Bl.b
    lQ = -2*pi*I*x; lP = 2*pi*I/x; SQ = Side(lQ, 60); SP = Side(lP, 40)
    cQ = confs(lQ); cP = confs(lP)
    print("   x = %s: |Q| = %s, |P^2| = %s" % (nstr(x, 3), nstr(abs(Qx), 3), nstr(abs(P*P), 3)))
    for a in (mpc('0.37', '0.1'), mpc('0.6', '-0.05'), mpc('0.45', '0.2'), H, H + x):
        T = exp(pi*I*(2*a - 1)/x)
        def B0(c0):
            By = BelowY(x, c0); a1 = a - c0
            return By.Jy_formula(a) - By.wt*Bl.I_formula(a1 - 1) + By.wt/P*T*Bl.I_formula(a1)
        h = mpf('0.004'); f = {k: B0(H + k*h) for k in (-2, -1, 1, 2)}
        der = (f[-2] - 8*f[-1] + 8*f[1] - f[2])/(12*h)
        a1 = a - H; I1 = Bl.I_formula(a1 - 1); I0 = Bl.I_formula(a1)
        nu0 = I*qp(P*P, P*P)*exp(-pi*I*a + pi*I/(4*x) - pi*I*a/x)/(b*exp(2*pi*I*x/8))/(-2*pi*I*qp(Qx, Qx))
        zz = exp(2*pi*I*a); w1 = -T/P**2; w2 = -T/P**4
        L = lambda dirs: nu0*(der + (2*pi*I/x)*(-T/P*I1*SP.Ghat(log(-w1)/2, dirs) + T*T/P**4*I0*SP.Ghat(log(-w2)/2, dirs)))
        gq = {k: SQ.Ghat(log(-zz)/2, cQ[k]) for k in (1, 2, 3)}; lp = {k: L(cP[k]) for k in (1, 2, 3)}
        print("   a = %-14s |B0(1/2)| = %s;  1 -> 1: %s;  2 -> 3: %s;  3 -> 2: %s;  controls 2 -> 2: %s, 1 -> 2: %s;  |Ghat^(1) - Ghat^(2)| = %s"
              % (nstr(a, 3), nstr(abs(B0(H)), 2), nstr(abs(gq[1] - lp[1]), 2), nstr(abs(gq[2] - lp[3]), 2), nstr(abs(gq[3] - lp[2]), 2), nstr(abs(gq[2] - lp[2]), 2), nstr(abs(gq[1] - lp[2]), 2), nstr(abs(gq[1] - gq[2]), 2)), flush=True)

# ---------------------------------------------------------------- 5
print("5. Q = e^(-eps) -> 1 at general z (the member at q = 1 is the finite sum 1)")
ms = (40, 56, 80, 112, 160, 224)
mp.dps = int(40 + 2*math.pi**2/(6/ms[-1])/2.302)
eps = [mpf(1)/k for k in ms]
sides = [Side(-e, int(math.sqrt(4*(mp.dps*2.4)/float(e))) + 20) for e in eps]
for zz in (mpc('0.7', '-0.4'), exp(mpc(0, '0.6')), mpc('2.0', '0.5'), mpc('-0.5', '0.3')):
    lzz = log(-zz)/2
    v2 = [s.Ghat(lzz, confs(s.lq)[2]) for s in sides]
    big = []
    for i in (2, 4):
        s = sides[i]; big.append("eps = 1/%d: |Ghat^(1)| = %s, |Ghat^(3)| = %s" % (ms[i], nstr(abs(s.Ghat(lzz, confs(s.lq)[1])), 3), nstr(abs(s.Ghat(lzz, confs(s.lq)[3])), 3)))
    print("   z = %-18s lim Ghat^(2) - 1 = %s;   %s" % (nstr(zz, 4), nstr(neville(eps, v2) - 1, 2), ";  ".join(big)), flush=True)
if MODE == "long":
    ms = (20, 28, 40, 56, 80)
    mp.dps = int(40 + 2*math.pi**2/(6/(4*ms[-1]))/2.302)
    eps = [mpf(1)/(4*k) for k in ms]
    sides = [Side(I*pi - e, int(math.sqrt(4*(mp.dps*2.4)/float(e))) + 20) for e in eps]
    for zz in (mpc('0.7', '-0.4'), exp(mpc(0, '0.6'))):
        lzz = log(-zz)/2; tgt = Gfin(mpc(-1), zz)
        print("   Q -> -1, z = %s: member at q = -1: %s;  lim Ghat^(k) - member, k = 1, 2, 3: %s" % (nstr(zz, 4), nstr(tgt, 8), ", ".join(nstr(abs(neville(eps, [s.Ghat(lzz, confs(s.lq)[k]) for s in sides]) - tgt), 2) for k in (1, 2, 3))), flush=True)

# ---------------------------------------------------------------- 6
print("6. the member on circles |q| = e^(-eps): maximum of |G(z; q)| over arg q (grid of 4001 points in [0, pi]) and its place")
def circ(z, e, K=4001):
    best = (0.0, 0.0)
    r = math.exp(-e)
    for k in range(K):
        th = math.pi*k/(K - 1); q = r*cmath.exp(1j*th)
        tot = 0j; po = 1 + 0j; qn = 1 + 0j; en = 1 + 0j; zn = 1 + 0j; n = 0
        while True:
            tot += zn*en*po
            n += 1; qn *= q; en *= qn; po *= (1 - qn); zn *= z
            if abs(en)*2.0**n < 1e-17: break
        if abs(tot) > best[0]: best = (abs(tot), th/(2*math.pi))
    return best
for e in (0.02, 0.01, 0.005):
    b1 = circ(1.0, e); b2 = circ(-1.0, e)
    print("   eps = %-6s z = 1: max %.4g at arg q/2pi = %.4f;   z = -1: max %.4g at arg q/2pi = %.4f" % (e, b1[0], b1[1], b2[0], b2[1]), flush=True)
