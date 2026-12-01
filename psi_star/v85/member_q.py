#!/usr/bin/env python3
"""Addendum v85: the member y = q of the family, G(z; q) = sum z^n q^(n(n+1)/2) (q;q)_n.

  python3 member_q.py          (mpmath; parts 1-5, about 6 minutes)
  python3 member_q.py long     (also the lattice test at the roots of order 3 and 4; 1000 and more digits, about 40 minutes)

 1  the equation G(z) = 1 + zq G(zq) - zq^2 G(zq^2); the shift y -> yq of the family; Theorem 32 at y = q
 2  z = -1: G(-1; q) = F_1(1,1;q) of Bringmann-Lovejoy-Rolen (their Proposition 3.2 at k = l = 1), exact to q^3000;
    sizes of the coefficients at z = -1 and z = 1
 3  the partner P(Q): the negative cone of the same indefinite form, weight 1/2 on the boundary;
    radial limits: P(zeta) = -G(-1; 1/zeta) at roots of unity
 4  P = P_int + (1/2) Q theta: P_int as a bilinear form in Nahm sums and sums of tails (exact to Q^40 and at complex Q);
    the boundary series as a product
 5  the rule on the lattice z = -Q^k: the termwise image at 1/q with the bilateral theta series sent to 0;
    the image equation; the values at roots of unity
"""
import sys, math
from mpmath import mp, mpf, mpc, exp, pi, nstr, qp, log, sqrt
I = mpc(0, 1)
LONG = len(sys.argv) > 1 and sys.argv[1] == "long"

def neville(xs, ys):
    T = ys[:]; n = len(xs)
    for m in range(1, n):
        for i in range(n - m):
            T[i] = (xs[i+m]*T[i] - xs[i]*T[i+1])/(xs[i+m] - xs[i])
    return T[0]
def Gfin(zq, z):                 # the member at a root of unity zq (a finite sum)
    tot = mpc(0); po = mpc(1); n = 0
    while abs(po) > mpf(10)**(-20) and n < 600:
        tot += z**n*zq**(n*(n+1)//2)*po; n += 1; po *= (1 - zq**n)
    return tot

# ---------------------------------------------------------------- 1
mp.dps = 30
q = mpc('0.21', '0.13')
def Fam(z, y, q): return sum(z**n*q**(n*(n+1)//2)*qp(y, q, n) for n in range(60))
def G(z, q): return Fam(z, q, q)
print("1. q = %s" % nstr(q, 3))
z = mpc('0.7', '-0.4'); y = mpc('0.3', '0.5')
print("   G(z) - 1 - zq G(zq) + zq^2 G(zq^2): %s" % nstr(abs(G(z, q) - 1 - z*q*G(z*q, q) + z*q*q*G(z*q*q, q)), 3))
print("   F(z, yq) - [F(z/q, y) - 1]/(z(1 - y)) at general y: %s;  F(z, 1) - 1: %s" % (nstr(abs(Fam(z, y*q, q) - (Fam(z/q, y, q) - 1)/(z*(1 - y))), 3), nstr(abs(Fam(z, mpf(1), q) - 1), 3)))
ipo = [1/qp(q, q, n) for n in range(80)]
T = [sum(ipo[:n+1]) for n in range(80)]
q4 = q**(mpf(1)/4)
H = lambda ze: sum(ze**n*q4**(n*n)*ipo[n] for n in range(70))
Ty = lambda ze: sum(ze**n*q4**(n*n + 2*n)*T[n] for n in range(70))
ze = mpc('0.6', '0.35')
print("   Theorem 32 (a) at y = q, z = -zeta^2, with T_n = sum_{j<=n} 1/(q;q)_j: %s" % nstr(abs(G(-ze*ze, q) - (H(-ze)*Ty(ze) + H(ze)*Ty(-ze))/2), 3))

# ---------------------------------------------------------------- 2
N = 3000
def coeffs(sign, N):
    out = [0]*(N+1); poch = [1] + [0]*N; n = 0
    while n*(n+1)//2 <= N:
        e = n*(n+1)//2; sg = sign**n
        for k in range(N+1-e):
            if poch[k]: out[e+k] += sg*poch[k]
        n += 1
        new = poch[:]
        for k in range(N+1-n):
            if poch[k]: new[k+n] -= poch[k]
        poch = new
    return out
gm = coeffs(-1, N); gp = coeffs(1, N)
h = [0]*(N+1); n = 0
while n*n + n <= N:
    for nu in range(-n, n+1):
        e = (5*n*n + 3*n)//2 - (3*nu*nu + nu)//2; s = (-1)**(n+nu)
        if e <= N: h[e] += s
        if e + 2*n + 1 <= N: h[e+2*n+1] -= s
    n += 1
print("2. G(-1; q) = sum_{n>=0, |nu|<=n} (-1)^(n+nu) q^((5n^2+3n)/2 - (3nu^2+nu)/2) (1 - q^(2n+1)) to q^%d: %s" % (N, h == gm))
print("   G(-1; q) = " + " ".join("%+d" % c for c in gm[:24]) + " ...")
print("   z = -1: max |coeff| = %d, share of zeros = %.3f, mean square = %.3f;   z = 1: max |coeff| up to q^100, q^1000, q^3000: %d, %d, %d"
      % (max(abs(c) for c in gm), sum(1 for c in gm if c == 0)/len(gm), sum(c*c for c in gm)/len(gm), max(abs(c) for c in gp[:101]), max(abs(c) for c in gp[:1001]), max(abs(c) for c in gp)))

# ---------------------------------------------------------------- 3
def cone(M):                     # 2 P_int and the boundary series, exact coefficients to Q^M
    a2 = [0]*(M+1); bd = [0]*(M+1)
    NU = int(math.sqrt(M)) + 12
    for nu in range(-NU, NU):
        b = abs(6*nu+1)
        for n in range(-(b+3)//10 - 2, (b+3)//10 + 2):
            a = abs(10*n+3); e = (3*nu*nu + nu - 5*n*n - 3*n)//2
            if 0 <= e <= M:
                if a < b: a2[e] += 2*(-1)**(n+nu)
                elif a == b: bd[e] += (-1)**(n+nu)
    return a2, bd
a2, bd = cone(60)
print("3. 2P(Q) = " + " ".join("%+d" % (x + y) for x, y in zip(a2[:20], bd[:20])) + " ...")
print("   boundary series = " + " ".join("%+dQ^%d" % (c, e) for e, c in enumerate(bd) if c) + " ...")
def P2(Q, NU):
    tot = mpc(0)
    for nu in range(-NU, NU):
        b = abs(6*nu+1)
        for n in range(-(b+3)//10 - 2, (b+3)//10 + 2):
            a = abs(10*n+3)
            if a <= b: tot += (2 if a < b else 1)*(-1)**(n+nu)*Q**((3*nu*nu + nu - 5*n*n - 3*n)//2)
    return tot
mp.dps = 25
print("   radial limits (extrapolated from eps = 1/(k^2 m), m = 20 ... 80):")
for hh, kk in ((0, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (1, 6)):
    z0 = exp(2*pi*I*mpf(hh)/kk)
    eps = [mpf(1)/(kk*kk*m) for m in (20, 28, 40, 56, 80)]
    L = neville(eps, [P2(z0*exp(-e), int((2*50/e)**0.5) + 6) for e in eps]); target = -2*Gfin(1/z0, mpf(-1))
    print("   h/k = %d/%d: lim 2P = %-30s -2 G(-1; 1/zeta) = %-30s diff %s" % (hh, kk, nstr(L, 9), nstr(target, 9), nstr(abs(L - target), 2)), flush=True)

# ---------------------------------------------------------------- 4
ORD = 40; INT = 4*(ORD + 80)      # series in t = Q^(1/4); internal order for the negative shifts
def trunc_mul(a, b, o):
    c = [0]*(o+1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), o + 1 - i)):
                if b[j]: c[i+j] += x*b[j]
    return c
NM = 30
ipser = []; s = [0]*(INT+1); s[0] = 1; ipser.append(s[:])
for k in range(1, NM+2):
    for i in range(4*k, INT+1): s[i] += s[i-4*k]
    ipser.append(s[:])
def Hinv(sgn, o):                 # Hi(sgn) = sum (-sgn)^n Q^((n^2+2n)/4)/(Q;Q)_n
    out = [0]*(o+1)
    for n in range(NM+1):
        e = n*n + 2*n
        if e > o: break
        for i in range(o + 1 - e):
            if ipser[n][i]: out[i+e] += (-sgn)**n*ipser[n][i]
    return out
tails = []
for n in range(NM+1):
    t = [0]*(INT+1)
    for j in range(n+1, NM+1):
        e = 2*j*(j+1)
        if e > INT: break
        for i in range(INT + 1 - e):
            if ipser[j][i]: t[i+e] += (-1)**j*ipser[j][i]
    tails.append(t)
def Ttail(sgn, o):                # sum sgn^n Q^(-n(n+2)/4) tail_n
    out = [0]*(o+1)
    for n in range(NM+1):
        e = n*n + 2*n
        if (n + 2)**2 > o: break
        for i, x in enumerate(tails[n]):
            if x and 0 <= i - e <= o: out[i-e] += sgn**n*x
    return out
o = 4*ORD
cand2 = [x + y for x, y in zip(trunc_mul(Hinv(-1, o), Ttail(1, o), o), trunc_mul(Hinv(1, o), Ttail(-1, o), o))]
a2, bd = cone(ORD)
ok = all(cand2[4*e] == a2[e] for e in range(ORD+1)) and all(cand2[i] == 0 for i in range(o+1) if i % 4)
print("4. Hi(-1) Tt(1) + Hi(1) Tt(-1) = 2 P_int as series, to Q^%d: %s" % (ORD, ok))
mp.dps = 30
class Side:
    """the termwise image at 1/q of Theorem 32 for y = q, in the variable Q = e^lq (|Q| < 1)"""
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
    def Qp(self, a): return exp(self.lq*a)
    def Hi(self, sg, k, shift=0):  # Hi(sg Q^(k/2) Q^(shift/2)) = sum (-sg)^n Q^((n^2 + 2n + 2(k+shift)n)/4)/(Q;Q)_n
        return sum((-sg)**n*self.Qp(mpf(2*n + 2*(k+shift)*n + n*n)/4)*self.ipo[n] for n in range(self.NN))
    def Tt(self, sg, k): return sum(sg**n*self.Qp(mpf(2*k*n - n*n - 2*n)/4)*self.tail[n] for n in range(self.NN))
    def Thr(self, sg, k):          # regularised partial theta at zeta = sg Q^(k/2): bilateral series = 0 at zeta = +-1
        v = -sg*self.Qp(mpf(1)/4)/2
        for j in range(1, k+1): v = 1 + sg*self.Qp(mpf(j-1)/2 - mpf(1)/4)*v
        for j in range(0, -k): v = (v - 1)*self.Qp(mpf(3)/4)/(sg*self.Qp(-mpf(j)/2))
        return v
    def Gt(self, k): return -(self.Hi(-1, k)*self.Tt(1, k) + self.Hi(1, k)*self.Tt(-1, k))/2
    def Ghat(self, k): return self.Gt(k) + self.poch*(self.Hi(-1, k)*self.Thr(1, k) + self.Hi(1, k)*self.Thr(-1, k))/2
for Q in (mpc('0.21', '0.13'), mpc('-0.3', '0.25')):
    S = Side(log(Q), 90)
    pint = P2(Q, 60)/2 - sum(c*Q**e for e, c in enumerate(cone(200)[1]))/2
    bser = sum(c*Q**e for e, c in enumerate(cone(200)[1]))
    prod = Q*qp(Q*Q, Q*Q)/(qp(Q**8, Q**20)*qp(Q**12, Q**20))
    rog = S.poch*sum(Q**(k*k)*S.ipo[2*k-1] for k in range(1, 30))
    print("   Q = %s: |P_int + Gt(1)| = %s;  |boundary - Q (Q^2;Q^2)/(Q^8,Q^12;Q^20)| = %s;  |(Q)_inf sum Q^(k^2)/(Q)_(2k-1) - the same| = %s"
          % (nstr(Q, 3), nstr(abs(pint + S.Gt(0)), 3), nstr(abs(bser - prod), 3), nstr(abs(rog - prod), 3)))
    print("   |P + Ghat(-1)| = %s" % nstr(abs(P2(Q, 60)/2 + S.Ghat(0)), 3))

# ---------------------------------------------------------------- 5
print("5. the rule on the lattice")
S = Side(log(mpc('0.21', '0.13')), 90); Q = S.Q
out = []
for k in (-2, -1, 0, 1, 2, 3):
    zz = -Q**k
    out.append(nstr(abs(S.Ghat(k) - 1 - (zz/Q)*S.Ghat(k-1) + (zz/Q**2)*S.Ghat(k-2)), 2))
print("   defect of Ghat(z) = 1 + (z/Q) Ghat(z/Q) - (z/Q^2) Ghat(z/Q^2) at z = -Q^k, k = -2 ... 3: " + ", ".join(out))
out = []; out2 = []
for sg in (1, -1):
    for k in (0, 1):
        c = sg*S.Qp(mpf(k)/2 - mpf(3)/4)
        out.append(nstr(abs(S.Tt(sg, k) - c*S.Tt(sg, k-1) - S.poch + S.Hi(sg, k-1)), 2))
        out2.append(nstr(abs(S.Hi(sg, k)*S.Hi(-sg, k-1) + S.Hi(sg, k-1)*S.Hi(-sg, k) - 2), 2))
print("   (d'): Tt(zeta) - c Tt(zeta') - (Q)_inf + Hi(zeta'): %s;   (c): Hi(zeta) Hi(-zeta') + Hi(zeta') Hi(-zeta) - 2: %s" % (", ".join(out), ", ".join(out2)))
runs = [(0, 1, (40, 56, 80, 112, 160, 224)), (1, 2, (20, 28, 40, 56, 80))]
if LONG: runs += [(1, 2, (40, 56, 80, 112, 160)), (1, 3, (20, 28, 40, 56, 80)), (1, 4, (14, 20, 28, 40, 56))]
for hh, kk, ms in runs:
    emin = 1.0/(kk*kk*ms[-1])
    mp.dps = int(40 + 2*math.pi**2/(6*emin)/2.302)
    z0 = exp(2*pi*I*mpf(hh)/kk)
    eps = [mpf(1)/(kk*kk*m) for m in ms]
    sides = [Side(2*pi*I*mpf(hh)/kk - e, int(math.sqrt(4*(mp.dps*2.4)/float(e))) + 20) for e in eps]
    out = []
    for k in (-1, 0, 1, 2):
        L = neville(eps, [s.Ghat(k) for s in sides]); target = Gfin(1/z0, -z0**k)
        out.append("%s (%s)" % (nstr(abs(L - target), 2), nstr(target, 5)))
    print("   h/k = %d/%d, eps down to 1/%d, %d digits: |lim Ghat(-Q^k) - member at q = 1/zeta, z = -q^(-k)| (the value), k = -1, 0, 1, 2: %s" % (hh, kk, kk*kk*ms[-1], mp.dps, "; ".join(out)), flush=True)
