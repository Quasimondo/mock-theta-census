"""Addendum v57: the sign twist at the fixed point below the real axis (the pair u, v of v39), with the explicit entries of v55, v56.
   Im tau < 0;  R = e^(-pi i tau),  Rt = e^(pi i/tau);  the continued law  G(tau) = N(tau) + M(tau) G(-1/tau)  of v39.
   eps = (+,+,-,-), eps' = (+,-,-,+) (period 4);  nahm(t, s, k) = sum_m s_m t^(m(m+k)/2)/(t^2;t^2)_m:
     A1 = nahm(eps, 1), A0 = nahm(eps', -1), B1 = nahm(eps', 1), B0 = nahm(eps, -1);   V+ = (A1(R), R A0(R)),  V- = (B1(R), -R B0(R)).
   c(tau) = e^(pi i/4) tau^(-1/2);  rho+ = i c (R/Rt)^(1/6),  rho- = c (R/Rt)^(1/6).
   tails(R, s) = - sum_{n>=0} s_n R^(-n(n+1)/2) sum_{m>n} R^(m^2)/(R^2;R^2)_m;   t = tails(R, eps'),  s0 = tails(R, eps).
   g2(w) = sum_{m odd > 0} m (-2/m) e^(pi i m^2 w/8),   Pi2(tau) = int_0^(i inf) g2(w) (w - tau)^(-1/2) dw,   k2 = e^(-pi i/4)/(2 sqrt 2).
   (p) exact power series to R^120:  A1 = (-R;R^2)_inf sum (-1)^j R^(2j^2+j)/(R^2;R^2)_j,  A0 = -R (-R;R^2)_inf sum (-1)^j R^(2j^2+3j)/(R^2;R^2)_j,  A1 B0 + A0 B1 = 2
   (e) M V+(Rt) = rho+ V+(R),  M V-(Rt) = rho- V-(R);  trace E = 0, det E = -1
   (r) the rigid half:  N + M N' = t(R) V-(R)
   (m) the Mordell integrals mu(1/2), mu(tau/2) of N (Theorem 38) have coefficient vectors along V+
   (f) the free half:  n+ - [s0(R)/2 - rho+ s0(Rt)/2] = (1/2) R^(1/8) (-R;R^2)_inf k2 Pi2(tau),   n+ the V+-component of N
   (s) a solution of the law:  G = (t/2) V- + (1/2)[s0 + R^(1/8) (-R;R^2)_inf Y] V+  with the non-holomorphic  Y = k2 int_(conj tau)^(i inf) g2(w) (w - tau)^(-1/2) dw
   N, M from the formulas of v55, v56 (fast); with the argument "quad" also from the quadratures of v39 at one point.
Usage: python3 w1_twist.py [p e r m f s] [quad]"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("v39", "v55", "v56"): sys.path.insert(0, os.path.join(here, "..", d))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp, lu_solve, quad, conj
mp.dps = 22
from y1_below import BelowY, H, I
import twist
args = sys.argv[1:]; useq = "quad" in args
parts = [a for a in args if a != "quad"] or ["p", "e", "r", "m", "f", "s"]
EPS = (1, 1, -1, -1); EPSP = (1, -1, -1, 1)
c = lambda tau: exp(I*pi/4)/sqrt(tau)
k2 = exp(-I*pi/4)/(2*sqrt(2))

def NM_formula(tau):
    B = BelowY(tau, -tau/2); b = B.b
    nu = I/b*exp(2*pi*I*tau/48)*exp(pi*I/(24*tau)); p = exp(-pi*I/tau); a1 = (1 + tau)/2
    N = matrix([nu*B.Jy_formula(mpf(1)/2), nu*B.Jy_formula(mpf(1)/2 + tau)])
    M = matrix([[nu*B.I_formula(a1 - 1), -p*nu*B.I_formula(a1)], [nu*B.I_formula(a1 + tau - 1), -p*nu*B.I_formula(a1 + tau)]])
    return N, M
def Vp(R): return twist.Vlow(R)
def Vm(R): return matrix([twist.nahm(R, EPSP, 1), -R*twist.nahm(R, EPS, -1)])
def tails(R, sign):
    terms = []; m = 0
    while m < 6 or abs(R)**(m*m - m*(m - 1)//2) > mpf(10)**(-mp.dps - 8):
        terms.append(R**(m*m)/qp(R*R, R*R, m)); m += 1
    return -sum(sign[n % 4]*R**(-(n*(n + 1)//2))*sum(terms[n + 1:]) for n in range(len(terms) - 1))
def chi8(m): return {1: 1, 3: 1, 5: -1, 7: -1}.get(m % 8, 0)
def g2(w):
    if abs(w) < 1: return (-I*w)**mpf("-1.5")*g2(-1/w)             # g2(-1/w) = (-i w)^(3/2) g2(w)
    s = mpc(0)
    for m in range(1, 4000, 2):
        t = exp(pi*I*m*m*w/8)
        if abs(t) < mpf(10)**(-mp.dps - 12): break
        s += m*chi8(m)*t
    return s
def Pi2(tau): return quad(lambda s: g2(I*s)/sqrt(I*s - tau)*I, [0, mpf(1)/20, mpf(1)/4, 1, 4, 20, 80, 300])
def Ynh(tau):
    z0 = conj(tau); return k2*quad(lambda s: g2(z0 + I*s)/sqrt(z0 + I*s - tau)*I, [0, 1, 4, 20, 80, 300])
class Pt:
    def __init__(self, tau, NM=NM_formula):
        self.tau = tau; self.N, self.M = NM(tau); self.Np, self.Mp = NM(-1/tau)
        self.R = exp(-pi*I*tau); self.Rt = exp(pi*I/tau)
        self.six = exp(-pi*I*tau/6)/exp(pi*I/tau/6)                # (R/Rt)^(1/6)
        self.rp = I*c(tau)*self.six; self.rm = c(tau)*self.six
        self.A = matrix([[Vp(self.R)[0], Vm(self.R)[0]], [Vp(self.R)[1], Vm(self.R)[1]]])
    def comp(self, X): return lu_solve(self.A, X)                  # (V+ component, V- component)
mx = lambda v: nstr(max(abs(x) for x in v), 3)

if __name__ == "__main__":
    print(f"{mp.dps} digits")
    if "p" in parts:
        Nn = 120
        def mul(a, b):
            r = [0]*(Nn + 1)
            for i, x in enumerate(a):
                if x:
                    for j, y in enumerate(b[:Nn + 1 - i]): r[i + j] += x*y
            return r
        def inv(a):
            r = [0]*(Nn + 1); r[0] = 1
            for n in range(1, Nn + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1) if a[k])
            return r
        one = [1] + [0]*Nn
        om = lambda j: [1] + [0]*(j - 1) + [-1] + [0]*(Nn - j) if j <= Nn else one[:]
        plus = lambda j: [1] + [0]*(j - 1) + [1] + [0]*(Nn - j) if j <= Nn else one[:]
        def nahm(expo, sign):
            out = [0]*(Nn + 1); den = one[:]; m = 0
            while True:
                e = expo(m)
                if e > Nn and m > 3: break
                if m > 0: den = mul(den, om(2*m))
                if e <= Nn:
                    iv = inv(den)
                    for i in range(Nn + 1 - e): out[e + i] += sign(m)*iv[i]
                m += 1
            return out
        A1 = nahm(lambda m: m*(m + 1)//2, lambda m: EPS[m % 4]); A0 = nahm(lambda m: m*(m - 1)//2, lambda m: EPSP[m % 4])
        B1 = nahm(lambda m: m*(m + 1)//2, lambda m: EPSP[m % 4]); B0 = nahm(lambda m: m*(m - 1)//2, lambda m: EPS[m % 4])
        N1 = nahm(lambda j: 2*j*j + j, lambda j: (-1)**j); N3 = nahm(lambda j: 2*j*j + 3*j, lambda j: (-1)**j)
        P1 = one[:]
        for j in range(1, Nn + 1, 2): P1 = mul(P1, plus(j))
        sh = lambda a: ([0] + a)[:Nn + 1]
        print(f"(p) to R^{Nn}:  A1 = (-R;R^2) N_Q(-R): {A1 == mul(N1, P1)};  A0 = -R (-R;R^2) N_Q(-R^3): {A0 == [-x for x in sh(mul(N3, P1))]};  A1 B0 + A0 B1 = 2: {[x + y for x, y in zip(mul(A1, B0), mul(A0, B1))] == [2] + [0]*Nn}")
    taus = [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]
    pts = None
    def get():
        global pts
        if pts is None:
            pts = [Pt(t) for t in taus]
            if useq: pts.append(Pt(taus[0], twist.NM))
        return pts
    lab = lambda i: "  (N, M by the quadratures of v39)" if i >= len(taus) else ""
    if "e" in parts:
        print("(e) |M V+(Rt) - rho+ V+(R)|, |M V-(Rt) - rho- V-(R)|, |trace E|, |det E + 1|:")
        for i, P in enumerate(get()):
            E = P.M*P.Mp
            print(f"   tau = {nstr(P.tau, 3)}: {mx(P.M*Vp(P.Rt) - P.rp*Vp(P.R))}, {mx(P.M*Vm(P.Rt) - P.rm*Vm(P.R))}, {nstr(abs(E[0, 0] + E[1, 1]), 3)}, {nstr(abs(E[0, 0]*E[1, 1] - E[0, 1]*E[1, 0] + 1), 3)}{lab(i)}")
    if "r" in parts:
        print("(r) the rigid half: N + M N' = x+ V+ + x- V-;  |x+|, x-, |x- - t(R)|:")
        for i, P in enumerate(get()):
            x = P.comp(P.N + P.M*P.Np); t = tails(P.R, EPSP)
            print(f"   tau = {nstr(P.tau, 3)}: {nstr(abs(x[0]), 3)}, {nstr(x[1], 16)}, {nstr(abs(x[1] - t), 3)}{lab(i)}")
    if "m" in parts:
        print("(m) V- components of the coefficient vectors of mu(1/2) and mu(tau/2) in N (relative to the V+ components):")
        for P in get()[:2]:
            tau = P.tau; B = BelowY(tau, -tau/2); R = P.R; a1 = (1 + tau)/2
            v1 = matrix([B.NQ(-R), -R*R*B.NQ(-R**3)])
            v2 = matrix([B.NQ(-R)*B.C(B.rhow, a1), B.Q*B.NQ(-R**3)*B.C(B.rhow, a1 + tau)])
            c1 = P.comp(v1); c2 = P.comp(v2)
            print(f"   tau = {nstr(tau, 3)}: {nstr(abs(c1[1]/c1[0]), 3)}, {nstr(abs(c2[1]/c2[0]), 3)}")
    if "f" in parts:
        print("(f) the free half: n+ - [s0(R)/2 - rho+ s0(Rt)/2] against (1/2) R^(1/8) (-R;R^2)_inf k2 Pi2(tau);  also 2 R^(-1/8) (...) /((-R;R^2)_inf Pi2):")
        for i, P in enumerate(get()):
            npl = P.comp(P.N)[0]; s0 = tails(P.R, EPS); s0t = tails(P.Rt, EPS)
            lhs = npl - (s0/2 - P.rp*s0t/2); pref = exp(-pi*I*P.tau/8)*qp(-P.R, P.R**2)/2; P2 = Pi2(P.tau)
            print(f"   tau = {nstr(P.tau, 3)}: {nstr(lhs, 14)}, difference {nstr(abs(lhs - pref*k2*P2), 3)}, ratio {nstr(lhs/(pref*P2), 16)}{lab(i)}", flush=True)
    if "s" in parts:
        print("(s) the law G = N + M G' for G = (t/2) V- + (1/2)[s0 + R^(1/8) (-R;R^2)_inf Ynh] V+:")
        for P in get()[:2]:
            def G(tau):
                R = exp(-pi*I*tau)
                return tails(R, EPSP)/2*Vm(R) + (tails(R, EPS) + exp(-pi*I*tau/8)*qp(-R, R*R)*Ynh(tau))/2*Vp(R)
            print(f"   tau = {nstr(P.tau, 3)}: |G - N - M G'| = {mx(G(P.tau) - P.N - P.M*G(-1/P.tau))}", flush=True)
