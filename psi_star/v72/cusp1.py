"""Addendum v72: the sign twist at the cusp 1; psi_1*, psi_0* on the other side of the real axis.
   Im x < 0,  b = sqrt x,  Q = e^(-2 pi i x),  P = e^(pi i/x)  (|Q|, |P| < 1);  Q^al = e^(-2 pi i x al), P^al = e^(pi i al/x).
   J(a/b), I(a/b): kernel and state integral of the type y = -q, continued below the axis (class Below of psi_star/v55, Theorem 37).
   Pf = 2^(-1/2) b^(-1) Q^(1/6) P^(1/24)   (the prefactor (-q;q)_inf/(b q^(1/8) (p;p^2)_inf) of Theorem Z, continued).
   The pair below the axis (v57-v67): eps = (+,+,-,-), eps' = (+,-,-,+); A1 = nahm(eps, 1), A0 = nahm(eps', -1), B1 = nahm(eps', 1), B0 = nahm(eps, -1),
     nahm(t, s, k) = sum_m s_m t^(m(m+k)/2)/(t^2;t^2)_m;  V+ = (A1, R A0), V- = (B1, -R B0);  tails(R, s) = -sum_n s_n R^(-n(n+1)/2) sum_{m>n} R^(m^2)/(R^2;R^2)_m;
     t = tails(R, eps'), s0 = tails(R, eps), W = s0 + (-R;R^2)_inf m(-R),  G = (t/2) V- + (W/2) V+   (Theorem 50; the solution of Theorem 54).
   For a = 1/2 and a = 1/2 + x (z = -1 and z = -q):
     Psi^(a)(x) = i Pf e^(-pi i a) [ J(a/b) - I((a-1)/b) G_1(-P) + P^(-1) I(a/b) G_2(-P) ]        (strip form of Theorem Z with w(-p) replaced by G(-1/p))
     = N^(a)(x) + (M(x) G(-P))^(a).
   At Q:  tau_n = sum_{m>n} Q^(m(m+1)/2)/(Q;Q)_m;  H_Q(zeta) = sum_m zeta^m Q^(m^2/4)/(Q;Q)_m;  h_e +- i h_o = H_Q(+-i Q^(1/2)),  h'_e +- i h'_o = H_Q(+-i);
     U+ = (h_e, -Q^(3/4) h'_o),  U- = (Q^(1/4) h_o, Q h'_e);
     ss = -sum_k (-1)^k Q^(-k(k+1)) tau_{2k},  kk = sum_k (-1)^k Q^(-(k+1)^2) tau_{2k+1},
     MM = -2 [sum_{n>=0} (-1)^n Q^((n+1)^2)/(1 - Q^(2n+1))]/theta_4(Q),   X = ss + (-Q;Q)_inf MM,   Y = -kk + (1/2) (-Q;Q)_inf.
   (a) Psi(x + 1) = Psi(x)
   (b) the Fourier coefficients of Psi against the exact power series of X U+ + Y U-
   (c) Observation S3:  Psi = X U+ + Y U-;  Observation E:  M V+(-P) = kappa+ U+,  M V-(-P) = kappa- U-,  kappa+ = -(i x)^(-1/2) Q^(5/24) P^(-1/6),  kappa- = i Q^(-1/4) kappa+;
       the scalar laws  X = n+ + (kappa+/2) W(-P),  Y = n- + (kappa-/2) t(-P)
   (d) the law of m at the cusp:  q^(-1/8) m(q) + (-i tau)^(-1/2) X^(-1/4) MM(X) = (1/2) int e^(pi i tau y^2)/cosh(pi y) dy,  q = e^(2 pi i tau), X = e^(-pi i/tau)
   (e) n+ = ss(Q) - (kappa+/2) s0(-P) - (kappa+/4) P^(1/8) (P;P^2)_inf int e^(pi i y^2/(2x))/cosh(pi y) dy
   (f) the freedom:  (kappa+/2) s^h(-P) = sigma^h(Q) := -(1/4) psi(Q) [(-Q^(1/2);Q)^8 + (Q^(1/2);Q)^8]/(-Q;Q)^4,  psi(Q) = sum Q^(n(n+1)/2)
   (g) periodicity and the pair's law:  D = M(x+1) - M(x) M_pair(sigma),  d = N(x+1) - N(x) - M(x) N_pair(sigma),  sigma = -1 - 1/x  (N_pair, M_pair as in psi_star/v57);
       D V+ = 0, D V- != 0 (rank one), and D G + d = 0 at R = -P(x+1)
   (h) on the radius: W(-e^(-eps)) against C e^(pi^2/(20 eps)), C = sqrt2 phi/5^(1/4): log of the quotient divided by eps
Usage: python3 cusp1.py [a b c d e f g h]"""
import sys, os
from fractions import Fraction
here = os.path.dirname(os.path.abspath(__file__))
for d in ("v55", "v38"): sys.path.insert(0, os.path.join(here, "..", d))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp, quad, cosh
from k1_below import Below
mp.dps = 22
parts = sys.argv[1:] or ["a", "b", "c", "d", "e", "f", "g", "h"]
I = mpc(0, 1); H = mpf(1)/2
EPS = (1, 1, -1, -1); EPSP = (1, -1, -1, 1)
tiny = lambda: mpf(10)**(-mp.dps - 8)
def nahm(t, s, k):
    tot = mpc(0); m = 0
    while m < 8 or abs(t)**(m*(m + k)/2) > tiny():
        tot += s[m % 4]*t**(m*(m + k)//2)/qp(t*t, t*t, m); m += 1
    return tot
def Vp(R): return matrix([nahm(R, EPS, 1), R*nahm(R, EPSP, -1)])
def Vm(R): return matrix([nahm(R, EPSP, 1), -R*nahm(R, EPS, -1)])
def tails(R, sign):
    terms = []; m = 0
    while m < 6 or abs(R)**(m*m - m*(m - 1)//2) > tiny():
        terms.append(R**(m*m)/qp(R*R, R*R, m)); m += 1
    return -sum(sign[n % 4]*R**(-(n*(n + 1)//2))*sum(terms[n + 1:]) for n in range(len(terms) - 1))
def frakm(q):
    s = mpc(1); n = 1
    while True:
        t = 4*q**(n*(n + 1)//2)/(1 + q**n); s += t; n += 1
        if abs(t) < tiny(): break
    return s/(4*qp(-q, q)**2*qp(q, q))
def pair(R):
    s0 = tails(R, EPS); W = s0 + qp(-R, R*R)*frakm(-R); t = tails(R, EPSP)
    return t/2*Vm(R) + W/2*Vp(R), W, t, s0
def MM(X): return -2*sum((-1)**n*X**((n + 1)**2)/(1 - X**(2*n + 1)) for n in range(60))/sum((-1)**n*X**(n*n) for n in range(-60, 61))
class Pt:
    def __init__(self, x):
        self.x = x = mpc(x); B = Below(x); self.b = b = B.b; self.P = P = B.P; self.Q = Q = B.Q
        self.Qp = Qp = lambda al: exp(-2*pi*I*x*al); self.Pp = lambda al: exp(pi*I*al/x)
        Pf = Qp(mpf(1)/6)*self.Pp(mpf(1)/24)/(sqrt(2)*b)
        N = []; rows = []
        for a in (H, H + x):
            c = I*Pf*exp(-pi*I*a)
            N.append(c*B.J_formula(a)); rows.append([-c*B.I_formula(a - 1), c*B.I_formula(a)/P])
        self.N = matrix(N); self.M = matrix(rows)
        self.G, self.W, self.t, self.s0 = pair(-P)
        self.Psi = self.N + self.M*self.G
        K = 60; ip = [1/qp(Q, Q, m) for m in range(K)]
        tau = [sum(Q**(m*(m + 1)//2)*ip[m] for m in range(n + 1, K)) for n in range(K - 1)]
        Hq = lambda zeta, e: sum(zeta**m*Qp(mpf(e(m))/4)*ip[m] for m in range(K))
        H1p = Hq(I, lambda m: m*m + 2*m); H1m = Hq(-I, lambda m: m*m + 2*m); H0p = Hq(I, lambda m: m*m); H0m = Hq(-I, lambda m: m*m)
        he = (H1p + H1m)/2; ho = (H1p - H1m)/(2*I); hpe = (H0p + H0m)/2; hpo = (H0p - H0m)/(2*I)
        self.Up = matrix([he, -Qp(mpf(3)/4)*hpo]); self.Um = matrix([Qp(mpf(1)/4)*ho, Q*hpe])
        kmax = 12
        self.ss = -sum((-1)**k*Q**(-k*(k + 1))*tau[2*k] for k in range(kmax))
        self.kk = sum((-1)**k*Q**(-(k + 1)**2)*tau[2*k + 1] for k in range(kmax))
        self.prod = qp(-Q, Q)
        self.X = self.ss + self.prod*MM(Q); self.Y = -self.kk + self.prod/2
        self.kp = -(I*x)**(-H)*Qp(mpf(5)/24)*self.Pp(-mpf(1)/6); self.km = I*Qp(-mpf(1)/4)*self.kp
    def comp(self, v):                                        # components along U+, U- (det [U+, U-] = Q)
        return (v[0]*self.Um[1] - v[1]*self.Um[0])/self.Q, (self.Up[0]*v[1] - self.Up[1]*v[0])/self.Q
mx = lambda v: nstr(max(abs(t) for t in v), 3)
# exact power series in Q (rational coefficients), order ORD
def series(ORD):
    def mul(a, b):
        r = [Fraction(0)]*(ORD + 1)
        for i, u in enumerate(a):
            if u:
                for j in range(ORD + 1 - i):
                    if b[j]: r[i + j] += u*b[j]
        return r
    def inv(a):
        r = [Fraction(0)]*(ORD + 1); r[0] = 1/Fraction(a[0])
        for n in range(1, ORD + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1) if a[k])/a[0]
        return r
    def mono(e, c=1):
        r = [Fraction(0)]*(ORD + 1)
        if 0 <= e <= ORD: r[e] = Fraction(c)
        return r
    add = lambda a, b, s=1: [u + s*v for u, v in zip(a, b)]
    ip = [mono(0)]
    for m in range(1, ORD + 3): ip.append(mul(ip[-1], inv(add(mono(0), mono(m), -1))))
    prod = mono(0)
    for k in range(1, ORD + 1): prod = mul(prod, add(mono(0), mono(k)))
    def tail_shift(n, e):                                     # Q^(-e) tau_n
        r = mono(-1); m = n + 1
        while m*(m + 1)//2 - e <= ORD: r = add(r, mul(mono(m*(m + 1)//2 - e), ip[m])); m += 1
        return r
    ss = mono(-1); kk = mono(-1); k = 0
    while (k + 1)**2 <= ORD: ss = add(ss, tail_shift(2*k, k*(k + 1)), -(-1)**k); k += 1
    k = 0
    while (k + 1)*(k + 2) <= ORD: kk = add(kk, tail_shift(2*k + 1, (k + 1)**2), (-1)**k); k += 1
    lam = mono(-1); n = 0
    while (n + 1)**2 <= ORD:
        j = 0
        while (n + 1)**2 + j*(2*n + 1) <= ORD: lam = add(lam, mono((n + 1)**2 + j*(2*n + 1), (-1)**n)); j += 1
        n += 1
    th4 = mono(0); n = 1
    while n*n <= ORD: th4 = add(th4, mono(n*n, 2*(-1)**n)); n += 1
    Ms = [-2*u for u in mul(lam, inv(th4))]
    X = add(ss, mul(prod, Ms)); Y = add([-u for u in kk], [u/2 for u in prod])
    def hser(e, parity, sgn):                                 # sum over m of the given parity of sgn(m) Q^(e(m))/(Q;Q)_m
        r = mono(-1); m = parity
        while e(m) <= ORD: r = add(r, mul(mono(e(m)), ip[m]), sgn(m)); m += 2
        return r
    he = hser(lambda m: m*(m + 2)//4, 0, lambda m: (-1)**(m//2)); ho3 = hser(lambda m: (m*(m + 2) - 3)//4, 1, lambda m: (-1)**((m - 1)//2))     # h_o = Q^(3/4) ho3
    hpe = hser(lambda m: m*m//4, 0, lambda m: (-1)**(m//2)); hpo1 = hser(lambda m: (m*m - 1)//4, 1, lambda m: (-1)**((m - 1)//2))             # h'_o = Q^(1/4) hpo1
    Psi1 = add(mul(he, X), mul(mul(mono(1), ho3), Y)); Psi0 = add([-u for u in mul(mul(mono(1), hpo1), X)], mul(mul(mono(1), hpe), Y))
    return Psi1, Psi0, X, Y, Ms

if __name__ == "__main__":
    print(f"{mp.dps} digits")
    pts = [mpc("0.3", "-0.6"), mpc("-0.4", "-0.7"), mpc("0.1", "-0.45")]
    if "a" in parts:
        print("(a) Psi(x + 1) - Psi(x), Psi(x + 2) - Psi(x):")
        for x in pts[:2]:
            p0 = Pt(x).Psi
            print(f"   x = {nstr(x, 3)}: Psi = ({nstr(p0[0], 12)}, {nstr(p0[1], 12)});  {mx(Pt(x + 1).Psi - p0)}, {mx(Pt(x + 2).Psi - p0)}", flush=True)
    if "b" in parts:
        ORD = 16; Nn = 36; y = mpf("0.4")
        vals = [Pt(mpc(mpf(k)/Nn, -y)).Psi for k in range(Nn)]
        P1, P0, Xs, Ys, Ms = series(ORD)
        print("(b) exact series:  X =", " ".join(str(c) for c in Xs[:10]), "...;  Y =", " ".join(str(c) for c in Ys[:10]), "...")
        print("    MM =", " ".join(str(c) for c in Ms[:12]), "...")
        for name, i, ex in (("Psi^(1/2)", 0, P1), ("Psi^(1/2+x)", 1, P0)):
            cs = [sum(vals[k][i]*exp(2*pi*I*n*mpf(k)/Nn) for k in range(Nn))/Nn*exp(2*pi*y*n) for n in range(-3, ORD + 1)]
            print(f"    2 {name}, exact series, Q^0 .. Q^{ORD}:", " ".join(str(2*c) for c in ex))
            print(f"       Fourier coefficients of the law minus the exact ones, largest difference: {nstr(max(abs(cs[n + 3] - mpf(ex[n].numerator)/ex[n].denominator) for n in range(ORD + 1)), 3)};  coefficients of Q^-3 .. Q^-1: {mx(cs[:3])}", flush=True)
    if "c" in parts:
        print("(c) Observation S3 and E, the scalar laws:")
        for x in pts:
            p = Pt(x); cl = p.X*p.Up + p.Y*p.Um
            ep = p.M*Vp(-p.P) - p.kp*p.Up; em = p.M*Vm(-p.P) - p.km*p.Um
            np_, nm_ = p.comp(p.N)
            print(f"   x = {nstr(x, 3)}: Psi - (X U+ + Y U-): {mx(p.Psi - cl)};  M V+ - kappa+ U+: {mx(ep)};  M V- - kappa- U-: {mx(em)};  X - n+ - kappa+ W/2: {nstr(abs(p.X - np_ - p.kp*p.W/2), 3)};  Y - n- - kappa- t/2: {nstr(abs(p.Y - nm_ - p.km*p.t/2), 3)}", flush=True)
            print(f"        sizes: |Psi| = {mx(p.Psi)}, |X| = {nstr(abs(p.X), 3)}, |Y| = {nstr(abs(p.Y), 3)}, |W(-P)| = {nstr(abs(p.W), 3)}, |n+| = {nstr(abs(np_), 3)}")
    if "d" in parts:
        print("(d) the law of m at the cusp:")
        for tau in (mpc("0.2", "0.9"), mpc("-0.3", "0.6"), mpc(0, "0.35")):
            q = exp(2*pi*I*tau); Xc = exp(-pi*I/tau)
            lhs = exp(-2*pi*I*tau/8)*frakm(q) + (-I*tau)**(-H)*exp(pi*I/tau/4)*MM(Xc)
            rhs = quad(lambda t: exp(pi*I*tau*t*t)/cosh(pi*t), [-8, -3, -1, 0, 1, 3, 8])/2
            print(f"   tau = {nstr(tau, 3)}: {nstr(abs(lhs - rhs), 3)}", flush=True)
    if "e" in parts:
        print("(e) n+ against ss(Q) - (kappa+/2) s0(-P) - (kappa+/4) P^(1/8) (P;P^2)_inf h:")
        for x in pts:
            p = Pt(x); np_, _ = p.comp(p.N)
            h = quad(lambda t: exp(pi*I*t*t/(2*x))/cosh(pi*t), [-8, -3, -1, 0, 1, 3, 8])
            print(f"   x = {nstr(x, 3)}: {nstr(abs(np_ - (p.ss - p.kp*p.s0/2 - p.kp/4*p.Pp(mpf(1)/8)*qp(p.P, p.P**2)*h)), 3)}", flush=True)
    if "f" in parts:
        print("(f) (kappa+/2) s^h(-P) against sigma^h(Q):")
        for x in pts:
            p = Pt(x); R = -p.P; Q = p.Q; rQ = p.Qp(H)
            sh = sum(R**(n*n) for n in range(-80, 81))*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
            sg = -sum(Q**(n*(n + 1)//2) for n in range(60))*(qp(-rQ, Q)**8 + qp(rQ, Q)**8)/(4*qp(-Q, Q)**4)
            print(f"   x = {nstr(x, 3)}: {nstr(abs(p.kp*sh/2 - sg), 3)}   (sigma^h = {nstr(sg, 8)})", flush=True)
    if "g" in parts:
        sys.path.insert(0, os.path.join(here, "..", "v56"))
        from y1_below import BelowY
        def NM_pair(tau):
            B = BelowY(tau, -tau/2); b = B.b
            nu = I/b*exp(2*pi*I*tau/48)*exp(pi*I/(24*tau)); p = exp(-pi*I/tau); a1 = (1 + tau)/2
            return (matrix([nu*B.Jy_formula(H), nu*B.Jy_formula(H + tau)]),
                    matrix([[nu*B.I_formula(a1 - 1), -p*nu*B.I_formula(a1)], [nu*B.I_formula(a1 + tau - 1), -p*nu*B.I_formula(a1 + tau)]]))
        print("(g) the cocycle on the two directions:")
        for x in pts[:2]:
            p0 = Pt(x); p1 = Pt(x + 1); Np, Mp = NM_pair(-1 - 1/x)
            D = p1.M - p0.M*Mp; d = p1.N - p0.N - p0.M*Np; R1 = -p1.P
            print(f"   x = {nstr(x, 3)}: pair law at sigma: {mx(p0.G - Np - Mp*p1.G)};  |D| = {mx(D)}, det D = {nstr(abs(D[0, 0]*D[1, 1] - D[0, 1]*D[1, 0]), 3)};  D V+: {mx(D*Vp(R1))};  D V-: {mx(D*Vm(R1))};  D G + d: {mx(D*p1.G + d)}", flush=True)
    if "h" in parts:
        mp.dps = 40
        phi = (sqrt(5) - 1)/2; C = sqrt(2)*phi/mpf(5)**(mpf(1)/4)
        print("(h) log[W(-e^(-eps)) e^(-pi^2/(20 eps))/C]/eps:")
        for eps in (mpf(2)/5, mpf(1)/5, mpf(1)/10, mpf(1)/20, mpf(1)/40):
            W = pair(-exp(-eps))[1]
            print(f"   eps = {nstr(eps, 4)}: {nstr(mp.log(W.real/(C*exp(pi**2/(20*eps))))/eps, 12)}", flush=True)
