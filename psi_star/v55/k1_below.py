"""Addendum v55: the kernel integral J and the state integral I of the type y = -q below the real axis, for general a (z = e^(2 pi i a)).
   Im x < 0,  b = sqrt x,  Q = e^(-2 pi i x),  P = e^(pi i/x)  (|Q|, |P| < 1),  zt^(-nu/2) := e^(-pi i a nu/x).
   J(u) = int e^(-pi i y^2 + 2 pi u y)/(Phi_b(y) (1 + e^(2 pi y/b))) dy,   I(u) = int e^(-pi i y^2 + 2 pi u y)/Phi_b(y) dy,   u = a/b   (v12, v38).
   Variable s = y/b, w = e^(2 pi s);  sigma = -i/(2x);  L* = sigma R  (on L*, |e^(2 pi x s)| = 1).
   mu(c) = int_R e^(-pi i x s^2 + 2 pi c s)/(1 + e^(2 pi s)) ds   (Mordell integral; = h(1/2 - c; -x)/2 in Zwegers' notation),   gamma(c) = (i x)^(-1/2) e^(-pi i c^2/x).
   (p) Phi_b(y) = (-P e^(2 pi y/b); P^2)_inf / (-Q^(1/2) e^(2 pi b y); Q)_inf  below the axis   (against the continuation by unitarity of v38)
   (f) partial fractions:  1/((1+w)(-Pw;P^2)_inf) = r0/(1+w) + sum_k rho_k/(1 + P^(2k+1) w),   1/(-Pw;P^2)_inf = sum_k rho''_k/(1 + P^(2k+1) w)
   (m) the rules  mu(c) + mu(c+1) = gamma(c),   mu(c+x) = Q^(1/2) e^(-2 pi i c) mu(c) + i Q^(3/8) e^(-pi i c)
   (e) Lemma P9:  J(a/b) = b sum_j c_j K~(a + j x),  c_j = Q^(j^2/2)/(Q;Q)_j,   K~(c) = int_(L*) e^(-pi i x s^2 + 2 pi c s)/((1+w)(-Pw;P^2)_inf) ds
       Lemma P10:  K~(c) = r0 mu(c) + sum_k rho_k P^((k+1/2)^2) e^(-2 pi i c (k+1/2)/x) mu(c - k - 1/2)
   (j) Theorem 37:  J(a/b)/b = N_Q(1/z) [ r0 mu(a) + C[rho] mu(a - 1/2) + E[rho] ] + r0 Q0(a) + C[rho] Q1(a)
       and            I(a/b)/b = N_Q(1/z) [ C[rho''] mu(a - 1/2) + E[rho''] ] + C[rho''] Q1(a),
       N_Q(v) = sum Q^(j^2) v^j/(Q;Q)_j,   C[r] = sum_k (-1)^k r_k P^((k+1/2)^2) zt^(-(k+1/2)),
       E[r] = sum_{k>=1} r_k P^((k+1/2)^2) zt^(-(k+1/2)) sum_{i=1..k} (-1)^(k-i) gamma(a - 1/2 - i),
       Q0 = i Q^(3/8) e^(-pi i a) sum_{j>m>=0} c_j z^(-m) Q^((2jm + j - 1 - m - m^2)/2),
       Q1 = -Q^(3/8) e^(-pi i a) sum_{j>m>=0} (-1)^j c_j (-z)^(-m) Q^((2jm + j - 1 - m - m^2)/2)
   (c) the classical point a = 1:  I(0), I(1/b) below the axis are the pure powers of Proposition M (v24);
       the Mordell integral mu(1/2) cancels in the continued formula of Theorem Z exactly when (exact power series, to q^200)
           sum_k q^(2k^2+2k)/((q^2;q^2)_k (1 - q^(2k+1))) = (1/2) [ H(q^2) A(q) + G(q^2) B(q) ]
       (G, H the Rogers-Ramanujan functions, A, B the false theta functions of v38)
Usage: python3 k1_below.py [p f m e j c]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v38"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, nstr, qp, arg
from other import _phi, _pts, I
mp.dps = 22
parts = sys.argv[1:] or ["p", "f", "m", "e", "j", "c"]
H = mpf(1)/2

class Below:
    def __init__(self, x):
        self.x = x = mpc(x); self.b = sqrt(x); self.Q = exp(-2*pi*I*x); self.P = P = exp(pi*I/x)
        self.Qp = lambda al: exp(-2*pi*I*x*al)                     # Q^al
        self.Pp = lambda al: exp(pi*I*al/x)                        # P^al
        self.Phi = _phi(x)
        sg = -I/(2*x); self.sh = sg/abs(sg)
        self.r0 = 1/qp(P, P**2); self.PP = qp(P**2, P**2)
        self.KMAX = 14; self.JMAX = 12
        self._mu = {}
    def rho(self, k):  P = self.P; return -(-1)**k*P**(k*k + 3*k + 1)/(self.PP*qp(P**2, P**2, k)*(1 - P**(2*k + 1)))
    def rho2(self, k): P = self.P; return (-1)**k*P**(k*k + k)/(self.PP*qp(P**2, P**2, k))
    def cj(self, j):   return self.Qp(mpf(j*j)/2)/qp(self.Q, self.Q, j)
    def NQ(self, v):   return sum(self.Q**(j*j)*v**j/qp(self.Q, self.Q, j) for j in range(40))
    def gam(self, c):  return exp(-pi*I*c*c/self.x)/sqrt(I*self.x)
    def mu(self, c):
        key = (mp.nstr(c.real, 18), mp.nstr(c.imag, 18)) if isinstance(c, mpc) else mp.nstr(c, 18)
        if key not in self._mu:
            x = self.x
            self._mu[key] = quad(lambda s: exp(-pi*I*x*s*s + 2*pi*c*s)/(1 + exp(2*pi*s)), [-14, -7, -3, -1.5, -0.5, 0, 0.5, 1.5, 3, 7, 14])
        return self._mu[key]
    def line(self, f):                                             # int over L*
        return quad(lambda t: f(t*self.sh)*self.sh, [-12, -8, -5, -3, -2, -1, -0.5, 0, 0.5, 1, 2, 3, 5, 8, 12])
    def Rk(self, w):   return 1/((1 + w)*qp(-self.P*w, self.P**2))
    def J_direct(self, a, kernel=True):                            # quadrature on the line of v38 (through 0, direction e^(-i d))
        b = self.b; Phi = self.Phi
        d = min(mpf(2)/5, (pi/2 - abs(arg(b)))/2); e = exp(-I*d); pts = _pts(10 if d >= mpf(2)/5 else 16)
        f = (lambda y: exp(-pi*I*y*y + 2*pi*(a/b)*y)/(Phi(y)*(1 + exp(2*pi*y/b)))) if kernel else (lambda y: exp(-pi*I*y*y + 2*pi*(a/b)*y)/Phi(y))
        return quad(lambda t: f(t*e)*e, pts)
    def Ktil_quad(self, c):
        x = self.x; return self.line(lambda s: exp(-pi*I*x*s*s + 2*pi*c*s)*self.Rk(exp(2*pi*s)))
    def Ktil(self, c):
        return self.r0*self.mu(c) + sum(self.rho(k)*self.Pp((k + H)**2)*exp(-2*pi*I*c*(k + H)/self.x)*self.mu(c - k - H) for k in range(self.KMAX))
    def C(self, r, a):  return sum((-1)**k*r(k)*self.Pp((k + H)**2)*exp(-2*pi*I*a*(k + H)/self.x) for k in range(40))
    def E(self, r, a):
        return sum(r(k)*self.Pp((k + H)**2)*exp(-2*pi*I*a*(k + H)/self.x)*sum((-1)**(k - i)*self.gam(a - H - i) for i in range(1, k + 1)) for k in range(1, 40))
    def Q01(self, a):
        z = exp(2*pi*I*a); q0 = q1 = mpc(0)
        for j in range(1, 30):
            c = self.cj(j)
            for m in range(0, j):
                t = self.Qp(mpf(2*j*m + j - 1 - m - m*m)/2)
                q0 += c*z**(-m)*t; q1 += (-1)**j*c*(-z)**(-m)*t
        pre = self.Qp(mpf(3)/8)*exp(-pi*I*a)
        return I*pre*q0, -pre*q1
    def J_formula(self, a):
        z = exp(2*pi*I*a); q0, q1 = self.Q01(a); C1 = self.C(self.rho, a)
        return self.b*(self.NQ(1/z)*(self.r0*self.mu(a) + C1*self.mu(a - H) + self.E(self.rho, a)) + self.r0*q0 + C1*q1)
    def I_formula(self, a):
        z = exp(2*pi*I*a); q0, q1 = self.Q01(a); C2 = self.C(self.rho2, a)
        return self.b*(self.NQ(1/z)*(C2*self.mu(a - H) + self.E(self.rho2, a)) + C2*q1)

if __name__ == "__main__":
    print(f"{mp.dps} digits")
    cases = [(mpc("0.3", "-0.6"), mpc("0.37", "0")), (mpc("-0.2", "-0.5"), mpc("0.8", "0.15")), (mpc("0.7", "-0.4"), mpc("-0.3", "0.1"))]
    if "p" in parts:
        B = Below(cases[0][0])
        print("(p) product formula below the axis:", ", ".join(nstr(abs(B.Phi(y) - qp(-B.P*exp(2*pi*y/B.b), B.P**2)/qp(-sqrt(B.Q)*exp(2*pi*B.b*y), B.Q)), 3) for y in (mpc("0.3", "0.2"), mpc("-0.7", "0.1"), mpc("1.1", "-0.2"))))
    if "f" in parts:
        B = Below(cases[0][0]); w = mpc("0.7", "-1.3")
        print("(f) partial fractions:", nstr(abs(B.Rk(w) - B.r0/(1 + w) - sum(B.rho(k)/(1 + B.P**(2*k + 1)*w) for k in range(40))), 3), ",",
              nstr(abs(1/qp(-B.P*w, B.P**2) - sum(B.rho2(k)/(1 + B.P**(2*k + 1)*w) for k in range(40))), 3))
    if "m" in parts:
        B = Below(cases[0][0]); c = mpc("0.37", "0.2")
        print("(m) rules for mu:", nstr(abs(B.mu(c) + B.mu(c + 1) - B.gam(c)), 3), ",", nstr(abs(B.mu(c + B.x) - (sqrt(B.Q)*exp(-2*pi*I*c)*B.mu(c) + I*B.Qp(mpf(3)/8)*exp(-pi*I*c))), 3))
    if "e" in parts:
        print("(e) Lemma P10 (K~ by quadrature on L* against the Mordell form) and Lemma P9 (J against b sum_j c_j K~(a + j x)):")
        for x, a in cases[:2]:
            B = Below(x); Jd = B.J_direct(a)
            k2 = abs(B.Ktil_quad(a) - B.Ktil(a))
            ser = B.b*sum(B.cj(j)*B.Ktil(a + j*x) for j in range(9))
            print(f"   x = {nstr(x, 3)}, a = {nstr(a, 3)}: P10 {nstr(k2, 3)};  J = {nstr(Jd, 15)}, P9 {nstr(abs(ser - Jd), 3)}", flush=True)
    if "j" in parts:
        print("(j) Theorem 37: J and I by quadrature against the formulas:")
        for x, a in cases + [(mpc("0.3", "-0.6"), mpf(1)), (mpc("0.3", "-0.6"), mpf(1)/2), (mpc("-0.2", "-0.5"), mpc(1) + mpc("-0.2", "-0.5"))]:
            B = Below(x); Jd = B.J_direct(a); Id = B.J_direct(a, kernel=False)
            print(f"   x = {nstr(x, 3)}, a = {nstr(a, 4)}: J = {nstr(Jd, 12)}, difference {nstr(abs(Jd - B.J_formula(a)), 3)};  I = {nstr(Id, 12)}, difference {nstr(abs(Id - B.I_formula(a)), 3)}", flush=True)
    if "c" in parts:
        from mpmath import sin
        x = cases[0][0]; B = Below(x); b = B.b
        pw = lambda e1, e2: exp(-I*pi/4)*2/sqrt(5)*exp(-pi*I*(e1*x + e2/x)/30)
        print("(c) I(0), I(1/b) against the pure powers of Proposition M:", nstr(abs(B.J_direct(mpf(0), kernel=False) - sin(2*pi/5)*pw(1, 1)), 3), ",", nstr(abs(B.J_direct(mpf(1), kernel=False) - sin(pi/5)*pw(1, 19)), 3))
        # the coefficient of mu(1/2) in the continued formula of Theorem Z at a = 1, numerically
        A_ = sum((1 if (m % 60) < 30 else -1)*B.P**((m*m - 1)//120) for m in range(1, 300) if m % 60 in (1, 11, 19, 29, 31, 41, 49, 59))
        B_ = sum((1 if (m % 60) < 30 else -1)*B.P**((m*m - 49)//120) for m in range(1, 300) if m % 60 in (7, 13, 17, 23, 37, 43, 47, 53))
        coef = B.C(B.rho, mpf(1)) + B.C(B.rho2, mpf(0))*A_/2 + B.P*B.C(B.rho2, mpf(1))*B_/2
        print("    coefficient of mu(1/2) at a = 1 with the other sides A(P)/2, -B(P)/2 of phi_0(-p), phi_1(-p):", nstr(abs(coef), 3))
        N = 200
        def mul(u, v):
            r = [0]*(N + 1)
            for i, p in enumerate(u):
                if p:
                    for j, q in enumerate(v[:N + 1 - i]): r[i + j] += p*q
            return r
        def inv(u):
            r = [0]*(N + 1); r[0] = 1
            for n in range(1, N + 1): r[n] = -sum(u[k]*r[n - k] for k in range(1, n + 1) if u[k])
            return r
        one = [1] + [0]*N
        om = lambda j: [1] + [0]*(j - 1) + [-1] + [0]*(N - j) if j <= N else one[:]
        Ls = [0]*(N + 1); G = [0]*(N + 1); Hh = [0]*(N + 1); den = one[:]; k = 0
        while 2*k*k <= N:
            if k > 0: den = mul(den, om(2*k))
            iv = inv(den)
            for i in range(N + 1 - 2*k*k): G[2*k*k + i] += iv[i]
            e = 2*k*k + 2*k
            if e <= N:
                for i in range(N + 1 - e): Hh[e + i] += iv[i]
                iv2 = inv(mul(den, om(2*k + 1)))
                for i in range(N + 1 - e): Ls[e + i] += iv2[i]
            k += 1
        As = [0]*(N + 1); Bs = [0]*(N + 1)
        for m in range(1, 400):
            r = m % 60
            if r in (1, 11, 19, 29, 31, 41, 49, 59) and (m*m - 1)//120 <= N: As[(m*m - 1)//120] += 1 if r < 30 else -1
            if r in (7, 13, 17, 23, 37, 43, 47, 53) and (m*m - 49)//120 <= N: Bs[(m*m - 49)//120] += 1 if r < 30 else -1
        print(f"    the identity as power series to q^{N}:", [2*t for t in Ls] == [u + v for u, v in zip(mul(Hh, As), mul(G, Bs))], "  left side =", Ls[:12], "...")
