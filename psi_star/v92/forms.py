"""Addendum v92, numerical checks of the proved statements (mpmath, 40 digits).

Sections of the output:
  A  Lemma P68 (the finite identity) in exact rational arithmetic
  B  Theorem 94 (a): C(zeta) from the definitions of v85 against the double sum
  C  Theorem 94 (b), (c): the lattice values of the solution of v85 (the rule), k = -3..4,
     against the double sum with the two step functions; the three-term relation
  D  Theorem 95: the forms of M = (Q)_inf sum_{a,b>=1} Q^{ab}/(Q)_{a+b-1}
  E  Theorem 96: the function F(x), its equation, the entire function F~ and its coefficients
  F  the diagonal D against the product and the boundary series (classical)

Run: python3 forms.py        (about 1 minute)
"""
import sys
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, qp, nsum, inf, sqrt, exp, log, pi, power

mp.dps = 60
NN = 90          # truncation of all series (Gaussian or geometric decay; |Q| <= 0.4)

def P(a, Q, n=None):
    return qp(a, Q, n) if n is not None else qp(a, Q)

def report(name, val, ref):
    d = abs(val - ref)
    print("  %-58s %s" % (name, mp.nstr(d, 3)))
    return d

# ---------------------------------------------------------------- A
print("A  Lemma P68: sum_{m+j<=L} (-1)^j Q^{m(N+1)+j(j+1)/2}/((Q)_m (Q)_j) = (Q)_N for L >= N (exact)")
def fpoch(q, n):
    r = Fr(1)
    for k in range(1, n+1): r *= (1 - q**k)
    return r
ok = True
for q in (Fr(2, 7), Fr(-3, 5)):
    for N in range(0, 6):
        for L in range(N, 2*N+3):
            s = Fr(0)
            for m in range(0, L+1):
                for j in range(0, L-m+1):
                    s += (-1)**j*q**(m*(N+1)+j*(j+1)//2)/(fpoch(q, m)*fpoch(q, j))
            ok &= (s == fpoch(q, N))
print("  all cases N <= 5, N <= L <= 2N+2, two rational Q:", ok)

# ---------------------------------------------------------------- definitions of v85
class Side:
    def __init__(self, Q):
        self.Q = Q
        self.Qinf = P(Q, Q)
        self.r4 = power(Q, mpf(1)/4)          # one fixed branch of Q^{1/4}
        self.poch = [P(Q, Q, n) for n in range(0, 3*NN)]
        # tails t_n = sum_{j>n} (-1)^j Q^{j(j+1)/2}/(Q)_j
        terms = [(-1)**j*Q**(j*(j+1)//2)/self.poch[j] for j in range(0, 3*NN)]
        self.t = [mpf(0)]*(2*NN)            # summed from the far end: no cancellation
        acc = mpf(0)
        for j in range(3*NN - 1, 0, -1):
            acc += terms[j]
            if j - 1 < 2*NN: self.t[j-1] = acc
    def Hi(self, z):      # sum (-z)^m Q^{(m^2+2m)/4}/(Q)_m
        return sum((-z)**m*self.r4**(m*m+2*m)/self.poch[m] for m in range(0, NN))
    def Tt(self, z):      # sum z^n Q^{-n(n+2)/4} t_n
        return sum(z**n*self.r4**(-(n*n+2*n))*self.t[n] for n in range(0, NN))
    def C(self, z):       # 1/2 [Hi(-z)Tt(z) + Hi(z)Tt(-z)]
        return (self.Hi(-z)*self.Tt(z) + self.Hi(z)*self.Tt(-z))/2
    def summand(self, a, b):
        n = a + b - 1
        if n < 0: return mpf(0)
        return self.Q**(a*b)/self.poch[n]
    def C_double(self, z2):   # -(Q)_inf sum_{b>=a>=1} z2^{a-1} Q^{ab}/(Q)_{a+b-1}
        s = mpf(0)
        for a in range(1, NN//2):
            for b in range(a, a + NN):
                s += z2**(a-1)*self.summand(a, b)
        return -self.Qinf*s
    # the rule of v85 on the lattice zeta = +-Q^{k/2}
    def Thr(self, k, sign):
        # Theta_r(sign*Q^{k/2}); Theta_r(1) = -Q^{1/4}/2, Theta_r(-1) = +Q^{1/4}/2
        th = -sign*self.r4/2
        r2 = self.r4**2
        if k >= 0:
            for i in range(1, k+1):      # Theta_r(zeta) = 1 + c(zeta) Theta_r(zeta'), zeta = sign Q^{i/2}
                c = sign*r2**i*self.r4**(-3)
                th = 1 + c*th
        else:
            for i in range(0, k, -1):    # Theta_r(zeta') = (Theta_r(zeta) - 1)/c(zeta), zeta = sign Q^{i/2}
                c = sign*r2**i*self.r4**(-3)
                th = (th - 1)/c
        return th
    def Ghat(self, k):
        z = self.r4**(2*k)               # zeta = Q^{k/2}
        That_p = self.Qinf*self.Thr(k, 1) - self.Tt(z)
        That_m = self.Qinf*self.Thr(k, -1) - self.Tt(-z)
        return (self.Hi(-z)*That_p + self.Hi(z)*That_m)/2
    def Ghat_double(self, k):
        # k >= 0: (Q)_inf/2 sum_{a>=1} Q^{k(a-1)} [sum_{b>=a} + sum_{b>=a+1-2k}] Q^{ab}/(Q)_{a+b-1}
        # k <  0: (Q)_inf [ sum_{a>=1, b>=a} - (1/2) sum_{a in Z, a<=b<=a-2k} ] Q^{k(a-1)+ab}/(Q)_{a+b-1}
        s = mpf(0)
        Q = self.Q
        if k >= 0:
            for a in range(1, NN//2):
                lo2 = a + 1 - 2*k
                for b in range(min(a, lo2), a + NN):
                    w = (1 if b >= a else 0) + (1 if b >= lo2 else 0)
                    if w: s += w*Q**(k*(a-1))*self.summand(a, b)
            return self.Qinf*s/2
        for a in range(1, NN//2):
            for b in range(a, a + NN):
                s += Q**(k*(a-1))*self.summand(a, b)
        for a in range(-NN//2, NN//2):
            for b in range(a, a - 2*k + 1):
                s -= Q**(k*(a-1) + a*b)/self.poch[a+b-1]/2 if a + b - 1 >= 0 else 0
        return self.Qinf*s

points = [mpc("0.21", "0.13"), mpc("-0.3", "0.25"), mpf("0.35")]

print("B  Theorem 94 (a): C(zeta) = -(Q)_inf sum_{b>=a>=1} zeta^{2(a-1)} Q^{ab}/(Q)_{a+b-1}")
for Q in points:
    S = Side(Q)
    for z in (mpf(1), mpc("0.7", "-0.4"), mpf("-1.3"), mpc("0", "2.1")):
        report("Q = %s, zeta = %s" % (mp.nstr(Q, 4), mp.nstr(z, 4)), S.C(z), S.C_double(z*z))

print("C  Theorem 94 (b), (c): lattice values Ghat(-Q^k) of the rule against the double sum")
for Q in points:
    S = Side(Q)
    vals = {}
    for k in range(-3, 5):
        vals[k] = S.Ghat(k)
        report("Q = %s, k = %d" % (mp.nstr(Q, 4), k), vals[k], S.Ghat_double(k))
    for k in range(-1, 5):
        # u_k = 1 - Q^{k-1} u_{k-1} + Q^{k-2} u_{k-2}
        report("   three-term relation at k = %d" % k, vals[k], 1 - Q**(k-1)*vals[k-1] + Q**(k-2)*vals[k-2])
    M = S.Qinf*sum(S.summand(a, b) for a in range(1, NN) for b in range(1, NN))
    report("   Ghat(-1) = M/2", vals[0], M/2)
    D = S.Qinf*sum(Q**(a*a)/S.poch[2*a-1] for a in range(1, 40))
    report("   C(1) = -(M + D)/2", S.C(1), -(M + D)/2)

print("D  Theorem 95: forms of M")
for Q in points:
    S = Side(Q); p = S.poch; Qi = S.Qinf
    M = Qi*sum(S.summand(a, b) for a in range(1, NN) for b in range(1, NN))
    print("  Q = %s, M = %s" % (mp.nstr(Q, 4), mp.nstr(M, 20)))
    # (i) regularisation: sum_n Q^{-n(n+1)} [ (Q)_n - (Q)_inf sum_{N<=n} Q^{(n+1)N}/(Q)_N ]
    d = max(abs(1 - Qi*sum(Q**((n+1)*N)/p[N] for N in range(0, n+1))/p[n]
                    - Qi*sum(Q**((n+1)*N)/p[N] for N in range(n+1, n+1+NN))/p[n]) for n in range(0, 8))
    print("  %-58s %s" % ("(i) the bracket is the tail (n <= 7, relative)", mp.nstr(d, 3)))
    s = sum(Q**(-n*(n+1))*Qi*sum(Q**((n+1)*N)/p[N] for N in range(n+1, n+1+NN)) for n in range(0, 100))
    report("(i) regularised series, brackets as tails (100 terms)", s, M)
    # (ii) Durfee weights: (Q)_inf sum_{m>=1} Q^{m^2}/(Q)_m^2 * Phi_{m-1}
    s = mpf(0); Phi = mpf(0)
    for m in range(1, 130):
        Phi += Q**(-(m-1)*m)*p[m-1]
        s += Q**(m*m)/p[m]**2*Phi
    report("(ii) Durfee mean of the partial sums", Qi*s, M)
    report("     the weights sum to 1", Qi*sum(Q**(m*m)/p[m]**2 for m in range(0, 40)), 1)
    # (iii) sum_j (-1)^j Q^{-j(j+1)/2} D_j/(Q)_j, D_j = sum_{A,B>j} Q^{AB} = sum_{A>j} Q^{A(j+1)}/(1-Q^A)
    s = sum((-1)**j*Q**(-(j*(j+1)//2))/p[j]*sum(Q**(A*(j+1))/(1 - Q**A) for A in range(j+1, j+1+NN)) for j in range(0, 30))
    report("(iii) truncated divisor sums", s, M)
    # (iv) sum_A Q^{A^2} (1+Q^A)/(1-Q^A) H_{A-1}(1/Q)
    s = mpf(0); H = mpf(0)
    for A in range(1, 40):
        H += (-1)**(A-1)*Q**(-((A-1)*A//2))/p[A-1]
        s += Q**(A*A)*(1 + Q**A)/(1 - Q**A)*H
    report("(iv) Lambert form with partial Rogers-Ramanujan sums", s, M)
    D = Qi*sum(Q**(a*a)/p[2*a-1] for a in range(1, 40))
    s1 = mpf(0); s2 = mpf(0); H = mpf(0)
    for A in range(1, 40):
        H += (-1)**(A-1)*Q**(-((A-1)*A//2))/p[A-1]
        s1 += Q**(A*A)*H; s2 += Q**(A*A)*H/(1 - Q**A)
    report("     D = sum Q^{A^2} H_{A-1}", s1, D)
    report("     C(1) = -sum Q^{A^2} H_{A-1}/(1-Q^A)", -s2, S.C(1))
    # (v) (1/(Q)_inf) sum_m Q^{m^2} J_m/(Q)_m, J_m = sum_{k<m} (-1)^k (2k+1) Q^{-k(k+1)/2}
    s = mpf(0); J = mpf(0)
    for m in range(1, 40):
        J += (-1)**(m-1)*(2*m-1)*Q**(-((m-1)*m//2))
        s += Q**(m*m)*J/p[m]
    report("(v) partial sums of Jacobi's series", s/Qi, M)

print("E  Theorem 96: F(x) = sum x^{a-b} Q^{ab} (Q^{a+b})_inf")
for Q in points[:2]:
    S = Side(Q); p = S.poch; Qi = S.Qinf
    def F(x):
        return Qi*sum(x**(a-b)*S.summand(a, b) for a in range(1, 260) for b in range(1, min(260, 300//a + 2)))
    x = mpc("1.3", "0.5") if abs(Q) < 0.3 else mpc("1.4", "0.3")
    assert 1 < abs(x) < 1/abs(Q)
    lhs = F(x*Q)
    rhs = Q*x*x*F(x) + Q*x*Qi*(1/P(1/x, Q) - 1/P(x*Q, Q))
    report("F(xQ) = Q x^2 F(x) + Q x (Q)_inf [1/(1/x)_inf - 1/(xQ)_inf]", lhs, rhs)
    def Ft(x): return P(1/x, Q)*P(x*Q, Q)*F(x)
    def f(k): return (-1)**k*Q**(-(k*(k+1)//2))*Qi*sum(Q**(m*m)/p[m] for m in range(k+1, k+60))
    y = mpc("0.9", "0.6")
    report("F~(y) = sum_k f_k (y^k - y^{-k-1})", Ft(y), sum(f(k)*(y**k - y**(-k-1)) for k in range(0, 40)))
    report("F~(1/y) = -y F~(y)", Ft(1/y), -y*Ft(y))
    report("F(1) = M", F(1), Qi*sum(S.summand(a, b) for a in range(1, NN) for b in range(1, NN)))
    report("M = sum (2k+1) f_k / (Q)_inf^2", F(1), sum((2*k+1)*f(k) for k in range(0, 40))/Qi**2)
    def Ftl(x): return sum(f(k)*(x**k - x**(-k-1)) for k in range(0, 60))
    H = mpf(0); d = mpf(0)
    for i in range(1, 7):
        H += (-1)**(i-1)*Q**(-((i-1)*i//2))/p[i-1]
        d = max(d, abs(Ftl(Q**i) - (-1)**i*Q**(i*(i-1)//2)*Qi**2*H)/abs(Ftl(Q**i)))
    print("  %-58s %s" % ("F~(Q^i) = (-1)^i Q^{i(i-1)/2} (Q)_inf^2 H_{i-1}, i <= 6 (relative)", mp.nstr(d, 3)))
    # coefficients of F: x^{2k}: Q^{-k^2} sum_{i>k} Q^{i^2} (Q^{2i})_inf ; x^{2k+1}: Q^{-k^2-k} sum_{i>k} Q^{i^2+i} (Q^{2i+1})_inf
    def coef(dd):
        return Qi*sum(S.summand(b + dd, b) for b in range(1, 80))
    d = mpf(0)
    for k in range(0, 4):
        d = max(d, abs(coef(2*k) - Q**(-k*k)*Qi*sum(Q**(i*i)/p[2*i-1] for i in range(k+1, 80))))
        d = max(d, abs(coef(2*k+1) - Q**(-k*k-k)*Qi*sum(Q**(i*i+i)/p[2*i] for i in range(k+1, 80))))
    print("  %-58s %s" % ("coefficients of x^d, d <= 7, as tails", mp.nstr(d, 3)))
    th = Qi*sum(Q**(i*i+i)/p[2*i] for i in range(0, 80))
    report("(Q)_inf sum Q^{i^2+i}/(Q)_{2i} = (Q,Q^9,Q^10;Q^10)(Q^8,Q^12;Q^20)", th,
           P(Q, Q**10)*P(Q**9, Q**10)*P(Q**10, Q**10)*P(Q**8, Q**20)*P(Q**12, Q**20))

print("F  the diagonal: (Q)_inf sum Q^{a^2}/(Q)_{2a-1} = Q (Q^2;Q^2)_inf/(Q^8,Q^12;Q^20)_inf = boundary series")
for Q in points:
    S = Side(Q)
    D = S.Qinf*sum(Q**(a*a)/S.poch[2*a-1] for a in range(1, 40))
    prod = Q*P(Q**2, Q**2)/(P(Q**8, Q**20)*P(Q**12, Q**20))
    bnd = Q*sum(Q**(15*m*m+7*m) - Q**(15*m*m+13*m+2) for m in range(-12, 13))
    report("Q = %s: diagonal - product" % mp.nstr(Q, 4), D, prod)
    report("             product - boundary series", prod, bnd)
