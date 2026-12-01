"""Addendum v74: the asymptotic series of W at the cusp R = -1, exactly in Q(sqrt 5).
   For eps > 0:  K(eps) = int_R rho_eps(s) ds,  rho_eps(s) = e^(-pi^2 s^2/eps + pi s)/((1 + w)(-e^(-eps) w; e^(-2 eps))_inf),  w = e^(2 pi s).
   With u = 2 pi s:  K = (1/2pi) int exp( f(u)/(2 eps) + sum_{n even >= 2} beta_n eps^(n-1) Li_{2-n}(-e^u) ) g(u) du,
       f(u) = Li_2(-e^u) - u^2/2,   g(u) = e^(u/2)/(1 + e^u),   beta_n = B_n(1/2) 2^(n-1)/n!
   (Euler-Maclaurin for the product: log(y q^(1/2); q)_inf = sum_n B_n(1/2) h^(n-1) Li_{2-n}(y)/n!,  q = e^h,  h = -2 eps,  y = -w).
   Saddle: e^u = phi = (sqrt5 - 1)/2,  f = -pi^2/15,  A = -f'' = 1 + phi^2 = (5 - sqrt5)/2,  sigma = e^u/(1 + e^u) = phi^2.
   Laplace expansion:  K = (eps/pi)^(1/2) 5^(-1/4) phi e^(-pi^2/(30 eps)) (1 + sum_k a_k eps^k),  and
       W(-e^(-eps)) ~ sqrt2 phi 5^(-1/4) e^(pi^2/(20 eps)) (1 + sum_k b_k eps^k),   sum b_k eps^k = e^(-5 eps/24) (1 + sum a_k eps^k).
   Exact arithmetic with pairs of fractions (a + b sqrt5); all derivatives at the saddle are polynomials in sigma.
Usage: python3 laplace.py [K]   (default 12)"""
import sys
from fractions import Fraction as Fr

class F5:                                   # a + b sqrt5
    __slots__ = ("a", "b")
    def __init__(s, a=0, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): o = F5.c(o); return F5(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = F5.c(o); return F5(s.a - o.a, s.b - o.b)
    def __mul__(s, o): o = F5.c(o); return F5(s.a*o.a + 5*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__
    def inv(s): n = s.a*s.a - 5*s.b*s.b; return F5(s.a/n, -s.b/n)
    def __truediv__(s, o): return s*F5.c(o).inv()
    def iszero(s): return s.a == 0 and s.b == 0
    @staticmethod
    def c(o): return o if isinstance(o, F5) else F5(o)
    def __float__(s): return float(s.hi(20))
    def __repr__(s):
        if s.b == 0: return str(s.a)
        return f"{s.a} {'+' if s.b > 0 else '-'} {abs(s.b)}*sqrt5"
    def hi(s, dps=30):                      # numerical value; the two parts cancel to many digits at high order, so work with 400 extra digits
        from mpmath import mp, mpf, sqrt
        with mp.workdps(dps + 400):
            v = mpf(s.a.numerator)/s.a.denominator + mpf(s.b.numerator)/s.b.denominator*sqrt(5)
        with mp.workdps(dps): return +v

def expansion(K):
    sig0 = F5(Fr(3, 2), Fr(-1, 2))          # phi^2
    def D(p):                               # d/du on polynomials in sigma: sigma' = sigma - sigma^2
        r = [Fr(0)]*(len(p) + 1)
        for i in range(1, len(p)):
            r[i] += i*p[i]; r[i + 1] -= i*p[i]
        return r
    def ev(p):
        r = F5(0)
        for c in reversed(p): r = r*sig0 + c
        return r
    MAXD = 2*K
    NDER = 3*MAXD + 6
    fd = {2: [Fr(-1), Fr(-1)]}              # f'' = -1 - sigma
    for k in range(3, NDER): fd[k] = D(fd[k - 1])
    A = F5(0) - ev(fd[2])
    gp = [[Fr(1)]]                          # g^(k)/g = p_k(sigma),  p_{k+1} = (1/2 - sigma) p_k + D(p_k)
    for k in range(1, MAXD + 1):
        p = gp[-1]; r = D(p) + [Fr(0)]
        for i, c in enumerate(p):
            r[i] += c/2; r[i + 1] -= c
        gp.append(r)
    fact = [1]
    for i in range(1, NDER + 2): fact.append(fact[-1]*i)
    B = [Fr(1)]                             # Bernoulli numbers
    for n in range(1, MAXD + 3):
        B.append(-sum(Fr(fact[n + 1], fact[k]*fact[n + 1 - k])*B[k] for k in range(n))/(n + 1))
    # the exponent beyond the Gaussian, as a series in d = sqrt(eps) with coefficients polynomials in tau = (u - u0)/d
    E = [dict() for _ in range(MAXD + 1)]   # E[j]: {power of tau: coefficient}
    def addto(dct, i, c):
        dct[i] = dct.get(i, F5(0)) + c
    for k in range(3, MAXD + 3): addto(E[k - 2], k, ev(fd[k])/(2*fact[k]))
    n = 2
    while 2*(n - 1) <= MAXD:
        beta = (Fr(1, 2**(n - 1)) - 1)*B[n]*2**(n - 1)/fact[n]
        cur = [Fr(0), Fr(-1)] if n == 2 else fd[n]          # Li_0(-e^u) = -sigma;  Li_{2-n}(-e^u) = f^(n)(u) for n >= 3
        for j in range(0, MAXD - 2*(n - 1) + 1):
            addto(E[2*(n - 1) + j], j, beta*ev(cur)/fact[j]); cur = D(cur)
        n += 2
    def pmul(p, q):
        r = {}
        for i, c in p.items():
            for j, e in q.items(): r[i + j] = r.get(i + j, F5(0)) + c*e
        return r
    X = [{0: F5(1)}]                        # exp(E): n X_n = sum_k k E_k X_{n-k}
    for n in range(1, MAXD + 1):
        acc = {}
        for k in range(1, n + 1):
            if E[k]:
                for i, c in pmul(E[k], X[n - k]).items(): acc[i] = acc.get(i, F5(0)) + c*k
        X.append({i: c/n for i, c in acc.items()})
    a = []
    twoA = F5(2)/A
    for k in range(K + 1):                  # coefficient of d^(2k) in exp(E) g(u0 + tau d)/g(u0), integrated against the Gaussian e^(-A tau^2/4)
        tot = F5(0)
        for j in range(0, 2*k + 1):
            gj = ev(gp[j])/fact[j]
            for i, c in X[2*k - j].items():
                m = i + j
                if m % 2 == 0:
                    df = 1
                    for t in range(1, m, 2): df *= t
                    mom = F5(df)
                    for _ in range(m//2): mom = mom*twoA
                    tot = tot + c*gj*mom
        a.append(tot)
    b = []
    for k in range(K + 1): b.append(sum((a[k - i]*Fr((-5)**i, 24**i*fact[i]) for i in range(k + 1)), F5(0)))
    return A, a, b

if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    A, a, b = expansion(K)
    print("A =", A)
    for k in range(K + 1):
        if k <= 6: print(f"a_{k} = {a[k]}")
    for k in range(K + 1):
        print(f"b_{k} = {b[k] if k <= 6 else ''}   = {b[k].hi(25)}" if k <= 6 else f"b_{k} = {b[k].hi(25)}")
    print("quotients b_k/(k b_{k-1}):", ", ".join(f"{float(b[k].hi()/(k*b[k-1].hi())):.5f}" for k in range(2, K + 1)))
