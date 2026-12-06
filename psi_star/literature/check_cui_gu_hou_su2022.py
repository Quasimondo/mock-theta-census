"""Numerical check of Cui-Gu-Hou-Su, Three-parameter mock theta functions,
J. Math. Anal. Appl. 515 (2022) 126459: Theorems 1.3, 1.5, 1.6, 1.7 as stated,
Theorem 1.4 in the forms of its proof ((3.4) and the even/odd final lines),
and Lemma 2.2 / (1.11).  Opus, 6 Dec 2026."""
from mpmath import mp, mpf, mpc, nsum, inf
from math import ceil
mp.dps = 30
from functools import lru_cache
def qp(a, q, n):
    # (a;q)_n, with (a;q)_{-n} = 1/(aq^{-n};q)_n (Cui-Gu-Hou-Su (2.2))
    if n < 0: return 1/qp(a*q**n, q, -n)
    p = mpf(1)
    for i in range(n): p *= 1 - a*q**i
    return p
def qinf(a, q, N=120): return qp(a, q, N)
@lru_cache(None)
def j(x, q): return qinf(x, q)*qinf(q/x, q)*qinf(q, q)
def mHM(x, q, z, R=30):
    s = sum((-1)**r*q**(r*(r-1)//2)*z**r/(1 - q**(r-1)*x*z) for r in range(-R, R+1))
    return s/j(z, q)
def series(num, m, x, q, N=80):
    return sum(num(n)/(qp(x*q**m, q**2, n+1)*qp(q**m/x, q**2, n+1)) for n in range(N))
q = mpf('0.31'); x = mpc('0.43', '0.27')
out = []
def rep(name, a, b): out.append(f"{name}: lhs={mp.nstr(a,15)}  rel.err={mp.nstr(abs(a-b)/abs(a),3)}")
for m in range(0, 5):  # Theorem 1.3
    lhs = series(lambda n: qp(-q, q**2, n)*q**(n*n+2*m*n), m, x, q)
    s = (-1)**ceil(m/2)*q**(-((m*m+m)//2))   # the sign (-1)^{ceil(m/2)}; the PDF text layer loses the brackets
    B = (-1)**(m+1)*x*qp(x*q**(2-m), q**2, m-1)/qp(-x*q**(1-m), q**2, m)
    if True:
        rhs = s*B*(mHM(x*x*q, q**4, q**(2*m+3)) + (-1)**(m+1)*x/q*mHM(x*x/q, q**4, q**(2*m+1)))
        for k in range(1, m+1):
            Bk = (-q)**(k-1)*qp(-q, q**2, k-1)*qp(-q, q**2, m-k)/((1+x*q**(m-2*k+1))*qp(q**2, q**2, k-1)*qp(q**2, q**2, m-k))
            rhs += s*Bk*(mHM(q**(4*k-2*m-1), q**4, q**(2*m+3)) + (-1)**m*q**(-m+2*k-2)*mHM(q**(4*k-2*m-3), q**4, q**(2*m+1)))
    rep(f"Thm 1.3 m={m}", lhs, rhs)
for m in range(1, 6):  # Theorem 1.4 via (3.4)
    lhs = series(lambda n: qp(-q**2, q**2, n)*q**(n*n+(2*m-1)*n), m, x, q)
    J24 = j(q**2, q**4)
    B = (-1)**(m+1)*qp(x*q**(2-m), q**2, m-1)/qp(-x*q**(2-m), q**2, m-1)
    def Bk(k): return (-1)**(k-1)*qp(-q**2, q**2, k-1)*qp(-1, q**2, m-k)/(qp(q**2, q**2, k-1)*qp(q**2, q**2, m-k-1)*(1+x*q**(m-2*k)))
    rhs = nsum(lambda n: (-1)**int(n)*q**(2*n*n+2*m*n)*(B/(1-x*q**(2*n+m)) + sum(Bk(k)/(1+q**(2*n+2*k)) for k in range(1, m))), [-inf, inf])/J24
    rep(f"Thm 1.4 (3.4) m={m}", lhs, rhs)
    if m % 2 == 0:
        M = m//2
        rhs2 = (-1)**M*q**(-2*M*M)*(B*mHM(x*x*q**2, q**4, 1/x) + sum(Bk(k)*mHM(q**(-4*M+4*k+2), q**4, -q**(2*M-2*k)) for k in range(1, m)))
    else:
        M = (m+1)//2
        rhs2 = (-1)**M*x*q**(-2*M*M+2*M-1)*B*mHM(x*x, q**4, 1/(x*q)) + sum((-1)**(M+1)*q**(-2*M*M+2*k)*Bk(k)*mHM(q**(-4*M+4*k+2), q**4, -q**(2*M-2*k-2)) for k in range(1, m))
    rep(f"Thm 1.4 final m={m}", lhs, rhs2)
for m in range(1, 5):  # Theorem 1.5
    lhs = series(lambda n: qp(q**2, q**4, n)*(-1)**n*q**(2*m*n), m, x, q)
    c = 2*q**(-m*m-m)*qp(-q**2, q**2, m-1)
    B = -x**(m+1)*qp(x*q**(2-m), q**2, m-1)/qp(x*x*q**(2-2*m), q**4, m)
    def Bk(k): return (-1)**(k-1)*q**(k*k-1)*qp(-q, q**2, k-1)*qp(-q, q**2, m-k)/(2*(1+x*q**(m+1-2*k))*qp(q**4, q**4, k-1)*qp(q**4, q**4, m-k))
    def Bb(k): return q**(k*k-1)*qp(q, q**2, k-1)*qp(q, q**2, m-k)/(2*(1-x*q**(m+1-2*k))*qp(q**4, q**4, k-1)*qp(q**4, q**4, m-k))
    rhs = c*B*mHM(-x*q**(-m), q**2, -1) + c*sum(Bk(m-k)*mHM(q**(-2*k-1), q**2, -1) + Bb(m-k)*mHM(-q**(-2*k-1), q**2, -1) for k in range(0, m))
    rep(f"Thm 1.5 m={m}", lhs, rhs)
for m in range(1, 5):  # Theorem 1.6
    lhs = series(lambda n: qp(-q, q, 2*n)*q**((2*m-1)*n), m, x, q)
    c = (-1)**m*q**(-m*m)*qp(q, q**2, m-1)
    B = (-1)**(m-1)*x**m*qp(x*q**(2-m), q**2, m-1)/qp(-x*q**(1-m), q, 2*m-1)
    def Bk(k): return -q**(k*k)*qp(-q**2, q**2, k-1)*qp(-1, q**2, m-k)/(qp(q, q, 2*k-1)*qp(q, q, 2*m-2*k-1)*(1+x*q**(m-2*k)))
    def Bb(k): return q**(k*k-k)*qp(-q, q**2, k-1)*qp(-q, q**2, m-k)/(qp(q, q, 2*k-2)*qp(q, q, 2*m-2*k)*(1+x*q**(m-2*k+1)))
    rhs = c*B*mHM(x*q**(1-m), q**2, q) + c*sum(Bk(m-k)*mHM(-q**(1-2*k), q**2, q) for k in range(1, m)) + c*sum(Bb(m-k)*mHM(-q**(-2*k), q**2, q) for k in range(0, m))
    rep(f"Thm 1.6 m={m}", lhs, rhs)
for m in range(1, 5):  # Theorem 1.7
    lhs = series(lambda n: qp(-1, q, 2*n)*q**((2*m+1)*n), m, x, q)
    c = 2*(-1)**(m+1)*q**(-(m+1)**2)*qp(q, q**2, m)
    B = (-1)**(m+1)*x**(m+2)*qp(x*q**(2-m), q**2, m-1)/qp(-x*q**(-m), q, 2*m+1)
    def Bk(k): return q**(k*k+2*k)*qp(-q**2, q**2, k-1)*qp(-1, q**2, m-k)/(qp(q, q, 2*k)*qp(q, q, 2*m-2*k)*(1+x*q**(m-2*k)))
    def Bb(k): return -q**(k*k+k-1)*qp(-q, q**2, k-1)*qp(-q, q**2, m-k)/(qp(q, q, 2*k-1)*qp(q, q, 2*m-2*k+1)*(1+x*q**(m+1-2*k)))
    rhs = c*B*mHM(x*q**(-1-m), q**2, q) + c*sum(Bk(m-k)*mHM(-q**(-2*k-1), q**2, q) for k in range(0, m+1)) + c*sum(Bb(m-k)*mHM(-q**(-2*k-2), q**2, q) for k in range(0, m))
    rep(f"Thm 1.7 m={m}", lhs, rhs)
# (1.11): Andrews' Abel-type value of the divergent sum (q;q^2)_n(-1)^n/(-xq,-q/x;q)_n
xx = mpf('0.37')
rhs = nsum(lambda n: (1+xx)*(1+1/xx)*q**(n*(n+1)/2)/((1+xx*q**n)*(1+q**n/xx)), [-inf, inf])/j(-1, q)
for al in [mpf('0.99'), mpf('0.999'), mpf('0.9999')]:
    t = mpf(1); lhs = mpf(0)
    for n in range(int(60/(1-al))):
        lhs += t
        t *= (1-al*q**(n+1))*(1-q**(2*n+1))*(-al)/((1-q**(n+1))*(1+al*xx*q**(n+1))*(1+al*q**(n+1)/xx))
    out.append(f"(1.11) alpha={al}: lhs={mp.nstr(lhs,12)} rhs={mp.nstr(rhs,12)}")
print("\n".join(out))
