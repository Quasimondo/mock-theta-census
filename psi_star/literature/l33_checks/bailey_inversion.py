"""L33 item 1: Andrews, Pacific J. Math. 114 (1984): (2.3) <-> inversion (4.1), and Bailey's lemma (2.4) (finite N) and its N -> infinity limit."""
from mpmath import mp, mpf, qp, binomial, nstr, rand
mp.dps = 40
a, q = mpf('0.37'), mpf('0.29')
rho1, rho2 = mpf('0.55'), mpf('-0.8')
P = lambda x, n: qp(x, q, n) if n >= 0 else 1/qp(x*q**n, q, -n)  # (2.2): (x)_n = (x)_inf/(xq^n)_inf
K = 12
beta = [rand() for _ in range(K)]
# (4.1): alpha_n = (1 - a q^{2n}) sum_j (aq)_{n+j-1} (-1)^{n-j} q^{C(n-j,2)} beta_j / (q)_{n-j}
alpha = [(1 - a*q**(2*n))*sum(P(a*q, n+j-1)*(-1)**(n-j)*q**((n-j)*(n-j-1)//2)*beta[j]/P(q, n-j) for j in range(n+1)) for n in range(K)]
# note (aq)_{-1} = 1/(1-a) for n=j=0
err = max(abs(beta[n] - sum(alpha[r]/(P(q, n-r)*P(a*q, n+r)) for r in range(n+1))) for n in range(K))
print("(4.1) inverts (2.3): max error", nstr(err, 3))
# (2.4) finite N
c = a*q/(rho1*rho2)
for N in range(6):
    lhs = sum(P(rho1, n)*P(rho2, n)*c**n*alpha[n]/(P(a*q/rho1, n)*P(a*q/rho2, n))/(P(q, N-n)*P(a*q, N+n)) for n in range(N+1))
    rhs = sum(P(rho1, n)*P(rho2, n)*c**n*beta[n]*P(c, N-n)/(P(q, N-n)*P(a*q/rho1, N)*P(a*q/rho2, N)) for n in range(N+1))
    print("(2.4) N=%d: |lhs-rhs| = %s" % (N, nstr(abs(lhs-rhs), 3)))

# Infinite form: LN II (5.2.2), and the draft's eq:bl (rho2 -> infinity).  Use a pair with alpha_n decaying fast:
# take the unit pair (2.12)-(2.13) of An84: alpha_n = (1-aq^{2n})(a)_n(-1)^n q^{C(n,2)}/((1-a)(q)_n), beta_n = delta_{n0}
from mpmath import inf
Kp = 60
al = [(1 - a*q**(2*n))*P(a, n)*(-1)**n*q**(n*(n-1)//2)/((1-a)*P(q, n)) for n in range(Kp)]
be = [1] + [0]*(Kp-1)
# generic pair: beta from alpha via (2.3) for a fast-decaying random-ish alpha
al2 = [q**(n*n)*(1+mpf(n)/3) for n in range(Kp)]
be2 = [sum(al2[r]/(P(q, n-r)*P(a*q, n+r)) for r in range(n+1)) for n in range(Kp)]
for (A_, B_, name) in ((al, be, "unit pair"), (al2, be2, "alpha_n = q^{n^2}(1+n/3)")):
    lhs = sum(P(rho1, n)*P(rho2, n)*c**n*B_[n] for n in range(Kp))
    rhs = qp(a*q/rho1, q)*qp(a*q/rho2, q)/(qp(a*q, q)*qp(c, q))*sum(P(rho1, n)*P(rho2, n)*c**n*A_[n]/(P(a*q/rho1, n)*P(a*q/rho2, n)) for n in range(Kp))
    print("LN II (5.2.2), %s: |lhs-rhs| = %s" % (name, nstr(abs(lhs-rhs), 3)))
    rho = rho1
    lhs = sum(P(rho, n)*(-1)**n*q**(n*(n-1)//2)*(a*q/rho)**n*B_[n] for n in range(Kp))
    rhs = qp(a*q/rho, q)/qp(a*q, q)*sum(P(rho, n)/P(a*q/rho, n)*(-1)**n*q**(n*(n-1)//2)*(a*q/rho)**n*A_[n] for n in range(Kp))
    print("draft eq:bl (rho2 -> inf), %s: |lhs-rhs| = %s" % (name, nstr(abs(lhs-rhs), 3)))
