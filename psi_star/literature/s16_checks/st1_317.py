# Sanity check of the reading of ST1 (arXiv:2206.15137v4 = SIGMA 19 (2023) 014), Cor. 3.6 (3.17), p. 18:
# mu(u,v;k+1) = sum_{l=0}^k q^l/(q)_l F_{k-l+1}(cos pi(u-v)|q) mu(u,v;1-l),
# with mu(u,v;alpha) from Def. 1.1 (p. 5), theta_11 taken as Zwegers' theta (Prop. 1.3), mu(u,v;1) = Zwegers' mu,
# and mu(u,v;-n) = -i q^{-1/8} H_n(cos pi(u-v)|q) (Theorem 1.6, p. 7).
from mpmath import mp, mpf, mpc, qp, exp, pi, nsum, inf, sqrt
mp.dps = 30
tau = mpc('0.13', '0.55'); q = exp(2j*pi*tau)
E = lambda z: exp(2j*pi*z)
def theta(z):
    return nsum(lambda n: exp(1j*pi*(n+0.5)**2*tau + 2j*pi*(n+0.5)*(z+0.5)), [-inf, inf])
def mu(u, v, al):  # Def. 1.1, first line
    s = nsum(lambda n: (-1)**n*E((n+0.5)*v)*q**(n*(n+1)/2)*qp(E(u)*q**(n+1), q)/qp(E(u)*q**(n-al+1), q), [-inf, inf])
    return exp(1j*pi*al*(u-v))/theta(v)*s
def phi11(a, z, J=120):
    return sum(qp(a, q, j)/qp(q, q, j)*(-1)**j*q**(j*(j-1)/2)*z**j for j in range(J))
def F(n1, w):  # F_{n+1}(cos pi w|q), n1 = n+1
    n = n1 - 1
    return exp(-1j*pi*n*w)*phi11(q**(-n), E(w)*q)*(-1)**n*q**(n*(n+1)/2)/qp(q, q, n)
def H(n, w):
    return sum(qp(q, q, n)/(qp(q, q, l)*qp(q, q, n-l))*exp(1j*pi*(n-2*l)*w) for l in range(n+1))
def mu_neg(n, u, v): return -1j*q**(-mpf(1)/8)*H(n, u-v)
u, v = mpc('0.21', '0.17'), mpc('-0.33', '0.08')
if __name__ == "__main__":
 for k in (0, 1, 2, 3):
    lhs = mu(u, v, k+1)
    rhs = sum(q**l/qp(q, q, l)*F(k-l+1, u-v)*(mu(u, v, 1) if l == 0 else mu_neg(l-1, u, v)) for l in range(k+1))
    print('k =', k, ' lhs =', mp.nstr(lhs, 15), ' |lhs-rhs| =', mp.nstr(abs(lhs-rhs), 3))
