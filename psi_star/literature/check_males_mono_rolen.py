# Males-Mono-Rolen, Higher depth mock theta functions and q-hypergeometric series (arXiv:2101.04991v4; Forum Math. 33 (2021) 857-866).
# Checks (3.1)-(3.3), Lemma 3.1, Lemma 2.1, Theorem 1.1 (1)-(3) for |zeta| < 1; Lemma 2.3's identity M = R + U;
# and the size of the terms of Theorem 1.1 at a root of unity.
from mpmath import mp, mpc, exp, pi, mpf, fabs
mp.dps = 28; I = mpc(0, 1)
def poch(a, Q, n):
    p = mpf(1)
    for k in range(n): p *= 1 - a*Q**k
    return p
def binq(M, n, Q): return poch(Q, Q, M)/(poch(Q, Q, M-n)*poch(Q, Q, n))
q = mpc(0.25, 0.18); Q = q*q; NN = 60
def Rr(a, b, Qb, N=NN): return sum((a*b)**n*Qb**(n*n)/(poch(a*Qb, Qb, n)*poch(b*Qb, Qb, n)) for n in range(N))
def phi11(a, b, Qb, z, N=NN): return sum(poch(a, Qb, n)/(poch(b, Qb, n)*poch(Qb, Qb, n))*z**n*(-1)**n*Qb**(n*(n-1)//2) for n in range(N))
def phi21(a1, a2, b, Qb, z, N=NN): return sum(poch(a1, Qb, n)*poch(a2, Qb, n)/(poch(b, Qb, n)*poch(Qb, Qb, n))*z**n for n in range(N))
nu = sum(q**(n*(n+1))/poch(-q, Q, n+1) for n in range(NN))
ph = sum(q**(n*n)/poch(-Q, Q, n) for n in range(NN))
rh = sum(q**(n*n)/poch(q, Q, n) for n in range(NN))
res = []
def rep(name, L, R):
    err = abs(L-R)/max(1, abs(L)); res.append(err); print("%-40s rel err %.1e" % (name, err))
rep("(3.1)", 1+nu, phi11(Q, -q, Q, -1)); rep("(3.2)", ph, phi11(Q, -Q, Q, -q)); rep("(3.3)", rh, phi11(Q, q, Q, -q))
z = mpc(0.22, -0.27)   # |zeta| < 1
L31 = [(phi21(Q, 0, -q, Q, z), 1 + z/((1-z)*(1+q))*Rr(z, -q, Q)),
       (phi21(Q, 0, -Q, Q, z), 1 + z/((1-z)*(1+Q))*Rr(z, -Q, Q)),
       (phi21(Q, 0, q, Q, z), 1 + z/((1-z)*(1-q))*Rr(z, q, Q))]
for k, (a, b) in enumerate(L31): rep("Lemma 3.1 (%d)" % (k+1), a, b)
f1 = (1+nu)*L31[0][1]; f2 = ph*L31[1][1]; f3 = rh*L31[2][1]
M = 45
def T1(m, n, zz): return (-1)**n*Q**(n*n)*zz**(n+m)*binq(m+n, m, Q)*poch(-Q**n/zz, Q, m)/((1+q**(2*n-1))*poch(-q, Q, m+2*n))
def T2(m, n, zz): return (-1)**n*q**(2*n*n+n)*zz**(n+m)*binq(m+n, m, Q)*poch(-q**(2*n+1)/zz, Q, m)/((1+q**(2*n))*poch(-Q, Q, m+2*n))
def T3(m, n, zz): return (-1)**n*q**(2*n*n+n)*zz**(n+m)*binq(m+n, m, Q)*poch(-q**(2*n+1)/zz, Q, m)*(1-1/q)/((1-q**(2*n-1))*poch(q, Q, m+2*n))
rep("Theorem 1.1 (1), |zeta|<1", f1, (1+1/q)*sum(T1(m, n, z) for m in range(M) for n in range(12)))
rep("Theorem 1.1 (2), |zeta|<1", f2, 2*sum(T2(m, n, z) for m in range(M) for n in range(12)))
rep("Theorem 1.1 (3), |zeta|<1", f3, sum(T3(m, n, z) for m in range(M) for n in range(12)))
# Lemma 2.1 at generic lambda, mu, z, zeta (base Q)
lam, mu_, zz, ze = mpc(0.3, 0.2), mpc(-0.4, 0.1), mpc(0.5, -0.3), mpc(0.2, 0.35)
L = phi11(lam, mu_, Q, -zz)*phi21(lam, 0, mu_, Q, ze)
Rh = sum(Q**(n*(n-1))*poch(lam, Q, m+n)*poch(-Q**n*zz/ze, Q, m)*poch(mu_/lam, Q, n)/(poch(mu_, Q, m+2*n)*poch(mu_, Q, n))*ze**m/poch(Q, Q, m)*(-lam*zz*ze)**n/poch(Q, Q, n) for m in range(M) for n in range(14))
rep("Lemma 2.1 (2.1), generic", L, Rh)
# Lemma 2.3: Ramanujan's identity M(u,v) = R(e(u), e(v); q) + U(e(u), e(v); q), M = i q^{1/8}(1-a) e^{pi i (v-u)} (aq... see p. 6
tau = mpc(0.11, 0.37); qq = exp(2*pi*I*tau); u, v = mpc(0.21, 0.05), mpc(-0.17, 0.09); a, b = exp(2*pi*I*u), exp(2*pi*I*v)
def muZ(u, v):
    a, b = exp(2*pi*I*u), exp(2*pi*I*v)
    den = -I*exp(2*pi*I*tau/8)*exp(-pi*I*v)*poch(qq, qq, 400)*poch(b, qq, 400)*poch(qq/b, qq, 400)
    return exp(pi*I*u)/den*sum((-1)**n*qq**(n*(n+1)//2)*b**n/(1-a*qq**n) for n in range(-80, 80))
Mf = I*exp(2*pi*I*tau/8)*(1-a)*exp(pi*I*(v-u))*poch(exp(2*pi*I*(tau-u)), qq, 400)*poch(1/b, qq, 400)*muZ(u, v)
Uf = sum(poch(1/a, qq, n)*poch(1/b, qq, n)*qq**n for n in range(1, 150))
rep("Lemma 2.3: M = R + U (entry 3.4.7)", Mf, Rr(a, b, qq, 150) + Uf)
# root of unity: size of the n = 0 terms of Theorem 1.1 (1) as m grows
zr = exp(2*pi*I/5)
print("Theorem 1.1 (1) at zeta = e^{2 pi i/5}: |term(m, n=0)| for m = 10, 25, 44:", ["%.3f" % abs(T1(m, 0, zr)) for m in (10, 25, 44)])
print("Theorem 1.1 (2) same:", ["%.3f" % abs(T2(m, 0, zr)) for m in (10, 25, 44)], " (3):", ["%.3f" % abs(T3(m, 0, zr)) for m in (10, 25, 44)])
print("ALL PASS (threshold 1e-15: truncation of the double sums in m is |zeta|^45 <= 1e-18)" if max(res) < 1e-15 else "FAIL", "max %.1e" % max(res))
