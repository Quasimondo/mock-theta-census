"""Independent spot check of addendum v91 (Claude Opus, 2 Dec 2026). Own code; nothing from two_variables.py.
Checked: the comparison of section 3 without integrals. kappa_0 of the Corollary, (P;P^2)/(2x(-Q;Q)), against the constant of
Lemma P50 of v83, x kappa_+ (-Q;Q) J_Q^3/(Pi J_B^3) with kappa_+ = -(ix)^(-1/2) Q^(5/24) P^(-1/6) (Theorem 64), and the two eta laws
quoted there, at several x with Im x < 0 (principal branches). Lemma P67: the recursion c_{k-1} = C Q^{k-1}(1 + E Q^{k-1}) c_k read off
from the equation (checked on a random Laurent polynomial).
Not checked: Theorem 93 and lines 1-3 of section 4 (they need the integrals j0, i0, i1), Proposition W of section 2."""
from mpmath import mp, mpc, exp, pi, sqrt, nstr, qp, rand
mp.dps = 30
I = mpc(0, 1)
for x in [mpc('0.3', '-0.6'), mpc('-0.4', '-0.7'), mpc('0.05', '-0.35'), mpc('1.2', '-0.9')]:
    Q = exp(-2*pi*I*x); P = exp(pi*I/x); B = P*P
    J = lambda b: qp(b, b)
    k0 = qp(P, B)/(2*x*qp(-Q, Q))
    kp = -1/sqrt(I*x)*exp(-2*pi*I*x*5/24)*exp(-pi*I/x/6)               # Q^(5/24), P^(-1/6) on the principal logs
    k50 = x*kp*qp(-Q, Q)*J(Q)**3/(qp(P, B)*J(B)**3)
    eta1 = J(B) - exp(-pi*I/x/12)*sqrt(I*x)*exp(-2*pi*I*x/24)*J(Q)        # J_{P^2} = P^{-1/12}(ix)^{1/2}Q^{1/24}J_Q
    eta2 = J(P) - exp(-pi*I/x/24)*sqrt(2*I*x)*exp(-2*pi*I*x/12)*J(Q*Q)    # J_P = P^{-1/24}(2ix)^{1/2}Q^{1/12}J_{Q^2}
    print(f'x = {nstr(x, 3)}: |kappa_0/kappa_P50 - 1| = {nstr(abs(k0/k50 - 1), 3)};  eta laws: {nstr(abs(eta1/J(B)), 3)}, {nstr(abs(eta2/J(P)), 3)}')
# Lemma P67: mu D(mu) = (C/Q) D(Q mu) + (E C/Q^2) D(Q^2 mu) on monomials gives c_{k-1} = C Q^{k-1}(1 + E Q^{k-1}) c_k
Q, C, E = mpc('0.25', '0.2'), mpc('0.8', '-0.5'), mpc('1.4', '0.9')
c = {0: mpc(1)}
for k in range(0, -6, -1): c[k - 1] = C*Q**(k - 1)*(1 + E*Q**(k - 1))*c[k]
mu = mpc('0.7', '0.4')
D = lambda m: sum(v*m**k for k, v in c.items())
lhs = mu*D(mu); rhs = (C/Q)*D(Q*mu) + (E*C/Q**2)*D(Q*Q*mu)
edge = c[-6]*mu**-6*((C/Q)*Q**-6 + (E*C/Q**2)*Q**-12)               # the lowest monomial has no partner on the left
print('Lemma P67 recursion: equation residual apart from the lowest monomial, relative:', nstr(abs(lhs - rhs + edge)/abs(edge), 3))
