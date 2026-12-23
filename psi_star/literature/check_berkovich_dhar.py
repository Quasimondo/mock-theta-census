"""Berkovich-Dhar, arXiv:2609.07490v2, (3.3) and Example 1 (3.6), read from the page images (pp. 4-6).
(3.3): sum_n q^{N1^2+..+Nnu^2 - M1 N1 - .. - Mnu Nnu} prod_i [n_i + L_1+..+L_i - 2(N_1+..+N_i); n_i]
       = sum_{s'=1}^{nu+1} G_{s'}(l - Mt, q) G_{s'}(Mt, 1/q),  L_j = l_j+..+l_nu,
G_s(l, q) = sum_n q^{N1^2+..+Nnu^2+N_s+..+N_nu} prod_i [n_i + L_1+..+L_i - 2(N_1+..+N_i) - max(0, i-s+1); n_i],
Mt = (M1-M2, .., M_{nu-1}-M_nu, M_nu), under l_i >= Mt_i >= 0 (M1 >= .. >= Mnu >= 0). The paper gives no proof ("elsewhere")."""
import itertools, sys
from sympy import symbols, expand, cancel, prod, Rational
q = symbols('q')
def gb(n, k, x):
    if k < 0 or n < 0 or k > n: return 0
    return prod([(1-x**(n-k+i))/(1-x**i) for i in range(1, k+1)])
def msum(nu, l, x, lin, alpha):
    L = [sum(l[j:]) for j in range(nu)]
    tot = 0
    bound = sum(L) + 2
    for ns in itertools.product(range(bound+1), repeat=nu):
        N = [sum(ns[i:]) for i in range(nu)]
        t = 1
        for i in range(nu):
            top = ns[i] + sum(L[:i+1]) - 2*sum(N[:i+1]) - alpha(i+1)
            g = gb(top, ns[i], x)
            if g == 0: t = 0; break
            t *= g
        if t == 0: continue
        tot += x**(sum(v*v for v in N) + lin(N)) * t
    return tot
def G(s, nu, l, x):
    return msum(nu, l, x, lambda N: sum(N[s-1:]), lambda i: max(0, i-s+1))
def check(nu, l, M):
    Mt = [M[i]-M[i+1] for i in range(nu-1)] + [M[-1]]
    lhs = msum(nu, l, q, lambda N: -sum(a*b for a, b in zip(M, N)), lambda i: 0)
    rhs = sum(G(s, nu, [a-b for a, b in zip(l, Mt)], q)*G(s, nu, Mt, 1/q) for s in range(1, nu+2))
    return expand(cancel(lhs-rhs)) == 0, lhs
if sys.argv[1] == 'ex1':
    ok, lhs = check(2, [4, 3], [3, 2])
    target = 2*q**-3+6*q**-2+8*q**-1+15+14*q+11*q**2+7*q**3+2*q**4
    print('(3.3) Example 1:', ok, ' (3.6):', expand(cancel(lhs-target)) == 0)
else:
    nu = int(sys.argv[1]); cnt = good = 0
    rng = range(0, 4 if nu == 1 else (3 if nu == 2 else 2))
    for l in itertools.product(range(0, 4 if nu < 3 else 3), repeat=nu):
        for M in itertools.product(rng, repeat=nu):
            if any(M[i] < M[i+1] for i in range(nu-1)): continue
            Mt = [M[i]-M[i+1] for i in range(nu-1)] + [M[-1]]
            if any(l[i] < Mt[i] for i in range(nu)): continue
            cnt += 1; good += check(nu, list(l), list(M))[0]
    print(f'(3.3) nu={nu}: {good}/{cnt} cases pass')
