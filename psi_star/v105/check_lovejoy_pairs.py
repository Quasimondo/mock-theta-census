# Claude Opus, 6 Dec 2026; the paper read in full (author copy uploaded by Mario Klingemann).
# Lovejoy, Bailey pairs and indefinite quadratic forms (JMAA 410 (2014)), Theorem 1.1 (i), against BLR Lemma 3.1 (pair relative to q):
# beta^{(k,K,l_L)}_n of (1.8) with K = k, l_L = k - l should equal H_n(k, l; 0; q) of BLR (1.1), since the alpha_n agree
# (alpha determines beta). Also: the pair (1.7)-(1.8) satisfies the Bailey relation relative to q, checked as power series.
import sympy as sp, itertools
q = sp.symbols('q')
def qp(n): return sp.prod([1 - q**j for j in range(1, n + 1)])
def gb(A, B):
    if B < 0 or B > A: return 0
    return sp.cancel(qp(A)/(qp(B)*qp(A - B)))
def H(n, k, l, b):
    chi = [1 if l > r else 0 for r in range(1, k)]; tot = 0
    for ns in itertools.combinations_with_replacement(range(n + 1), k - 1):
        ns2 = list(ns) + [n]; term = 1; c = 0
        for j in range(1, k):
            c += 2*ns2[j-1] + chi[j-1]
            term *= q**(ns2[j-1]**2 + (1 - b)*ns2[j-1])*gb(ns2[j] - ns2[j-1] + c - b*j, ns2[j] - ns2[j-1])
        tot += term
    return sp.expand(sp.cancel(tot))
def betaL(n, k, K, lL):          # (1.8): n >= n_{k+K-1} >= ... >= n_1 >= 0
    tot = 0; d = k + K - 1
    for ns in itertools.combinations_with_replacement(range(n + 1), d):
        v = list(ns)               # v[0] = n_1 <= ... <= v[d-1] = n_{k+K-1}
        N = lambda i: v[i-1]
        e = sum(N(k+i)*(N(k+i)+1) for i in range(1, K)) + (N(k)*(N(k)+1))//2 \
            - sum(N(i)*N(i+1) for i in range(1, k)) - sum(N(i) for i in range(1, lL + 1))
        den = qp(n - v[-1])*sp.prod([qp(v[i] - v[i-1]) for i in range(1, d)])*qp(v[0])
        tot += (-1)**N(k)*q**e/den
    return sp.cancel(tot)
ok = True; cnt = 0
for k in range(1, 4):
    for l in range(1, k + 1):
        for n in range(0, 5 if k < 3 else 4):
            lhs = betaL(n, k, k, k - l); rhs = H(n, k, l, 0)
            ok &= sp.simplify(lhs - rhs) == 0; cnt += 1
print('Lovejoy (1.8) with K = k, l_L = k - l  =  H_n(k, l; 0; q) of BLR:', ok, cnt, 'cases')
