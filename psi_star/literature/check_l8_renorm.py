"""Reading request L8, question 2 (23 Dec 2026): Li-Ngo-Rhoades I, Definition 1.2 (page image, p. 2) needs
lim_{n->oo} H_n(q^{-1}) to converge as a power series in q. For BLR's F_1..F_4 (definition (1.4), H_n from (1.1),
page images p. 1-2) compute each summand at q^{-1} exactly (Laurent polynomial in q) and report its lowest
exponent; compare with -k n(n+1)-type growth from BLR (1.3). Also sigma_n(q^{-1}) = 1/(-q;q)_n for contrast.
Run: ~/venvs/general/bin/python check_l8_renorm.py  (seconds)
"""
import itertools, sympy as sp
q = sp.symbols('q')
def poch(a, n, Q):
    r = sp.Integer(1)
    for j in range(n): r *= (1 - a * Q ** j)
    return r
def gauss(n, k, Q):
    if k < 0 or k > n: return sp.Integer(0)
    return sp.cancel(poch(Q, n, Q) / (poch(Q, n - k, Q) * poch(Q, k, Q)))
def H(n, k, l, b, Q):
    tot = sp.Integer(0)
    for ns in itertools.product(range(n + 1), repeat=k - 1):
        if any(ns[i] > ns[i + 1] for i in range(len(ns) - 1)): continue
        nn = list(ns) + [n]          # n_1..n_{k-1}, n_k = n
        term = sp.Integer(1)
        for j in range(1, k):
            nj, nj1 = nn[j - 1], nn[j]
            top = nj1 - nj - b * j + sum(2 * nn[r - 1] + (1 if l > r else 0) for r in range(1, j + 1))
            term *= Q ** (nj ** 2 + (1 - b) * nj) * gauss(top, nj1 - nj, Q)
        tot += term
    return tot
def low(expr):
    e = sp.expand(sp.cancel(expr))
    num, den = sp.fraction(sp.together(e))
    pn, pd = sp.Poly(num, q), sp.Poly(den, q)
    return min(m[0] for m in pn.monoms()) - min(m[0] for m in pd.monoms())
for k in (1, 2, 3):
    for l in range(1, k + 1):
        rows = []
        for n in range(1, 6):
            Qi = 1 / q
            s1 = poch(Qi, n, Qi) * (-1) ** n * Qi ** (n * (n + 1) // 2) * H(n, k, l, 0, Qi)
            s2 = poch(Qi ** 2, n, Qi ** 2) * (-1) ** n * H(n, k, l, 0, Qi)
            s3 = poch(Qi, n - 1, Qi) * (-1) ** n * Qi ** (n * (n + 1) // 2) * H(n, k, l, 1, Qi)
            s4 = poch(-1, n, Qi) * poch(Qi, n - 1, Qi) * (-Qi) ** n * H(n, k, l, 1, Qi)
            rows.append((n, low(s1), low(s2), low(s3), low(s4)))
        print(f"k={k} l={l}: lowest q-exponent of the n-th summand at q^-1 (n; F1, F2, F3, F4):", rows)
print("sigma_n(q^-1) = 1/(-q;q)_n has lowest exponent 0 for all n (a power series with a limit).")
