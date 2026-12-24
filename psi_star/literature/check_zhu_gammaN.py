"""L12 Q2: Zhu arXiv:2512.15334v1, Theorem 7.2 (7.3) with mu_G of (1.6), p. 3 and p. 42 (page images).
For A = (a b; c d) in Gamma(N), N | c > 0: is rho(A)_{w,v} = delta_{w,v}, i.e. aw = w in L#/L, e(abQ(w)) = 1, mu_G(a, c) = 1?
Tested for many positive definite even Gram matrices of even rank n (2, 4, 6), including non-squarefree discriminants."""
import random
from fractions import Fraction
from sympy import Matrix, ilcm
random.seed(1)
def kron(a, n):   # Kronecker symbol (a/n)
    if n == 0: return 1 if abs(a) == 1 else 0
    r = 1
    if n < 0:
        n = -n
        if a < 0: r = -r
    while n % 2 == 0:
        n //= 2
        if a % 2 == 0: return 0
        if a % 8 in (3, 5): r = -r
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
def e_is_one(x): return Fraction(x).denominator == 1
def level(G):
    Gi = G.inv(); N = 1
    while True:
        M = N*Gi
        if all(v.q == 1 for v in M) and all(M[i, i] % 2 == 0 for i in range(G.rows)): return N
        N += 1
def random_gram(n):
    while True:
        B = Matrix(n, n, lambda i, j: random.randint(-2, 2)); G = B.T*B
        for i in range(n): G[i, i] += 2*random.randint(0, 2)
        G = G + (G.T - G)/2
        if all(G[i, i] % 2 == 0 for i in range(n)) and G.det() > 0 and all(G[:k, :k].det() > 0 for k in range(1, n+1)): return G
grams = [Matrix([[2, -1], [-1, 2]]), Matrix([[2, 0], [0, 6]]), Matrix([[6, 3], [3, 6]]), Matrix([[2, 1], [1, 4]]),
         Matrix([[18, 9], [9, 18]]), Matrix([[2, 0], [0, 18]]), Matrix([[4, 0], [0, 4]])]
grams += [random_gram(n) for n in (2, 2, 2, 4, 4, 6) for _ in range(4)]
bad = 0; tested = 0
for G in grams:
    n = G.rows; D = int(G.det()); N = level(G)
    for _ in range(300):
        # random A in Gamma(N) with c > 0
        while True:
            a = 1 + N*random.randint(-40, 40); c = N*random.randint(1, 40)
            from math import gcd
            if gcd(a, c) == 1: break
        # d with ad - bc = 1 and d = 1 mod N, b = 0 mod N: solve a d = 1 mod c, then adjust d by c
        d = pow(a, -1, c*N)          # a d = 1 mod cN, so N | b and d = 1 mod N
        b = (a*d - 1)//c
        assert b % N == 0 and (d - 1) % N == 0
        if a % 2:
            s = 1 if a > 0 else -1
            x = Fraction(n*s*(1 - a), 8) % 1
            ex = {Fraction(0): 1, Fraction(1, 2): -1}.get(x)          # e(x); None if not +-1
            val = kron(-s*c, abs(a))**n * kron(D, a) * ex if ex is not None else None
        else:
            val = kron(a, D)
        ok = val == 1
        tested += 1
        if not ok:
            bad += 1
            if bad < 6: print("  mu != 1:", G.tolist(), "N =", N, "D =", D, "a, c =", a, c)
    print(f"n = {n}, D = {D}, N = {N}: done")
print(f"{tested} matrices of Gamma(N), {bad} with mu_G(a, c) != 1")
