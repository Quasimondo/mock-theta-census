"""Reading request L5: Andrews-Knopfmacher-Paule, Adv. Appl. Math. 25 (2000) 2-11, from the PAGE
IMAGES (pp. 4-7; 23 Dec 2026).  Checks, with the Schur polynomials of AKP ((3)-(5): d_0 = 1, d_1 = 0,
e_0 = 0, e_1 = 1, c_{m+2} = c_{m+1} + q^m c_m):
 1. Proposition 1, (13): d_m e_{m+k} - d_{m+k} e_m = (-1)^m q^{C(m,2)} sum_j [k-1-j; j] q^{j^2+mj}.
 2. BP I (1.13) (Berkovich-Paule, arXiv:math/0102073, p. 2, page image), with BP's e_L, d_L
    (d_0 = 0, e_0 = e_1 = d_1 = 1, c_L = c_{L-1} + q^{L-1} c_{L-2}), which are AKP's e_{L+1}, d_{L+1}:
    sum_t q^{t^2+mt}[L-t; t] = (-1)^m q^{-C(m,2)} d_{m-1} e_{L+m} + (-1)^{m+1} q^{-C(m,2)} e_{m-1} d_{L+m}.
 3. AKP (8) (= GIS (3.5) as quoted by AKP), to order q^60.
Run: ~/venvs/general/bin/python check_akp_image.py  (seconds).
"""
N = 60
def mul(A, B):
    C = [0] * (N + 1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B[:N + 1 - i]): C[i + j] += a * b
    return C
def sh(A, e):
    C = [0] * (N + 1)
    for i, a in enumerate(A):
        if 0 <= i + e <= N: C[i + e] += a
    return C
def add(A, B, s=1): return [a + s * b for a, b in zip(A, B)]
def one(): return [1] + [0] * N
def zero(): return [0] * (N + 1)
def qbin(n, k):
    if k < 0 or k > n: return zero()
    # via recurrence [n;k] = [n-1;k-1] + q^k [n-1;k]
    T = {}
    def b(n, k):
        if k < 0 or k > n: return zero()
        if k == 0 or k == n: return one()
        if (n, k) not in T: T[(n, k)] = add(b(n - 1, k - 1), sh(b(n - 1, k), k))
        return T[(n, k)]
    return b(n, k)
M = 40
dA = [one(), zero()]; eA = [zero(), one()]
for m in range(0, M):
    dA.append(add(dA[m + 1], sh(dA[m], m))); eA.append(add(eA[m + 1], sh(eA[m], m)))
ok = True
# 1
c = 0
for m in range(0, 9):
    for k in range(1, 12):
        lhs = add(mul(dA[m], eA[m + k]), mul(dA[m + k], eA[m]), -1)
        rhs = zero()
        for j in range(0, k):
            rhs = add(rhs, sh(qbin(k - 1 - j, j), j * j + m * j))
        rhs = [(-1) ** m * x for x in sh(rhs, m * (m - 1) // 2)]
        ok &= lhs == rhs; c += 1
print("1. AKP (13):", c, "cases", "PASS" if ok else "FAIL")
# 2: BP d_L = dA[L+1], e_L = eA[L+1]; BP d_{-1}? m >= 1 only (m-1 >= 0)
ok2 = True; c = 0
for m in range(1, 8):
    for L in range(0, 12):
        lhs = zero()
        for t in range(0, L + 1): lhs = add(lhs, sh(qbin(L - t, t), t * t + m * t))
        r = add(mul(dA[m], eA[L + m + 1]), mul(eA[m], dA[L + m + 1]), -1)   # BP d_{m-1} e_{L+m} - e_{m-1} d_{L+m}
        # times (-1)^m q^{-C(m,2)}: compare q^{C(m,2)} lhs with (-1)^m r
        ok2 &= sh(lhs, m * (m - 1) // 2) == [(-1) ** m * x for x in r]; c += 1
print("2. BP (1.13) = AKP (13) with k = L+1 and the index shift by one:", c, "cases", "PASS" if ok2 else "FAIL")
# 3: AKP (8)
def qpoch_inv_prod(res):  # 1/prod_{n = res mod 5} (1-q^n)
    P = one()
    for n in range(1, N + 1):
        if n % 5 in res:
            # multiply by 1/(1-q^n)
            for i in range(n, N + 1): P[i] += P[i - n]
    return P
G = qpoch_inv_prod({1, 4}); H = qpoch_inv_prod({2, 3})
ok3 = True
for m in range(0, 6):
    lhs = zero(); qq = one()
    for n in range(0, 9):
        if n: 
            for i in range(N, n - 1, -1): pass
        # 1/(q;q)_n
        P = one()
        for i in range(1, n + 1):
            for t in range(i, N + 1): P[t] += P[t - i]
        lhs = add(lhs, sh(P, n * n + m * n))
    rhs = add(mul(dA[m], G), mul(eA[m], H), -1)
    ok3 &= sh(lhs, m * (m - 1) // 2) == [(-1) ** m * x for x in rhs]
print("3. AKP (8) to q^60, m <= 5:", "PASS" if ok3 else "FAIL")
