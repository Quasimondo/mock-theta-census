"""Reading request L5, part GIS: Garrett, Ismail, Stanton, Adv. Appl. Math. 23 (1999) 274-299, pp. 279-280
from the PAGE IMAGES (23 Dec 2026; (3.5) also as a 600 dpi crop).
 1. (3.4): sum q^{n^2+mn}/(q)_n = (q)_inf^{-1} sum_{s=0}^m [m;s] q^{2s(s-m)} (q^5, q^{3+4s-2m}, q^{2-4s+2m}; q^5)_inf
 2. (3.5) with a_m, b_m of (3.6), first sign as printed (-1)^n (meaningless: n is the summation index)
    and as (-1)^m (AKP's quotation): which one holds.
 3. (3.6) = AKP's d_m, e_m (initial values a_0 = 1 = b_1, a_1 = b_0 = 0; a_{m+2} = a_{m+1} + q^m a_m).
 4. (3.7): a_m = sum_j q^{j^2+j}[m-j-2; j], b_m = sum_j q^{j^2}[m-j-1; j], for which m.
Laurent series to order q^N. Run: ~/venvs/general/bin/python check_gis_image.py (seconds).
"""
N = 50; OFF = 40   # store exponents -OFF..N
def Z(): return [0] * (N + OFF + 1)
def mono(e, c=1):
    A = Z()
    if -OFF <= e <= N: A[e + OFF] = c
    return A
def add(A, B, s=1): return [a + s * b for a, b in zip(A, B)]
def mul(A, B):
    C = Z()
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                if b:
                    e = (i - OFF) + (j - OFF)
                    if -OFF <= e <= N: C[e + OFF] += a * b
    return C
def qbin(n, k):
    if k < 0 or k > n or n < 0: return Z()
    P = mono(0)
    for i in range(1, k + 1):
        P = mul(P, add(mono(0), mono(n - k + i), -1))
        # divide by (1-q^i): multiply by geometric series
        G = Z()
        for t in range(0, N + 1, i): G[t + OFF] = 1
        P = mul(P, G)
    return P
def inv_poch_set(res):          # 1/prod_{n>=1, n mod 5 in res}(1-q^n)
    P = mono(0)
    for n in range(1, N + 1):
        if n % 5 in res:
            G = Z()
            for t in range(0, N + 1, n): G[t + OFF] = 1
            P = mul(P, G)
    return P
def prod5(a):                    # (q^a; q^5)_inf, a may be <= 0
    P = mono(0)
    for t in range(0, (N + OFF) // 5 + 3):
        e = a + 5 * t
        if e > N: break
        P = mul(P, add(mono(0), mono(e), -1))
    return P
def lhs(m):
    L = Z()
    for n in range(0, 9):
        P = mono(n * n + m * n)
        for i in range(1, n + 1):
            G = Z()
            for t in range(0, N + 1, i): G[t + OFF] = 1
            P = mul(P, G)
        L = add(L, P)
    return L
qinf_inv = inv_poch_set({0, 1, 2, 3, 4})
A = [mono(0), Z()]; B = [Z(), mono(0)]
for m in range(0, 12):
    A.append(add(A[m + 1], mul(mono(m), A[m]))); B.append(add(B[m + 1], mul(mono(m), B[m])))
def cut(X): return X[: N - 25 + OFF]   # compare well inside the truncation (negative exponents down to -C(m,2) - 2s(m-s))
G14 = inv_poch_set({1, 4}); G23 = inv_poch_set({2, 3})
r1 = r2m = 0; r2n_fail = 0; tot = 0
for m in range(0, 7):
    L = lhs(m)
    R = Z()
    for s in range(0, m + 1):
        R = add(R, mul(mul(qbin(m, s), mono(2 * s * (s - m))), mul(prod5(5), mul(prod5(3 + 4 * s - 2 * m), prod5(2 - 4 * s + 2 * m)))))
    R = mul(qinf_inv, R)
    r1 += cut(L) == cut(R)
    c = m * (m - 1) // 2
    Rm = add(mul(mono(-c, (-1) ** m), mul(A[m], G14)), mul(mono(-c, (-1) ** (m + 1)), mul(B[m], G23)))
    r2m += cut(L) == cut(Rm)
    # (-1)^n read literally cannot be a single factor; test it as +1 and as -1
    for sgn in (1, -1):
        Rn = add(mul(mono(-c, sgn), mul(A[m], G14)), mul(mono(-c, (-1) ** (m + 1)), mul(B[m], G23)))
        r2n_fail += cut(L) != cut(Rn)
    tot += 1
print(f"1. (3.4): {r1}/{tot} PASS" if r1 == tot else f"1. (3.4): {r1}/{tot} FAIL")
print(f"2. (3.5) with (-1)^m: {r2m}/{tot}", "PASS" if r2m == tot else "FAIL",
      f"| with the first sign fixed to +1 or -1 independently of m: {r2n_fail} of {2*tot} fail")
# 3 (3.6) closed forms
ok3 = True
for m in range(1, 12):
    a = Z(); b = Z()
    for lam in range(-3, 4):
        a = add(a, mul(mono(lam * (5 * lam - 3) // 2, (-1) ** (lam % 2)), qbin(m - 1, (m + 1 - 5 * lam) // 2)))
        b = add(b, mul(mono(lam * (5 * lam + 1) // 2, (-1) ** (lam % 2)), qbin(m - 1, (m - 1 - 5 * lam) // 2)))
    ok3 &= a == A[m] and b == B[m]
print("3. (3.6) = the recurrence with a_0 = 1 = b_1, a_1 = b_0 = 0, m = 1..11:", "PASS" if ok3 else "FAIL")
# 4 (3.7)
res = []
for m in range(0, 12):
    a = Z(); b = Z()
    for j in range(0, m + 1):
        a = add(a, mul(mono(j * j + j), qbin(m - j - 2, j))); b = add(b, mul(mono(j * j), qbin(m - j - 1, j)))
    res.append((m, a == A[m], b == B[m]))
print("4. (3.7) with [n;k] = 0 for n < 0: a_m holds for m in", [m for m, x, y in res if x], "; b_m for m in", [m for m, x, y in res if y])
