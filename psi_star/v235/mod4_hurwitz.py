"""Verification script for docs/addendum-v235.md (mod-4 congruences for psi0, psi1, f0, f1,
Hurwitz class numbers H(60n-1), H(60n+11), and the BLR k=1 Maass forms F3(1,1;q), F1(1,1;q)).

Run from repo root (with venv activated):
    python psi_star/v235/mod4_hurwitz.py

Checks:
  1. Exact reduction f0(2m+1) = psi0(2m+1), f1(2m) = psi1(2m) (n < 1000).
  2. Modular-half mod-4 identities (Lemma P311a, m < 500).
  3. Exact 5a^2 - 6b^2 Hecke-Rogers identities for theta4*(F0-1), theta4*F1 (m < 500).
  4. Lemma P312: algebraic bijection & sign rule on all residues mod 60; exact Z[[q]]
     identities -F3(1,1;q) = N^+_{(1,1)}(q) = sum (A0 - B0) q^n and
     F1(1,1;q) = N^+_{(3,1)}(q) = sum (A1 - B1) q^n, and R(D) = (1/2) sum_{d|D} (15/d) (n < 2000).
  5. Observation M98: master mod-4 congruences (M0)-(M1) for ALL n < 10,000 (19,999 values).
  6. Theorem 246 & Corollary 100: complete mod-4 classification of all even coefficients
     and all residue-class congruence families for ALL n <= 30,000 (60,001 values).
"""
import time
from math import isqrt
from sympy import factorint, legendre_symbol

t0 = time.time()


def mul(a, b, L=None):
    if L is None:
        L = len(a)
    c = [0] * L
    for i, ai in enumerate(a):
        if not ai:
            continue
        lim = min(len(b), L - i)
        for j in range(lim):
            c[i + j] += ai * b[j]
    return c


def eta_prod(k, L):
    res = [0] * L
    m = 0
    while True:
        e1 = k * m * (3 * m - 1) // 2
        e2 = k * m * (3 * m + 1) // 2
        if e1 >= L and e2 >= L:
            break
        s = -1 if (m & 1) else 1
        if e1 < L:
            res[e1] += s
        if m > 0 and e2 < L:
            res[e2] += s
        m += 1
    return res


def J_ab(a, b, L):
    res = [0] * L
    for n in range(-L, L):
        e = b * n * (n - 1) // 2 + a * n
        if 0 <= e < L:
            res[e] += -1 if (n & 1) else 1
        elif n > 0 and e >= L:
            break
    return res


def theta4(L):
    res = [0] * L
    res[0] = 1
    k = 1
    while k * k < L:
        res[k * k] = -2 if (k & 1) else 2
        k += 1
    return res


def compute_psi_mod(N, mod=None):
    """Compute psi0[0..N-1] and psi1[0..N-1] (exact if mod is None, else modulo mod)."""
    psi0 = [0] * N
    psi1 = [0] * N
    prod = [0] * N
    prod[0] = 1
    for n in range(N):
        e1 = n * (n + 1) // 2
        e0 = (n + 1) * (n + 2) // 2
        if e1 >= N:
            break
        if mod is None:
            for k in range(N - e1):
                psi1[k + e1] += prod[k]
            if e0 < N:
                for k in range(N - e0):
                    psi0[k + e0] += prod[k]
            s = n + 1
            for k in range(N - 1, s - 1, -1):
                prod[k] += prod[k - s]
        else:
            for k in range(N - e1):
                psi1[k + e1] = (psi1[k + e1] + prod[k]) % mod
            if e0 < N:
                for k in range(N - e0):
                    psi0[k + e0] = (psi0[k + e0] + prod[k]) % mod
            s = n + 1
            for k in range(N - 1, s - 1, -1):
                prod[k] = (prod[k] + prod[k - s]) % mod
    return psi0, psi1


def compute_f0_f1(N):
    f0 = [0] * N
    f1 = [0] * N
    inv = [0] * N
    inv[0] = 1
    for n in range(N):
        e0 = n * n
        e1 = n * n + n
        if e0 >= N:
            break
        for k in range(N - e0):
            f0[k + e0] += inv[k]
        if e1 < N:
            for k in range(N - e1):
                f1[k + e1] += inv[k]
        s = n + 1
        for k in range(s, N):
            inv[k] -= inv[k - s]
    return f0, f1


def compute_F0_F1_mock(M):
    """Fifth-order F0(q) = sum q^{2n^2}/(q;q^2)_n, F1(q) = sum q^{2n^2+2n}/(q;q^2)_{n+1}."""
    F0 = [0] * M
    F1 = [0] * M
    inv = [0] * M
    inv[0] = 1
    for n in range(M):
        e0 = 2 * n * n
        e1 = 2 * n * n + 2 * n
        if e0 >= M:
            break
        for k in range(M - e0):
            F0[k + e0] += inv[k]
        # multiply inv by 1/(1 - q^{2n+1})
        s = 2 * n + 1
        for k in range(s, M):
            inv[k] += inv[k - s]
        if e1 < M:
            for k in range(M - e1):
                F1[k + e1] += inv[k]
    return F0, F1


def compute_BLR_F1_F3(N):
    """BLR k=1 series (docs/blr-components-theorems-v1.md §0.1):
    F1(1,1;q) = sum_{n>=0} (-1)^n q^{n(n+1)/2} (q)_n,
    F3(1,1;q) = sum_{n>=1} (-1)^n q^{n(n+1)/2} (q)_{n-1}.
    """
    F1 = [0] * N
    F3 = [0] * N
    p = [0] * N
    p[0] = 1
    for n in range(N):
        e1 = n * (n + 1) // 2
        e3 = (n + 1) * (n + 2) // 2
        if e1 >= N:
            break
        sgn = -1 if (n & 1) else 1
        for k in range(N - e1):
            F1[k + e1] += sgn * p[k]
        if e3 < N:
            for k in range(N - e3):
                F3[k + e3] -= sgn * p[k]  # (-1)^{n+1} = -sgn
        s = n + 1
        for k in range(N - 1, s - 1, -1):
            p[k] -= p[k - s]
    return F1, F3


def compute_A_B_arrays(N):
    """Count fundamental-domain orbits 15y^2 - x^2 = D, y > 0, 0 < x < 3y."""
    A0 = [0] * N
    B0 = [0] * N
    A1 = [0] * N
    B1 = [0] * N
    maxD = 60 * N + 20
    for y in range(1, isqrt(maxD // 6) + 2):
        y2_15 = 15 * y * y
        for x in range(1, 3 * y):
            D = y2_15 - x * x
            if 0 < D < maxD:
                r60 = D % 60
                if r60 == 59:
                    n = (D + 1) // 60
                    if n < N:
                        if (x % 30) in (1, 4, 26, 29):
                            A0[n] += 1
                        else:
                            B0[n] += 1
                elif r60 == 11:
                    n = (D - 11) // 60
                    if n < N:
                        if (x % 30) in (2, 7, 23, 28):
                            A1[n] += 1
                        else:
                            B1[n] += 1
    return A0, B0, A1, B1


def hurwitz_tables_mod60(N):
    """Fast exact Hurwitz class numbers H(60n - 1) for 1 <= n < N and H(60n + 11) for 0 <= n < N."""
    H0 = [0] * N  # H(60n - 1)
    H1 = [0] * N  # H(60n + 11)
    maxD = 60 * N + 20
    # Precompute valid c mod 15 for each (a mod 15, b mod 15) giving 4ac - b^2 == 14 or 11 mod 15
    valid_c = {}
    for am in range(15):
        for bm in range(15):
            r0 = [cm for cm in range(15) if (4 * am * cm - bm * bm) % 15 == 14]
            r1 = [cm for cm in range(15) if (4 * am * cm - bm * bm) % 15 == 11]
            valid_c[(am, bm)] = (r0, r1)

    bmax = isqrt(maxD // 3) + 1
    for b in range(1, bmax + 1, 2):
        b2 = b * b
        bm = b % 15
        amax = isqrt((maxD + b2) // 4)
        for a in range(b, amax + 1):
            r0, r1 = valid_c[(a % 15, bm)]
            if not r0 and not r1:
                continue
            a4 = 4 * a
            cmax = (maxD + b2 - 1) // a4
            for cm in r0:
                c_start = a + ((cm - a) % 15)
                for c in range(c_start, cmax + 1, 15):
                    D = a4 * c - b2
                    n = (D + 1) // 60
                    if n < N:
                        H0[n] += 1 if (a == b or a == c) else 2
            for cm in r1:
                c_start = a + ((cm - a) % 15)
                for c in range(c_start, cmax + 1, 15):
                    D = a4 * c - b2
                    n = (D - 11) // 60
                    if n < N:
                        H1[n] += 1 if (a == b or a == c) else 2
    return H0, H1


def chi15(p):
    r = p % 60
    if r in (1, 7, 11, 17, 43, 49, 53, 59):
        return 1
    if r in (13, 19, 23, 29, 31, 37, 41, 47):
        return -1
    return 0


def R_divisor_sum(D):
    """(1/2) * sum_{d | D} (15/d) via factorization."""
    prod = 1
    for p, e in factorint(D).items():
        c = chi15(p)
        if c == -1:
            if e & 1:
                return 0
        elif c == 1:
            prod *= (e + 1)
    assert prod % 2 == 0
    return prod // 2


# =====================================================================
# CHECK 1: Exact reduction f0(2m+1) = psi0(2m+1), f1(2m) = psi1(2m)
# =====================================================================
N1 = 1000
psi0_1, psi1_1 = compute_psi_mod(N1, mod=None)
f0_1, f1_1 = compute_f0_f1(N1)
m1_f0 = sum(1 for n in range(1, N1, 2) if f0_1[n] != psi0_1[n])
m1_f1 = sum(1 for n in range(0, N1, 2) if f1_1[n] != psi1_1[n])
print(f"[Check 1] Exact f0(2m+1) == psi0(2m+1) (n<{N1}): mismatches = {m1_f0}")
print(f"[Check 1] Exact f1(2m)   == psi1(2m)   (n<{N1}): mismatches = {m1_f1}")
assert m1_f0 == 0 and m1_f1 == 0

# =====================================================================
# CHECK 2: Lemma P311(a) — modular-half mod-4 theta-product identities
# =====================================================================
M2 = 500
q1 = eta_prod(1, M2)
j210 = J_ab(2, 10, M2)
j410 = J_ab(4, 10, M2)
th4 = theta4(M2)
S0 = mul(mul(q1, j210, M2), th4, M2)
S1 = mul(mul(q1, j410, M2), th4, M2)
m2_0 = sum(1 for m in range(M2) if (psi0_1[2 * m + 1] - S0[m]) % 4 != 0)
m2_1 = sum(1 for m in range(M2) if (psi1_1[2 * m] - S1[m]) % 4 != 0)
print(f"[Check 2] psi0(2m+1) == [(q)_inf J_{{2,10}} theta4] (mod 4, m<{M2}): mismatches = {m2_0}")
print(f"[Check 2] psi1(2m)   == [(q)_inf J_{{4,10}} theta4] (mod 4, m<{M2}): mismatches = {m2_1}")
assert m2_0 == 0 and m2_1 == 0

# =====================================================================
# CHECK 3: Lemma P311(b) — exact 5a^2 - 6b^2 Hecke-Rogers for theta4*(F0-1), theta4*F1
# =====================================================================
M3 = 500
F0_mock, F1_mock = compute_F0_F1_mock(M3)
F0_m1 = F0_mock[:]
F0_m1[0] -= 1
lhs_F0 = mul(th4, F0_m1, M3)
lhs_F1 = mul(th4, F1_mock, M3)

# Verify exact even/odd dissection psi0(2m) = F0(m) - delta_{m,0}, psi1(2m+1) = F1(m)
assert all(psi0_1[2 * m] == F0_m1[m] for m in range(M3))
assert all(psi1_1[2 * m + 1] == F1_mock[m] for m in range(M3))


def chi_m3(a):
    r = a % 3
    return 1 if r == 1 else (-1 if r == 2 else 0)


def chi_20(b):
    r = b % 20
    if r in (1, 3, 17, 19):
        return 1
    if r in (7, 9, 11, 13):
        return -1
    return 0


rhs_F0 = [0] * M3
rhs_F1 = [0] * M3
max_val = 120 * M3 + 100
# Since 6b < 5a => 5a^2 - 6b^2 > 5a^2 - (25/6)a^2 = (5/6)a^2 => a < sqrt(6/5 * max_val)
amax3 = isqrt(6 * max_val // 5) + 5
for a in range(1, amax3, 2):
    ca = chi_m3(a)
    if ca == 0:
        continue
    a2_5 = 5 * a * a
    bmax = (5 * a - 1) // 6
    for b in range(1, bmax + 1, 2):
        cb = chi_20(b)
        if cb == 0:
            continue
        val = a2_5 - 6 * b * b
        if val >= max_val:
            continue
        r5 = b % 5
        if r5 in (1, 4):
            if (val + 1) % 120 == 0:
                m = (val + 1) // 120
                if 0 <= m < M3:
                    rhs_F0[m] += ca * cb
        elif r5 in (2, 3):
            if (val - 71) % 120 == 0:
                m = (val - 71) // 120
                if 0 <= m < M3:
                    rhs_F1[m] -= ca * cb

m3_0 = sum(1 for m in range(M3) if lhs_F0[m] != rhs_F0[m])
m3_1 = sum(1 for m in range(M3) if lhs_F1[m] != rhs_F1[m])
print(f"[Check 3] Exact theta4*(F0-1) == 5a^2-6b^2 sum (m<{M3}): mismatches = {m3_0}")
print(f"[Check 3] Exact theta4*F1     == 5a^2-6b^2 sum (m<{M3}): mismatches = {m3_1}")
assert m3_0 == 0 and m3_1 == 0

# =====================================================================
# CHECK 4: Lemma P312 — bijection, BLR k=1 Maass forms, and R(D) divisor sum
# =====================================================================
# 4a. Exhaustive residue-class verification of sign rule (-1)^{n+nu} mod 30
for alpha, r60, A_set, B_set in [
    (1, 59, {1, 4, 26, 29}, {11, 14, 16, 19}),
    (3, 11, {2, 7, 23, 28}, {8, 13, 17, 22}),
]:
    seen = {}
    for x in range(30):
        for y in range(60):
            if (15 * y * y - x * x) % 60 != r60:
                continue
            Xt, Yt = 5 * y - x, 3 * y - x
            epsX = 1 if (Xt - alpha) % 10 == 0 else -1
            epsY = 1 if (Yt - 1) % 6 == 0 else -1
            X, Y = epsX * Xt, epsY * Yt
            assert (X - alpha) % 10 == 0 and (Y - 1) % 6 == 0
            sgn = -1 if (((X - alpha) // 10 + (Y - 1) // 6) & 1) else 1
            if x in seen:
                assert seen[x] == sgn
            else:
                seen[x] = sgn
    assert {x for x, s in seen.items() if s == 1} == A_set
    assert {x for x, s in seen.items() if s == -1} == B_set

# 4b. Exact Z[[q]] match to N = 2000 for -F3(1,1;q) and F1(1,1;q), plus R(D)
N4 = 2000
F1_blr, F3_blr = compute_BLR_F1_F3(N4)
A0_4, B0_4, A1_4, B1_4 = compute_A_B_arrays(N4)
m4_F3 = sum(1 for n in range(1, N4) if -F3_blr[n] != A0_4[n] - B0_4[n])
m4_F1 = sum(1 for n in range(0, N4) if F1_blr[n] != A1_4[n] - B1_4[n])
m4_R0 = sum(1 for n in range(1, N4) if A0_4[n] + B0_4[n] != R_divisor_sum(60 * n - 1))
m4_R1 = sum(1 for n in range(0, N4) if A1_4[n] + B1_4[n] != R_divisor_sum(60 * n + 11))
print(f"[Check 4] Exact -F3(1,1;q) == sum(A0-B0)q^n (n<{N4}): mismatches = {m4_F3}")
print(f"[Check 4] Exact +F1(1,1;q) == sum(A1-B1)q^n (n<{N4}): mismatches = {m4_F1}")
print(f"[Check 4] Exact R0(60n-1), R1(60n+11) == (1/2)sum(15/d) (n<{N4}): mismatches = {m4_R0}, {m4_R1}")
assert m4_F3 == 0 and m4_F1 == 0 and m4_R0 == 0 and m4_R1 == 0

# =====================================================================
# CHECK 5: Observation M98 — Master mod-4 congruences (M0)-(M1) to N = 10,000
# =====================================================================
N5 = 10000
psi0_5, psi1_5 = compute_psi_mod(N5, mod=4)
A0_5, B0_5, A1_5, B1_5 = compute_A_B_arrays(N5)
H0_5, H1_5 = hurwitz_tables_mod60(N5)
# Sanity-check fast Hurwitz table on small known values
assert H0_5[1] == 3 and H0_5[2] == 10 and H0_5[3] == 5  # H(59)=3, H(119)=10, H(179)=5
assert H1_5[0] == 1 and H1_5[1] == 7 and H1_5[2] == 5   # H(11)=1, H(71)=7, H(131)=5

m5_0 = sum(1 for n in range(1, N5) if (psi0_5[n] - H0_5[n] - 2 * A0_5[n]) % 4 != 0)
m5_1 = sum(1 for n in range(0, N5) if (psi1_5[n] - H1_5[n] - 2 * B1_5[n]) % 4 != 0)
print(f"[Check 5] (M0) psi0(n) == H(60n-1)  + 2*A0(60n-1)  (mod 4, 1<=n<{N5}): mismatches = {m5_0}")
print(f"[Check 5] (M1) psi1(n) == H(60n+11) + 2*B1(60n+11) (mod 4, 0<=n<{N5}): mismatches = {m5_1}")
assert m5_0 == 0 and m5_1 == 0

# =====================================================================
# CHECK 6: Theorem 246 & Corollary 100 — complete mod-4 classification to n <= 30,000
# =====================================================================
N6 = 30001
psi0_6, psi1_6 = compute_psi_mod(N6, mod=4)
NONPRINC = {7, 17, 43, 53}

m6_class = 0
m6_corA = 0  # p == +-7, +-17 (mod 60), p || D, (D/p|p) = -1 => 0 (mod 4)
m6_corB = 0  # p in {1,13,19,23,29,31,37,41,47,49} (mod 60), p || D, (D/p|p) = +1 => 0 (mod 4)
m6_corC = 0  # p in {11,59} (mod 60), p || D, D/p != sq, (D/p|p) = +1 => 0 (mod 4)
m6_p3 = 0    # any p with v_p(D) == 3 (mod 4) => 0 (mod 4)
counts = {"omega>=3": 0, "2a_0": 0, "2a_2": 0, "2b_0": 0, "2b_2": 0, "1_v3": 0, "1_odd": 0}
cor_hits = {"A": 0, "B": 0, "C": 0, "p3": 0}

for arr, offset, start in [(psi0_6, -1, 1), (psi1_6, 11, 0)]:
    for n in range(start, N6):
        D = 60 * n + offset
        fac = factorint(D)
        odd_p = [(p, e) for p, e in fac.items() if e & 1]
        c = arr[n]

        # Complete classification (Theorem 246)
        if len(odd_p) == 1 and (odd_p[0][1] & 3) == 1:
            counts["1_odd"] += 1
            if (c & 1) != 1:
                m6_class += 1
        else:
            if len(odd_p) >= 3:
                pred = 0
                counts["omega>=3"] += 1
            elif len(odd_p) == 1:
                pred = 0
                counts["1_v3"] += 1
            else:
                (p, ep), (q, eq) = odd_p
                if (ep & 3) == 3 or (eq & 3) == 3:
                    pred = 0
                    counts["2a_0" if (p % 60 in NONPRINC) else "2b_0"] += 1
                else:
                    leg = int(legendre_symbol(p, q))
                    if p % 60 in NONPRINC:
                        pred = 0 if leg == -1 else 2
                        counts["2a_0" if pred == 0 else "2a_2"] += 1
                    else:
                        pred = 0 if leg == 1 else 2
                        counts["2b_0" if pred == 0 else "2b_2"] += 1
            if c != pred:
                m6_class += 1

        # Corollary 100 explicit checks
        if any((e & 3) == 3 for _, e in odd_p):
            cor_hits["p3"] += 1
            if c != 0:
                m6_p3 += 1
        for p, e in odd_p:
            if e != 1:
                continue
            r60 = p % 60
            leg = int(legendre_symbol((D // p) % p, p))
            if r60 in NONPRINC:
                if leg == -1:
                    cor_hits["A"] += 1
                    if c != 0:
                        m6_corA += 1
            elif r60 in (11, 59):
                if leg == 1 and len(odd_p) >= 2:
                    cor_hits["C"] += 1
                    if c != 0:
                        m6_corC += 1
            else:
                if leg == 1:
                    cor_hits["B"] += 1
                    if c != 0:
                        m6_corB += 1

print(f"[Check 6] Complete mod-4 classification (n <= {N6 - 1}, 60,001 values): mismatches = {m6_class}")
print(f"          Case counts: {counts}")
print(f"          Corollary 100 hits/mismatches:")
print(f"            (A) p == +-7,+-17 (mod 60), p||D, (D/p|p)=-1: {cor_hits['A']} hits, {m6_corA} mism")
print(f"            (B) 10 other non-11/59 classes, p||D, (D/p|p)=+1: {cor_hits['B']} hits, {m6_corB} mism")
print(f"            (C) p == 11,59 (mod 60), p||D, D/p!=sq, (D/p|p)=+1: {cor_hits['C']} hits, {m6_corC} mism")
print(f"            (D) any p with v_p(D) == 3 (mod 4): {cor_hits['p3']} hits, {m6_p3} mism")
assert m6_class == 0 and m6_corA == 0 and m6_corB == 0 and m6_corC == 0 and m6_p3 == 0

print(f"\nALL 6 CHECKS PASSED in {time.time() - t0:.2f}s.")
