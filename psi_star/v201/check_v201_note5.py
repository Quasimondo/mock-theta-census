"""Check of note 5 of docs/lean-proof-notes-v201.md (the formal proof of Lemma P216 of v201) by the second instance
(Claude Opus, 15 Dec 2026). Exact integer arithmetic in Z[z, 1/z][[s]] truncated at s^D (Q = s^2); own code.
Every step of the note is tested as an identity of coefficients, and Lemma P216 itself."""
from collections import defaultdict
import time
t0 = time.time(); D = 44; ok = True
def mul(a, b):
    r = defaultdict(int)
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            if i + k <= D: r[(i + k, j + l)] += c*d
    return {k: v for k, v in r.items() if v}
def one(): return {(0, 0): 1}
def add(a, b, sgn=1):
    r = defaultdict(int, a)
    for k, v in b.items(): r[k] += sgn*v
    return {k: v for k, v in r.items() if v}
def prod_factor(sdeg, zdeg, sign=-1):       # (1 + sign s^sdeg z^zdeg)
    return {(0, 0): 1, (sdeg, zdeg): sign} if sdeg <= D else one()
def inv_factor(sdeg, zdeg):                 # 1/(1 - s^sdeg z^zdeg), sdeg >= 1
    return {(k*sdeg, k*zdeg): 1 for k in range(D//sdeg + 1)}
# (Q)_inf as a series in s
Qinf = one()
for n in range(1, D//2 + 1): Qinf = mul(Qinf, prod_factor(2*n, 0))
# E = 1/((sz; Q)(s/z; Q)) = prod_k 1/(1 - s^{2k+1} z) 1/(1 - s^{2k+1}/z)
E = one()
for k in range(D//2 + 1):
    E = mul(E, inv_factor(2*k + 1, 1)); E = mul(E, inv_factor(2*k + 1, -1))
# Theta0 = (Q)_inf (z^-2; Q)_inf (Q z^2; Q)_inf
Th0 = dict(Qinf)
for k in range(D//2 + 1):
    Th0 = mul(Th0, prod_factor(2*k, -2)); Th0 = mul(Th0, prod_factor(2*k + 2, 2))
Th = mul(Th0, {(0, 0): 1, (0, 2): -1})                      # Theta = (1 - z^2) Theta0
def gamma(n):
    r = defaultdict(int)
    for b in range(n):
        if 2*b*(n - 1 - b) <= D: r[(2*b*(n - 1 - b), 0)] += 1      # (my slip: a dict comprehension merged equal exponents)
    return dict(r)
def Lof(sz_sign):                                          # L(s z^{+-1}) = sum gamma_n s^n z^{+-n}
    r = {}
    for n in range(1, D + 1):
        for (i, j), c in gamma(n).items():
            if i + n <= D: r[(i + n, sz_sign*n)] = r.get((i + n, sz_sign*n), 0) + c
    return r
F = add(Lof(1), Lof(-1), -1)
# Lemma P216: s (Q)_inf Theta E^2 = (1/z - z) F
lhs = mul({(1, 0): 1}, mul(Qinf, mul(Th, mul(E, E))))
rhs = mul({(0, -1): 1, (0, 1): -1}, F)
diff = {k: v for k, v in add(lhs, rhs, -1).items() if k[0] <= D - 1}
good = not diff; ok &= good
print(f'Lemma P216: s (Q)_inf Theta E^2 = (1/z - z)(L(sz) - L(s/z)) below s^{D}: {good}')
# the coordinates x_N = s^{-N} [z^N]: a series in s with possibly negative powers; represented as dict sdeg -> coeff
def coord(A, N):
    return {i - N: c for (i, j), c in A.items() if j == N}
def smul(a, b, lim):
    r = defaultdict(int)
    for i, c in a.items():
        for k, d in b.items():
            if i + k <= lim: r[i + k] += c*d
    return {k: v for k, v in r.items() if v}
def sadd(a, b, sgn=1):
    r = defaultdict(int, a)
    for k, v in b.items(): r[k] += sgn*v
    return {k: v for k, v in r.items() if v}
def Qp(m): return {2*m: 1}
def eq(a, b, lim): return all(a.get(k, 0) == b.get(k, 0) for k in set(a) | set(b) if k <= lim)
Qi = {i: c for (i, j), c in Qinf.items()}
# 1/(Q)_inf^2 as a series
inv = {0: 1}
for n in range(1, D//2 + 1):
    geo = {2*n*k: 1 for k in range(D//(2*n) + 1)}; inv = smul(smul(inv, geo, D), geo, D)
lim = D//2
# E: eps_n + Q^{n+1} eps_{n+1} = 1/(Q)_inf^2, all n
good = all(eq(sadd(coord(E, n), smul(Qp(n + 1), coord(E, n + 1), D)), inv, lim - abs(n) - 2) for n in range(-8, 9)); ok &= good
print(f'eps_n + Q^(n+1) eps_(n+1) = 1/(Q)_inf^2 for |n| <= 8: {good}')
U = mul(Th0, E)
def tau(N):
    if N % 3 == 2: return {}
    e = N*(N + 2)//3
    return {e: (-1)**(N//3)} if e <= D else {}
good = all(eq(coord(U, M), {k - M: v for k, v in tau(M).items()}, lim) for M in range(-9, 10)); ok &= good
print(f'U = Theta0 E = sum tau(M) z^M (Lemma P123 of v148) for |M| <= 9: {good}')
good = all(eq(coord(U, M), smul(Qp(M - 2), coord(U, M - 3), D), lim) if False else eq(coord(U, M), {k: -v for k, v in smul(Qp(M - 2), coord(U, M - 3), D).items()}, lim) for M in range(-6, 10)); ok &= good
print(f'u_M = -Q^(M-2) u_(M-3) for -6 <= M <= 9: {good}')
su = {}
for M in range(-12, 13): su = sadd(su, coord(U, M))
good = eq(su, {k: 2*v for k, v in Qi.items()}, lim - 4); ok &= good
print(f'sum_M u_M = 2 (Q)_inf (|M| <= 12, below s^{lim - 4}): {good}')
good = all(eq(sadd(coord(mul(U, E), N), {k: -v for k, v in smul(Qp(N - 1), coord(mul(U, E), N - 2), D).items()}), smul({k: 2*v for k, v in Qi.items()}, smul(inv, {0: 1}, D), D), lim - abs(N) - 4) for N in range(-6, 8)); ok &= good
print(f'w_N - Q^(N-1) w_(N-2) = 2/(Q)_inf for -6 <= N <= 7 (W = U E): {good}')
good = all(eq(sadd(coord(F, N + 2), {k: -v for k, v in smul(Qp(N), coord(F, N), D).items()}), {0: 2}, lim - abs(N) - 4) for N in range(-6, 8)); ok &= good
good2 = all(eq(coord(F, -N), {k: -v for k, v in smul(Qp(N), coord(F, N), D).items()}, lim - abs(N) - 4) for N in range(0, 8)); ok &= good2
print(f'phi_(N+2) - Q^N phi_N = 2 for -6 <= N <= 7: {good}; phi_(-N) = -Q^N phi_N for N <= 7: {good2}')
WE = mul(U, E)
good = all(eq({k: v for k, v in coord(WE, -N - 1).items()}, {k: -v for k, v in smul(Qp(N), coord(WE, N - 1), D).items()}, lim - abs(N) - 4) for N in range(0, 8)); ok &= good
print(f'z^2 W(z) = -W(1/z) in the coordinates: w_(-N-1) = -Q^N w_(N-1) for N <= 7: {good}')
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.1f} s)')
