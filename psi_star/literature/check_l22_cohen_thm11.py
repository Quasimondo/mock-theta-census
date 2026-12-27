"""L22: Cohen, Invent. Math. 91 (1988), Theorem 1.1 (p. 410, page image), checked by enumeration.

chi_1((alpha)), alpha = x + y sqrt6, (alpha) coprime to 6:
   i^{y x^{-1}} (12/x)      if y even,     i^{y x^{-1} + 1} (12/x)   if y odd,
reading x^{-1} as the inverse of x mod 4 (x is odd); the alternative reading i^{yx-1} is tested too.
(4): phi(q) = sum_a chi_1(a) q^{Na/24};  (3): phi(q) = q^{1/24} sigma(q) + q^{-1/24} sigma*(q) = sum_{n = 1 (24)} T(n) q^{|n|/24}.
Checks: chi_1 well defined (invariant under alpha -> -alpha, alpha -> eps*alpha, eps = 5 + 2 sqrt6);
values +-1; sum over ideals of norm m equals [q^k] sigma (m = 24k+1), [q^k] sigma* (m = 24k-1), 0 otherwise.
"""
from math import isqrt
from sympy import jacobi_symbol

def kron12(x):            # Kronecker (12/x) for odd x coprime to 3: depends on x mod 12
    return {1: 1, 11: 1, 5: -1, 7: -1}[x % 12]

def chi(x, y, reading):
    if x % 2 == 0 or x % 3 == 0: return 0
    xinv = x % 4                                    # x^{-1} = x mod 4
    if reading == 'inverse':
        e = y * xinv + (0 if y % 2 == 0 else 1)
    else:                                           # 'minus one': i^{yx - 1} (+1 if y odd)
        e = y * x - 1 + (0 if y % 2 == 0 else 1)
    return [1, 1j, -1, -1j][e % 4] * kron12(x)

def mul_eps(x, y): return 5*x + 12*y, 2*x + 5*y      # (x + y s6)(5 + 2 s6)

K = 60                                              # coefficients q^0 .. q^K
M = 24*K + 1
# q-series sigma and sigma* to order K (exact integers)
def times_1_minus_qk(poly, k):                      # poly * (1 - q^k), truncated at q^K
    out = poly[:]
    for i in range(K+1-k): out[i+k] -= poly[i]
    return out
def series_sigma():                                 # 1 + sum_n (-1)^n q^{n+1} (q;q)_n
    s = [0]*(K+1); s[0] = 1; poly = [1] + [0]*K
    for n in range(0, K):
        if n > 0: poly = times_1_minus_qk(poly, n)
        for i in range(K+1-(n+1)): s[i+n+1] += (-1)**n * poly[i]
    return s
def series_sigma_star():                            # -2 sum_n q^{n+1} (q^2;q^2)_n
    s = [0]*(K+1); poly = [1] + [0]*K
    for n in range(0, K):
        if n > 0: poly = times_1_minus_qk(poly, 2*n)
        for i in range(K+1-(n+1)): s[i+n+1] += -2 * poly[i]
    return s
sig, sigs = series_sigma(), series_sigma_star()

for reading in ['inverse', 'minus one']:
    # well-definedness and values on a box
    bad_val = bad_inv = 0
    for x in range(-60, 61):
        for y in range(-25, 26):
            c = chi(x, y, reading)
            if c == 0: continue
            if c not in (1, -1): bad_val += 1
            if chi(-x, -y, reading) != c: bad_inv += 1
            if chi(*mul_eps(x, y), reading) != c: bad_inv += 1
    # one generator per ideal: alpha > 0 with 1 <= alpha/|alpha'| < eps^2  (eps^2 = 49 + 20 sqrt6)
    import math
    s6 = math.sqrt(6); E2 = (5 + 2*s6)**2
    tot = {}
    Y = isqrt(M) + 1
    for y in range(-4*Y, 4*Y+1):
        for x in range(-int(10*math.sqrt(M))-50, int(10*math.sqrt(M))+51):
            m = abs(x*x - 6*y*y)
            if m == 0 or m > M: continue
            a, ab = x + y*s6, x - y*s6
            if a <= 0: continue
            r = a/abs(ab)
            if not (1 - 1e-12 <= r < E2 * (1 - 1e-12)): continue
            c = chi(x, y, reading)
            if c: tot[m] = tot.get(m, 0) + c
    ok = True
    for m in range(1, M+1):
        want = sig[(m-1)//24] if m % 24 == 1 else (sigs[(m+1)//24] if m % 24 == 23 else 0)
        if tot.get(m, 0) != want: ok = False; first = (m, tot.get(m, 0), want); break
    print(f"reading {reading!r}: values not +-1: {bad_val}; invariance failures: {bad_inv}; "
          f"(4) vs sigma, sigma* up to norm {M}: {'ALL MATCH' if ok else 'MISMATCH at (m, got, want) = ' + str(first)}")
print('sigma :', sig[:12]); print('sigma*:', sigs[:12])
