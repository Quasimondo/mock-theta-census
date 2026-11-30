"""Is psi1* (or psi0*) in the span of the 4_1 descendant q-series of Garoufalidis-Zagier, "Knots and their related
q-series", SIGMA 19 (2023) 082, Section 4.1 (G_0^(m), G_1^(m))? Linear algebra over F_p on power series to order M:
relations  p_0(q) * T(q) = sum_k p_k(q) * B_k(q^s)  with Laurent polynomial coefficients of degree <= D,
T = psi* times a prefactor (q;q)^a (q^2;q^2)^b (q^4;q^4)^c, B_k = G_j^(m)(q^s), j = 0,1, m = 0,1, s = 1,2.
(Claude Opus, 30 Nov 2026.)"""
import sys, itertools
import numpy as np
M = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
D = int(sys.argv[2]) if len(sys.argv) > 2 else 4
PR = [1000003, 999983]
def run(p):
    def mul(a, b): return np.convolve(a, b)[:M + 1] % p
    def one():
        a = np.zeros(M + 1, dtype=np.int64); a[0] = 1; return a
    def div1(a, e, s):                                                   # a/(1 + s q^e)
        b = a.copy()
        for k in range(e, M + 1): b[k] = (b[k] - s*b[k - e]) % p
        return b
    def times1(a, e, s):
        b = a.copy(); b[e:] = (b[e:] + s*a[:M + 1 - e]) % p; return b
    def inv(a):                                                          # a[0] = 1
        b = np.zeros(M + 1, dtype=np.int64); b[0] = 1
        for n in range(1, M + 1): b[n] = (-int(np.dot(a[1:n + 1] % p, b[n - 1::-1][:n] % p))) % p
        return b
    def euler(k):                                                        # (q^k;q^k)_inf
        a = one(); j = 1
        while k*j <= M: a = times1(a, k*j, -1); j += 1
        return a
    def stretch(a, s):
        b = np.zeros(M + 1, dtype=np.int64); b[::s] = a[:M//s + 1]; return b
    E1 = one().copy()                                                    # 1 - 4 sum d(n) q^n
    for n in range(1, M + 1): E1[n::n] = (E1[n::n] - 4) % p
    def G(j, m):
        s = np.zeros(M + 1, dtype=np.int64); n = 0
        R = E1.copy(); R[0] = (R[0] + 2*m) % p                           # 2m + E1 + 2 sum_{i<=n} (1+q^i)/(1-q^i); 2m only in the constant term
        while n*(n + 1)//2 + m*n <= M:
            if n >= 1:
                t = one(); t[n::n] = 2 % p                               # (1+q^n)/(1-q^n) = 1 + 2 sum_k q^{nk}
                R = (R + 2*t) % p
            e = n*(n + 1)//2 + m*n
            term = np.zeros(M + 1, dtype=np.int64); term[e] = (-1)**n % p
            for i in range(1, n + 1): term = div1(div1(term, i, -1), i, -1)   # /(q;q)_n^2
            if j == 1: term = mul(term, R)
            s = (s + term) % p; n += 1
        return s
    def psistar(shift):                                                  # sum (-1)^n q^{(n+shift)(n+shift+1)/2} (-q;q)_n
        s = np.zeros(M + 1, dtype=np.int64); n = 0
        while (n + shift)*(n + shift + 1)//2 <= M:
            t = np.zeros(M + 1, dtype=np.int64); t[(n + shift)*(n + shift + 1)//2] = (-1)**n % p
            for i in range(1, n + 1): t = times1(t, i, 1)
            s = (s + t) % p; n += 1
        return s
    basis = {}
    for j, m, sc in itertools.product((0, 1), (0, 1), (1, 2)):
        g = G(j, m); basis[f'G{j}^({m})(q^{sc})'] = g if sc == 1 else stretch(g, sc)
    e1, e2, e4 = euler(1), euler(2), euler(4)
    ie1, ie2, ie4 = inv(e1), inv(e2), inv(e4)
    def pw(a, ia, k):
        r = one()
        for _ in range(abs(k)): r = mul(r, a if k > 0 else ia)
        return r
    def fstar(e2, e1):                                                   # sum (-1)^n q^{e2 n^2 + e1 n}/(-q;q)_n
        s = np.zeros(M + 1, dtype=np.int64); n = 0
        while e2*n*n + e1*n <= M:
            t = np.zeros(M + 1, dtype=np.int64); t[e2*n*n + e1*n] = (-1)**n % p
            for i in range(1, n + 1): t = div1(t, i, 1)
            s = (s + t) % p; n += 1
        return s
    targets = {'psi1*': psistar(0), 'psi0*': psistar(1), 'f1*': fstar(1, 1), 'f0*': fstar(1, 0)}
    return basis, targets, (e1, e2, e4, ie1, ie2, ie4, pw, mul), G
def rank_mod(cols, p):
    A = np.array(cols, dtype=np.int64).T % p                             # rows: coefficients, cols: series
    A = A[: A.shape[0]].copy(); r = 0; nr, nc = A.shape
    for c in range(nc):
        piv = None
        for i in range(r, nr):
            if A[i, c]: piv = i; break
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r]*pow(int(A[r, c]), p - 2, p)) % p
        nz = np.nonzero(A[:, c])[0]
        for i in nz:
            if i != r: A[i] = (A[i] - A[i, c]*A[r]) % p
        r += 1
    return r
def shifted(a, k):                                                       # q^k a, k >= 0, truncated
    b = np.zeros_like(a); b[k:] = a[:len(a) - k]; return b
p = PR[int(sys.argv[3]) if len(sys.argv) > 3 else 0]
basis, targets, (e1, e2, e4, ie1, ie2, ie4, pw, mul), G = run(p)
cols_B = [shifted(v, k) for v in basis.values() for k in range(2*D + 1)]
rB = rank_mod(cols_B, p)
print(f'M = {M}, D = {D}: basis {list(basis)}; {len(cols_B)} columns, rank {rB} (independent: {rB == len(cols_B)})')
hits = []
for name, T in targets.items():
    for a, b, c in itertools.product(range(-2, 3), repeat=3):
        TT = mul(mul(mul(T, pw(e1, ie1, a)), pw(e2, ie2, b)), pw(e4, ie4, c))
        cols = cols_B + [shifted(TT, k) for k in range(2*D + 1)]
        r = rank_mod(cols, p)
        if r < len(cols): hits.append((name, a, b, c, len(cols) - r))
print('relations found (target, a, b, c, nullity):', hits if hits else 'none')
print(f'(prefactor (q;q)^a (q^2;q^2)^b (q^4;q^4)^c, a, b, c in -2..2; checked mod {p})')
