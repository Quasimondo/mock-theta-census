"""Do the bounded (and mock) rank-2 sums reduce to known q-series? (Claude Opus, 1 Dec 2026.)
Known basis K: 1, theta4, the fifth-order psi0, psi1, f0, f1, their sign twists psi0*, psi1*, f0*, f1*, the Rogers-Ramanujan
sign twists R0 = sum (-1)^n q^{n^2}/(q)_n, R1, and theta4*R0, theta4*R1 (v2), the Rogers-Ramanujan G, H.
Test: T = sum_k p_k(q) K_k with Laurent polynomials of degree <= D (exact over F_p on M coefficients)."""
import json, sys, numpy as np, collections
from series2 import run, P
M = int(sys.argv[1]) if len(sys.argv) > 1 else 400
D = int(sys.argv[2]) if len(sys.argv) > 2 else 2
R = {r['id']: r for r in json.load(open('cands2.json'))}
import os
rep = json.load(open('results/report2.json' if os.path.exists('results/report2.json') else 'report2.json')); qt = sorted(r['id'] for k in ('quantum type', 'mock') for r in rep[k])   # bounded and mock (mixed E/Q)
S, mul, div1, times1, one = run(M + 2*D)
MM = M + 2*D
def sg(a): return [int(x) if x < P//2 else int(x) - P for x in a]
def norm(c):
    c = c[1:]
    while c and c[0] == 0: c = c[1:]
    if c and c[0] < 0: c = [-x for x in c]
    return c
ser = {i: S(R[i]) for i in qt}
bad = [i for i in qt if norm(sg(ser[i][:40]))[:15] != R[i]['coeffs'][:15]]
print(f'normalized coefficients agree with the catalog (whose canonical form also identifies q -> -q) for {len(qt) - len(bad)} of {len(qt)} (disagree: {bad[:10]})')
# known series
def single(expo, f, sgn=1, shift=0):                                  # sum_{n>=0} sgn^n q^{expo(n)} f(n)
    s = np.zeros(MM + 1, dtype=np.int64); n = 0
    while expo(n) <= MM + 5 and n < 400:
        if expo(n) <= MM:
            t = np.zeros(MM + 1, dtype=np.int64); t[expo(n)] = sgn**n % P
            s = (s + f(n, t)) % P
        n += 1
    return s
def poch(kind):
    def f(n, t):
        for j in range(1, n + 1):
            t = times1(t, j, 1) if kind == '(-q)' else (div1(t, j, 1) if kind == '1/(-q)' else div1(t, j, -1))
        return t
    return f
K = {}
K['1'] = one[:MM + 1].copy()
th4 = np.zeros(MM + 1, dtype=np.int64); n = 0
while n*n <= MM: th4[n*n] = (th4[n*n] + (1 if n == 0 else 2*(-1)**n)) % P; n += 1
K['theta4'] = th4
for tw in (1, -1):
    t = '' if tw == 1 else '*'
    K['psi1' + t] = single(lambda n: (n + 1)*(n + 2)//2 - 1, poch('(-q)'), tw)        # psi1/q style: sum q^{n(n+1)/2}(-q;q)_n
    K['psi0' + t] = single(lambda n: (n + 1)*(n + 2)//2, poch('(-q)'), tw)
    K['f0' + t] = single(lambda n: n*n, poch('1/(-q)'), tw)
    K['f1' + t] = single(lambda n: n*n + n, poch('1/(-q)'), tw)
K['R0'] = single(lambda n: n*n, poch('1/(q)'), -1); K['R1'] = single(lambda n: n*n + n, poch('1/(q)'), -1)
K['G'] = single(lambda n: n*n, poch('1/(q)'), 1); K['H'] = single(lambda n: n*n + n, poch('1/(q)'), 1)
K['th4R0'] = mul(th4, K['R0'])[:MM + 1]; K['th4R1'] = mul(th4, K['R1'])[:MM + 1]
# check v2's identity 2 psi0* = f0* - theta4 R0 in these normalisations (psi0* here = sum (-1)^n q^{(n+1)(n+2)/2}(-q)_n)
for nm in list(K):
    if nm != '1': K[nm + '(-q)'] = np.array([(x*(-1)**k) % P for k, x in enumerate(K[nm])], dtype=np.int64)
print('v2 identity 2psi0* = f0* - th4 R0:', np.array_equal((2*K['psi0*']) % P, (K['f0*'] - K['th4R0']) % P))
def shifted(a, k):
    b = np.zeros(MM + 1, dtype=np.int64); b[k:] = a[:MM + 1 - k]; return b
def rank_mod(cols):
    A = np.array(cols, dtype=np.int64).T[:M + 1] % P; r = 0; nr, nc = A.shape
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i, c]), None)
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]; A[r] = (A[r]*pow(int(A[r, c]), P - 2, P)) % P
        for i in np.nonzero(A[:, c])[0]:
            if i != r: A[i] = (A[i] - A[i, c]*A[r]) % P
        r += 1
    return r
colsK = [shifted(v, k) for v in K.values() for k in range(2*D + 1)]
rK = rank_mod(colsK); print(f'known basis {list(K)}: {len(colsK)} columns, rank {rK}')
hits = []
for i in qt:
    cols = colsK + [shifted(ser[i][:MM + 1], k) for k in range(2*D + 1)]
    if rank_mod(cols) < rK + 2*D + 1: hits.append(i)
print(f'reducible to the known basis (degree <= {D}, {M} coefficients): {len(hits)} of {len(qt)}')
print('  ', [(i, R[i]['label']) for i in hits[:40]])
rest = [i for i in qt if i not in hits]
r_all = rank_mod([ser[i][:MM + 1] for i in rest])
print(f'the other {len(rest)}: rank of their span (constant coefficients) = {r_all}')
r_all2 = rank_mod(colsK + [ser[i][:MM + 1] for i in rest])
print(f'   together with the known basis: rank {r_all2} (basis alone {rK}); so {r_all2 - rK} independent new directions')
json.dump(dict(hits=hits, rest=rest), open('reduce_out.json', 'w'))
