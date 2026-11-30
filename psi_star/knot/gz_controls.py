"""Controls for gz_descendants.py (Claude Opus, 30 Nov 2026): the series against the coefficients printed in
Garoufalidis-Zagier (2.4), (2.9), (2.13); the recursion (4.1); det w_0 = 2; and that the relation search finds the
known relations G^(2) = (2 - q^1) G^(1) - G^(0), at q and at q^2."""
import sys; sys.argv = ['x', '300', '2']
src = open('gz_descendants.py').read()
exec(src.split('def rank_mod')[0])
exec('def rank_mod' + src.split('def rank_mod')[1].split('p = PR[0]')[0])
import numpy as np
p = PR[0]
basis, targets, (e1, e2, e4, ie1, ie2, ie4, pw, mul), G = run(p)
def signed(a, n=12): return [int(x) if x < p//2 else int(x) - p for x in a[:n]]
g = {(j, m): G(j, m) for j in (0, 1) for m in (0, 1, 2)}
print('G0 =', signed(g[0, 0], 8), '  paper (2.4): 1 -1 -2 -2 -2 0 1')
print('G1 =', signed(g[1, 0], 9), '  paper (2.9): 1 -7 -14 -8 -2 30 43 95 109')
print('G0*G1 =', signed(mul(g[0, 0], g[1, 0]), 6), '  paper Ind_41: 1 -8 -9 18 46 90')
two_q = np.zeros(M + 1, dtype=np.int64); two_q[0] = 2; two_q[1] = p - 1
for j in (0, 1):
    print(f'recursion (4.1), j = {j}, m = 1: G^(2) = (2 - q) G^(1) - G^(0):', np.array_equal(g[j, 2], (mul(two_q, g[j, 1]) - g[j, 0]) % p))
print('det w_0 = G0^(0) G1^(1) - G1^(0) G0^(1) =', signed((mul(g[0, 0], g[1, 1]) - mul(g[1, 0], g[0, 1])) % p, 6), ' (paper: 2)')
D = 2
cols_B = [shifted(v, k) for v in basis.values() for k in range(2*D + 1)]
for nm, T in (('G0^(2)(q)', g[0, 2]), ('G1^(2)(q^2)', (lambda a: (lambda b: (b.__setitem__(slice(None, None, 2), a[:M//2 + 1]), b)[1])(np.zeros(M + 1, dtype=np.int64)))(g[1, 2]))):
    cols = cols_B + [shifted(T, k) for k in range(2*D + 1)]
    print(f'control: target {nm}: nullity {len(cols) - rank_mod(cols, p)} (expected > 0)')
