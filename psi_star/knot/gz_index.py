"""Do products of the census sign twists give the 4_1 index Ind = G0*G1 (Garoufalidis-Zagier (2.13))?
Relations p0(q) * T1(q) T2(q) * eta-prefactor = p1(q) * Ind(q^s) (+ p2(q) * Ind(q^s') ...) with Laurent polynomials of degree <= D,
over F_p on M coefficients. Also: T1*T2 against G0(q^s)*G0(q^s), G1(q^s)^2 (Claude Opus, 30 Nov 2026)."""
import sys, itertools
import numpy as np
M = int(sys.argv[1]) if len(sys.argv) > 1 else 600
D = int(sys.argv[2]) if len(sys.argv) > 2 else 4
src = open('gz_descendants.py').read()
sys.argv = ['x', str(M), str(D)]
exec(src.split('def rank_mod')[0])
exec('def rank_mod' + src.split('def rank_mod')[1].split('p = PR')[0])
p = PR[0]
basis, targets, (e1, e2, e4, ie1, ie2, ie4, pw, mul), G = run(p)
def stretch(a, s):
    b = np.zeros(M + 1, dtype=np.int64); b[::s] = a[:M//s + 1]; return b
g0, g1 = G(0, 0), G(1, 0)
ind = mul(g0, g1)
right = {}
for s in (1, 2):
    right[f'Ind(q^{s})'] = stretch(ind, s); right[f'G0(q^{s})^2'] = stretch(mul(g0, g0), s); right[f'G1(q^{s})^2'] = stretch(mul(g1, g1), s)
cols_R = [shifted(v, k) for v in right.values() for k in range(2*D + 1)]
print(f'M = {M}, D = {D}; right side {list(right)}: {len(cols_R)} columns, rank {rank_mod(cols_R, p)}')
names = list(targets)
hits = []
for i, j in itertools.combinations_with_replacement(range(len(names)), 2):
    T = mul(targets[names[i]], targets[names[j]])
    for a, b, c in itertools.product(range(-3, 4), range(-3, 4), range(-2, 3)):
        TT = mul(mul(mul(T, pw(e1, ie1, a)), pw(e2, ie2, b)), pw(e4, ie4, c))
        cols = cols_R + [shifted(TT, k) for k in range(2*D + 1)]
        r = rank_mod(cols, p)
        if r < len(cols): hits.append((names[i], names[j], a, b, c, len(cols) - r))
print('relations (T1, T2, a, b, c, nullity):', hits if hits else 'none')
print(f'(prefactor (q;q)^a (q^2;q^2)^b (q^4;q^4)^c, a, b in -3..3, c in -2..2; mod {p})')
