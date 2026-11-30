"""The exact search of gz_descendants.py widened to descendants with half-integer shift at nome q^2:
B = G_j^(lam)(q^2) for lam in {0, 1/2, 1, 3/2} (by the recursion y_{lam+1} - (2 - q^lam) y_lam + y_{lam-1} = 0 these span all
lam in Z/2 over Laurent polynomials), plus G_j^(0), G_j^(1) at q. Rationale (knot/README.md, m003 section): m003 and 4_1 have
equivalent edge equations, so they can differ only in the peripheral insertions q^{lam n}; at nome q^2 an integer series needs
2 lam in Z. G_1^(lam) carries 2 lam + E_1 + 2 sum (1+q^j)/(1-q^j). (Claude Opus, 30 Nov 2026.)"""
import sys, itertools
import numpy as np
M = int(sys.argv[1]) if len(sys.argv) > 1 else 900
D = int(sys.argv[2]) if len(sys.argv) > 2 else 3
src = open('gz_descendants.py').read()
sys.argv = ['x', str(M), str(D)]
exec(src.split('def rank_mod')[0])
exec('def rank_mod' + src.split('def rank_mod')[1].split('p = PR')[0])
p = PR[0]
basis, targets, (e1, e2, e4, ie1, ie2, ie4, pw, mul), G = run(p)
def one():
    a = np.zeros(M + 1, dtype=np.int64); a[0] = 1; return a
def div1(a, e, s):
    b = a.copy()
    for k in range(e, M + 1): b[k] = (b[k] - s*b[k - e]) % p
    return b
E1sq = one().copy()                                                      # E_1(q^2) = 1 - 4 sum d(n) q^{2n}
for n in range(1, M//2 + 1): E1sq[2*n::2*n] = (E1sq[2*n::2*n] - 4) % p
def Gsq(j, twolam):                                                      # G_j^(lam)(q^2), lam = twolam/2, as a series in q
    s = np.zeros(M + 1, dtype=np.int64); n = 0
    R = E1sq.copy(); R[0] = (R[0] + twolam) % p                          # 2 lam + E1(q^2) + 2 sum_{i<=n} (1+q^{2i})/(1-q^{2i})
    while n*(n + 1) + twolam*n <= M:
        if n >= 1:
            t = one(); t[2*n::2*n] = 2; R = (R + 2*t) % p
        e = n*(n + 1) + twolam*n
        term = np.zeros(M + 1, dtype=np.int64); term[e] = (-1)**n % p
        for i in range(1, n + 1): term = div1(div1(term, 2*i, -1), 2*i, -1)
        if j == 1: term = mul(term, R)
        s = (s + term) % p; n += 1
    return s
# control: the integer-lam entries agree with the stretched ones of gz_descendants
print('control G_j^(0), G_j^(1) at q^2 agree with gz_descendants:', all(np.array_equal(Gsq(j, 2*m), basis[f'G{j}^({m})(q^2)']) for j in (0, 1) for m in (0, 1)))
two = one()*0; two[0] = 2
lamser = {tl: (Gsq(0, tl), Gsq(1, tl)) for tl in (-1, 1, 3)}
qhalf = lambda tl: (lambda a: (a.__setitem__(tl, 1) if tl <= M else None, a)[1])(np.zeros(M + 1, dtype=np.int64))   # q^{2 * lam} = q^{tl}
for j in (0, 1):
    ok = np.array_equal(lamser[3][j], (mul((2*one() - qhalf(1)) % p, lamser[1][j]) - lamser[-1][j]) % p)
    print(f'control: recursion at lam = 1/2 (q^2 nome) for j = {j}:', ok)
B2 = {f'G{j}^({tl}/2)(q^2)': lamser[tl][j] for j in (0, 1) for tl in (1, 3)}
allbasis = dict(basis); allbasis.update(B2)
cols_B = [shifted(v, k) for v in allbasis.values() for k in range(2*D + 1)]
rB = rank_mod(cols_B, p)
print(f'M = {M}, D = {D}: basis {list(allbasis)}; {len(cols_B)} columns, rank {rB}')
hits = []
for name, T in targets.items():
    for a, b, c in itertools.product(range(-2, 3), repeat=3):
        TT = mul(mul(mul(T, pw(e1, ie1, a)), pw(e2, ie2, b)), pw(e4, ie4, c))
        cols = cols_B + [shifted(TT, k) for k in range(2*D + 1)]
        r = rank_mod(cols, p)
        if r < len(cols): hits.append((name, a, b, c, len(cols) - r))
print('relations found (target, a, b, c, nullity):', hits if hits else 'none')
print(f'(prefactor (q;q)^a (q^2;q^2)^b (q^4;q^4)^c, a, b, c in -2..2; mod {p})')
