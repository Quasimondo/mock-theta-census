"""3D index I_T(0,0)(q) of SnapPy triangulations (Dimofte-Gaiotto-Gukov; formula as in Garoufalidis, arXiv:1208.1663,
Def. 2.3, 2.11): I = sum_{k in Z^{N-r}} q^{nu.k/2} prod_j I_Delta(-b_j.k, a_j.k), with A = a - c, B = b - c from the gluing
equations (z'' eliminated by z z' z'' = -1), nu = 2 - sum_j c_ij for edges, one edge equation dropped.
Series in x = q^{1/2}, exact integers. Controls: I_Delta(0,0) = G_0; Garoufalidis-Zagier's rotated Ind_{4_1} = sum I_Delta(k1,k2) I_Delta(k2,k1)
= 1 - 8q - 9q^2 + 18q^3 + 46q^4 + 90q^5 (their (2.13)); m004 against DGG (arXiv:1112.5179, (4.18)) and arXiv:1604.02688:
I_{4_1}(0,0) = 1 - 2q - 3q^2 + 2q^3 + 8q^4 + 18q^5 + 18q^6 + 14q^7 - 12q^8 - 52q^9 - 106q^10.
(Claude Opus, 30 Nov 2026.)"""
import sys, warnings
warnings.filterwarnings('ignore')
import snappy
from functools import lru_cache
NX = int(sys.argv[2]) if len(sys.argv) > 2 else 40                    # order in x = q^{1/2}
def padd(a, b, c=1):
    for k, v in b.items(): a[k] = a.get(k, 0) + c*v
def pmul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= NX: r[i + j] = r.get(i + j, 0) + x*y
    return r
def pmul_to(a, b, top):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= top: r[i + j] = r.get(i + j, 0) + x*y
    return r
@lru_cache(None)
def inv_poch(n, top):                                                    # 1/(q)_n as series in x (even powers), to order top
    s = {0: 1}
    for i in range(1, n + 1):
        s = pmul_to(s, {2*i*k: 1 for k in range(top//(2*i) + 1)}, top)
    return tuple(sorted(s.items()))
@lru_cache(None)
def IDelta(m, e):                                                        # tetrahedron index, series in x, truncated at x^NX
    r = {}; n = max(0, -e)
    while True:
        ex2 = n*(n + 1) - (2*n + e)*m                                    # exponent of x = 2*(n(n+1)/2 - (n + e/2) m)
        lowest = ex2                                                     # the rest of the term has nonnegative exponents
        if n > max(0, -e) + 3 and lowest > NX and n*(n + 1) - (2*n + e)*m > NX: break
        if n > 400: break
        if lowest <= NX:
            top = NX - ex2                                               # expand far enough that the shifted term is exact to x^NX
            t = pmul_to(dict(inv_poch(n, top)), dict(inv_poch(n + e, top)), top)
            padd(r, {k + ex2: v*(-1)**n for k, v in t.items() if k + ex2 <= NX})
        n += 1
    return tuple(sorted((k, v) for k, v in r.items() if v))
def index(name, K=30):
    M = snappy.Manifold(name)
    Gm = M.gluing_equations()
    rows = [[int(Gm[i, j]) for j in range(Gm.shape[1])] for i in range(Gm.shape[0])]
    N = M.num_tetrahedra(); r = M.num_cusps()
    edges = rows[:N]
    use = edges[:N - r]
    # SnapPy orders the columns per tetrahedron: (a_1, b_1, c_1, a_2, b_2, c_2, ...) = exponents of (z_j, z_j', z_j'')
    A = [[row[3*j] - row[3*j + 2] for j in range(N)] for row in use]
    B = [[row[3*j + 1] - row[3*j + 2] for j in range(N)] for row in use]
    nu = [2 - sum(row[3*j + 2] for j in range(N)) for row in use]
    import itertools
    tot = {}
    for k in itertools.product(range(-K, K + 1), repeat=N - r):
        pref = sum(nu[i]*k[i] for i in range(N - r))                     # exponent of x: q^{nu.k/2} = x^{nu.k}
        term = {pref: 1}
        for j in range(N):
            mm = -sum(B[i][j]*k[i] for i in range(N - r)); ee = sum(A[i][j]*k[i] for i in range(N - r))
            term = pmul(term, dict(IDelta(mm, ee)))
            if not term: break
        padd(tot, term)
    return {k: v for k, v in sorted(tot.items()) if v and k <= NX}, (A, B, nu)
if __name__ == '__main__':
    for name in sys.argv[1].split(','):
        s, (A, B, nu) = index(name)
        print(f'{name}: A = {A}, B = {B}, nu = {nu}')
        print('  I(0,0) =', ' '.join((f'{v:+d}q^{k//2}' if k % 2 == 0 else f'{v:+d}q^({k}/2)') for k, v in list(s.items())[:16]))
    import itertools
    tot = {}
    for k1, k2 in itertools.product(range(-12, 13), repeat=2): padd(tot, pmul(dict(IDelta(k1, k2)), dict(IDelta(k2, k1))))
    print('control, GZ rotated Ind_41 =', ' '.join(f'{v:+d}q^{k//2}' for k, v in sorted(tot.items()) if v and k <= 12), '  (paper: 1 -8 -9 18 46 90)')
    tot = {}
    for k in range(-30, 31): padd(tot, pmul(dict(IDelta(-k, -k)), dict(IDelta(-k, -k))))
    print('control, DGG (4.18) I_41(0,0) =', ' '.join(f'{v:+d}q^{k//2}' for k, v in sorted(tot.items()) if v and k <= 20))
