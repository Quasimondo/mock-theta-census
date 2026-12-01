"""The T_min 3D index as a bilinear form in the dual-frame blocks of Theorem I (Claude Opus, 1 Dec 2026).
Motivation: [GGM] (Garoufalidis-Gu-Marino, arXiv:2012.00062), Conj. 3 (c), 4: the Stokes matrix is bilinear in a fundamental
solution of the dual q-difference equation, S+ = W(x^-1; q^-1) W(x; q)^T, and its distinguished entry is the rotated index.
Here: E_e, O_e = even-n, odd-n parts of sum_n p^{(n^2+en)/2}/(p^2;p^2)_n (the p-side of D(+-1/(2b)), e = 1, 3, ...),
and Ind(m, u; x) = sum_e I_Delta(e + m, e; x) u^e, the index of T_min = U(1)_{-3/2} + chiral, with x = p (= q_T^{1/2}).
I_Delta from psi_star/knot/index3d.py (DGG tetrahedron index). Exact over F_p (P = 1000003) to p^M; then exact rational solve.
Usage: python3 index_bilinear.py [M, default 150]"""
import sys, itertools, numpy as np, sympy as sp
M = int(sys.argv[1]) if len(sys.argv) > 1 else 150
src = open('../knot/index3d.py').read().split('def index(')[0].replace('NX = int(sys.argv[2]) if len(sys.argv) > 2 else 40', f'NX = {M + 4*18 + 8}')   # buffer: u = p^k with k up to 4 and |e| <= 18, shift up to 6
g = {}; exec(compile(src, 'index3d', 'exec'), g); IDelta = g['IDelta']
P = 1000003
def z(): return np.zeros(M + 1, dtype=np.int64)
def mul(a, b): return np.convolve(a, b)[:M + 1] % P
def pinv(n, c):
    a = z(); a[0] = 1
    for j in range(1, n + 1):
        for k in range(c*j, M + 1): a[k] = (a[k] + a[k - c*j]) % P
    return a
def blk(e, par):
    s = z(); n = par
    while n <= 80:
        ex = (n*n + e*n)//2
        if 0 <= ex <= M: t = z(); t[ex] = 1; s = (s + mul(t, pinv(n, 2))) % P
        n += 2
    return s
def ind(m, sign, k, shift=0):          # sum_e I_Delta(e+m, e) (sign p^k)^e p^shift
    t = z()
    for e in range(-18, 19):
        for kk, v in IDelta(e + m, e):
            ex = kk + k*e + shift
            if 0 <= ex <= M: t[ex] = (t[ex] + v*sign**e) % P
    return t
sg = lambda a: [int(v) if v < P//2 else int(v) - P for v in a]
B = {f'{"E" if par == 0 else "O"}{e}': blk(e, par) for e in (1, 3) for par in (0, 1)}
names = sorted(B); pairs = list(itertools.combinations_with_replacement(names, 2)); prods = [mul(B[a], B[b]) for a, b in pairs]
print(f'exact to p^{M}; basis: the 10 products of E1, O1, E3, O3')
for sign in (1, -1):
    for k in (0, 1, 2):
        T = ind(0, sign, k)
        A = sp.Matrix([sg([c[i] for c in prods]) for i in range(80)])
        try: sol, _ = A.gauss_jordan_solve(sp.Matrix(sg(T[:80])))
        except ValueError: print(f'Ind(0, u = {sign:+d} p^{k}): no relation   [{sg(T[:12])} ...]'); continue
        full = z()
        for s_, b in zip(sol, prods): full = (full + int(s_)*b) % P
        terms = ' '.join(f'{"+" if s_ > 0 else "-"}{"" if abs(s_) == 1 else abs(s_)}{a}{b}' for s_, (a, b) in zip(sol, pairs) if s_)
        print(f'Ind(0, u = {sign:+d} p^{k}) = {terms}   (holds to p^{M}: {bool(all(full == T))})')
print('direct checks of E_a E_b - O_a O_b against Ind(m, u = -p^k)·p^shift, m in -3..3, k in -3..4, shift in -6..6:')
for a, b in ((1, 1), (1, 3), (3, 3), (3, 5), (1, 5)):
    c = (mul(blk(a, 0), blk(b, 0)) - mul(blk(a, 1), blk(b, 1))) % P
    hits = [(m, k, s) for m in range(-3, 4) for k in range(-3, 5) for s in range(-6, 7) if all(ind(m, -1, k, s) == c)]
    print(f'  E{a}E{b} - O{a}O{b}: (m, k, shift) =', hits if hits else 'none')
# integer (not mod P) check of the three Gram entries, with Python integers
def zi(): return [0]*(M + 1)
def muli(a, b):
    r = zi()
    for i, x in enumerate(a):
        if x:
            for j in range(M + 1 - i): r[i + j] += x*b[j]
    return r
def blki(e, par):
    s = zi(); n = par
    while n <= 80:
        ex = (n*n + e*n)//2
        if 0 <= ex <= M:
            t = zi(); t[ex] = 1
            for j in range(1, n + 1):
                for k in range(2*j, M + 1): t[k] += t[k - 2*j]
            s = [x + y for x, y in zip(s, t)]
        n += 2
    return s
def indi(m, sign, k, shift=0):
    t = zi()
    for e in range(-18, 19):
        for kk, v in IDelta(e + m, e):
            ex = kk + k*e + shift
            if 0 <= ex <= M: t[ex] += v*sign**e
    return t
E1, O1, E3, O3 = blki(1, 0), blki(1, 1), blki(3, 0), blki(3, 1)
g00 = [a - b for a, b in zip(muli(E1, E1), muli(O1, O1))]; g01 = [a - b for a, b in zip(muli(E1, E3), muli(O1, O3))]
g11 = [a - b for a, b in zip(muli(E3, E3), muli(O3, O3))]
print('Gram matrix W J W^T, W = [[E1, O1], [E3, O3]], J = diag(1, -1), integer check to p^%d:' % M)
print('  E1^2 - O1^2 == Ind(0, -1):', g00 == indi(0, -1, 0), '  max |coeff| =', max(map(abs, g00)))
print('  E1E3 - O1O3 == 1:', g01 == [1] + [0]*M)
print('  E3^2 - O3^2 == p^-1 Ind(2, -1):', g11 == indi(2, -1, 0, -1), '  max |coeff| =', max(map(abs, g11)))
print('  first terms: Ind(0,-1) =', g00[:16], '; p^-1 Ind(2,-1) =', g11[:16])
