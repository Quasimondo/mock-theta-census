"""Are the Stokes series W, pW3, F_a, F_b of psi1* (and of f1*) T_min blocks / half-indices? Exact relation search over F_p
(Claude Opus, 1 Dec 2026). Basis (nome p): half-indices R(w; Q) = sum w^n Q^{n^2}/(Q;Q)_n for Q = p, p^2 and w = +-1, +-Q, +-Q^{1/2}
(integer exponents only); dual-frame blocks B(e, s) = sum s^n p^{n(n+e)/2}/(p^2;p^2)_n, e = 1, 3; theta3, theta4 at p, p^2;
with prefactors (p;p)^a (p^2;p^2)^b, a, b in -2..2 and Laurent coefficients of degree <= D."""
import sys, itertools, numpy as np
M = int(sys.argv[1]) if len(sys.argv) > 1 else 400
D = int(sys.argv[2]) if len(sys.argv) > 2 else 2
P = 1000003
def z(): return np.zeros(M + 1, dtype=np.int64)
def one(): a = z(); a[0] = 1; return a
def mul(a, b): return np.convolve(a, b)[:M + 1] % P
def div1(a, e, s):
    b = a.copy()
    for k in range(e, M + 1): b[k] = (b[k] - s*b[k - e]) % P
    return b
def times1(a, e, s):
    b = a.copy(); b[e:] = (b[e:] + s*a[:M + 1 - e]) % P; return b
def inv(a):
    b = z(); b[0] = 1
    for n in range(1, M + 1): b[n] = (-int(np.dot(a[1:n + 1], b[n - 1::-1][:n]))) % P
    return b
def euler(k):
    a = one(); j = 1
    while k*j <= M: a = times1(a, k*j, -1); j += 1
    return a
def nahm(quad2, lin2, c, sgn):                                           # sum sgn^n p^{(quad2 n^2 + lin2 n)/2} / (p^c;p^c)_n
    s = z(); n = 0
    while (quad2*n*n + lin2*n)//2 <= M:
        e2 = quad2*n*n + lin2*n
        if e2 % 2 == 0 and e2 >= 0:
            t = z(); t[e2//2] = sgn**n % P
            for j in range(1, n + 1): t = div1(t, c*j, -1)
            s = (s + t) % P
        n += 1
    return s
def theta(c, sgn):
    a = z(); n = 0
    while c*n*n <= M: a[c*n*n] = (a[c*n*n] + (1 if n == 0 else 2*sgn**n)) % P; n += 1
    return a
import stokes_series as ss
ss.N = M
def nahm_part(e, parity):
    out = z(); n = parity
    while (n*n + e*n)//2 <= M:
        t = z(); t[(n*n + e*n)//2] = 1
        for j in range(1, n + 1): t = div1(t, 2*j, -1)
        out = (out + t) % P; n += 2
    return out
E1, O1, E3, O3 = nahm_part(1, 0), nahm_part(1, 1), nahm_part(3, 0), nahm_part(3, 1)
targets = {}
for nm, f in (('W', lambda: ss.W(1)), ('pW3', lambda: ss.shift(ss.W(3), 1)), ('F_a', lambda: ss.F(2, -1, 0)), ('F_b', lambda: ss.F(2, -3, 1))):
    targets[nm] = np.array([x % P for x in f()], dtype=np.int64)
Wp, pW3 = targets['W'], targets['pW3']
ioddp = one()                                                            # 1/(p;p^2)_inf, the p-part of the prefactor P
for j in range(0, M):
    if 2*j + 1 > M: break
    ioddp = div1(ioddp, 2*j + 1, -1)
SB = (mul(Wp, E3) + mul(pW3, O1)) % P; SS = (mul(Wp, O3) + mul(pW3, E1)) % P
targets = {'Sigma_Sbar/(p;p^2)': mul(SB, ioddp), 'Sigma_S/(p;p^2)': mul(SS, ioddp), 'Sigma_Sbar': SB, 'Sigma_S': SS, 'W': Wp, 'pW3': pW3}
basis = {}
for c in (1, 2):
    for (lin2, lab) in ((0, 'w=1'), (2*c, 'w=Q'), (c, 'w=Q^1/2')):       # R(w;Q): exponent c n^2 + (lin2/2) n
        for sgn in (1, -1):
            basis[f'R({"-" if sgn < 0 else ""}{lab}; p^{c})'] = nahm(2*c, lin2, c, sgn)
for e in (1, 3):
    for sgn in (1, -1):
        basis[f'B(e={e},{sgn:+d})'] = nahm(1, e, 2, sgn)
for c in (1, 2):
    basis[f'theta3(p^{c})'] = theta(c, 1); basis[f'theta4(p^{c})'] = theta(c, -1)
basis['1'] = one()
def shifted(a, k): b = z(); b[k:] = a[:M + 1 - k]; return b
def rank_mod(cols):
    A = np.array(cols, dtype=np.int64).T % P; r = 0; nr, nc = A.shape
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i, c]), None)
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]; A[r] = (A[r]*pow(int(A[r, c]), P - 2, P)) % P
        for i in np.nonzero(A[:, c])[0]:
            if i != r: A[i] = (A[i] - A[i, c]*A[r]) % P
        r += 1
    return r
colsB = [shifted(v, k) for v in basis.values() for k in range(2*D + 1)]
rB = rank_mod(colsB)
print(f'M = {M}, D = {D}: basis of {len(basis)} series ({len(colsB)} columns, rank {rB}): {list(basis)}')
e1, e2 = euler(1), euler(2); ie1, ie2 = inv(e1), inv(e2)
def pw(a, ia, k):
    r = one()
    for _ in range(abs(k)): r = mul(r, a if k > 0 else ia)
    return r
hits = []
for nm, T in targets.items():
    for a, b in itertools.product(range(-2, 3), repeat=2):
        TT = mul(mul(T, pw(e1, ie1, a)), pw(e2, ie2, b))
        cols = colsB + [shifted(TT, k) for k in range(2*D + 1)]
        if rank_mod(cols) < rB + 2*D + 1: hits.append((nm, a, b))
print('relations (target, a, b):', hits if hits else 'none')
# pairwise: are the four Stokes series related among themselves?
cols = [shifted(T, k) for T in targets.values() for k in range(2*D + 1)]
print('the Stokes series with Laurent coefficients: rank', rank_mod(cols), 'of', len(cols))
