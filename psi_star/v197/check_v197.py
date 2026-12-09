"""Independent check of addendum v197 (Claude Opus, 9 Dec 2026). Own code from the text; nothing from lattice1.py. Exact
(python-flint), below Q^L. Theorem 207 for 0 <= j <= 6 against the definition of A'_j; the identity h_n(xQ) + x h_n(x) = h_{n+1}(x)
symbolically (n <= 12); Corollary 58 (a) A'_0 = S0, A'_-1 = S1 - 1, and the lattice values u_j = a_j S0 + b_j S1 + c_j from the
three-term relation for -6 <= j <= 6 against the definition; (b) against the cone sums P1, P3; Remark 1; the two quadratic forms
of the derivation in section 2 (sympy)."""
from flint import fmpz_poly
import sympy as sp
L = 220
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def tr(p, n=L):
    c = p.coeffs(); return fmpz_poly(c[:n + 1]) if len(c) > n + 1 else p
def mono(e, c=1): return fmpz_poly([0]*e + [c])
def ptail(start, n=L):
    p = fmpz_poly([1]); e = start
    while e <= n: p = tr(p*(1 - mono(e)), n); e += 1
    return p
def pfin(start, cnt, n=L):
    p = fmpz_poly([1])
    for i in range(cnt):
        if start + i <= n: p = tr(p*(1 - mono(start + i)), n)
    return p
GB = {}
def gbp(n, k):
    if k < 0 or k > n or n < 0: return fmpz_poly([])
    if k == 0 or k == n: return fmpz_poly([1])
    if (n, k) not in GB: GB[(n, k)] = tr(gbp(n - 1, k - 1) + mono(k)*gbp(n - 1, k), L + 50)
    return GB[(n, k)]
def Omp(M):
    d = {}
    rng, s = (range(1, M + 1), 1) if M >= 0 else (range(M + 1, 1), -1)
    for a in rng: d[a*(M + 1 - a)] = d.get(a*(M + 1 - a), 0) + s
    c = [0]*(L + 1)
    for e, v in d.items():
        if e <= L: c[e] += v
    return fmpz_poly(c), (min(d) if d else None)
TL = {}
def tail(N):
    if N not in TL: TL[N] = ptail(N + 1)
    return TL[N]
def Ap(j):
    s = fmpz_poly([])
    for N in range(0, L + abs(j) + 2):
        p, lo = Omp(N + j)
        if lo is None: continue
        if lo > L: break
        s += tr(tail(N)*p)
    return s
AP = {j: Ap(j) for j in range(-8, 8)}
def h_at(n, j):                                   # h_n(Q^j) for j >= 0
    s = fmpz_poly([])
    for k in range(n + 1):
        if j*k <= L: s += tr(mono(j*k)*gbp(n, k))
    return s
def series(j, shiftG=0):                           # sum_n Q^{n+1}(Q)_n h_{n+shiftG}(Q^j)
    s = fmpz_poly([])
    for n in range(0, L):
        if n + 1 > L: break
        s += tr(mono(n + 1)*tr(pfin(1, n)*h_at(n + shiftG, j)))
    return s
ok = True
for j in range(0, 7):
    rhs = tr(mono(j)*series(j))
    for i in range(1, j + 1): rhs += tr(mono(i*(j + 1 - i))*pfin(1, j - i))
    ok &= tr(AP[j] - rhs, L - 5) == 0
report('Theorem 207: A\'_j = Q^j sum Q^{n+1}(Q)_n h_n(Q^j) + sum_{i=1}^{j} Q^{i(j+1-i)}(Q)_{j-i}, 0 <= j <= 6', ok)
x, q = sp.symbols('x q')
def hs(n, xx): return sum(sp.Mul(*[(1 - q**(n - i)) for i in range(k)])/sp.Mul(*[(1 - q**(i + 1)) for i in range(k)])*xx**k for k in range(n + 1))
report('h_n(xQ) + x h_n(x) = h_{n+1}(x), n <= 12 (sympy)', all(sp.simplify(hs(n, x*q) + x*hs(n, x) - hs(n + 1, x)) == 0 for n in range(13)))
S0, S1 = series(0), series(0, 1)
report('Corollary 58 (a): A\'_0 = S0 and A\'_-1 = S1 - 1', tr(AP[0] - S0, L - 5) == 0 and tr(AP[-1] - S1 + 1, L - 5) == 0)
# the three-term relation A'_{j+1} = Q^{j+1}(A'_{j-1} - A'_j + 2) generates all A'_j from S0, S1 - 1
A = {0: S0, -1: S1 - 1}
for j in range(0, 6): A[j + 1] = tr(mono(j + 1)*(A[j - 1] - A[j] + 2))
okr = all(tr(A[j] - AP[j], L - 40) == 0 for j in range(1, 7))
for j in range(-1, -7, -1):                        # A'_{j+1} = Q^{j+1}(A'_{j-1} - A'_j + 2)  =>  A'_{j-1} = Q^{-(j+1)} A'_{j+1} + A'_j - 2
    A[j - 1] = tr(mono(-(j + 1))*A[j + 1]) + A[j] - 2
okr &= all(tr(A[j] - AP[j], L - 40) == 0 for j in range(-7, 0))
report('Corollary 58 (a): every A\'_j, -7 <= j <= 6, from S0, S1 by the three-term relation equals the definition', okr)
def cone2(alpha, beta):
    c = [0]*(L + 1)
    for n in range(-70, 71):
        X = abs(10*n + alpha)
        for nu in range(-70, 71):
            Y = abs(6*nu + beta)
            if X > Y: continue
            e = -(n*(alpha + 5*n) - nu*(beta + 3*nu))//2
            if 0 <= e <= L: c[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return fmpz_poly(c)
P1x2, P3x2 = cone2(3, 1), cone2(1, 1)
report('Corollary 58 (b): 2 P1 = -S0 and 2 P3 = 1 - S1 (cone sums)', tr(P1x2 + S0, L - 5) == 0 and tr(P3x2 - 1 + S1, L - 5) == 0)
okg = all(tr(h_at(n + 1, 0) - 2*h_at(n, 0) + tr((1 - mono(n))*h_at(n - 1, 0)), L) == 0 for n in range(1, 30))
rem = fmpz_poly([])
for n in range(1, L):
    rem += tr(mono(n + 1)*tr(pfin(1, n)*tr((1 - mono(n))*h_at(n - 1, 0))))
report('Remark 1: G_{n+1} = 2G_n - (1 - Q^n)G_{n-1} (n < 30), and S1 - 2 S0 = -sum Q^{n+1}(Q)_n(1 - Q^n)G_{n-1}', okg and tr(S1 - 2*S0 + rem, L - 5) == 0)
a, b, c = sp.symbols('a b c')
f1 = sp.expand(4*(4*a + 8*b)**2 - 3*(8*b)**2)
f2 = sp.expand(4*(2*a + c*b)**2 - 3*(8*b)**2)
report('Section 2: 4Y^2 - 3X^2 = 64(a^2 + 4ab + b^2) for |Y| = 4a + 8b, X = 8b (leading forms); symmetry for |Y| = 2a + cb needs c^2 = 52',
       f1 == 64*(a**2 + 4*a*b + b**2) and sp.solve(sp.Eq(f2.coeff(a, 2), f2.coeff(b, 2)), c) == [-2*sp.sqrt(13), 2*sp.sqrt(13)])
print('ALL OK' if ok_all else 'SOME FAILED')
