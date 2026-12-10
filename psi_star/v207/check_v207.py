"""Independent check of addendum v207 (Claude Opus, 10 Dec 2026). Own code (python-flint, exact integer polynomials and series);
nothing from sqrt3.py.
 1. Lemma P231 (A), (B), (C) as polynomial identities for n <= 30, and (D) for n <= 31.
 2. Lemma P232: the closed forms of alpha_n (section 0, item 3) = 2(-1)^n x^{n(n+1)/2} - (1 - x^n) x^{2n-2} U_{n-1}, n <= 30; and the
    pair itself checked directly from the definition of a Bailey pair, beta_n = sum_r alpha_r/((x)_{n-r}(x)_{n+r}), as power series
    in x below x^200, n <= 24 (not through the inversion formula).
 3. Lemma P233 (i), (ii), and (iii) for this pair (N3 = Lambda + sum Q^n alpha_n(Q^2)/(1 - Q^{2n})), below Q^200.
 4. Theorem 217: N3 against both forms, below Q^200; Corollary 70 with Lovejoy's (2.16) and the termwise reading at q = 1/Q
    (done in check_v206.py) recalled."""
from flint import fmpz_poly
L = 200
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
X = fmpz_poly([0, 1]); ONE = fmpz_poly([1])
def xp(e): return fmpz_poly([0]*e + [1])
def poch(n):                                     # (x; x)_n
    r = ONE
    for i in range(1, n + 1): r *= ONE - xp(i)
    return r
P = [poch(n) for n in range(130)]
def gb(N, M):
    if M < 0 or M > N or N < 0: return fmpz_poly(0)
    q, r = divmod(P[N], P[M]*P[N - M]); assert r == 0; return q
C2 = lambda m: m*(m - 1)//2
def U(n): return sum((xp(C2(n - j))*((-1)**(n - j))*gb(n + j - 1, 2*j - 1)*P[j - 1] for j in range(1, n + 1)), fmpz_poly(0))
def W(n): return sum((xp(C2(n - j))*((-1)**(n - j))*gb(n + j, 2*j)*P[j] for j in range(0, n + 1)), fmpz_poly(0))
Us = [U(n) for n in range(0, 34)]; Ws = [W(n) for n in range(0, 33)]
okA = all(Ws[n] + xp(n)*Us[n] + xp(2*n - 2)*Us[n - 1] == 0 for n in range(1, 31))
okB = all(xp(n)*Ws[n] + xp(2*n)*Us[n] + Us[n + 1] == 2*(-1)**n*xp(n*(n + 1)//2) for n in range(0, 31))
okC = all(Us[n + 1] - xp(3*n - 2)*Us[n - 1] == 2*(-1)**n*xp(n*(n + 1)//2) for n in range(1, 31))
def sumx(js, f): return sum((xp(f(j)) for j in js), fmpz_poly(0))
okD = True
for n in range(0, 16):
    # U_{2n} = -2 x^{3n^2-2n} sum_{j=0}^{n-1} x^{-j^2-j};  U_{2n+1} = x^{3n^2+n} sum_{|j|<=n} x^{-j^2}
    okD &= Us[2*n] == -2*sumx(range(0, n), lambda j: 3*n*n - 2*n - j*j - j)
    okD &= Us[2*n + 1] == sumx(range(-n, n + 1), lambda j: 3*n*n + n - j*j)
report('1. Lemma P231 (A), (B), (C), n <= 30, and (D), n <= 31, as polynomial identities', okA and okB and okC and okD)
alpha = [ONE] + [2*(-1)**n*xp(n*(n + 1)//2) - (ONE - xp(n))*xp(2*n - 2)*Us[n - 1] for n in range(1, 31)]
okE = True
for k in range(0, 15):
    if 2*k <= 30:
        a2k = sumx(range(-k, k + 1), lambda j: 3*k*k + k - j*j) - sumx(range(-(k - 1), k), lambda j: 3*k*k - k - j*j) if k >= 1 else ONE
        okE &= alpha[2*k] == a2k
    if 2*k + 1 <= 30:
        a2k1 = -sumx(range(-k - 1, k + 1), lambda j: 3*k*k + 4*k + 1 - j*j - j) + sumx(range(-k, k), lambda j: 3*k*k + 2*k - j*j - j)
        okE &= alpha[2*k + 1] == a2k1
report('2. Lemma P232: the closed forms of alpha_n of section 0 = 2(-1)^n x^{n(n+1)/2} - (1 - x^n) x^{2n-2} U_{n-1}, n <= 30', okE)
def tr(p, n=L): return fmpz_poly(p.coeffs()[:n]) if p.degree() >= n else p
def inv(p):                                      # power series inverse, p(0) = +-1
    c = [int(v) for v in p.coeffs()] + [0]*L; out = [c[0]]
    for n in range(1, L): out.append(-c[0]*sum(c[k]*out[n - k] for k in range(1, n + 1) if c[k]))
    return fmpz_poly(out)
iP = [inv(P[n]) for n in range(60)]
okP = True
for n in range(0, 25):
    beta = tr(P[n]*iP[2*n])
    rhs = sum((tr(alpha[r]*tr(iP[n - r]*iP[n + r])) for r in range(0, n + 1)), fmpz_poly(0))
    okP &= tr(rhs) == beta
report('2. the Bailey pair from its definition: (x)_n/(x)_{2n} = sum_r alpha_r/((x)_{n-r}(x)_{n+r}), n <= 24, below x^200', okP)
# 3, 4 in Q
def sub2(p): return fmpz_poly([c if i % 2 == 0 else 0 for i, c in enumerate(fmpz_poly([v for k in p.coeffs() for v in (k, 0)]).coeffs())])
def subQ2(p):                                    # p(x) -> p(Q^2)
    cs = []
    for c in p.coeffs(): cs += [c, 0]
    return fmpz_poly(cs)
def pq(c, e, step, n):                           # prod_{i<n} (1 - c Q^{e + step i})
    r = ONE
    for i in range(n): r = tr(r*(ONE - c*xp(e + step*i))) if e + step*i < L else r
    return r
Lam = sum((tr((-1)**(m + 1)*xp(m)*inv(ONE - xp(m))) for m in range(1, L)), fmpz_poly(0))
lhs_i = sum((tr(tr(pq(1, 1, 2, n)*xp(n))*inv(tr(pq(1, 2, 2, n)*(ONE - xp(2*n))))) for n in range(1, L)), fmpz_poly(0))
theta = sum((xp(m*m)*(-1)**(m + 1) for m in range(1, 15)), fmpz_poly(0))
lhs_ii = tr(Lam + 2*sum((tr((-1)**n*xp(n*n + 2*n)*inv(ONE - xp(2*n))) for n in range(1, 14)), fmpz_poly(0)))
report('3. Lemma P233 (i) and (ii), below Q^200', tr(lhs_i) == tr(Lam) and lhs_ii == tr(theta))
N3 = sum((tr(tr(xp(n)*pq(1, 2, 2, n - 1))*inv(pq(-1, 1, 1, 2*n))) for n in range(1, L)), fmpz_poly(0))
rhs_iii = tr(Lam + sum((tr(tr(xp(n)*tr(subQ2(alpha[n])))*inv(ONE - xp(2*n))) for n in range(1, 31)), fmpz_poly(0)))
report('3. Lemma P233 (iii) for the pair of P232: N3 = Lambda + sum Q^n alpha_n(Q^2)/(1 - Q^{2n}) (alpha_n to n = 30, enough below Q^200)', tr(N3) == rhs_iii)
form1 = tr(theta - sum((xp((3*a*a - b*b)//2)*(-1)**a for a in range(1, 40) for b in range(-(a - 2), a - 1) if (b - a) % 2 == 0 and (3*a*a - b*b)//2 < L), fmpz_poly(0)))
d = {}
for n in range(-30, 31):
    for j in range(-120, 121):
        if abs(j) >= 3*abs(n) and not (n == 0 and j == 0):
            e = j*j - 3*n*n
            if 0 <= e < L:
                w = 2 if abs(j) > 3*abs(n) else 1            # in units of 1/4: weight 1/2 * (1 or 1/2)
                d[e] = d.get(e, 0) + w*(1 if (n + j + 1) % 2 == 0 else -1)
assert all(v % 4 == 0 for v in d.values())
form2 = fmpz_poly([d.get(e, 0)//4 for e in range(L)])
report('4. Theorem 217: N3 = first form = second form (cone |j| >= 3|n|, weight 1/2 on the edge), below Q^200', tr(N3) == form1 == tr(form2))
print('4. Corollary 70: the reading of M3 at q = 1/Q and M3 = 1/2 N+ (Lovejoy (2.16)) were checked in check_v206.py, part 7.')
print('ALL OK' if ok_all else 'SOME FAILED')
