"""Independent check of addendum v196 (Claude Opus, 9 Dec 2026). Own code from the text (and v101 section 1 for the rule); nothing
from rule2.py. Exact: series as python-flint fmpz_poly / fmpq_poly with a power-of-Q shift, truncated above Q^L.
Lemma P208 (i), k <= 8; (ii) through Theorem 206 (a), (b), each tested at 63 integer values of x, which fixes every Q-coefficient
below the order as a polynomial in x; Theorem 206 (c) in both forms; Lemma P209 (i)-(iii); Corollary 57 (a) (all lattice values
-13 <= j <= 0), (b) in the tails form and as Ramanujan's identity, (c) against the cone sum; Observation M78 for k = 1..4, all l,
with the rule of v101 section 1 and the lattice values V_j taken from the definition (not from Corollary 57)."""
from flint import fmpz_poly, fmpq_poly, fmpq
import itertools, time
t0 = time.time()
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name + f'  ({time.time() - t0:.0f} s)', flush=True)
L = 300
def tr(p, n=None):
    n = L if n is None else n
    c = p.coeffs(); return type(p)(c[:n + 1]) if len(c) > n + 1 else p
def mono(e, c=1): return fmpz_poly([0]*e + [c])
def inv(p, n=None):
    n = L if n is None else n
    c = p.coeffs(); assert c[0] in (1, -1)
    out = [0]*(n + 1); out[0] = c[0]
    for k in range(1, n + 1):
        s = 0
        for i in range(1, min(k, len(c) - 1) + 1):
            if c[i]: s += c[i]*out[k - i]
        out[k] = -s*c[0]
    return fmpz_poly(out)
def ptail(start, step=1, sign=-1, n=None):       # prod_{i>=0} (1 + sign Q^{start + i step})
    n = L if n is None else n
    p = fmpz_poly([1]); e = start
    while e <= n:
        p = tr(p*(1 + sign*mono(e)), n); e += step
    return p
def pfin(start, cnt, step=1, sign=-1, n=None):
    n = L if n is None else n
    p = fmpz_poly([1])
    for i in range(cnt):
        e = start + i*step
        if e <= n: p = tr(p*(1 + sign*mono(e)), n)
    return p
order = lambda p: next((i for i, x in enumerate(p.coeffs()) if x), 10**9)
eq = lambda a, b, n=None: tr(a - b, L if n is None else n) == 0
GB = {}
def gbp(n, k):                                    # Gaussian binomial [n; k] by the q-Pascal rule, truncated above Q^(L + 100)
    if k < 0 or k > n or n < 0: return fmpz_poly([])
    if k == 0 or k == n: return fmpz_poly([1])
    if (n, k) not in GB: GB[(n, k)] = tr(gbp(n - 1, k - 1) + mono(k)*gbp(n - 1, k), L + 100) if k <= L + 100 else gbp(n - 1, k - 1)
    return GB[(n, k)]
import sys; sys.setrecursionlimit(100000)
# a test of the Pascal construction against the product formula
def gb_prod(n, k):
    num = fmpz_poly([1])
    for i in range(k): num = num*(1 - mono(n - i))
    den = fmpz_poly([1])
    for i in range(1, k + 1): den = den*(1 - mono(i))
    q, r = divmod(num, den); assert r == 0
    return q
assert all(gbp(n, k) == gb_prod(n, k) for n in range(12) for k in range(n + 1))
# ---------- Lemma P208 (i)
ok = True
for k in range(0, 9):
    lhs = fmpz_poly([])
    for N in range(k + 1, L + 1):
        if (k + 1)*N > L: break
        lhs += mono((k + 1)*N)*ptail(N + 1, n=L - (k + 1)*N)
    rhs = fmpz_poly([])
    for n in range(k, L + 1):
        e = k*(k + 1) + n + 1
        if e > L: break
        rhs += mono(e)*tr(pfin(1, n)*gbp(n, k), L - e)
    ok &= eq(lhs, rhs)
report('Lemma P208 (i), k <= 8, below Q^300', ok)
# ---------- Theorem 206 (a), (b) at 63 values of x (fixes the identity coefficientwise below Q^60)
LX = 60
okA = okB = True
for x in range(-31, 32):
    la = fmpz_poly([]); lb = fmpz_poly([]); ra = fmpz_poly([]); rb = fmpz_poly([])
    for N in range(1, LX + 2):
        t = ptail(N + 1, n=LX)
        wa = fmpz_poly([]); wb = fmpz_poly([])
        for m in range(1, N + 1):
            e = m*(2*N + 1 - m)//2
            if e <= LX: wa += x**(m - 1)*mono(e)
            e = m*(N + 1 - m)
            if e <= LX: wb += x**(m - 1)*mono(e)
        la += tr(t*wa, LX); lb += tr(t*wb, LX)
    for n in range(0, LX):
        qn = pfin(1, n, n=LX)
        mx = fmpz_poly([1])
        for i in range(n): mx = tr(mx*(1 + x*mono(i + 1)), LX)          # (-xQ)_n
        hn = fmpz_poly([])
        for k in range(n + 1): hn += x**k*gbp(n, k)
        ra += tr(mono(n + 1)*tr(qn*mx, LX), LX); rb += tr(mono(n + 1)*tr(qn*tr(hn, LX), LX), LX)
    okA &= eq(la, ra, LX); okB &= eq(lb, rb, LX)
report('Theorem 206 (a) at x = -31..31, below Q^60 (a polynomial identity in x coefficient by coefficient)', okA)
report('Theorem 206 (b) at x = -31..31, below Q^60', okB)
# ---------- the lattice sums of v196
def Omp(M):                                       # Omega'(M) as {exp: coef}, oriented
    d = {}
    if M >= 0: rng, s = range(1, M + 1), 1
    else: rng, s = range(M + 1, 1), -1
    for a in rng: d[a*(M + 1 - a)] = d.get(a*(M + 1 - a), 0) + s
    return {e: v for e, v in d.items() if v}
def dpoly(d, n=None):
    n = L if n is None else n
    c = [0]*(n + 1)
    for e, v in d.items():
        assert e >= 0
        if e <= n: c[e] += v
    return fmpz_poly(c)
T2 = {}
def tail2(N):                                     # (Q^{2N+2}; Q^2)_inf
    if N not in T2: T2[N] = ptail(2*N + 2, step=2)
    return T2[N]
def Acal(j):
    s = fmpz_poly([])
    for N in range(0, L + abs(j) + 2):
        o = Omp(2*N + j)
        if not o: continue
        if min(o) > L: break
        s += tr(tail2(N)*dpoly(o))
    return s
AC = {j: Acal(j) for j in range(-15, 5)}
def shQ(p, e):                                    # Q^e p, e may be negative if p has order >= -e
    if e >= 0: return tr(mono(e)*p)
    c = p.coeffs(); assert all(x == 0 for x in c[:-e]); return fmpz_poly(c[-e:])
ok = True
for j in range(-13, 3):
    # A_j = (1 + Q^{-j-2}) A_{j+2} - 2
    rhs = AC[j + 2] + shQ(AC[j + 2], -j - 2) - 2
    ok &= eq(AC[j], rhs, L - 10)
report('Lemma P209 (i): A_j = (1 + Q^{-j-2}) A_{j+2} - 2, -13 <= j <= 2', ok)
# A_i of v195 in base Q^2: A_i(Q) = sum_N (Q^{N+1})_inf Omega(N + i), Omega(M) = sum_{m=1}^{2M} Q^{m(2M+1-m)/2}
def Om(M):
    d = {}
    if 2*M >= 0: rng, s = range(1, 2*M + 1), 1
    else: rng, s = range(2*M + 1, 1), -1
    for m in rng: d[m*(2*M + 1 - m)//2] = d.get(m*(2*M + 1 - m)//2, 0) + s
    return {e: v for e, v in d.items() if v}
def A195_base2(i):                                # A_i(Q^2)
    s = fmpz_poly([])
    for N in range(0, L):
        o = {2*e: v for e, v in Om(N + i).items()}
        if not o: continue
        if min(o) > L: break
        s += tr(ptail(2*N + 2, step=2)*dpoly(o))
    return s
report('Lemma P209 (ii): A_{2i}(Q) = A_i(Q^2) of v195, -6 <= i <= 2', all(eq(AC[2*i], A195_base2(i)) for i in range(-6, 3)))
c2 = [0]*(L + 1)
for n in range(1, L + 1):
    for m in range(2*n, L + 1, 2*n): c2[m] += 1
D2 = fmpz_poly(c2)                                # D(Q^2)
ords = [order(AC[-2*k - 1] + (2*k + 1) - 2*D2) for k in range(1, 7)]
report(f'Lemma P209 (iii): A_(-2k-1) + 2k + 1 - 2D(Q^2) has order >= 2k, k = 1..6 (orders {ords})', all(o >= 2*k for k, o in zip(range(1, 7), ords)))
# ---------- Theorem 206 (c), Corollary 57
sigstar2 = fmpz_poly([])                          # sigma*(Q^2) = -2 sum Q^{2n+2}(Q^4;Q^4)_n
for n in range(0, L):
    if 2*n + 2 > L: break
    sigstar2 += -2*tr(mono(2*n + 2)*pfin(4, n, step=4))
sig = fmpz_poly([1])                              # sigma(Q) = 1 + sum (-1)^n Q^{n+1}(Q)_n
for n in range(0, L):
    if n + 1 > L: break
    sig += (-1)**n*tr(mono(n + 1)*pfin(1, n))
neg = lambda p: fmpz_poly([(-1)**i*c for i, c in enumerate(p.coeffs())])   # Q -> -Q
report('Corollary 57 (a): A_0 = -sigma*(Q^2)', eq(AC[0], -sigstar2))
report('Theorem 206 (c): A_(-1) = -sigma(-Q)', eq(AC[-1], -neg(sig)))
w = fmpz_poly([])
for N in range(0, L):
    if N == 0: wN = fmpz_poly([1])
    else:
        d = {}
        for j in range(-N + 1, N):
            e = N*N - j*j
            d[e] = d.get(e, 0) + (-1)**(N - 1)*(-1)**(j % 2)
        if min(d) > L: break
        wN = dpoly({e: v for e, v in d.items() if v})
    w += tr(tail2(N)*wN)
report('Theorem 206 (c), first form: sigma(Q) = sum_N (Q^{2N+2};Q^2)_inf w_N', eq(w, sig))
okA = True
for kap in range(1, 7):
    r = -2*tr(pfin(2, kap - 1, step=2, sign=+1)*sigstar2)
    for i in range(1, kap + 1): r += -2*pfin(2*i, kap - i, step=2, sign=+1)
    okA &= eq(AC[-2*kap], r, L - 10)
    r = -tr(pfin(1, kap, step=2, sign=+1)*neg(sig))
    for i in range(1, kap + 1): r += -2*pfin(2*i + 1, kap - i, step=2, sign=+1)
    okA &= eq(AC[-2*kap - 1], r, L - 10)
report('Corollary 57 (a): A_(-2k), A_(-2k-1) for k = 1..6 against the definition', okA)
# (b) Ramanujan: sum_n [(-Q)_inf - 1/(Q;Q^2)_{n+1}] = (-Q)_inf (-1/2 + D(Q^2)) + sigma(Q)/2   (times 2)
mQ = ptail(1, sign=+1)
lhs = fmpz_poly([])
for n in range(0, L): lhs += mQ - inv(pfin(1, n + 1, step=2))
report('Corollary 57 (b): Ramanujan\'s identity (times 2)', eq(2*lhs, tr(mQ*(-1 + 2*D2)) + sig))
# the tails form in the proof: (-Q;Q^2)_inf A_(-1) = 2D(Q^2) - 1 + 2 sum_i [(-Q^{2i+1};Q^2)_inf - 1]
r = 2*D2 - 1
for i in range(1, L): r += 2*(ptail(2*i + 1, step=2, sign=+1) - 1)
report('Corollary 57 (b), the tails form', eq(tr(ptail(1, step=2, sign=+1)*AC[-1]), r))
# (c): P1 = -1/2 sum Q^{n+1}(Q)_n sum_k [n;k]  (against the cone sum, times 2)
LC = 200
rc = fmpz_poly([])
for n in range(0, LC):
    hn = fmpz_poly([])
    for k in range(n + 1): hn += gbp(n, k)
    rc += tr(mono(n + 1)*tr(pfin(1, n, n=LC)*tr(hn, LC), LC), LC)
c = [0]*(LC + 1)
for n in range(-60, 61):
    X = abs(10*n + 3)
    for nu in range(-60, 61):
        Yv = abs(6*nu + 1)
        if X > Yv: continue
        e = -(n*(3 + 5*n) - nu*(1 + 3*nu))//2
        if 0 <= e <= LC: c[e] += (2 if X < Yv else 1)*(-1)**((n + nu) % 2)
report('Corollary 57 (c): 2 P1 = -sum Q^{n+1}(Q)_n h_n(1), below Q^200', eq(fmpz_poly(c), -rc, LC))
# ---------- Observation M78
def cone_m(k, al, be, n):                         # 2 x N^-_{(al,be)} for (p, p') = (2k+2, 2k+1), below Q^n, as {exp: coef} (exponents may be >= 0 only)
    p, pp = 2*k + 2, 2*k + 1
    d = {}; R = int((8*p*pp*(n + 5))**0.5)//(2*pp) + 4
    for nu in range(-R, R + 1):
        Y = 2*pp*nu + be
        for n_ in range(-R, R + 1):
            X = 2*p*n_ + al
            if abs(X) > abs(Y): continue
            num = p*Y*Y - pp*X*X + pp*al*al - p*be*be
            assert num % (8*p*pp) == 0
            e = num//(8*p*pp)
            if e <= n: d[e] = d.get(e, 0) + (2 if abs(X) < abs(Y) else 1)*(-1)**((nu + n_) % 2)
    return d
def V2(j, n):                                      # 2 V_j = Q^{-j} A_j as (shift, poly): value Q^{shift} * poly
    if j not in AC2: AC2[j] = Acal(j)
    return (-j, tr(AC2[j], n))
def rule2(k, l, kind, n, extra=0):                          # 2 x rule, as dict exponent -> int, below Q^n
    b = 0 if kind == 'F2' else 1
    acc = {}
    def addterm(shift, poly, sgn):
        for i, cf in enumerate(poly.coeffs()):
            if cf and shift + i <= n: acc[shift + i] = acc.get(shift + i, 0) + sgn*cf
    mmax = int((2*n)**0.5) + 4 + extra
    for ns in itertools.combinations_with_replacement(range(mmax + 1), k - 1):
        cs = []; a_ = 0
        for i in range(1, k):
            a_ += 2*ns[i - 1] + (1 if i < l else 0) - b; cs.append(a_)
        if k == 1: cs = [0]                       # k = 1: no indices, c = m = 0, e0 = 0 (v196 section 4)
        if min(cs) < 0: continue
        m = ns[-1] if k > 1 else 0; c = cs[-1]
        if b == 0: e0 = -sum(x*x + x for x in ns) - sum((ns[i + 1] - ns[i])*cs[i] for i in range(k - 2)) + m*c
        else: e0 = -sum(x*x for x in ns) - sum((ns[i + 1] - ns[i])*cs[i] for i in range(k - 2)) + m*c
        pre = fmpz_poly([1])
        for i in range(k - 2): pre = pre*gbp(ns[i + 1] - ns[i] + cs[i], cs[i])
        ipc = inv(pfin(1, c, n=n + 200), n + 200)
        for j in range(0, c + 1):
            if b == 0:
                ex = e0 + j*(j - 1)//2 + (1 - m)*j; s_, vp = V2(j - c, n + 200); sgn = (-1)**j
            else:
                ex = e0 + j*(j - 1)//2 + (1 - m)*j + j - c - 1; s_, vp = V2(j - c - 1, n + 200); sgn = -2*(-1)**j
            tot = ex + s_
            if tot > n: continue
            body = tr(tr(pre*gbp(c, j), n + 200)*ipc, n + 200)
            addterm(tot, tr(body*vp, n - tot if n - tot >= 0 else 0) if tot <= n else fmpz_poly([]), sgn)
    return {e: v for e, v in acc.items() if v}, mmax
AC2 = AC
res = []
for k, n in ((1, 300), (2, 150), (3, 80), (4, 50)):
    for l in range(1, k + 1):
        be = 2*k + 1 - 2*l
        r2, mm = rule2(k, l, 'F2', n); r4, _ = rule2(k, l, 'F4', n)
        c2_ = cone_m(k, 2*k, be, n); c0 = cone_m(k, 0, be, n)
        trn = lambda d: {e: v for e, v in d.items() if e <= n - 5 and v}
        okF2 = trn({e: 2*v for e, v in r2.items()}) == trn({e: -v for e, v in c2_.items()})   # 4 rule = -2 N-  <=>  2*(2 rule) = -(2N-)
        okF4 = trn(r4) == trn(c0)                                                          # 2 rule = 2 N-
        nz = len(trn(c2_)), len(trn(c0))
        if k in (2, 3) and l == 1:
            r2x, _ = rule2(k, l, 'F2', n, extra=3); r4x, _ = rule2(k, l, 'F4', n, extra=3)
            report(f'  the cut of the tuples: three more values of n_(k-1) change nothing below Q^{n} (k = {k})', trn(r2x) == trn(r2) and trn(r4x) == trn(r4))
        report(f'Observation M78, k = {k}, l = {l}: rule(F2) = -N-(2k, beta)/2: {okF2};  rule(F4) = N-(0, beta): {okF4}  (below Q^{n - 5}; nonzero coefficients {nz})', okF2 and okF4)
print('ALL OK' if ok_all else 'SOME FAILED')
