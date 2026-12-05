"""Independent check of addenda v131-v135 (k = 3), Claude Opus 5.5, 5 Dec 2026. Own code: written from the
statements only, without reading Fable's scripts in psi_star/v131 ... v135.

All series are exact integer power series in r = Q^(1/2), truncated at r^N.  A Laurent series is stored as
an fmpz_poly in r multiplied by r^OFF (a global shift), so that the finitely many negative powers fit.

Checked:
  v125 defs  Z_1, Z_2, Z_3, zeta_1..3 from their sums; the matrix (Z_le, Z_lo, zeta_l).
  v131  Theorem 126: (e1), (e2), (e3) coefficientwise in x (x^0 .. x^8); D(x) = -1 at x = Q^m, m = -2..3, and x = -1;
        det Z = -1 from the definitions of v125 (not through E, O, C).
  v132  Lemma P107 for random sequences alpha (Laurent polynomials in Q), n <= 9; Theorem 127: (Q)oo Z_l = theta sums.
  v133  Theorem 128: sum_j alpha_j [2n; n-j]_Q = (-r; Q)_n, n <= 40, exact polynomials.
  v134  Theorem 129 (i) n <= 40; (ii) (Q)oo G_0, G_1, G_2; (iii) the three products; zeta_2 = G_0, zeta_3 = G_0 - G_1,
        zeta_1 = (1 + 1/Q) G_1 - G_2/Q.
  v135  Lemma P108, the six sums, a = -6 .. 6; Theorem 130, the eight pairings with a_k, b_k (Schur's recurrence).
"""
import random, sys
from flint import fmpz_poly

N = int(sys.argv[1]) if len(sys.argv) > 1 else 400       # order in r
OFF = 40                                                  # global shift: r^OFF * (series)
M = N + OFF
r = fmpz_poly([0, 1])
ONE = fmpz_poly([1])

def tr(p, m=M): return fmpz_poly(p.coeffs()[:m + 1]) if p.degree() > m else p
def mul(a, b): return tr(a * b)
def mono(e, c=1):                     # c * r^e as an unshifted poly (e >= 0)
    assert e >= 0
    return fmpz_poly([0] * e + [c])
def inv(a, m=M):                      # 1/a for a with constant term +-1
    c = a.coeffs(); assert c and abs(c[0]) == 1
    out = [0] * (m + 1); out[0] = c[0]
    for n in range(1, m + 1):
        s = 0
        for k in range(1, min(n, len(c) - 1) + 1):
            if c[k]: s += c[k] * out[n - k]
        out[n] = -s * c[0]
    return fmpz_poly(out)
def poch(c, e, n, step=2, m=M):        # (c r^e; r^step)_n = prod_{k<n} (1 - c r^(e + step k))
    p = ONE
    for k in range(n):
        ee = e + step * k
        if ee > m: break
        p = tr(p * (ONE - mono(ee, c)), m)
    return p
def qpoch_inf(e, step=2, m=M):         # (r^e; r^step)_oo
    p = ONE; k = 0
    while e + step * k <= m:
        p = tr(p * (ONE - mono(e + step * k)), m); k += 1
    return p

Qinf = qpoch_inf(2)                    # (Q; Q)_oo
iQ = {}                                # 1/(Q)_m
def invQ(m_):
    if m_ < 0: return None
    if m_ not in iQ: iQ[m_] = inv(poch(1, 2, m_))
    return iQ[m_]
def shifted(e, ser):                   # r^(e + OFF) * ser, truncated
    assert e + OFF >= 0, e
    return tr(mono(e + OFF) * ser) if e + OFF <= M else fmpz_poly([])
def unshift(p, k=1):                   # divide by r^(k*OFF) (all lower coefficients must vanish)
    c = p.coeffs(); assert all(x == 0 for x in c[:k * OFF]), 'negative powers left'
    return fmpz_poly(c[k * OFF:])
def eq(a, b, upto): # compare two shifted series up to r^upto (unshifted exponent)
    ca, cb = a.coeffs(), b.coeffs()
    L = upto + OFF + 1
    ca += [0] * (L - len(ca)); cb += [0] * (L - len(cb))
    return ca[:L] == cb[:L]
def even_odd(p):                       # p(r) = e(Q) + r o(Q), returned as series in r (Q = r^2)
    c = p.coeffs(); ce = c[0::2]; co = c[1::2]
    return fmpz_poly([x for y in ce for x in (y, 0)]), fmpz_poly([x for y in co for x in (y, 0)])
ok_all = True
sg = lambda m: 1 if m % 2 == 0 else -1     # (-1)^m for any integer m
def report(name, ok):
    global ok_all; ok_all &= ok
    print(('ok   ' if ok else 'FAIL ') + name, flush=True)

SAFE = N - 10                          # compare up to r^SAFE

# ---------------------------------------------------------------- v125 definitions (shift 0 here: plain series)
def ser_sum(term, nmax):
    s = fmpz_poly([])
    for t in range(nmax):
        x = term(t)
        if x is None: continue
        s = s + x
    return tr(s, N)
def Zsum(e_of_t, lead, sub):           # lead * sum_t r^e(t) (-r;Q)_t / (Q)_{2t - sub}
    def term(t):
        e = e_of_t(t) + lead
        if e > N or 2 * t - sub < 0: return None
        return tr(mono(e) * poch(-1, 1, t, m=N) * inv(poch(1, 2, 2 * t - sub, m=N), N), N)
    return ser_sum(term, 40)
Z1 = Zsum(lambda t: 2 * t * t, 0, 0)
Z2 = Zsum(lambda t: 2 * t * t - 2 * t, 1, 1)
Z3 = Zsum(lambda t: 2 * t * t + 2 * t, 1, 0)
def zsum(e_of_a, lead, plus):          # Q^lead * sum_a Q^e(a) (-Q;Q)_a / (Q)_{2a+plus}, Q = r^2
    def term(a):
        e = 2 * (e_of_a(a) + lead)
        if e > N: return None
        return tr(mono(e) * poch(-1, 2, a, m=N) * inv(poch(1, 2, 2 * a + plus, m=N), N), N)
    return ser_sum(term, 40)
z1 = zsum(lambda a: a * a + a, 0, 1)
z2 = zsum(lambda a: a * a, 0, 0)
z3 = zsum(lambda a: a * a + 2 * a, 1, 1)

# ---------------------------------------------------------------- v131 / v125 (a): det Z = -1 from the definitions
cols = []
for Z, z in ((Z1, z1), (Z2, z2), (Z3, z3)):
    e, o = even_odd(Z); cols.append((e, o, z))
def m3det(A):
    (a, b, c), (d, e, f), (g, h, i) = A
    T = lambda x, y, w: tr(tr(x * y, N) * w, N)
    return T(a, e, i) - T(a, f, h) - T(b, d, i) + T(b, f, g) + T(c, d, h) - T(c, e, g)
dZ = m3det(cols)
report('v125 / Theorem 126 (iii): det Z = -1 from the definitions of v125, to Q^%d' % (SAFE // 2),
       eq(shifted(0, dZ), shifted(0, fmpz_poly([-1])), SAFE))

# ---------------------------------------------------------------- v131 Theorem 126 (i), (ii)
NX = 10
Ap = [tr(mono(2 * n * n) * poch(-1, 1, n) * invQ(2 * n), M) if 2 * n * n <= M else fmpz_poly([]) for n in range(NX + 4)]   # coefficient of x^n in A_+
En, On = [], []
for p in Ap:
    e, o = even_odd(p); En.append(e)
    On.append(o)                       # even_odd already returns O with A_+ = E + r O
Cn = [tr(mono(2 * n * n) * poch(-1, 2, n) * invQ(2 * n + 1), M) if 2 * n * n <= M else fmpz_poly([]) for n in range(NX + 4)]
Qp = lambda k: mono(2 * k)             # Q^k, k >= 0
def coefx(f, j, n):                    # coefficient of x^n in f(Q^j x), j >= 0, f given by list of coefficients
    return tr(Qp(j * n) * f[n], M) if f[n] is not None else fmpz_poly([])
ok = True
for n in range(NX):
    # (e1) E(x) - O(Qx) - (1 + Qx) E(Q^2 x) + O(Q^3 x) = 0
    t1 = En[n] - coefx(On, 1, n) - coefx(En, 2, n) + coefx(On, 3, n)
    if n >= 1: t1 = t1 - tr(Qp(1) * coefx(En, 2, n - 1), M)
    # (e2) Q O(x) - E(Qx) - Q (1 + Qx) O(Q^2 x) + E(Q^3 x) = 0
    t2 = tr(Qp(1) * On[n], M) - coefx(En, 1, n) - tr(Qp(1) * coefx(On, 2, n), M) + coefx(En, 3, n)
    if n >= 1: t2 = t2 - tr(Qp(2) * coefx(On, 2, n - 1), M)
    # (e3) C(x) - C(Qx) - Q (1 + x) C(Q^2 x) + Q C(Q^3 x) = 0
    t3 = Cn[n] - coefx(Cn, 1, n) - tr(Qp(1) * coefx(Cn, 2, n), M) + tr(Qp(1) * coefx(Cn, 3, n), M)
    if n >= 1: t3 = t3 - tr(Qp(1) * coefx(Cn, 2, n - 1), M)
    for t in (t1, t2, t3):
        ok &= eq(t, fmpz_poly([]), M - OFF - 10)
report('Theorem 126 (i): (e1), (e2), (e3), coefficients of x^0 .. x^%d, to r^%d' % (NX - 1, M - 10), ok)

def at(fco, xexp):                     # f(x) at x = Q^xexp (xexp may be negative), returned shifted by r^OFF
    s = fmpz_poly([])
    for n, c in enumerate(fco):
        e = 2 * xexp * n
        if c.degree() < 0: continue
        if e + OFF < 0:
            # Q^(e) * c(Q): c divisible by Q^(n^2 - n) (v131): shift inside
            cc = c.coeffs(); low = next(i for i, x in enumerate(cc) if x)
            assert low + e + OFF >= 0
            s = s + fmpz_poly([0] * (low + e + OFF) + cc[low:])
        else:
            s = s + shifted(e, c)
    return tr(s)
def ev(f, j, xexp): return at(f, xexp + j)       # f_j at x = Q^xexp
EnL, OnL, CnL = En[:NX + 4], On[:NX + 4], Cn[:NX + 4]
ok = True
for xexp in (-2, -1, 0, 1, 2, 3):
    Q1 = shifted(2, ONE)               # r^OFF Q  (shifted once)
    rows = [[ev(EnL, 0, xexp), ev(OnL, 0, xexp), ev(CnL, 1, xexp)],
            [tr(mono(2) * ev(OnL, -1, xexp)), ev(EnL, -1, xexp), ev(CnL, 0, xexp)],
            [tr(mono(2) * ev(OnL, 1, xexp)), ev(EnL, 1, xexp), tr(mono(2) * ev(CnL, 2, xexp))]]
    (a, b, c), (d, e, f), (g, h, i) = rows
    T = lambda x, y, w: tr(tr(x * y, 3 * M) * w, 3 * M)
    D = T(a, e, i) - T(a, f, h) - T(b, d, i) + T(b, f, g) + T(c, d, h) - T(c, e, g)   # shifted by r^(3 OFF)
    cD = D.coeffs(); want = [0] * (3 * OFF) + [-1]
    upto = 3 * OFF + 150
    cD += [0] * (upto + 1 - len(cD)); want += [0] * (upto + 1 - len(want))
    ok &= cD[:upto + 1] == want[:upto + 1]
report('Theorem 126 (ii): D(x) = -1 at x = Q^m, m = -2 .. 3 (to r^150)', ok)

# ---------------------------------------------------------------- v132 Lemma P107 on random sequences (Laurent in Q: dicts)
def lmul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items(): out[i + j] = out.get(i + j, 0) + x * y
    return {k: v for k, v in out.items() if v}
def ladd(a, b, s=1):
    out = dict(a)
    for k, v in b.items(): out[k] = out.get(k, 0) + s * v
    return {k: v for k, v in out.items() if v}
def qbin(n, k):                       # [n; k]_Q as dict
    if k < 0 or k > n: return {}
    num = {0: 1}; den = {0: 1}
    # use the recurrence [n;k] = [n-1;k-1] + Q^k [n-1;k]
    tab = {(0, 0): {0: 1}}
    def g(n, k):
        if k < 0 or k > n: return {}
        if (n, k) in tab: return tab[(n, k)]
        v = ladd(g(n - 1, k - 1), lmul({k: 1}, g(n - 1, k)))
        tab[(n, k)] = v; return v
    return g(n, k)
QB = {}
def qb(n, k):
    if (n, k) not in QB: QB[(n, k)] = qbin(n, k)
    return QB[(n, k)]
def Bn(gam, n):
    s = {}
    for j in range(n + 1): s = ladd(s, lmul(gam[j], qb(2 * n, n - j)))
    return s
def Lmap(gam):
    out = [dict(gam[0])]; T = {}
    Ts = []
    for n in range(len(gam)):
        T = ladd(T, lmul({-n * n: 1}, gam[n])); Ts.append(T)
    for n in range(1, len(gam)):
        out.append(ladd(lmul({n * n + n: 1}, Ts[n]), lmul({n * n - n: 1}, Ts[n - 1]), -1))
    return out
random.seed(135)
ok = True
for trial in range(4):
    gam = [{random.randint(-3, 5): random.randint(-4, 4) or 1, random.randint(-3, 5): random.randint(-4, 4)} for _ in range(10)]
    gam = [{k: v for k, v in g.items() if v} for g in gam]
    gp = Lmap(gam)
    for n in range(10): ok &= Bn(gp, n) == lmul({n: 1}, Bn(gam, n))
report('Lemma P107: B_n(L alpha) = Q^n B_n(alpha), 4 random sequences, n <= 9', ok)

# ---------------------------------------------------------------- v133 Theorem 128 (polynomials in r; Q = r^2)
def qb_r(n, k):                       # [n;k]_Q as fmpz_poly in r
    d = qb(n, k); return sum((mono(2 * e, c) for e, c in d.items()), fmpz_poly([]))
s_ = lambda m: sg(m // 2)
def alpha128(n):
    if n == 0: return ONE
    return mono(n * (3 * n - 1) // 2, s_(n)) - mono(n * (3 * n + 1) // 2, s_(n - 1))
ok = True
for n in range(41):
    lhs = sum((alpha128(j) * qb_r(2 * n, n - j) for j in range(n + 1)), fmpz_poly([]))
    rhs = ONE
    for k in range(n): rhs = rhs * (ONE + mono(1 + 2 * k))
    ok &= lhs == rhs
report('Theorem 128: sum_j alpha_j [2n; n-j]_Q = (-r; Q)_n exactly, n <= 40', ok)

# ---------------------------------------------------------------- v134 Theorem 129
def eta(n):
    if n == 0: return ONE
    if n % 2: return fmpz_poly([])
    j = n // 2
    return mono(2 * j * (3 * j - 1), sg(j)) * (ONE + mono(4 * j))
ok = True
for n in range(41):
    lhs = sum((eta(j) * qb_r(2 * n, n - j) for j in range(n + 1)), fmpz_poly([]))
    rhs = ONE
    for k in range(1, n + 1): rhs = rhs * (ONE + mono(2 * k))
    ok &= lhs == rhs
report('Theorem 129 (i): B_n(eta) = (-Q; Q)_n exactly, n <= 40', ok)
def G(c):
    def term(n):
        e = 2 * (n * n + c * n)
        if e > N: return None
        return tr(mono(e) * poch(-1, 2, n, m=N) * inv(poch(1, 2, 2 * n, m=N), N), N)
    return ser_sum(term, 40)
G0, G1, G2 = G(0), G(1), G(2)
def Theta(a):
    s = fmpz_poly([])
    for j in range(-12, 13):
        e = 2 * (7 * j * j + a * j)
        if 0 <= e <= N: s = s + mono(e, sg(j))
    return s
QN = qpoch_inf(2, m=N)
mulN = lambda a, b: tr(a * b, N)
okG = (eq(shifted(0, mulN(QN, G0)), shifted(0, Theta(1)), SAFE) and
       eq(shifted(0, mulN(QN, G1)), shifted(0, Theta(1) - mulN(mono(2), Theta(5))), SAFE) and
       eq(shifted(0, mulN(QN, G2)), shifted(0, mulN(ONE + mono(2), Theta(1) - mulN(mono(2), Theta(5))) - mulN(mono(2), Theta(3))), SAFE))
report('Theorem 129 (ii): (Q)oo G_0, G_1, G_2 as theta series', okG)
def prod14(*es):
    p = ONE
    for e in es: p = mulN(p, qpoch_inf(2 * e, 28, N))
    return p
okP = (eq(shifted(0, mulN(QN, z1)), shifted(0, prod14(4, 10, 14)), SAFE) and
       eq(shifted(0, mulN(QN, z2)), shifted(0, prod14(6, 8, 14)), SAFE) and
       eq(shifted(0, mulN(QN, z3)), shifted(0, mulN(mono(2), prod14(2, 12, 14))), SAFE))
report('Theorem 129 (iii): (Q)oo zeta_1, zeta_2, zeta_3 = the products of modulus 14', okP)
# zeta_1 = (1 + 1/Q) G_1 - G_2/Q  <=>  Q zeta_1 = (Q + 1) G_1 - G_2
okR = (z2 == G0 and eq(shifted(0, z3), shifted(0, G0 - G1), SAFE) and
       eq(shifted(0, mulN(mono(2), z1)), shifted(0, mulN(ONE + mono(2), G1) - G2), SAFE))
report('v134 §0 item 3: zeta_2 = G_0, zeta_3 = G_0 - G_1, zeta_1 = (1 + 1/Q) G_1 - G_2/Q', okR)

# ---------------------------------------------------------------- v132 Theorem 127 / v125 (b)
def thetaZ(c7, lead):                  # r^lead * sum_n (-1)^floor(n/2) r^(n(7n + c7)/2)
    s = fmpz_poly([])
    for n in range(-15, 16):
        e = n * (7 * n + c7) // 2 + lead
        if 0 <= e <= N: s = s + mono(e, sg(n // 2))
    return s
okZ = (eq(shifted(0, mulN(QN, Z1)), shifted(0, thetaZ(-1, 0)), SAFE) and
       eq(shifted(0, mulN(QN, Z2)), shifted(0, thetaZ(-5, 1)), SAFE) and
       eq(shifted(0, mulN(QN, Z3)), shifted(0, thetaZ(3, 1)), SAFE))
report('Theorem 127: (Q)oo Z_1, Z_2, Z_3 = the theta sums of Observation M26 (b)', okZ)

# ---------------------------------------------------------------- v135 Lemma P108
mr_inf = ONE; k = 0
while 1 + 2 * k <= M: mr_inf = tr(mr_inf * (ONE + mono(1 + 2 * k))); k += 1       # (-r; Q)_oo
mQ_inf = ONE; k = 1
while 2 * k <= M: mQ_inf = tr(mQ_inf * (ONE + mono(2 * k))); k += 1               # (-Q; Q)_oo
iQinf = inv(Qinf)
Pi_r = mul(mr_inf, iQinf); Pi_Q = mul(mQ_inf, iQinf)
def mr(n): return poch(-1, 1, n)       # (-r; Q)_n
def mq(n): return poch(-1, 2, n)       # (-Q; Q)_n
def S6(kind, a):
    s = fmpz_poly([])
    for i in range(0, 40):
        if kind == 'D': e, w, d1, d2 = i * i, mr(i), i - a, i + a
        if kind == 'V': e, w, d1, d2 = i * i, mr(i + 1), i - a, i + a + 1
        if kind == 'H': e, w, d1, d2 = i * i - 2 * i, mul(ONE - mono(4 * i + 2), mr(i)), i - a, i + a + 1
        if kind == 'S': e, w, d1, d2 = i * (i + 1), mq(i), i - a, i + a + 1
        if kind == 'E': e, w, d1, d2 = i * (i - 1), mq(i), i - a, i + a
        if kind == 'K': e, w, d1, d2 = i * (i - 3), mul(ONE - mono(2 * i), mq(i)), i - a, i + a
        if d1 < 0 or d2 < 0 or e + OFF > M: continue
        s = s + shifted(e, mul(w, mul(invQ(d1), invQ(d2))))
    return tr(s)
def rsum(es, f=ONE):                   # sum of r^e over es (e may be negative), times f, shifted
    return tr(sum((shifted(e, f) for e in es), fmpz_poly([])))
ok = True
for a in range(-6, 7):
    ok &= eq(S6('D', a), rsum([a * a], Pi_r), SAFE)
    ok &= eq(S6('V', a), rsum([a * a, (a + 1) ** 2], Pi_r), SAFE)
    ok &= eq(S6('H', a), rsum([(a - 1) ** 2 - 1, a * a - 1, (a + 1) ** 2 - 1, (a + 2) ** 2 - 1], Pi_r), SAFE)
    ok &= eq(S6('S', a), rsum([a * (a + 1)], Pi_Q), SAFE)
    ok &= eq(S6('E', a), rsum([a * (a - 1), a * (a + 1)], Pi_Q), SAFE)
    ok &= eq(S6('K', a), rsum([(a - 1) * (a - 2) - 2, a * (a - 1) - 2, a * (a + 1) - 2, (a + 1) * (a + 2) - 2], Pi_Q), SAFE)
report('Lemma P108: (D), (V), (H), (S), (E), (K) for a = -6 .. 6', ok)

# ---------------------------------------------------------------- v135 Theorem 130
KMAX = 44
e_ = [ONE, fmpz_poly([])]; D_ = [fmpz_poly([]), ONE]
for k in range(KMAX):
    e_.append(tr(e_[-1] + mono(2 * k) * e_[-2])); D_.append(tr(D_[-1] + mono(2 * k) * D_[-2]))
a_ = [tr(mono(2 * k) * e_[k]) for k in range(KMAX)]                                 # a_k = Q^k e_k
b_ = [fmpz_poly([])] + [tr(mono(2 * (k - 1)) * D_[k]) for k in range(1, KMAX)]      # b_k = Q^(k-1) D_k (b_0 = 0)
def U(x):    return tr(sum((shifted(i * i - 2 * i, mul(mul(mr(i), x[2 * i]), invQ(2 * i))) for i in range(KMAX // 2 - 1) if i * i - 2 * i + OFF <= M), fmpz_poly([])))
def Uo(x):   return tr(sum((shifted(i * (i - 1), mul(mul(mq(i), x[2 * i + 1]), invQ(2 * i + 1))) for i in range(KMAX // 2 - 1) if i * (i - 1) + OFF <= M), fmpz_poly([])))
def V(x):    return tr(sum((shifted(i * i - 4 * i, mul(mul(mr(i), x[2 * i + 1]), invQ(2 * i))) for i in range(KMAX // 2 - 1) if i * i - 4 * i + OFF <= M), fmpz_poly([])))
def Vo(x):   return tr(sum((shifted(i * i - 5 * i, mul(mul(mq(i - 1), x[2 * i]), invQ(2 * i - 1))) for i in range(1, KMAX // 2 - 1) if i * i - 5 * i + OFF <= M), fmpz_poly([])))
def Nrs(rho, sig, lead):               # r^lead * N(rho, sig), shifted
    es, sg = [], []
    s = fmpz_poly([])
    for n in range(-6, 7):
        for e, c in ((45 * n * n + (9 * rho - 5 * sig) * n, 1), (45 * n * n + (9 * rho + 5 * sig) * n + rho * sig, -1)):
            if 0 <= e + lead + OFF <= M: s = s + mono(e + lead + OFF, c)
    return s
pr = lambda P, X: tr(P * X)
TAB = [('U[a]', U(a_), Pi_r, Nrs(1, 1, 0)), ('U[b]', U(b_), Pi_r, Nrs(3, 1, 1)),
       ('Uo[a]', Uo(a_), Pi_Q, Nrs(4, 1, 6)), ('Uo[b]', Uo(b_), Pi_Q, Nrs(2, 1, 0)),
       ('V[a]', V(a_), Pi_r, Nrs(4, 4, 3)), ('V[b]', V(b_), Pi_r, Nrs(2, 4, 0)),
       ('Vo[a]', Vo(a_), Pi_Q, Nrs(1, 4, 0)), ('Vo[b]', Vo(b_), Pi_Q, Nrs(3, 4, -2))]
UPTO = min(SAFE, 2 * (KMAX // 2 - 2) ** 2 // 2 - 20)
for name, lhs, P, Nv in TAB:
    report('Theorem 130: %-6s = prefactor * N, to r^%d' % (name, UPTO), eq(lhs, pr(P, Nv), UPTO))

print('\nALL OK' if ok_all else '\nSOME CHECKS FAILED')
