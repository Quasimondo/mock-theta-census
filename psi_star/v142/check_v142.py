"""Independent check of addendum v142 (k = 4: Observation M28 proved), Claude Opus 5.5, 6 Dec 2026.
Own code, written from v101, v136-v138 and v142; nothing from the scripts of v136-v142.

  1. Lemma P114 (a)-(e): Y_L, X_L from their definitions, all relations exactly (L <= 24, r, s in -6 .. 10).
  2. Theorem 137 (c) against the rule: the terms T_l[s, kappa], summed from the triple sum of the rule (v136 notation),
     equal (1/(Q)_s) * [eta Q^{(s^2-(l-rho)^2)/4} X_s(l, rho)] * (the weights K(i,0), J(i,0) resp. U_i, V_i - (1+Q)U_i)
     / (Q)_kappa, for l = 1..4, s <= 14, kappa <= 14 (as power series, exactly below Q^200).
  3. Lemma P115: sum_L Q^{L^2/4} X_L(r, s)/(Q)_L = Q^{(r-s)^2/4} N(s, 2r)/(Q)oo, r = 0..6, s = -2..8, below Q^300.
  4. Theorem 139: det Lambda = 1/Q below Q^300; the general claim det (Q^{-rho l} N^(k)(rho, 2l)) = Q^{-k(k+1)(2k+1)/6} (Q)oo^k
     for the characters of M(k+1, 2k+1), k = 1..6.
  5. Corollary 18: the first-order relations between J and K, J° and K°, i, m <= 12, exactly.
"""
from flint import fmpz_poly

# ---------------------------------------------------------------- Laurent polynomials: (low exponent, fmpz_poly)
class LP:
    __slots__ = ('e', 'p')
    def __init__(self, e=0, p=None):
        p = p if p is not None else fmpz_poly([])
        c = p.coeffs(); k = next((i for i, x in enumerate(c) if x), None)
        if k is None: self.e, self.p = 0, fmpz_poly([])
        else: self.e, self.p = e + k, fmpz_poly(c[k:])
    def __add__(s, o):
        if s.p.degree() < 0: return o
        if o.p.degree() < 0: return s
        e = min(s.e, o.e)
        return LP(e, fmpz_poly([0] * (s.e - e) + s.p.coeffs()) + fmpz_poly([0] * (o.e - e) + o.p.coeffs()))
    def __neg__(s): return LP(s.e, -s.p)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        if isinstance(o, int): return LP(s.e, o * s.p)
        return LP(s.e + o.e, s.p * o.p)
    __rmul__ = __mul__
    def sh(s, k): return LP(s.e + k, s.p)
    def __eq__(s, o): return s.e == o.e and s.p == o.p if s.p.degree() >= 0 else o.p.degree() < 0
ONE = LP(0, fmpz_poly([1])); ZERO = LP()
def mono(k, c=1): return LP(k, fmpz_poly([c]))
QB = {}
def qbp(n, k):
    if k < 0 or n < 0 or k > n: return fmpz_poly([])
    if k == 0 or k == n: return fmpz_poly([1])
    if (n, k) not in QB: QB[(n, k)] = qbp(n - 1, k - 1) + fmpz_poly([0] * k + [1]) * qbp(n - 1, k)
    return QB[(n, k)]
def qb(n, k): return LP(0, qbp(n, k))
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

# ---------------------------------------------------------------- 1. Lemma P114
def Y(L, u, v):
    t = ZERO
    for k in range(-10, 11): t = t + (qb(L, v - 5 * k)).sh(20 * k * k + u * k)
    return t
def X(L, r, s):
    if (L - r + s) % 2: return None
    return Y(L, 5 * r - 4 * s, (L - r + s) // 2) - Y(L, 5 * r + 4 * s, (L - r - s) // 2).sh(r * s)
ok_a = ok_b = ok_c = ok_d = ok_e = True
for L in range(0, 25):
    for u in range(-12, 13, 3):
        for v in range(-6, L + 7):
            ok_a &= Y(L, u, v) == Y(L, -u, L - v)
            ok_a &= Y(L, u, v) == Y(L, u + 40, v - 5).sh(20 + u)
            if L >= 1: ok_a &= Y(L, u, v) == Y(L - 1, u, v - 1) + Y(L - 1, u - 5, v).sh(v)
    for r in range(-6, 11):
        for s in range(-6, 11):
            x = X(L, r, s)
            if x is None: continue
            ok_b &= X(L, -r, -s) == x
            ok_b &= (X(L, r, -s) == -(x.sh(-r * s)))
            if r == 0 or s == 0 or s == 5: ok_b &= x == ZERO
            if L >= 1:
                ok_c &= x == X(L - 1, 4 - r, 5 - s) + X(L - 1, r - 1, s).sh((L - r + s) // 2)
    if L == 0:
        for r in range(1, 5):
            for s in range(1, 5):
                if (r - s) % 2 == 0: ok_d &= X(0, r, s) == (ONE if r == s else ZERO)
    if L >= 1:
        for s in range(-4, 10):
            if (L - 1 + s) % 2 == 0:
                ok_e &= X(L, 1, s) == X(L - 1, 3, 5 - s)
                ok_e &= X(L, 3, s) == X(L - 1, 1, 5 - s) + X(L - 1, 2, s).sh((L - 3 + s) // 2)
            if (L - 2 + s) % 2 == 0:
                ok_e &= X(L, 2, s) == X(L - 1, 2, 5 - s) + X(L - 1, 1, s).sh((L - 2 + s) // 2)
            if (L - 4 + s) % 2 == 0:
                ok_e &= X(L, 4, s) == X(L - 1, 3, s).sh((L - 4 + s) // 2)
                ok_e &= X(L, 4, s) == X(L, 1, 5 - s).sh((L - 4 + s) // 2)
report('Lemma P114 (a): the three relations of Y_L (L <= 24)', ok_a)
report('Lemma P114 (b): symmetries and zeros of X_L (L <= 24, r, s in -6..10)', ok_b)
report('Lemma P114 (c): (R1) for all r, s in -6..10, 1 <= L <= 24', ok_c)
report('Lemma P114 (d): X_0(r, s) = delta_rs', ok_d)
report('Lemma P114 (e): (i)-(iv), 1 <= L <= 24', ok_e)

# ---------------------------------------------------------------- power series (stored as plain fmpz_poly, below Q^PREC, with shift OFF)
PREC = 300; OFF = 80; M = PREC + OFF
def tr(p, m=M): return fmpz_poly(p.coeffs()[:m + 1]) if p.degree() > m else p
def inv(a, m=M):
    c = a.coeffs(); assert abs(c[0]) == 1
    out = [0] * (m + 1); out[0] = c[0]
    for n in range(1, m + 1):
        s = 0
        for k in range(1, min(n, len(c) - 1) + 1):
            if c[k]: s += c[k] * out[n - k]
        out[n] = -s * c[0]
    return fmpz_poly(out)
QP = {0: fmpz_poly([1])}
def qp(n):
    if n not in QP: QP[n] = tr(qp(n - 1) * fmpz_poly([1] + [0] * (n - 1) + [-1]))
    return QP[n]
IQP = {}
def iqp(n):
    if n not in IQP: IQP[n] = inv(qp(n))
    return IQP[n]
def store(lp):                                   # a Laurent polynomial as a stored series
    if lp.p.degree() < 0: return fmpz_poly([])
    assert lp.e + OFF >= 0, lp.e
    return tr(fmpz_poly([0] * (lp.e + OFF) + lp.p.coeffs())) if lp.e + OFF <= M else fmpz_poly([])
def mul_sp(stored, plain): return tr(stored * plain)           # stored * plain power series -> stored
def mulss(a, b): return tr(fmpz_poly((a * b).coeffs()[OFF:]))  # stored * stored -> stored
def eqs(a, b, upto):
    ca, cb = a.coeffs(), b.coeffs(); L = upto + OFF
    ca += [0] * (L - len(ca)); cb += [0] * (L - len(cb)); return ca[:L] == cb[:L]
Qinf = tr(qp(M)); IQinf = inv(Qinf)

# ---------------------------------------------------------------- 2. Theorem 137 (c) against the rule
def chis(l): return [1 if l > i else 0 for i in (1, 2, 3)]
def T_rule_num(l, s, kap):                        # (Q)_c * T_l[s, kappa] as a Laurent polynomial (c = s + kappa)
    x1, x2, x3 = chis(l); chi = x1 + x2 + x3
    if (s + kap - chi) % 2 or s + kap - chi < 0: return ZERO
    Mt = (s + kap - chi) // 2; tot = ZERO
    for m in range(Mt + 1):
        for n2 in range(m + 1):
            n1 = Mt - m - n2
            if not (0 <= n1 <= n2): continue
            c1 = 2 * n1 + x1; c2 = 2 * (n1 + n2) + x1 + x2; c = s + kap; j = s
            ex = (-(n1*n1 + n1 + n2*n2 + n2 + m*m + m) - (n2 - n1) * c1 - (m - n2) * c2 + m * c
                  + j * (j - 1) // 2 + (1 - m) * j)
            tot = tot + (qb(n2 - n1 + c1, c1) * qb(m - n2 + c2, c2) * qb(c, j)).sh(ex) * ((-1) ** j)
    return tot
def P1(Mm, kap):                                  # P_{M,kappa}, l = 1
    t = ZERO
    for n2 in range(Mm + 1):
        for n1 in range(n2 + 1):
            if n1 + 2 * n2 > Mm: continue
            t = t + (qb(n1 + n2, n2 - n1) * qb(Mm + n1, Mm - n1 - 2 * n2)).sh(2*n1*n1 + 2*n1*n2 + 2*n2*n2 - kap * (n1 + n2))
    return t
def J(i, m):                                      # v137: J(i, m) = -sum Q^{2(a^2-ad+d^2)-2id+d+1-2a} [d; 2a-1][i+m+a; 2d]
    t = ZERO
    for d in range(0, i + m + 3):
        for a in range(1, d + 2):
            t = t - (qb(d, 2 * a - 1) * qb(i + m + a, 2 * d)).sh(2*(a*a - a*d + d*d) - 2*i*d + d + 1 - 2*a)
    return t
def Kad(i, m, plus=0, odd=False):                 # v137/v138 double-sum forms; plus = 1 gives L, L°
    t = ZERO
    for d in range(0, i + m + 3):
        for a in range(0, d + 2):
            if odd: t = t + (qb(d + plus, 2 * a) * qb(i + m + 1 + a, 2 * d)).sh(2*(a*a - a*d + d*d) - (2*i + 1) * d)
            else:   t = t + (qb(d + plus, 2 * a) * qb(i + m + a, 2 * d)).sh(2*(a*a - a*d + d*d) - 2*i*d)
    return t
TAB = {1: [(1, 0, 1), (-1, 1, 3), (-1, 0, 2), (-1, 2, 4)],
       2: [(-1, 1, 1), (1, 0, 3), (1, 0, 2), (1, 0, 4)],
       3: [(1, 3, 1), (-1, 0, 3), (-1, 1, 2), (-1, -1, 4)],
       4: [(-1, 6, 1), (1, 1, 3), (1, 3, 2), (1, -1, 4)]}        # eta_{l,j} = eps Q^c, rho_j (the table of M28 (a))
def coef(l, j, s):                                # eta Q^{(s^2-(l-rho)^2)/4} X_s(l, rho) = (-1)^s Q^g coef_{l,j}(s)
    eps, c, rho = TAB[l][j - 1]
    x = X(s, l, rho)
    if x is None: return None
    e2 = s * s - (l - rho) ** 2; assert e2 % 4 == 0
    return x.sh(c + e2 // 4) * eps
ok = True; ncase = 0
W = {}
for i in range(8):
    W[2 * i] = (P1(i, 2 * i).sh(i * i - i), J(i, 0).sh(i * i - i))
    U = P1(i + 1, 2 * i + 1); V = P1(i + 2, 2 * i + 1)
    W[2 * i + 1] = (U.sh(i * i), (V - U - U.sh(1)).sh(i * i))
for l in range(1, 5):
    for s in range(0, 15):
        for kap in range(0, 15):
            lhs = T_rule_num(l, s, kap)                     # (Q)_{s+kappa} T
            js = (1, 2) if kap % 2 == 0 else (3, 4)
            ca, cb = coef(l, js[0], s), coef(l, js[1], s)
            if ca is None:                                   # wrong parity of s for this column: T must vanish
                ok &= lhs == ZERO; continue
            w1, w2 = W[kap]
            rhs_num = ca * w1 + cb * w2                      # = (Q)_s (Q)_kappa T
            # compare (Q)_{s+kappa} T = [(Q)_{s+kappa}/((Q)_s (Q)_kappa)] * rhs_num = [s+kappa; s] * rhs_num
            ok &= lhs == qb(s + kap, s) * rhs_num; ncase += 1
report(f'Theorem 137 (c) against the rule: T_l[s, kappa] = (1/(Q)_s) eta Q^(..) X_s(l, rho) x weights / (Q)_kappa, exactly, {ncase} cases (l = 1..4, s, kappa <= 14)', ok)
# the forms of K, U, V of v137/v138 against P
ok = all(P1(i + m, 2 * i) == Kad(i, m) for i in range(7) for m in range(7)) and \
     all(P1(i + m + 1, 2 * i + 1) == Kad(i, m, odd=True) for i in range(7) for m in range(7)) and \
     all(J(i, m) == Kad(i, m) - Kad(i, m, plus=1) for i in range(7) for m in range(7))
report('the double-sum forms of K, K°, J of v137/v138 (K = P_{i+m,2i}, K° = P_{i+m+1,2i+1}, J = K - L), i, m <= 6', ok)

# ---------------------------------------------------------------- 3. Lemma P115
def Nch(r, s_, p=5, pp=9):
    t = fmpz_poly([])
    for n in range(-20, 21):
        for e, c in ((p*pp*n*n + (pp*r - p*s_)*n, 1), (p*pp*n*n + (pp*r + p*s_)*n + r*s_, -1)):
            if 0 <= e + OFF <= M: t += fmpz_poly([0] * (e + OFF) + [c])
    return t                                       # stored
ok = True; bad = []
for r in range(0, 7):
    for s_ in range(-2, 9):
        lhs = fmpz_poly([])
        for L in range(0, 60):
            x = X(L, r, s_)
            if x is None or x.p.degree() < 0: continue
            if (L * L) % 4: continue
            lhs += mul_sp(store(x.sh(L * L // 4)), iqp(L))
        e2 = (r - s_) ** 2
        if e2 % 4: continue
        rhs = mul_sp(Nch(s_, 2 * r), IQinf)
        rhs = tr(fmpz_poly([0] * (e2 // 4) + rhs.coeffs()))
        if not eqs(lhs, rhs, PREC - 20): ok = False; bad.append((r, s_))
report(f'Lemma P115: sum_L Q^(L^2/4) X_L(r, s)/(Q)_L = Q^((r-s)^2/4) N(s, 2r)/(Q)oo, r = 0..6, s = -2..8, below Q^{PREC - 20}' + (f' (fails at {bad})' if bad else ''), ok)

# ---------------------------------------------------------------- 4. Theorem 139 and the general k
def det(Mx):
    if len(Mx) == 1: return Mx[0][0]
    t = fmpz_poly([])
    for c in range(len(Mx)):
        t += (-1) ** c * mulss(Mx[0][c], det([row[:c] + row[c + 1:] for row in Mx[1:]]))
    return tr(t)
Lam = [[tr(fmpz_poly([0] * (TAB[l][j][1] + OFF) + mul_sp(Nch(TAB[l][j][2], 2 * l), IQinf).coeffs()[OFF:]) * TAB[l][j][0])
        for j in range(4)] for l in range(1, 5)]
report(f'Theorem 139: det Lambda = 1/Q below Q^{PREC - 20}', eqs(det(Lam), fmpz_poly([0] * (OFF - 1) + [1]), PREC - 20))
ok = True; info = []
for k in range(1, 7):
    p, pp = k + 1, 2 * k + 1
    Mx2 = [[None] * k for _ in range(k)]
    E0 = max(rho * l for rho in range(1, k + 1) for l in range(1, k + 1))
    for rho in range(1, k + 1):
        for l in range(1, k + 1):
            Mx2[rho - 1][l - 1] = tr(fmpz_poly([0] * (E0 - rho * l) + Nch(rho, 2 * l, p, pp).coeffs()))   # times Q^{E0 - rho l}
    D2 = det(Mx2)                                            # = Q^{k E0} det(Q^{-rho l} N), stored with offset OFF
    want_e = k * E0 - k * (k + 1) * (2 * k + 1) // 6
    want = tr(fmpz_poly([0] * (want_e + OFF) + fmpz_poly(Qinf.coeffs()).coeffs()))
    for _ in range(k - 1): want = tr(want * Qinf)
    good = eqs(D2, want, PREC - 20 - k * E0); ok &= good; info.append(f'k={k}:{"ok" if good else "FAIL"}')
report('Theorem 139, general k: det (Q^{-rho l} N^(k)(rho, 2l)) = Q^{-k(k+1)(2k+1)/6} (Q)oo^k for M(k+1, 2k+1), ' + ', '.join(info), ok)

# ---------------------------------------------------------------- 5. Corollary 18
ok = True
for i in range(13):
    for m in range(13):
        ok &= J(i, m + 1) - J(i, m) == -(P1(i + m + 1, 2 * i).sh(1)) + (P1(i + m, 2 * i) - P1(i + m, 2 * i).sh(2 * m + 1)).sh(1)
        Jo = lambda ii, mm: Kad(ii, mm, odd=True) - Kad(ii, mm, plus=1, odd=True)
        ok &= Jo(i, m + 1) - Jo(i, m) == -(Kad(i, m + 1, odd=True).sh(1)) + (Kad(i, m, odd=True) - Kad(i, m, odd=True).sh(2 * m + 2)).sh(1)
report('Corollary 18: J(i,m+1) - J(i,m) = -Q K(i,m+1) + Q(1 - Q^{2m+1}) K(i,m), and the same for J°, K° with Q^{2m+2}, i, m <= 12', ok)
print('\nALL OK' if ok_all else '\nSOME CHECKS FAILED')
