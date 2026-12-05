"""Independent check of addendum v143 (every k: Observation M29, Theorem 140, Lemmas P116, P117), Claude Opus 5.5, 6 Dec 2026.
Own code from v101 §1, v136-v138 and v143; nothing from the scripts of v136-v143.  Exact Laurent polynomials in Q.

  1. Lemma P116 (a)-(e) for k = 2..8, L <= 18.
  2. Observation M29 (a) and (b) for k = 2..8: the left sides from the tuples of the rules of v101 §1 (F_1: b = 0,
     F_3: b = 1), the right sides from X^(k) and X~ (Q -> 1/Q). Ranges below; v143 verified k <= 7.
  3. Theorem 140 (b), the weights for k = 4: K(i,0) = X~_{2i}(1,1), J(i,0) = -X~_{2i}(1,3), U_i = X~_{2i+1}(1,2),
     V_i - (1+Q)U_i = X~_{2i+1}(1,4), with K, J, U, V from their defining sums in v136-v138, i <= 10.
  4. Lemma P117 for k = 2..7, r = 0..k+1, s = -1..k+2, as power series below Q^150.
  Controls: E_1 + 1 in M29 (a); X~ replaced by X; the wrong rho-parity.
"""
import sys
from flint import fmpz_poly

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
    def inv(s):                                    # Q -> 1/Q
        c = s.p.coeffs()
        if not c: return LP()
        return LP(-(s.e + len(c) - 1), fmpz_poly(c[::-1]))
    def zero(s): return s.p.degree() < 0
    def __eq__(s, o): return (s.zero() and o.zero()) or (s.e == o.e and s.p == o.p)
ZERO = LP(); ONE = LP(0, fmpz_poly([1]))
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

XC = {}
def X(k, L, r, s):                                 # X^(k)_L(r, s), None if the parity is wrong
    if (L - r + s) % 2: return None
    key = (k, L, r, s)
    if key not in XC:
        t = ZERO
        for j in range(-8, 9):
            t = t + qb(L, (L - r + s) // 2 - (k + 1) * j).sh(j * (k * (k + 1) * j + (k + 1) * r - k * s))
            t = t - qb(L, (L - r - s) // 2 - (k + 1) * j).sh((k * j + r) * ((k + 1) * j + s))
        XC[key] = t
    return XC[key]

# ---------------------------------------------------------------- 1. Lemma P116
ok = True
for k in range(2, 9):
    for L in range(0, 19):
        for r in range(-3, k + 3):
            for s in range(-3, k + 4):
                x = X(k, L, r, s)
                if x is None: continue
                ok &= X(k, L, -r, -s) == x and X(k, L, r, -s) == -(x.sh(-r * s))
                if r == 0 or s == 0 or s == k + 1: ok &= x.zero()
                if L >= 1: ok &= x == X(k, L - 1, k - r, k + 1 - s) + X(k, L - 1, r - 1, s).sh((L - r + s) // 2)
                if L == 0 and 1 <= r <= k and 1 <= s <= k: ok &= x == (ONE if r == s else ZERO)
        if L >= 1:
            for s in range(1, k + 1):
                if (L - 1 + s) % 2 == 0: ok &= X(k, L, 1, s) == X(k, L - 1, k - 1, k + 1 - s)
                if (L - k + s) % 2 == 0:
                    ok &= X(k, L, k, s) == X(k, L - 1, k - 1, s).sh((L - k + s) // 2)
                    ok &= X(k, L, k, s) == X(k, L, 1, k + 1 - s).sh((L - k + s) // 2)
    if k == 2:
        for L in range(0, 19):
            for s in (1, 2):
                if (L - 1 + s) % 2 == 0: ok &= X(2, L, 1, s) == ONE
                if (L - 2 + s) % 2 == 0: ok &= X(2, L, 2, s) == ONE.sh((L - 2 + s) // 2)
report('Lemma P116 (a)-(e), k = 2..8, L <= 18, r, s beyond 1..k', ok)

# ---------------------------------------------------------------- 2. Observation M29 from the rules of v101 §1
def tuples(n, total):                              # non-decreasing (n_1..n_n) of naturals with the given sum
    def rec(i, lo, rem):
        if i == n:
            if rem == 0: yield ()
            return
        left = n - i
        for v in range(lo, rem // left + 1):
            for t in rec(i + 1, v, rem - v): yield (v,) + t
    if total < 0: return
    yield from rec(0, 0, total)
def lhs(k, l, b, s, kap):
    """(-1)^s (Q)_s (Q)_kappa T_l[s, kappa] (b = 0), resp. (-1)^{s+1} (Q)_s (Q)_{kappa-1} T3_l[s, kappa] (b = 1), from v101."""
    chi = [1 if l > i else 0 for i in range(1, k)]
    c = s + kap if b == 0 else s + kap - 1
    tot2 = c + b * (k - 1) - sum(chi)
    if tot2 % 2: return ZERO
    t = ZERO
    for ns in tuples(k - 1, tot2 // 2):
        cs = []; acc = 0
        for i, n in enumerate(ns, 1): acc += 2 * n + chi[i - 1]; cs.append(acc - b * i)
        if any(x < 0 for x in cs): continue
        assert cs[-1] == c
        m = ns[-1]
        e0 = (-sum(n * n + n for n in ns) if b == 0 else -sum(n * n for n in ns)) \
             - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
        ex = e0 + s * (s - 1) // 2 + (1 - m) * s + (s - c - 1 if b == 1 else 0)
        pr = ONE
        for i in range(k - 2): pr = pr * qb(ns[i + 1] - ns[i] + cs[i], cs[i])
        t = t + pr.sh(ex)
    return t
def rhs_a(k, l, s, kap, dE=0, tilde=True, par=1):
    t = ZERO
    for rho in range(1, k + 1):
        if (rho - kap - par) % 2: continue
        x1 = X(k, s, l, rho); x2 = X(k, kap, 1, rho)
        if x1 is None or x2 is None: continue
        E4 = s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho)
        assert E4 % 4 == 0
        t = t + (x1 * (x2.inv() if tilde else x2)).sh(E4 // 4 + dE)
    return t
def rhs_b(k, l, s, kap):
    t = ZERO
    for rho in range(1, k + 1):
        if (rho - kap - k + 1) % 2: continue
        x1 = X(k, s, l, rho); x2 = X(k, kap - 1, 1, k + 1 - rho)
        if x1 is None or x2 is None: continue
        E4 = s * s + kap * kap - 6 * kap + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k + 1
        assert E4 % 4 == 0
        t = t + (x1 * x2.inv()).sh(E4 // 4)
    return t
RANGE = {2: 24, 3: 20, 4: 16, 5: 14, 6: 12, 7: 11, 8: 10}
tot_a = tot_b = nz_a = nz_b = 0
for k in range(2, 9):
    oka = okb = True; R = RANGE[k]
    for l in range(1, k + 1):
        for s in range(0, R + 1):
            for kap in range(0, R + 1):
                L = lhs(k, l, 0, s, kap); Rr = rhs_a(k, l, s, kap)
                oka &= L == Rr; tot_a += 1; nz_a += not L.zero()
                if kap >= 1:
                    L3 = lhs(k, l, 1, s, kap); R3 = rhs_b(k, l, s, kap)
                    okb &= L3 == R3; tot_b += 1; nz_b += not L3.zero()
    report(f'Observation M29 (a), (b) for k = {k}: s, kappa <= {R}, all l', oka and okb)
print(f'     cases: (a) {tot_a} ({nz_a} nonzero), (b) {tot_b} ({nz_b} nonzero)')
# controls (k = 5)
k = 5
c1 = any(lhs(k, l, 0, s, kap) != rhs_a(k, l, s, kap, dE=1) for l in range(1, 6) for s in range(6) for kap in range(6) if not lhs(k, l, 0, s, kap).zero())
c2 = any(lhs(k, l, 0, s, kap) != rhs_a(k, l, s, kap, tilde=False) for l in range(1, 6) for s in range(6) for kap in range(6) if not lhs(k, l, 0, s, kap).zero())
c3 = any(lhs(k, l, 0, s, kap) != rhs_a(k, l, s, kap, par=0) for l in range(1, 6) for s in range(6) for kap in range(6) if not lhs(k, l, 0, s, kap).zero())
report('controls for k = 5: E_1 + 1, X~ replaced by X, the other parity of rho: each fails', c1 and c2 and c3)

# ---------------------------------------------------------------- 3. Theorem 140 (b): the weights of k = 4
def P1(M, kap):
    t = ZERO
    for n2 in range(M + 1):
        for n1 in range(n2 + 1):
            if n1 + 2 * n2 > M: continue
            t = t + (qb(n1 + n2, n2 - n1) * qb(M + n1, M - n1 - 2 * n2)).sh(2*n1*n1 + 2*n1*n2 + 2*n2*n2 - kap * (n1 + n2))
    return t
def J0(i):
    t = ZERO
    for d in range(0, i + 3):
        for a in range(1, d + 2):
            t = t - (qb(d, 2 * a - 1) * qb(i + a, 2 * d)).sh(2*(a*a - a*d + d*d) - 2*i*d + d + 1 - 2*a)
    return t
ok = True
for i in range(11):
    ok &= P1(i, 2 * i) == X(4, 2 * i, 1, 1).inv()
    ok &= J0(i) == -(X(4, 2 * i, 1, 3).inv())
    U = P1(i + 1, 2 * i + 1); V = P1(i + 2, 2 * i + 1)
    ok &= U == X(4, 2 * i + 1, 1, 2).inv()
    ok &= V - U - U.sh(1) == X(4, 2 * i + 1, 1, 4).inv()
report('Theorem 140 (b): K(i,0), J(i,0), U_i, V_i - (1+Q)U_i are X~_{2i}(1,1), -X~_{2i}(1,3), X~_{2i+1}(1,2), X~_{2i+1}(1,4), i <= 10', ok)

# ---------------------------------------------------------------- 4. Lemma P117
PREC = 150; OFF = 60; M = PREC + OFF
def tr(p): return fmpz_poly(p.coeffs()[:M + 1]) if p.degree() > M else p
def inv(a):
    c = a.coeffs(); out = [0] * (M + 1); out[0] = c[0]
    for n in range(1, M + 1):
        s = 0
        for kk in range(1, min(n, len(c) - 1) + 1):
            if c[kk]: s += c[kk] * out[n - kk]
        out[n] = -s * c[0]
    return fmpz_poly(out)
QP = {0: fmpz_poly([1])}
def qp(n):
    if n not in QP: QP[n] = tr(qp(n - 1) * fmpz_poly([1] + [0] * (n - 1) + [-1]))
    return QP[n]
IQ = {}
def iqp(n):
    if n not in IQ: IQ[n] = inv(qp(n))
    return IQ[n]
IQinf = inv(tr(qp(M)))
def store(lp):
    if lp.zero(): return fmpz_poly([])
    assert lp.e + OFF >= 0
    return tr(fmpz_poly([0] * (lp.e + OFF) + lp.p.coeffs())) if lp.e + OFF <= M else fmpz_poly([])
def Nk(k, r, s_):
    p, pp = k + 1, 2 * k + 1; t = ZERO
    for n in range(-12, 13):
        t = t + ONE.sh(p * pp * n * n + (pp * r - p * s_) * n) - ONE.sh(p * pp * n * n + (pp * r + p * s_) * n + r * s_)
    return t
ok = True
for k in range(2, 8):
    for r in range(0, k + 2):
        for s_ in range(-1, k + 3):
            if (r - s_) % 2: e4 = None
            lhs_ = fmpz_poly([])
            for L in range(0, 40):
                x = X(k, L, r, s_)
                if x is None or x.zero() or (L * L) % 4: continue
                lhs_ += tr(store(x.sh(L * L // 4)) * iqp(L))
            e2 = (r - s_) ** 2
            if e2 % 4: continue
            rhs_ = tr(store(Nk(k, s_, 2 * r).sh(e2 // 4)) * IQinf)
            a, b = lhs_.coeffs()[:PREC + OFF - 10], rhs_.coeffs()[:PREC + OFF - 10]
            a += [0] * (PREC + OFF - 10 - len(a)); b += [0] * (PREC + OFF - 10 - len(b))
            ok &= a == b
report(f'Lemma P117: sum_L Q^(L^2/4) X^(k)_L(r,s)/(Q)_L = Q^((r-s)^2/4) N^(k)(s,2r)/(Q)oo, k = 2..7, r = 0..k+1, s = -1..k+2, below Q^{PREC - 10}', ok)
print('\nALL OK' if ok_all else '\nSOME CHECKS FAILED')
