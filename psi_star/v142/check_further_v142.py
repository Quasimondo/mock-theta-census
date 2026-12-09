"""Further check of addendum v142 (Claude Opus, 9 Dec 2026): Theorem 138 directly, for all 16 pairs (l, j), including the eight
with l - rho_j odd, which the Lemma P115 part of check_v142.py skipped (it only took r - s even). Lambda_{l,j} is summed from the
formula of Theorem 137 (c) used in the proof, eta Q^{-(l-rho)^2/4} sum_{s = l - rho mod 2} Q^{s^2/4} X_s(l, rho)/(Q)_s, and compared
with eta N(rho_j, 2l)/(Q)oo, exactly below Q^280. The helpers (Laurent polynomials, X_L, the table of eta and rho) are copied
from my check_v142.py; nothing from the scripts of v136-v142."""

# ---------------------------------------------------------------- Laurent polynomials: (low exponent, fmpz_poly)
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
def Nch(r, s_, p=5, pp=9):
    t = fmpz_poly([])
    for n in range(-20, 21):
        for e, c in ((p*pp*n*n + (pp*r - p*s_)*n, 1), (p*pp*n*n + (pp*r + p*s_)*n + r*s_, -1)):
            if 0 <= e + OFF <= M: t += fmpz_poly([0] * (e + OFF) + [c])
    return t                                       # stored
ok = True; info = []
for l in range(1, 5):
    for j in range(1, 5):
        eps, c, rho = TAB[l][j - 1]
        lhs = fmpz_poly([])
        for s in range(0, 60):
            x = coef(l, j, s)
            if x is None or x.p.degree() < 0: continue
            lhs += mul_sp(store(x), iqp(s))
        rhs = tr(fmpz_poly([0]*c + (eps*mul_sp(Nch(rho, 2*l), IQinf)).coeffs())) if c >= 0 else tr(fmpz_poly((eps*mul_sp(Nch(rho, 2*l), IQinf)).coeffs()[-c:]))
        good = eqs(lhs, rhs, PREC - 20); ok &= good; info.append(f'({l},{j}){"" if good else " FAIL"}')
report('Theorem 138: (Q)oo Lambda_{l,j} = eta_{l,j} N(rho_j, 2l) for all l, j = 1..4 (l - rho odd included), below Q^' + str(PREC - 20), ok)
# control: the other sign of eta at (1, 2) fails
eps, c, rho = TAB[1][1]
lhs = fmpz_poly([])
for s in range(0, 60):
    x = coef(1, 2, s)
    if x is None or x.p.degree() < 0: continue
    lhs += mul_sp(store(x), iqp(s))
rhs = tr(fmpz_poly([0]*c + (-eps*mul_sp(Nch(rho, 2), IQinf)).coeffs()))
report('control: eta_{1,2} with the other sign fails', not eqs(lhs, rhs, PREC - 20))
print('ALL OK' if ok_all else 'SOME FAILED')
