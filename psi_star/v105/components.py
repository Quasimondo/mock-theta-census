"""Addendum v105: q-series for all components of the vector of Bringmann, Lovejoy and Rolen, and the rule of v101 on them.

Notation: p = 2k+3, p' = 2k+1, be = 2k-2l+1, H_n(k, l; b; q) the polynomials of the paper ((1.1) there).
Two families of series, for odd al:
  family 1 (from the Bailey pair relative to 1, beta_n = H_n(k, l; 1; q)):
      A_al(k, l; q) = sum_{n >= 1} (-1)^n q^{n(n-1)/2} (q)_{n-1} phi_al(q^n) H_n(k, l; 1; q),
      phi_1 = x (this is F_3), phi_3 = 1, phi_5 = 1/x + (1 - x)/q, phi_7, ... from a triangular system (computed below);
  family 2 (from the pair relative to q, beta_n = H_n(k, l; 0; q)), al = p - 2m, m = 1, 2, ...:
      B_al(k, l; q) = sum_{n >= 0} (-1)^n q^{n(n+1)/2} (q)_n psi_m(q^n) H_n(k, l; 0; q),
      psi_1 = 1 (this is F_1), psi_2 = 1 + 1/x, ...
Theorem 113 (Hecke forms):
      A_al = - sum_{n >= 1} sum_{nu = -n}^{n-1} (-1)^{n+nu} q^{p n^2/2 - al n/2 - (p' nu^2 + be nu)/2} (1 + q^{al n}),
      B_al =   sum_{n >= 0} sum_{|nu| <= n}     (-1)^{n+nu} q^{p n^2/2 + al n/2 - (p' nu^2 + be nu)/2} (1 - q^{(p - al)(2n+1)/2}).
Parts:
For every k <= kmax, every l and every odd al <= 2k+1, and both families, three comparisons to the given order:
  - the series against its Hecke form (Theorem 113);
  - the series against the positive cone sum N+ of the component (al, be) (normalised to start at q^0) plus the Laurent
    polynomial of Corollary 9;
  - the rule of v101 on the series against the negative cone sum N- plus the same Laurent polynomial at 1/Q (Observation M15).
The rule: a term Q^{j n} Q^{-n(n+1)} (Q)_n is replaced by u_j (family 2), a term Q^{j n} Q^{-n^2} (Q)_{n-1} by Q^{j-1} u_{j-1}
(family 1); u_j the lattice values of k = 1 (u_0 = -P_1, u_{-1} = -Q P_3 from the cone sums, the others by the three-term relation).

python3 components.py [order] [kmax]      (default 120 3)
"""
import sys
from fractions import Fraction as Fr
import sympy as sp
from flint import fmpq_series, fmpq, ctx

OUT = int(sys.argv[1]) if len(sys.argv) > 1 else 120
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3
SH = 12                                    # all series are carried times Q^SH (negative powers occur)
ORD = OUT + SH + 8
ctx.cap = ORD + 1
Qv = fmpq_series([0, 1]); ONE = fmpq_series([1]); ZERO = fmpq_series([0])
def mono(e):
    assert e >= 0, e
    return ZERO if e > ORD else fmpq_series([0]*e + [1])
_po = {0: ONE}; _ipo = {}
def poch(n):
    if n not in _po: _po[n] = poch(n - 1)*(ONE - mono(n))
    return _po[n]
def ipoch(n):
    if n not in _ipo: _ipo[n] = ONE/poch(n)
    return _ipo[n]
_g = {}
def gauss(A, B):
    if B < 0 or B > A: return ZERO
    if (A, B) not in _g: _g[A, B] = poch(A)*ipoch(B)*ipoch(A - B)
    return _g[A, B]
def co(s):
    c = s.coeffs()
    return [Fr(int(x.p), int(x.q)) for x in c][:ORD + 1] + [Fr(0)]*(ORD + 1 - len(c))
def from_dict(d):
    """series Q^SH * sum d[e] Q^e"""
    c = [Fr(0)]*(ORD + 1)
    for e, v in d.items():
        if e + SH < 0: raise ValueError("exponent below -SH")
        if e + SH <= ORD: c[e + SH] += v
    return fmpq_series([fmpq(x.numerator, x.denominator) for x in c])
def compare(x, y):
    """x, y carried times Q^SH. Returns a description of x - y up to Q^OUT."""
    cx, cy = co(x), co(y)
    d = {i - SH: cx[i] - cy[i] for i in range(OUT + SH + 1) if cx[i] != cy[i]}
    if not d: return "equal to Q^%d" % OUT
    if max(d) < OUT//2: return "differ by the Laurent polynomial " + " ".join("%+d Q^%d" % (int(v), e) for e, v in sorted(d.items()))
    return "DIFFER (first at Q^%d)" % min(d)

# ---------- the weights phi_al, psi_m (sympy, coefficients Laurent polynomials in q) ----------
q, x = sp.symbols('q x')
def qp(a, n):
    r = sp.Integer(1)
    for i in range(n): r *= (1 - a*q**i)
    return r
def solve_weights(basis, target, lo, hi):
    cs = sp.symbols('c0:%d' % len(basis))
    expr = sp.expand(sum(c*b[1] for c, b in zip(cs, basis)) - target)
    sol = sp.solve([sp.Eq(expr.coeff(x, e), 0) for e in range(lo, hi + 1)], cs, dict=True)[0]
    return sp.expand(sum(sol.get(c, 0)*b[0] for c, b in zip(cs, basis)))
def laurent(expr):
    """{power of x: {power of q: integer}}"""
    out = {}
    expr = sp.expand(expr)
    for term in sp.Add.make_args(expr):
        if term == 0: continue
        cx_, ex = term.as_coeff_exponent(x)
        cq, eq = sp.expand(cx_).as_coeff_exponent(q)
        out.setdefault(int(ex), {}); out[int(ex)][int(eq)] = out[int(ex)].get(int(eq), 0) + int(cq)
    return out
J = KMAX
# family 1: weight x -> gamma x/(1-x)... in the normalisation gamma_r = (-1)^r q^{r(r-1)/2} G(q^r)/(1 - q^r):
#   phi = x -> G = x ;  phi = x^{-j} (x;q)_{j+1} -> G = x^{-j} (1-x) (x q^{-j}; q)_{2j+1} ;  target G = x^{-j} (1 + x^{2j+3})/(1 + x)
b1 = [(x, x)] + [(sp.expand(x**(-j)*qp(x, j + 1)), sp.expand(x**(-j)*(1 - x)*qp(x*q**(-j), 2*j + 1))) for j in range(J + 1)]
PHI = {}
for j in range(-1, J):
    PHI[2*j + 3] = laurent(solve_weights(b1, sp.expand(sp.cancel(x**(-j)*(1 + x**(2*j + 3))/(1 + x))), -J - 2, J + 4))
# family 2: psi = x^{-j} (q x; q)_j -> G = x^{-j} (x q^{1-j}; q)_{2j} ; target G = x^{-(m-1)} sum_{i<m} q^i x^{2i}
b2 = [(sp.expand(x**(-j)*qp(q*x, j)), sp.expand(x**(-j)*qp(x*q**(1 - j), 2*j))) for j in range(J + 2)]
PSI = {}
for m in range(1, J + 2):
    PSI[m] = laurent(solve_weights(b2, sp.expand(x**(-(m - 1))*sum(q**i*x**(2*i) for i in range(m))), -J - 3, 2*J + 4))
def show(w):
    return " + ".join("(%s) x^%d" % (" ".join("%+d q^%d" % (c, e) for e, c in sorted(d.items())), ex) for ex, d in sorted(w.items()))
print("weights of family 1:")
for al in sorted(PHI): print("   phi_%d = %s" % (al, show(PHI[al])))
print("weights of family 2:")
for m in sorted(PSI): print("   psi_%d = %s" % (m, show(PSI[m])))

# ---------- positive side ----------
def Hpoly(k, l, n, b):
    chi = [1 if l > r else 0 for r in range(1, k)]
    tot = ZERO
    def rec(idx, ns, coef, e, c):
        nonlocal tot
        if idx == k - 1:
            m = ns[-1] if ns else 0
            if k == 1: tot = tot + coef; return
            if c < 0: return
            if e <= ORD: tot = tot + coef*mono(e)*gauss(n - m + c, n - m)
            return
        start = ns[-1] if ns else 0
        for y in range(start, n + 1):
            c2 = c + 2*y + chi[idx] - b
            e2 = e + y*y + (1 - b)*y
            if e2 > ORD: break
            cf = coef
            if ns:
                if c < 0: continue
                cf = coef*gauss(y - ns[-1] + c, y - ns[-1])
            rec(idx + 1, ns + [y], cf, e2, c2)
    rec(0, [], ONE, 0, 0)
    return tot
def series_pos(k, l, fam, w):
    """Q^SH times the series of family fam with weight w (in the variable q, here called Q)"""
    tot = ZERO
    n = 1 if fam == 1 else 0
    while True:
        base = n*(n - 1)//2 if fam == 1 else n*(n + 1)//2
        lowest = base + min(ex*n + min(d) for ex, d in w.items())
        if lowest + SH > ORD and n > 3: break
        Hn = Hpoly(k, l, n, 1 if fam == 1 else 0)
        pf = poch(n - 1) if fam == 1 else poch(n)
        acc = ZERO
        for ex, d in w.items():
            for eq, c in d.items():
                e = base + ex*n + eq + SH
                assert e >= 0
                if e <= ORD: acc = acc + c*mono(e)
        t = acc*pf*Hn
        tot = tot + t if n % 2 == 0 else tot - t
        n += 1
    return tot
def hecke(k, l, fam, al):
    p, pp, be = 2*k + 3, 2*k + 1, 2*k - 2*l + 1
    d = {}
    n = 1 if fam == 1 else 0
    while True:
        any_ = False
        rng = range(-n, n) if fam == 1 else range(-n, n + 1)
        for nu in rng:
            e1 = Fr(p*n*n - al*n if fam == 1 else p*n*n + al*n, 2) - Fr(pp*nu*nu + be*nu, 2)
            e2 = e1 + (al*n if fam == 1 else Fr((p - al)*(2*n + 1), 2))
            sg = 1 if (n + nu) % 2 == 0 else -1
            for e, s in ((e1, -sg if fam == 1 else sg), (e2, -sg)):
                assert e.denominator == 1
                if e <= ORD: d[int(e)] = d.get(int(e), 0) + s; any_ = True
        if not any_ and n > 4: break
        n += 1
    return from_dict({e: Fr(v) for e, v in d.items()})
def cone_pos(k, al, be):
    p, pp = 2*k + 3, 2*k + 1
    d = {}
    R = int((2*ORD/1.0)**0.5) + 8
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            if pp*abs(X) <= p*abs(Y): continue
            e = Fr(X*X, 8*p) - Fr(Y*Y, 8*pp) - (Fr(al*al, 8*p) - Fr(be*be, 8*pp))
            assert e.denominator == 1
            if e <= ORD: d[int(e)] = d.get(int(e), 0) + (1 if (n + v) % 2 == 0 else -1)
    return from_dict({e: Fr(v) for e, v in d.items()})
def cone_neg(k, al, be):
    p, pp = 2*k + 3, 2*k + 1
    Qa = Fr(al*al, 8*p) - Fr(be*be, 8*pp); d = {}
    R = int((ORD*4*p*pp)**0.5/(2*pp)) + 6
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            e = Fr(Y*Y, 8*pp) - Fr(X*X, 8*p) + Qa
            assert e.denominator == 1
            if e <= ORD: d[int(e)] = d.get(int(e), 0) + (Fr(1) if abs(X) < abs(Y) else Fr(1, 2))*(1 if (n + v) % 2 == 0 else -1)
    return from_dict(d)

# ---------- negative side: the rule ----------
P1 = cone_neg(1, 3, 1); P3 = cone_neg(1, 1, 1)           # times Q^SH
def unshift(s):
    c = s.coeffs(); c = list(c) + [0]*(SH + 1)
    assert all(v == 0 for v in c[:SH])
    return fmpq_series(c[SH:])
P1 = unshift(P1); P3 = unshift(P3)
U = {0: -P1, -1: -Qv*P3}
j = 0
while j - 2 >= -(2*ORD + 8):
    U[j - 2] = mono(2 - j)*(U[j] - ONE) + Qv*U[j - 1]; j -= 1
U[1] = ONE - U[0] - P3                                     # u_1 = 1 - u_0 + Q^{-1} u_{-1}
for j in range(2, 2*KMAX + 4): U[j] = ONE - mono(j - 1)*U[j - 1] + mono(j - 2)*U[j - 2]
def inner(c, m, b, s):
    """b = 0: (1/(Q)_c) sum_j (-1)^j [c; j] Q^{j(j-1)/2 + (1-m) j} u_{j-c+s};
       b = 1: -(1/(Q)_c) sum_j (-1)^j [c; j] Q^{j(j-1)/2 + (1-m) j + (j-c-1+s)} u_{j-c-1+s}."""
    ex = lambda j: j*(j - 1)//2 + (1 - m)*j + b*(j - c - 1 + s)
    off = min(ex(j) for j in range(c + 1))
    tot = ZERO
    for j in range(c + 1):
        e = ex(j) - off
        if e > ORD: continue
        t = mono(e)*gauss(c, j)*U[j - c - b + s]
        tot = tot + t if j % 2 == 0 else tot - t
    tot = tot*ipoch(c)
    return off, (tot if b == 0 else -tot)
def rule(k, l, b, s, extra):
    """Q^SH Q^extra times the rule for the series with the factor Q^{s n} more than F_1 (b = 0) or F_3 (b = 1)"""
    chi = [1 if l > r else 0 for r in range(1, k)]
    total = ZERO
    def add(coef, sser, e):
        nonlocal total
        e += SH + extra
        if e >= 0: total = total + mono(e)*coef*sser if e <= ORD else total
        else:
            cc = (coef*sser).coeffs(); assert all(v == 0 for v in cc[:-e]), "below -SH"
            total = total + fmpq_series(list(cc[-e:]))
    def rec(idx, ns, coef, e_acc, c_acc):
        if idx == k - 1:
            m = ns[-1]; c = c_acc
            if c < 0: return False
            off, sser = inner(c, m, b, s)
            e = e_acc + m*c + off
            sc = sser.coeffs(); val = next((i for i, v in enumerate(sc) if v != 0), None)
            if val is None or e + val + SH + extra > ORD: return False
            add(coef, sser, e); return True
        start = ns[-1] if ns else 0
        any_hit = False; n = start
        while True:
            c_new = c_acc + 2*n + chi[idx] - b
            e_new = e_acc - (n*n + (1 - b)*n)
            cf = coef
            if ns:
                if c_acc < 0:
                    if n > start + 3 and n*n > 4*ORD + 40: break
                    n += 1; continue
                cf = coef*gauss(n - ns[-1] + c_acc, c_acc); e_new -= (n - ns[-1])*c_acc
            hit = rec(idx + 1, ns + [n], cf, e_new, c_new)
            any_hit = any_hit or hit
            if not hit and n > start + 3 and n*n > 4*ORD + 40: break
            if n > 3*int(ORD**0.5) + 12: break
            n += 1
        return any_hit
    assert k >= 2
    rec(0, [], ONE, 0, 0)
    return total
def rule_weight(k, l, fam, w):
    """the rule on the series of family fam with weight w: x = q^n = Q^{-n}, coefficients at q = 1/Q.
       family 1: (-1)^n q^{n(n-1)/2}(q)_{n-1} x^i = F_3-weight times q^{(i-1) n} = Q^{(1-i) n}: shift s = 1 - i;
       family 2: F_1-weight times q^{i n}: shift s = -i."""
    tot = ZERO
    for ex, d in w.items():
        for eq, c in d.items():
            s = (1 - ex) if fam == 1 else -ex
            tot = tot + c*rule(k, l, 1 if fam == 1 else 0, s, -eq)
    return tot

def lam(fam, al, be):
    """the Laurent polynomial of Corollary 9 as {exponent: coefficient}: family 1: -sum_{i=1}^{d-1} q^{-i(d-i)}, d = (al-be)/2;
       family 2: +sum_{i=0}^{e} q^{-i(e-i)}, e = (be-al)/2 (empty sums are 0)"""
    d = (al - be)//2; out = {}
    if fam == 1:
        for i in range(1, d): out[-i*(d - i)] = out.get(-i*(d - i), 0) - 1
    else:
        for i in range(0, -d + 1): out[-i*(-d - i)] = out.get(-i*(-d - i), 0) + 1
    return out
def lstr(d, var):
    return "0" if not d else " ".join("%+d %s^%d" % (c, var, e) for e, c in sorted(d.items()))
bad = 0
for k in range(2, KMAX + 1):
    p = 2*k + 3
    print("k = %d" % k)
    for l in range(1, k + 1):
        be = 2*k - 2*l + 1
        for al in range(1, 2*k + 2, 2):
            cp = cone_pos(k, al, be); cn = cone_neg(k, al, be)
            print("   l = %d, component (%d, %d):" % (l, al, be))
            for fam, w in ((1, PHI[al]), (2, PSI[(p - al)//2])):
                S = series_pos(k, l, fam, w)
                sg = -1 if fam == 1 else 1
                L = lam(fam, al, be)
                Lq = from_dict({e: Fr(c) for e, c in L.items()}); LQ = from_dict({-e: Fr(c) for e, c in L.items()})
                r1 = compare(S, hecke(k, l, fam, al)); r2 = compare(S, sg*cp + Lq); r3 = compare(rule_weight(k, l, fam, w), -sg*cn + LQ)
                bad += sum(0 if r.startswith("equal") else 1 for r in (r1, r2, r3))
                print("      family %d: Hecke form (Theorem 113): %s | series = %sN+ + (%s) (Corollary 9): %s | rule = %sN- + (%s) (Observation M15): %s"
                      % (fam, r1, "-" if sg < 0 else "+", lstr(L, "q"), r2, "+" if sg < 0 else "-", lstr({-e: c for e, c in L.items()}, "Q"), r3))
print("all equal" if bad == 0 else "%d FAILURES" % bad)
