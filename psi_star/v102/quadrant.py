"""Addendum v102: the rule of v101 inside the quadrant; one functional L for every k.

Notation: 0 < |Q| < 1; u_k = Ghat(-Q^k) the lattice values of the member y = q at 1/q (v85, Theorem 94 of v92);
P_1, P_3 the cone sums of k = 1 (u_0 = -P_1, u_{-1} = -Q P_3, Theorem 103 of v96).

For a Laurent series g(t) = sum_s g_s t^s (finitely many negative s):

    L[g] = sum_{a,B >= 1} Q^{aB} g_{a+B-1}  -  sum_{a,B <= 0} Q^{aB} g_{a+B-1}
         = sum_{s >= 1} g_s D+_s - sum_{s <= -1} g_s D-_s,
    D+_s = sum_{a=1}^{s} Q^{a(s+1-a)},   D-_s = sum_{a=s+1}^{0} Q^{a(s+1-a)}.

A. The tilt in the coordinates of the cone does not work: u_{-j} = A_j P_1 + B_j P_3 + C_j with Laurent polynomials
   that grow with j, whereas the cone sums with the weight Q^{jn} and the cone moved along are +-P_1, +-P_3 or 0;
   with the cone fixed, the difference to P_3 at j = 1 is an infinite series along the edge.
B. Lemma P80: u_k = (1/2) Q^{-k} (Q)_inf L[t^k/(t;Q)_inf] for every integer k (here k = -10..10), as power series.
C. Theorem 110: the rule of v101 is the statement
       -Q^{Q(a)} N^-_a(Q) = (1/2)(Q)_inf * sum over n_1 <= ... <= n_{k-1} of
             Q^{e0 + c} prod [..] (1/(Q)_c) L[ t^{-c} (t Q^{-m};Q)_c/(t;Q)_inf ]              (F_1),
   and for F_3 with -L[ t^{-c-1} (t Q^{1-m};Q)_c/(t;Q)_inf ] and no factor Q^c.
   Computed here directly from L (no lattice values, no recurrence) and compared with the cone sums, k = 2, 3.
   C1: the explicit form for k = 2,
       R_{2,l} = (1/2)(Q)_inf sum_m (-1)^m Q^{m(m+1)/2 + chi(m+1)}/(Q)_{2m+chi} L[t^{-m-chi}(Q/t;Q)_m/(t Q^{m+chi};Q)_inf].

python3 quadrant.py [order] [kmax]     (default order 120: a few seconds; with kmax also part E: k = 4..kmax, the
                                        statement of Observation M11 for these k; the log is `300 5`, a few minutes)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx

OUT = int(sys.argv[1]) if len(sys.argv) > 1 else 120
MARGIN = 40
ORD = OUT + MARGIN
ctx.cap = ORD + 1
Qv = fmpq_series([0, 1]); ONE = fmpq_series([1]); ZERO = fmpq_series([0]); HALF = fmpq_series([fmpq(1, 2)])

def mono(e):
    if e > ORD: return ZERO
    return fmpq_series([0]*e + [1])
_po = {0: ONE}; _ipo = {}
def poch(n):
    if n not in _po: _po[n] = poch(n - 1)*(ONE - mono(n))
    return _po[n]
def ipoch(n):
    if n < 0: return ZERO
    if n not in _ipo: _ipo[n] = ONE/poch(n)
    return _ipo[n]
_g = {}
def gauss(A, B):
    if B < 0 or B > A: return ZERO
    if (A, B) not in _g: _g[A, B] = poch(A)*ipoch(B)*ipoch(A - B)
    return _g[A, B]
QINF = poch(ORD)
def coeffs(s):
    c = s.coeffs()
    return [Fr(int(x.p), int(x.q)) for x in c] + [Fr(0)]*(ORD + 1 - len(c))
def shifted(s, e):
    if e >= 0: return mono(e)*s
    c = s.coeffs()
    assert all(x == 0 for x in c[:-e]), "negative power"
    assert -e <= MARGIN, "margin too small"
    return fmpq_series(list(c[-e:]))
def report(name, a, b):
    ca, cb = coeffs(a), coeffs(b)
    first = next((i for i in range(OUT + 1) if ca[i] != cb[i]), None)
    print("   %s: %s   (first coefficients: %s)" % (name, "equal to Q^%d" % OUT if first is None else "DIFFER at Q^%d" % first, ' '.join(str(x) for x in cb[:12])), flush=True)

def cone_neg(k, al, be, tilt=0, fixed=None):
    """Q^{Q(a)} N^-_a(Q); with tilt and fixed = alpha0: weight Q^{tilt*n}, cone |2pn + alpha0| <= |Y| (k = 1 only).
       Returns (offset, series)."""
    p, pp = 2*k + 3, 2*k + 1
    Qa = Fr(al*al, 8*p) - Fr(be*be, 8*pp); co = {}
    R = int((ORD*4*p*pp)**0.5/(2*pp)) + 6 + abs(tilt)
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            Xc = X if fixed is None else 2*p*n + fixed
            if abs(Xc) > abs(Y): continue
            e = Fr(Y*Y, 8*pp) - Fr(X*X, 8*p) + Qa + tilt*n
            assert e.denominator == 1
            e = int(e)
            if e <= ORD: co[e] = co.get(e, Fr(0)) + (Fr(1) if abs(Xc) < abs(Y) else Fr(1, 2))*(1 if (n + v) % 2 == 0 else -1)
    off = min(min(co), 0)
    lst = [co.get(i + off, Fr(0)) for i in range(ORD + 1)]
    return off, fmpq_series([fmpq(c.numerator, c.denominator) for c in lst])

_dp = {}; _dm = {}
def Dplus(s):
    if s not in _dp:
        co = [0]*(ORD + 1)
        for a in range(1, s + 1):
            e = a*(s + 1 - a)
            if e <= ORD: co[e] += 1
        _dp[s] = fmpq_series(co)
    return _dp[s]
def Dminus(s):
    if s not in _dm:
        co = [0]*(ORD + 1)
        for a in range(s + 1, 1):
            e = a*(s + 1 - a)
            if e <= ORD: co[e] += 1
        _dm[s] = fmpq_series(co)
    return _dm[s]
def L(gs, smin, smax):
    """gs(s) -> series; sum over smin <= s <= smax"""
    tot = ZERO
    for s in range(smin, smax + 1):
        if s == 0: continue
        g = gs(s)
        tot = tot + g*Dplus(s) if s > 0 else tot - g*Dminus(s)
    return tot

# ---------------------------------------------------------------- A
print("A. the tilt in the coordinates of the cone")
P1 = cone_neg(1, 3, 1)[1]; P3 = cone_neg(1, 1, 1)[1]
U = {0: -P1, -1: -Qv*P3}
# upward: u_k = 1 - Q^{k-1} u_{k-1} + Q^{k-2} u_{k-2};  u_1 needs Q^{-1} u_{-1} = -P_3
U[1] = ONE - U[0] - P3
for k in range(2, 12): U[k] = ONE - mono(k - 1)*U[k - 1] + mono(k - 2)*U[k - 2]
j = 0
while j - 2 >= -12:
    U[j - 2] = mono(2 - j)*(U[j] - ONE) + Qv*U[j - 1]; j -= 1
# symbolic: u_{-j} = A P_1 + B P_3 + C with Laurent polynomials (dict exponent -> coefficient)
def padd(x, y, s=1):
    r = dict(x)
    for e, c in y.items():
        r[e] = r.get(e, 0) + s*c
        if r[e] == 0: del r[e]
    return r
def pmul(x, e0): return {e + e0: c for e, c in x.items()}
def pstr(x):
    if not x: return "0"
    def term(e, c):
        if e == 0: return "%+d" % c
        return ("+" if c > 0 else "-") + ("" if abs(c) == 1 else str(abs(c))) + ("Q" if e == 1 else "Q^%d" % e)
    return ' '.join(term(e, c) for e, c in sorted(x.items()))
S = {0: ({0: -1}, {}, {}), -1: ({}, {1: -1}, {})}
j = 0
while j - 2 >= -6:
    a = tuple(padd(pmul(padd(S[j][i], {0: 1} if i == 2 else {}, -1), 2 - j), pmul(S[j - 1][i], 1)) for i in range(3))
    S[j - 2] = a; j -= 1
for j in range(0, 7):
    A_, B_, C_ = S[-j]
    chk = ZERO
    for (pl, ser) in ((A_, P1), (B_, P3), (C_, ONE)):
        for e, c in pl.items(): chk = chk + c*mono(e)*ser
    ok = coeffs(chk)[:OUT + 1] == coeffs(U[-j])[:OUT + 1]
    print("   u_%d = (%s) P_1 + (%s) P_3 + (%s)   [%s]" % (-j, pstr(A_), pstr(B_), pstr(C_), "ok" if ok else "WRONG"))
print("   cone moved along with the tilt (alpha = 3 - 2j): the sum is Q^shift times")
for j in range(0, 11):
    al = 3 - 2*j
    off, s = cone_neg(1, al, 1)
    cs = coeffs(s)[:OUT + 1]
    def strip(lst):
        i = next((i for i, x in enumerate(lst) if x != 0), None)
        return (None, []) if i is None else (i, lst[i:])
    v, body = strip(cs)
    name = "0" if v is None else None
    for nm, ser in (("P_1", P1), ("P_3", P3)):
        w, ref = strip(coeffs(ser)[:OUT + 1])
        for sg in (1, -1):
            if name is None:
                L_ = min(len(body), len(ref)) - 30
                if body[:L_] == [sg*x for x in ref[:L_]]: name = ("+" if sg == 1 else "-") + nm
    print("      j = %d (alpha = %d): %s" % (j, al, name))
off, T1 = cone_neg(1, 1, 1, fixed=3)          # exponent of P_3 (= that of P_1 plus n), cone of P_1
d = coeffs(T1 - P3)[:OUT + 1] if off == 0 else None
nz = [i for i, x in enumerate(d) if x != 0]
print("   cone fixed, j = 1: (sum over the cone of P_1 with the exponent of P_3) - P_3 has %d nonzero coefficients up to Q^%d;" % (len(nz), OUT))
print("      exponents %s ..., coefficients %s ..." % (nz[:10], [str(d[i]) for i in nz[:10]]))

# ---------------------------------------------------------------- B
print("B. Lemma P80: u_k = (1/2) Q^{-k} (Q)_inf L[t^k/(t;Q)_inf], k = -10..10")
worst = None
for k in range(-10, 11):
    # g_s = 1/(Q)_{s-k}; s >= k.  Positive quadrant: D+_s has valuation s; needed up to s = ORD.
    val = HALF*QINF*L(lambda s: ipoch(s - k), min(k, 1), ORD)
    lhs = shifted(val, -k) if k > 0 else mono(-k)*val
    ca, cb = coeffs(lhs), coeffs(U[k])
    lim = OUT
    first = next((i for i in range(lim + 1) if ca[i] != cb[i]), None)
    if first is not None: worst = (k, first)
print("   all 21 equal to Q^%d" % OUT if worst is None else "   DIFFER: k = %d at Q^%d" % worst)

# ---------------------------------------------------------------- C
def Lg(c, mu, d, need):
    """Q^{mu(mu+1)/2} * L[t^{-d} (t Q^{-mu};Q)_c/(t;Q)_inf] for c >= mu >= -1, to order `need` (a power series)."""
    if mu >= 0:
        w = c - mu
        cf = [gauss(mu, i)*mono((mu - i)*(mu - i + 1)//2) for i in range(mu + 1)]
        def gs(s):
            E = s + d; tot = ZERO
            for i in range(mu + 1):
                if E - i < 0: break
                if w*(E - i) + (mu - i)*(mu - i + 1)//2 > need: continue
                t = cf[i]*mono(w*(E - i))*ipoch(E - i)
                tot = tot + t if i % 2 == 0 else tot - t
            return tot
    else:                                       # mu = -1: 1/((1 - t)(t Q^{c+1};Q)_inf)
        assert mu == -1
        part = {}
        def gs(s):
            E = s + d
            if E < 0: return ZERO
            if E not in part:
                part[E] = (part[E - 1] if E >= 1 else ZERO) + mono((c + 1)*E)*ipoch(E) if E >= 1 else ONE
            return part[E]
        for E in range(0, need + d + 2): gs(E - d)
    return L(gs, -d, max(need, 0))

def rule(k, l, b=0):
    chi = [1 if l > r else 0 for r in range(1, k)]
    total = ZERO; emin = [0]
    def rec(idx, ns, coef, e_acc, c_acc):
        nonlocal total
        if idx == k - 1:
            m = ns[-1]; c = c_acc
            if c < 0: return False
            mu, d = (m, c) if b == 0 else (m - 1, c + 1)
            assert c >= mu
            e = e_acc + m*c + (c if b == 0 else 0) - mu*(mu + 1)//2
            emin[0] = min(emin[0], e)
            if e > ORD: return False
            s = Lg(c, mu, d, ORD - e)*ipoch(c)
            sc = s.coeffs(); val = next((i for i, x in enumerate(sc) if x != 0), None)
            if val is None or e + val > ORD: return False
            t = shifted(coef*s, e)
            total = total + t if b == 0 else total - t
            return True
        start = ns[-1] if ns else 0
        any_hit = False; n = start
        while True:
            c_new = c_acc + 2*n + chi[idx] - b
            e_new = e_acc - (n*n + (1 - b)*n)
            co = coef
            if ns:
                if c_acc < 0:
                    if n > start + 3 and n*n > 4*ORD + 40: break
                    n += 1; continue
                co = coef*gauss(n - ns[-1] + c_acc, c_acc); e_new -= (n - ns[-1])*c_acc
            hit = rec(idx + 1, ns + [n], co, e_new, c_new)
            any_hit = any_hit or hit
            if not hit and n > start + 3 and n*n > 4*ORD + 40: break
            if n > 3*int(ORD**0.5) + 12: break
            n += 1
        return any_hit
    rec(0, [], ONE, 0, 0)
    return HALF*QINF*total, emin[0]

print("C. Theorem 110: the rule as one functional, against the cone sums")
for (k, l) in ((2, 1), (2, 2), (3, 1), (3, 2), (3, 3)):
    r, em = rule(k, l)
    report("F_1(%d,%d): (1/2)(Q)_inf sum L[...] = -Q^{Q(a)} N^-" % (k, l), r, -cone_neg(k, 2*k + 1, 2*k - 2*l + 1)[1])
for (k, l) in ((2, 1), (2, 2), (3, 1), (3, 2), (3, 3)):
    r, em = rule(k, l, 1)
    report("F_3(%d,%d): -(1/2)(Q)_inf sum L[...] = Q^{Q(a)} N^-" % (k, l), r, cone_neg(k, 1, 2*k - 2*l + 1)[1])
print("C1. k = 2 in explicit form")
for l in (1, 2):
    chi = l - 1; tot = ZERO; m = 0
    while m*(m + 1)//2 + chi*(m + 1) <= ORD:
        e = m*(m + 1)//2 + chi*(m + 1); w = m + chi
        def gs(s, m=m, w=w):
            E = s + m + chi; t = ZERO
            for i in range(m + 1):
                if E + i < 0: continue
                x = gauss(m, i)*mono(i*(i + 1)//2 + w*(E + i))*ipoch(E + i)
                t = t + x if i % 2 == 0 else t - x
            return t
        s = L(gs, -(2*m + chi), ORD - e)*ipoch(2*m + chi)*mono(e)
        tot = tot + s if m % 2 == 0 else tot - s
        m += 1
    report("R_{2,%d} explicit = -Q^{Q(a)} N^-" % l, HALF*QINF*tot, -cone_neg(2, 5, 5 - 2*l)[1])

if len(sys.argv) > 2:
    KMAX = int(sys.argv[2])
    print("E. k = 4 .. %d (the same formula, not tested in v101)" % KMAX)
    for k in range(4, KMAX + 1):
        for l in range(1, k + 1):
            r, em = rule(k, l)
            report("F_1(%d,%d)" % (k, l), r, -cone_neg(k, 2*k + 1, 2*k - 2*l + 1)[1])
        for l in range(1, k + 1):
            r, em = rule(k, l, 1)
            report("F_3(%d,%d)" % (k, l), r, cone_neg(k, 1, 2*k - 2*l + 1)[1])
