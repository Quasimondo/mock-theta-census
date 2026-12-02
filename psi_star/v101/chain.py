"""Addendum v101: the negative halves for k >= 2 from the lattice values of the case k = 1 (Observation M11).

T_{k,l}(Q) = -Q^{Q(a)} N^-_a(Q), (al, be) = (2k+1, 2k-2l+1): the series of negative coefficients of the Maass form with
positive half F_1(k, l; q) (v99), from the cone sum |X| <= |Y| with weight 1/2 on the boundary.

u_j = Ghat(-Q^j), j <= 0: the lattice values of the member y = q at 1/q (v85; double sums in Theorem 94 of v92);
here u_0 = -P_1, u_{-1} = -Q P_3 from the cone sums (Theorem 103 of v96) and u_{j-2} = Q^{2-j}(u_j - 1) + Q u_{j-1}.

The rule:  in F_1(k, l; 1/Q) = sum over n_1 <= ... <= n_{k-1} <= n, sum over n first, with
           sum_{n >= 0} Q^{j n} Q^{-n(n+1)} (Q;Q)_n  :=  u_j.
Result (c_i = sum_{r <= i} (2 n_r + chi(l > r)), c = c_{k-1}, m = n_{k-1}):

  R_{k,l}(Q) = sum_{0 <= n_1 <= ... <= n_{k-1}} Q^{e0} prod_{i <= k-2} [n_{i+1} - n_i + c_i; c_i]_Q
               * (1/(Q;Q)_c) sum_{j=0}^{c} (-1)^j [c; j]_Q Q^{j(j-1)/2 + (1 - m) j} u_{j-c},
  e0 = -sum_{i <= k-1} (n_i^2 + n_i) - sum_{i <= k-2} (n_{i+1} - n_i) c_i + m c.

A. k = 2: R_{2,l} = T_{2,l}, l = 1, 2, as exact power series.
B. k = 3: R_{3,l} = T_{3,l}, l = 1, 2, 3.
D. F_3(k, l): the component (1, 2k-2l+1), k = 2, 3; the same rule with
           sum_{n >= 1} Q^{j n} Q^{-n^2} (Q;Q)_{n-1}  :=  Q^{j-1} u_{j-1}      (this is -F_3-type: z q G(z q) at 1/q),
   and H_n(k, l; 1; q) (c_i = sum_{r <= i} (2 n_r + chi(l > r)) - i, exponents n_i^2).
C. sigma: the series sum_n Q^{-n(n+1)} (Q^2;Q^2)_n = F_2(1,1;1/Q), after Euler's expansion of (Q^2;Q^2)_n, summed over
   the convergent quadrant and halved, gives
   sigma*(q) = -2 (q;q)_inf sum_{c,d >= 1} q^{c(2d-1)}/(q;q)_{c+d-1}   (checked against sigma*(q) = -2 sum q^{n+1}(q^2;q^2)_n).

python3 chain.py [order]      (default 150: a few seconds; order 600: about two minutes)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx

OUT = int(sys.argv[1]) if len(sys.argv) > 1 else 150       # the order to which the series are compared
ORD = OUT + 8                                              # working order (terms are shifted down by a few powers)
ctx.cap = ORD + 1
Qv = fmpq_series([0, 1])
ONE = fmpq_series([1])
ZERO = fmpq_series([0])

def mono(e):
    """Q^e for 0 <= e <= ORD (else 0)"""
    if e > ORD: return ZERO
    return fmpq_series([0]*e + [1])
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
def coeffs(s):
    c = s.coeffs()
    return [Fr(int(x.p), int(x.q)) for x in c] + [Fr(0)]*(ORD + 1 - len(c))

def cone_neg(k, al, be):
    """Q^{Q(a)} N^-_a(Q) as a series"""
    p, pp = 2*k + 3, 2*k + 1
    Qa = Fr(al*al, 8*p) - Fr(be*be, 8*pp); co = [Fr(0)]*(ORD + 1)
    R = int((ORD*4*p*pp)**0.5/(2*pp)) + 4
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            e = Fr(Y*Y, 8*pp) - Fr(X*X, 8*p) + Qa
            assert e.denominator == 1
            if e <= ORD: co[int(e)] += (Fr(1) if abs(X) < abs(Y) else Fr(1, 2))*(1 if (n + v) % 2 == 0 else -1)
    return fmpq_series([fmpq(c.numerator, c.denominator) for c in co])

# the lattice values of k = 1
U = {0: -cone_neg(1, 3, 1), -1: -Qv*cone_neg(1, 1, 1)}
j = 0
while j - 2 >= -(2*ORD + 8):
    U[j - 2] = mono(2 - j)*(U[j] - ONE) + Qv*U[j - 1]
    j -= 1

def shifted(s, e):
    """Q^e * s for an integer e that may be negative; asserts that no negative power survives"""
    if e >= 0: return mono(e)*s
    c = s.coeffs()
    assert all(x == 0 for x in c[:-e]), "negative power"
    return fmpq_series(list(c[-e:]))

def inner(c, m, b):
    """b = 0: (1/(Q)_c) sum_j (-1)^j [c; j] Q^{j(j-1)/2 + (1-m) j} u_{j-c};
       b = 1: -(1/(Q)_c) sum_j (-1)^j [c; j] Q^{j(j-1)/2 + (1-m) j + j - c - 1} u_{j-c-1}.
       Returned as (offset, series) with offset <= 0."""
    ex = lambda j: j*(j - 1)//2 + (1 - m)*j + (b*(j - c - 1))
    off = min(ex(j) for j in range(c + 1))
    tot = ZERO
    for j in range(c + 1):
        e = ex(j) - off
        if e > ORD: continue
        t = mono(e)*gauss(c, j)*U[j - c - b]
        tot = tot + t if j % 2 == 0 else tot - t
    tot = tot*ipoch(c)
    return off, (tot if b == 0 else -tot)

def rule(k, l, b=0):
    chi = [1 if l > r else 0 for r in range(1, k)]          # chi(l > r), r = 1..k-1
    total = ZERO
    def rec(idx, ns, coef, e_acc, c_acc):
        nonlocal total
        # idx: number of indices chosen; ns: chosen n_1..n_idx; coef: product of binomials; e_acc: exponent so far; c_acc = c_idx
        if idx == k - 1:
            m = ns[-1]; c = c_acc
            if c < 0: return False                              # the binomial vanishes
            assert c >= m - b
            off, s = inner(c, m, b)
            e = e_acc + m*c + off
            # lowest possible exponent of this term: e + (valuation of s); skip if beyond the order
            sc = s.coeffs(); val = next((i for i, x in enumerate(sc) if x != 0), None)
            if val is None or e + val > ORD: return False
            total = total + shifted(coef*s, e)
            return True
        start = ns[-1] if ns else 0
        any_hit = False; n = start
        while True:
            c_new = c_acc + 2*n + chi[idx] - b
            e_new = e_acc - (n*n + (1 - b)*n)
            co = coef
            if ns:        # the binomial [n_{i+1} - n_i + c_i; c_i] and the power Q^{-(n_{i+1}-n_i) c_i} for i = idx (previous index)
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
    return total

def report(name, a, b):
    ca, cb = coeffs(a), coeffs(b)
    first = next((i for i in range(OUT + 1) if ca[i] != cb[i]), None)
    print("   %s: %s   (first coefficients: %s)" % (name, "equal to Q^%d" % OUT if first is None else "DIFFER at Q^%d" % first, ' '.join(str(x) for x in cb[:14])), flush=True)

print("A. k = 2, order %d" % OUT)
for l in (1, 2):
    report("R_{2,%d} = T_{2,%d}" % (l, l), rule(2, l), -cone_neg(2, 5, 5 - 2*l))
print("B. k = 3")
for l in (1, 2, 3):
    report("R_{3,%d} = T_{3,%d}" % (l, l), rule(3, l), -cone_neg(3, 7, 7 - 2*l))
print("D. F_3: the component (1, 2k-2l+1), with sum_{n >= 1} Q^{j n} Q^{-n^2} (Q;Q)_{n-1} := Q^{j-1} u_{j-1}")
for (k, l) in ((2, 1), (2, 2), (3, 1), (3, 2), (3, 3)):
    report("R3_{%d,%d} = Q^{Q(a)} N^-" % (k, l), rule(k, l, 1), cone_neg(k, 1, 2*k - 2*l + 1))
print("C. sigma*")
ss = ZERO; n = 0
p2 = ONE
while n + 1 <= ORD:
    ss = ss + mono(n + 1)*p2
    n += 1
    p2 = p2*(ONE - mono(2*n)) if 2*n <= ORD else p2
sig_star = -2*ss
ds = ZERO
for c in range(1, ORD + 1):
    d = 1
    while c*(2*d - 1) <= ORD:
        ds = ds + mono(c*(2*d - 1))*ipoch(c + d - 1); d += 1
report("sigma*(q) = -2 (q)_inf sum q^{c(2d-1)}/(q)_{c+d-1}", -2*poch(ORD)*ds, sig_star)
