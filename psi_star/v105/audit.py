"""Addendum v105, audit of the proof of Theorem 113 and Corollary 9 (added 3 Dec 2026 after an outside review).

 1. The specialised Bailey steps, each one separately, as exact power series (k = 2, 3, all l, j = 0..JMAX, order ORD):
      pair relative to 1 (beta_n = H_n(k,l;1;q), alpha_n of Lemma 3.1 of the paper):
        (2.2)   sum_{n>=1} (-1)^n q^{n(n+1)/2} (q)_{n-1} beta_n = sum_{n>=1} (-1)^n q^{n(n+1)/2} alpha_n/(1-q^n)
        (L_j)   sum_{n>=1} (-1)^n q^{n(n-1)/2 - jn} (q)_{n+j} beta_n = sum_{n>j} (-1)^n q^{n(n-1)/2 - jn} (q^{n-j};q)_{2j+1} alpha_n
      pair relative to q (beta_n = H_n(k,l;0;q)):
        (M_j)   sum_{n>=0} (-1)^n q^{n(n+1)/2 - jn} (q)_{n+j} beta_n = (1-q) sum_{n>=j} (-1)^n q^{n(n+1)/2 - jn} (q^{n-j+1};q)_{2j} alpha_n
 2. The two bases (sympy, J <= 6): lowest exponents and leading coefficients of x, x^{-j}(x;q)_{j+1} and of their images;
    the symmetry g(1/x) = x^{-2} g(x) of the images and of the targets; the same for the second family with g(1/(qx)) = g(x).
 3. Corollary 9 on the level of sets (k <= 8, all odd al <= 2k+1, all be): the set D of the Hecke form against the cone C in a
    box: D minus C and C minus D are the diagonal sets of the proof; al p' = be p never occurs.

python3 audit.py [ORD] [JMAX]      (default 150 3; a minute; needs python-flint and sympy)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 150
JMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3
SH = 4*JMAX + 6
W = ORD + SH + 4
ctx.cap = W + 1
ONE = fmpq_series([1]); ZERO = fmpq_series([0])
def mono(e):
    assert e >= 0, e
    return ZERO if e > W else fmpq_series([0]*e + [1])
_po = {0: ONE}
def poch(n):
    if n not in _po: _po[n] = poch(n - 1)*(ONE - mono(n))
    return _po[n]
_ip = {}
def ipoch(n):
    if n not in _ip: _ip[n] = ONE/poch(n)
    return _ip[n]
def gauss(A, B):
    if B < 0 or B > A: return ZERO
    return poch(A)*ipoch(B)*ipoch(A - B)
def qpoch_shift(e0, n):       # (q^{e0}; q)_n for an integer e0 (may be <= 0: then a factor 1 - q^{e0+i} with e0+i <= 0)
    r = ONE
    for i in range(n):
        e = e0 + i
        if e == 0: return ZERO
        assert e > 0
        r = r*(ONE - mono(e))
    return r
def H(k, l, n, b):
    chi = [1 if l > r else 0 for r in range(1, k)]
    tot = ZERO
    def rec(idx, ns, coef, e, c):
        nonlocal tot
        if idx == k - 1:
            m = ns[-1]
            if c < 0: return
            if e <= W: tot = tot + coef*mono(e)*gauss(n - m + c, n - m)
            return
        start = ns[-1] if ns else 0
        for y in range(start, n + 1):
            c2 = c + 2*y + chi[idx] - b; e2 = e + y*y + (1 - b)*y
            if e2 > W: break
            cf = coef
            if ns:
                if c < 0: continue
                cf = coef*gauss(y - ns[-1] + c, y - ns[-1])
            rec(idx + 1, ns + [y], cf, e2, c2)
    rec(0, [], ONE, 0, 0)
    return tot
def alpha1(k, l, n):
    pp, be = 2*k + 1, 2*k - 2*l + 1
    s = ZERO
    for nu in range(-n, n):
        e = (k + 1)*n*n - n - (pp*nu*nu + be*nu)//2
        assert (pp*nu*nu + be*nu) % 2 == 0 and e >= 0
        s = s + (mono(e) if nu % 2 == 0 else -1*mono(e))
    return -1*(ONE - mono(2*n))*s
def alphaq(k, l, n):
    pp, be = 2*k + 1, 2*k - 2*l + 1
    s = ZERO
    for nu in range(-n, n + 1):
        e = (k + 1)*n*n + k*n - (pp*nu*nu + be*nu)//2
        assert e >= 0
        s = s + (mono(e) if nu % 2 == 0 else -1*mono(e))
    return (ONE - mono(2*n + 1))*s/(ONE - mono(1))
def same(x, y):
    cx = list(x.coeffs()) + [0]*(W + 1); cy = list(y.coeffs()) + [0]*(W + 1)
    return all(cx[i] == cy[i] for i in range(ORD + SH + 1))
NTOP = int((2*W)**0.5) + 2*JMAX + 6
ok_all = True
print("1. the Bailey steps one by one, to q^%d" % ORD)
for k in (2, 3):
    for l in range(1, k + 1):
        b1 = {n: H(k, l, n, 1) for n in range(1, NTOP)}; b0 = {n: H(k, l, n, 0) for n in range(0, NTOP)}
        a1 = {n: alpha1(k, l, n) for n in range(1, NTOP)}; aq = {n: alphaq(k, l, n) for n in range(0, NTOP)}
        sg = lambda n: 1 if n % 2 == 0 else -1
        lhs = sum((sg(n)*mono(n*(n + 1)//2 + SH)*poch(n - 1)*b1[n] for n in range(1, NTOP)), ZERO)
        rhs = sum((sg(n)*mono(n*(n + 1)//2 + SH)*a1[n]/(ONE - mono(n)) for n in range(1, NTOP)), ZERO)
        res = [same(lhs, rhs)]
        for j in range(JMAX + 1):
            lhs = sum((sg(n)*mono(n*(n - 1)//2 - j*n + SH)*poch(n + j)*b1[n] for n in range(1, NTOP) if n*(n - 1)//2 - j*n + SH <= W), ZERO)
            rhs = sum((sg(n)*mono(n*(n - 1)//2 - j*n + SH)*qpoch_shift(n - j, 2*j + 1)*a1[n] for n in range(j + 1, NTOP) if n*(n - 1)//2 - j*n + SH <= W), ZERO)
            res.append(same(lhs, rhs))
            lhs = sum((sg(n)*mono(n*(n + 1)//2 - j*n + SH)*poch(n + j)*b0[n] for n in range(0, NTOP) if n*(n + 1)//2 - j*n + SH <= W), ZERO)
            rhs = (ONE - mono(1))*sum((sg(n)*mono(n*(n + 1)//2 - j*n + SH)*qpoch_shift(n - j + 1, 2*j)*aq[n] for n in range(j, NTOP) if n*(n + 1)//2 - j*n + SH <= W), ZERO)
            res.append(same(lhs, rhs))
        ok_all = ok_all and all(res)
        print("   k = %d, l = %d: (2.2) and (L_j), (M_j) for j = 0..%d: %s" % (k, l, JMAX, "all hold" if all(res) else "FAIL %s" % res))

print("2. the two bases (J <= 6)")
import sympy as sp
q, x = sp.symbols('q x')
def qp(a, n):
    r = sp.Integer(1)
    for i in range(n): r *= (1 - a*q**i)
    return r
def low(expr):
    P = sp.Poly(sp.expand(expr*x**20), x)
    e = min(m[0] for m in P.monoms()); return e - 20, sp.simplify(P.coeff_monomial(x**e))
ok2 = True
for j in range(0, 7):
    bj = x**(-j)*qp(x, j + 1); gj = x**(-j)*(1 - x)*qp(x*q**(-j), 2*j + 1)
    ok2 = ok2 and low(bj) == (-j, 1) and low(gj) == (-j, 1)
    ok2 = ok2 and sp.simplify(gj.subs(x, 1/x) - gj/x**2) == 0
    tj = sp.cancel(x**(-j)*(1 + x**(2*j + 3))/(1 + x))
    ok2 = ok2 and sp.simplify(tj.subs(x, 1/x) - tj/x**2) == 0 and low(tj)[0] == -j
    ej = x**(-j)*qp(q*x, j); hj = x**(-j)*qp(x*q**(1 - j), 2*j)
    ok2 = ok2 and low(ej) == (-j, 1) and low(hj) == (-j, 1)
    ok2 = ok2 and sp.simplify(hj.subs(x, 1/(q*x)) - hj) == 0
    m = j + 1
    tm = sp.expand(x**(1 - m)*sum(q**i*x**(2*i) for i in range(m)))
    ok2 = ok2 and sp.simplify(tm.subs(x, 1/(q*x)) - tm) == 0 and low(tm)[0] == 1 - m
ok_all = ok_all and ok2
print("   lowest terms x^{-j} with coefficient 1 for the basis elements and their images; symmetries of images and targets: %s" % ("hold" if ok2 else "FAIL"))

print("3. Corollary 9 on the level of sets (k <= 8)")
ok3 = True; BOX = 30
for k in range(1, 9):
    p, pp = 2*k + 3, 2*k + 1
    for al in range(1, 2*k + 2, 2):
        for be in range(1, 2*k, 2):
            ok3 = ok3 and al*pp != be*p
            # family 1: coset X = 2pn - al
            C = {(n, v) for n in range(-BOX, BOX + 1) for v in range(-BOX, BOX + 1) if pp*abs(2*p*n - al) > p*abs(2*pp*v + be)}
            Dset = {(n, v) for n in range(1, BOX + 1) for v in range(-n, n)} | {(n, v) for n in range(-BOX, 0) for v in range(n, -n)}
            if al*pp < be*p: ok3 = ok3 and {t for t in Dset ^ C if max(abs(t[0]), abs(t[1])) < BOX} == set()
            else:
                ok3 = ok3 and {t for t in Dset - C if abs(t[0]) < BOX} == {(n, -n) for n in range(1, BOX)}
                ok3 = ok3 and {t for t in C - Dset if abs(t[0]) < BOX and abs(t[1]) < BOX} == {(-m, m) for m in range(0, BOX)}
            # family 2: coset X = 2pn + al
            C = {(n, v) for n in range(-BOX, BOX + 1) for v in range(-BOX, BOX + 1) if pp*abs(2*p*n + al) > p*abs(2*pp*v + be)}
            Dset = {(n, v) for n in range(0, BOX + 1) for v in range(-n, n + 1)} | {(n, v) for n in range(-BOX, 0) for v in range(n + 1, -n)}
            if al*pp > be*p: ok3 = ok3 and {t for t in Dset ^ C if max(abs(t[0]), abs(t[1])) < BOX} == set()
            else:
                ok3 = ok3 and {t for t in Dset - C if abs(t[0]) < BOX} == {(n, n) for n in range(0, BOX)}
                ok3 = ok3 and {t for t in C - Dset if abs(t[0]) < BOX and abs(t[1]) < BOX} == {(-m, -m) for m in range(1, BOX)}
ok_all = ok_all and ok3
print("   D against the cone, both families, all components: %s" % ("as in the proof" if ok3 else "FAIL"))
print("all hold" if ok_all else "FAILURE")
