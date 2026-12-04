"""Addendum v125: for k = 3 the rule of v101 collapses, as it does for k = 2 (Theorem 125 and Observation M26).

Notation: r = Q^(1/2); all series are computed as power series in r (python-flint, exact rational coefficients).
<X> is the part of X in Z((r)) with integer powers of Q.  chi_1 = [l > 1], chi_2 = [l > 2], chi = chi_1 + chi_2.

  Z_1(r) = sum_{t>=0} r^(2t^2) (-r;Q)_t/(Q)_{2t},   Z_2(r) = r sum_{t>=1} r^(2t^2-2t) (-r;Q)_t/(Q)_{2t-1},
  Z_3(r) = r sum_{t>=0} r^(2t^2+2t) (-r;Q)_t/(Q)_{2t};
  zeta_1 = sum_a Q^(a^2+a) (-Q;Q)_a/(Q)_{2a+1},  zeta_2 = sum_a Q^(a^2) (-Q;Q)_a/(Q)_{2a},  zeta_3 = Q sum_a Q^(a^2+2a) (-Q;Q)_a/(Q)_{2a+1};
  U(r)  = sum_{i>=0} r^(i^2-2i) (-r;Q)_i u_{-2i}/(Q)_{2i},      U0 = sum_{i>=0} Q^(i(i-1)/2) (-Q;Q)_i u_{-2i-1}/(Q)_{2i+1};
  V(r)  = sum_{i>=0} r^(i^2-4i) (-r;Q)_i u_{-2i-1}/(Q)_{2i},    V0 = sum_{i>=1} Q^((i^2-5i)/2) (-Q;Q)_{i-1} u_{-2i}/(Q)_{2i-1}.

 1. Theorem 125: the coefficient of u_{-kappa} in R_{3,l} and R^(3)_{3,l}: the double sum of v101 against the product formula, kappa <= 10.
 2. rule(F_1(3,l)) = (-1)^chi (<Z_l U> - zeta_l U0) and rule(F_3(3,l)) = (-1)^(chi+1) (<r^-3 Z_l V> - zeta_l V0), against the cone sums
    -N^-_(7,7-2l) and +N^-_(1,7-2l).
 3. Observation M26 (a): Z_l = Z_{l,e} + r Z_{l,o};  det [Z_{l,e}, Z_{l,o}, zeta_l]_{l=1,2,3} = -1.
 4. Observation M26 (b): (Q)_inf Z_l(r) and (Q)_inf zeta_l as theta series; Z_l(r) as infinite products of period 28 in r.
 5. Observation M26 (c): the sums U, U0, V, V0 with a_kappa, b_kappa in place of u_{-kappa}: numerators of characters of M(5,9) at the nome r,
    N(rho, sigma) = sum_n (r^(45n^2+(9rho-5sigma)n) - r^(45n^2+(9rho+5sigma)n+rho sigma)).
 6. The six middle components (alpha = 5, 3): the rule of B_alpha(3,l) with the same coefficients h_kappa and shifted lattice values, against M15.
 7. General k: the exponent e_0 of v101 and the binomials of the rule in the variables c_i = sum_{r<=i} (2 n_r + chi_r), on random tuples.

python3 collapse3.py [order in Q]      (default 100: under a minute)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 100
SH = 12                              # even; series with negative powers are stored multiplied by r^SH
W = 2*ORD + SH + 30
ctx.cap = W + 1
ONE = fmpq_series([1]); ZERO = fmpq_series([0])
def mr(e):
    assert e >= 0 and e == int(e), e
    return ZERO if e > W else fmpq_series([0]*int(e) + [1])
def mq(e): return mr(2*e)
def prodr(a, n, sign):
    """prod_{i<n} (1 + sign r^(a+2i))"""
    p = ONE
    for i in range(n):
        if a + 2*i > W: break
        p = p*(ONE + sign*mr(a + 2*i))
    return p
_c = {}
def cached(key, fn):
    if key not in _c: _c[key] = fn()
    return _c[key]
def qp(n): return cached(("qp", n), lambda: prodr(2, n, -1))          # (Q;Q)_n
def iq(n): return cached(("iq", n), lambda: ONE/qp(n))
def mrp(n): return cached(("mr", n), lambda: prodr(1, n, +1))        # (-r;Q)_n
def prp(n): return cached(("pr", n), lambda: prodr(1, n, -1))        # (r;Q)_n
def mQp(n): return cached(("mQ", n), lambda: prodr(2, n, +1))        # (-Q;Q)_n
def gauss(A, B):
    if B < 0 or B > A: return ZERO
    return qp(A)*iq(B)*iq(A - B)
def coeffs(s, n):
    c = list(s.coeffs()); return c[:n] + [fmpq(0)]*(n - len(c))
def even_part(s):
    c = coeffs(s, W + 1)
    return fmpq_series([c[i] if i % 2 == 0 else fmpq(0) for i in range(W + 1)])
def odd_part_over_r(s):
    c = coeffs(s, W + 2)
    return fmpq_series([c[i + 1] if i % 2 == 0 else fmpq(0) for i in range(W + 1)])
ok = True
def same(x, y, what, n=None):
    """compare the coefficients of r^0 .. r^(SH + 2 ORD) (series stored with the factor r^SH), or of r^0 .. r^(n-1)"""
    global ok
    off = SH if n is None else 0
    n = SH + 2*ORD + 1 if n is None else n
    cx, cy = coeffs(x, n), coeffs(y, n)
    bad = next((i for i in range(n) if cx[i] != cy[i]), None)
    print("   %s: %s" % (what, "equal to Q^%d" % ((n - 1 - off)//2) if bad is None else "DIFFER at r^%d" % (bad - off)), flush=True)
    ok = ok and bad is None
    return bad is None
def cone_neg(k, al, be):
    p, pp = 2*k + 3, 2*k + 1
    Qa = Fr(al*al, 8*p) - Fr(be*be, 8*pp); co = {}
    R = int((ORD*4*p*pp)**0.5/(2*pp)) + 8
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            e = Fr(Y*Y, 8*pp) - Fr(X*X, 8*p) + Qa
            assert e.denominator == 1
            if e <= ORD + 20: co[int(e)] = co.get(int(e), Fr(0)) + (Fr(1) if abs(X) < abs(Y) else Fr(1, 2))*(1 if (n + v) % 2 == 0 else -1)
    lst = [fmpq(0)]*(W + 1)
    for e, c in co.items():
        if 2*e <= W: lst[2*e] = fmpq(c.numerator, c.denominator)
    return fmpq_series(lst)
sh = mr(SH)

KM = int((8*ORD)**0.5) + 16
u = {0: -cone_neg(1, 3, 1), -1: -mq(1)*cone_neg(1, 1, 1)}
av = {0: ONE, 1: ZERO}; bv = {0: ZERO, 1: ONE}
for kap in range(0, KM + 4):
    u[-kap - 2] = mq(kap + 2)*(u[-kap] - ONE) + mq(1)*u[-kap - 1]
    av[kap + 2] = mq(kap + 2)*av[kap] + mq(1)*av[kap + 1]
    bv[kap + 2] = mq(kap + 2)*bv[kap] + mq(1)*bv[kap + 1]

def Zser(l):
    tot = ZERO; t = 0
    while True:
        if l == 1: e, den = 2*t*t, 2*t
        elif l == 2:
            if t == 0: t += 1; continue
            e, den = 1 + 2*t*t - 2*t, 2*t - 1
        else: e, den = 1 + 2*t*t + 2*t, 2*t
        if e > W: break
        tot = tot + mr(e)*mrp(t)*iq(den); t += 1
    return tot
def zser(l):
    tot = ZERO; a = 0
    while True:
        e, den = [(a*a + a, 2*a + 1), (a*a, 2*a), (a*a + 2*a + 1, 2*a + 1)][l - 1]
        if 2*e > W: break
        tot = tot + mq(e)*mQp(a)*iq(den); a += 1
    return tot
Z = {l: Zser(l) for l in (1, 2, 3)}; zeta = {l: zser(l) for l in (1, 2, 3)}

def h_direct(l, b, kap):
    """coefficient of u_{-kappa} in R_{3,l} (b = 0) or R^(3)_{3,l} (b = 1), from the formulas of v101 section 1; times r^SH"""
    chi1, chi2 = (1 if l > 1 else 0), (1 if l > 2 else 0); chi = chi1 + chi2
    tot = ZERO; m = 0
    while True:
        hit = False
        for n1 in range(0, m + 1):
            c1 = 2*n1 + chi1 - b; c = 2*n1 + 2*m + chi - 2*b
            if c1 < 0 or c < 0: continue
            j = c + b - kap
            if j < 0 or j > c: continue
            if b == 0:
                E = -(n1*n1 + n1) - (m*m + m) - (m - n1)*c1 + m*c + j*(j - 1)//2 + (1 - m)*j
            else:
                E = -n1*n1 - m*m - (m - n1)*c1 + m*c + j*(j - 1)//2 + (1 - m)*j + j - c - 1
            if 2*E + SH > W: continue
            hit = True
            t = mr(2*E + SH)*gauss(m - n1 + c1, c1)*gauss(c, j)*iq(c)
            sg = (1 if j % 2 == 0 else -1)*(1 if b == 0 else -1)
            tot = tot + t if sg > 0 else tot - t
        if not hit and m > 6 and 2*m*m > 4*ORD + 40*kap + 400: break
        m += 1
    return tot
def h_formula(l, b, kap):
    chi = (1 if l > 1 else 0) + (1 if l > 2 else 0)
    sg = (-1)**chi if b == 0 else (-1)**(chi + 1)
    if b == 0:
        if kap % 2 == 0:
            i = kap//2
            if i*i - 2*i + SH > W: return ZERO
            return sg*even_part(Z[l]*mr(i*i - 2*i + SH)*mrp(i))*iq(kap)
        i = (kap - 1)//2
        if i*(i - 1) + SH > W: return ZERO
        return -sg*zeta[l]*mr(i*(i - 1) + SH)*mQp(i)*iq(kap)
    if kap == 0: return ZERO
    if kap % 2 == 1:
        i = (kap - 1)//2
        if i*i - 4*i - 3 + SH > W: return ZERO
        return sg*even_part(Z[l]*mr(i*i - 4*i - 3 + SH)*mrp(i))*iq(kap - 1)
    i = kap//2
    if i*i - 5*i + SH > W: return ZERO
    return -sg*zeta[l]*mr(i*i - 5*i + SH)*mQp(i - 1)*iq(kap - 1)

print("1. Theorem 125: the coefficient of u_{-kappa}, double sum of v101 against the product formula, kappa = 0 .. 10")
for b in (0, 1):
    for l in (1, 2, 3):
        good = True
        for kap in range(0, 11):
            x, y = h_direct(l, b, kap), h_formula(l, b, kap)
            if coeffs(x, SH + 2*ORD + 1) != coeffs(y, SH + 2*ORD + 1): good = False
        print("   %s(3,%d): %s" % ("F_1" if b == 0 else "F_3", l, "equal to Q^%d for all eleven kappa" % ORD if good else "DIFFER"), flush=True)
        ok = ok and good
print("2. the collapsed rule against the cone sums")
for b in (0, 1):
    for l in (1, 2, 3):
        R = ZERO
        for kap in range(0, KM + 1): R = R + h_formula(l, b, kap)*u[-kap]
        ref = -cone_neg(3, 7, 7 - 2*l) if b == 0 else cone_neg(3, 1, 7 - 2*l)
        same(R, sh*ref, "rule(%s(3,%d)) = %sN^-_(%d,%d)" % ("F_1" if b == 0 else "F_3", l, "-" if b == 0 else "+", 7 if b == 0 else 1, 7 - 2*l))
print("3. Observation M26 (a): the determinant")
Mx = [[even_part(Z[l]), odd_part_over_r(Z[l]), zeta[l]] for l in (1, 2, 3)]
det = (Mx[0][0]*(Mx[1][1]*Mx[2][2] - Mx[1][2]*Mx[2][1]) - Mx[0][1]*(Mx[1][0]*Mx[2][2] - Mx[1][2]*Mx[2][0]) + Mx[0][2]*(Mx[1][0]*Mx[2][1] - Mx[1][1]*Mx[2][0]))
same(det, -ONE, "det [Z_{l,e}, Z_{l,o}, zeta_l] = -1", 2*ORD + 1)
print("   constant terms of the matrix:", [[int(coeffs(x, 1)[0].p) for x in row] for row in Mx])
print("4. Observation M26 (b): theta series")
Einf = prodr(2, W, -1)
def theta4(c, shift, floor=True):
    """r^shift * sum_n (-1)^floor(n/2) r^(n(7n+c)/2)"""
    lst = [fmpq(0)]*(W + 1)
    for n in range(-60, 61):
        e = n*(7*n + c)//2 + shift
        assert n*(7*n + c) % 2 == 0
        if 0 <= e <= W: lst[e] += (1 if (n//2) % 2 == 0 else -1)
    return fmpq_series(lst)
def theta14(c, shift):
    """Q^shift sum_n (-1)^n Q^(7n^2+cn)"""
    lst = [fmpq(0)]*(W + 1)
    for n in range(-40, 41):
        e = 2*(7*n*n + c*n + shift)
        if 0 <= e <= W: lst[e] += (1 if n % 2 == 0 else -1)
    return fmpq_series(lst)
same(Einf*Z[1], theta4(-1, 0), "(Q)_inf Z_1(r) = sum (-1)^floor(n/2) r^(n(7n-1)/2)", 2*ORD + 1)
same(Einf*Z[2], theta4(-5, 1), "(Q)_inf Z_2(r) = r sum (-1)^floor(n/2) r^(n(7n-5)/2)", 2*ORD + 1)
same(Einf*Z[3], theta4(3, 1), "(Q)_inf Z_3(r) = r sum (-1)^floor(n/2) r^(n(7n+3)/2)", 2*ORD + 1)
same(Einf*zeta[1], theta14(3, 0), "(Q)_inf zeta_1 = sum (-1)^n Q^(7n^2+3n) = (Q^4, Q^10, Q^14; Q^14)_inf", 2*ORD + 1)
same(Einf*zeta[2], theta14(1, 0), "(Q)_inf zeta_2 = sum (-1)^n Q^(7n^2+n) = (Q^6, Q^8, Q^14; Q^14)_inf", 2*ORD + 1)
same(Einf*zeta[3], theta14(5, 1), "(Q)_inf zeta_3 = Q sum (-1)^n Q^(7n^2+5n) = Q (Q^2, Q^12, Q^14; Q^14)_inf", 2*ORD + 1)
def prod28(resid, shift):
    p = ONE
    for m in range(1, W + 1):
        if m % 28 == 14: p = p*(ONE - mr(m))
        elif m % 28 in resid: p = p/(ONE - mr(m))
    return mr(shift)*p
same(Z[1], prod28({2, 3, 7, 8, 11, 12, 16, 17, 20, 21, 25, 26}, 0), "Z_1(r) as a product of period 28", 2*ORD + 1)
same(Z[2], prod28({1, 4, 7, 10, 12, 13, 15, 16, 18, 21, 24, 27}, 1), "Z_2(r) as r times a product of period 28", 2*ORD + 1)
same(Z[3], prod28({4, 5, 6, 7, 8, 9, 19, 20, 21, 22, 23, 24}, 1), "Z_3(r) as r times a product of period 28", 2*ORD + 1)
print("5. Observation M26 (c): the homogeneous parts are characters of M(5,9) at the nome r")
def N59(rho, sig, shift):
    lst = [fmpq(0)]*(W + 1)
    for n in range(-14, 15):
        e = 45*n*n + (9*rho - 5*sig)*n + shift
        if 0 <= e <= W: lst[e] += 1
        e = 45*n*n + (9*rho + 5*sig)*n + rho*sig + shift
        if 0 <= e <= W: lst[e] -= 1
    return fmpq_series(lst)
mrinf = prodr(1, W, +1); mQinf = prodr(2, W, +1)
def lattice(kind, x):
    tot = ZERO
    for i in range(0, KM//2 + 1):
        if kind == "U":
            e = i*i - 2*i + SH; t = mrp(i)*x[2*i]*iq(2*i)
        elif kind == "U0":
            e = i*(i - 1) + SH; t = mQp(i)*x[2*i + 1]*iq(2*i + 1)
        elif kind == "V":
            e = i*i - 4*i + SH; t = mrp(i)*x[2*i + 1]*iq(2*i)
        else:
            if i == 0: continue
            e = i*i - 5*i + SH; t = mQp(i - 1)*x[2*i]*iq(2*i - 1)
        if e <= W: tot = tot + mr(e)*t
    return tot
table = [("U", "a", (1, 1), 0), ("U", "b", (3, 1), 1), ("U0", "a", (4, 1), 6), ("U0", "b", (2, 1), 0),
         ("V", "a", (4, 4), 3), ("V", "b", (2, 4), 0), ("V0", "a", (1, 4), 0), ("V0", "b", (3, 4), -2)]
for kind, nm, (rho, sig), shift in table:
    x = av if nm == "a" else bv
    pref = mrinf if kind in ("U", "V") else mQinf
    same(lattice(kind, x)*Einf, pref*N59(rho, sig, shift + SH), "(Q)_inf %s[%s] = %s r^%d N(%d,%d)" % (kind, nm, "(-r;Q)_inf" if kind in ("U", "V") else "(-Q;Q)_inf", shift, rho, sig))
print("6. the middle components: rule(B_5(3,l)) = sum h_kappa (u_{-kappa} + u_{1-kappa}), rule(B_3(3,l)) = sum h_kappa (u_{2-kappa} + (1+Q) u_{1-kappa})")
u[1] = ONE - u[0] - cone_neg(1, 1, 1)            # u_1 = 1 - u_0 + Q^-1 u_{-1}
u[2] = ONE - mq(1)*u[1] + u[0]
for al in (5, 3):
    for l in (1, 2, 3):
        R = ZERO
        for kap in range(0, KM + 1):
            h = h_formula(l, 0, kap)
            R = R + h*(u[-kap] + u[1 - kap] if al == 5 else u[2 - kap] + (ONE + mq(1))*u[1 - kap])
        be = 7 - 2*l; e = (be - al)//2
        ref = -cone_neg(3, al, be)
        for i in range(0, e + 1): ref = ref + mq(i*(e - i))
        same(R, sh*ref, "rule(B_%d(3,%d)) = -N^-_(%d,%d) + (the polynomial of M15)" % (al, l, al, be))
print("7. general k: e_0 = sum_i (n_i^2 + (chi_i - 1) n_i), and the binomials are [(c_{i-1} + c_{i+1} + chi_i - chi_{i+1})/2; c_i]")
import random
random.seed(1); good = True
for trial in range(2000):
    k = random.randint(2, 7); l = random.randint(1, k)
    chi = [1 if l > rr else 0 for rr in range(1, k)]
    ns = sorted(random.randint(0, 9) for _ in range(k - 1))
    c = []; acc = 0
    for i in range(k - 1):
        acc += 2*ns[i] + chi[i]; c.append(acc)
    e0 = -sum(n*n + n for n in ns) - sum((ns[i + 1] - ns[i])*c[i] for i in range(k - 2)) + ns[-1]*c[-1]
    good = good and e0 == sum(n*n + (x - 1)*n for n, x in zip(ns, chi))
    cc = [0] + c
    for i in range(1, k - 1):
        good = good and 2*(ns[i] - ns[i - 1] + cc[i]) == cc[i + 1] + cc[i - 1] + chi[i - 1] - chi[i]
print("   2000 random tuples with k <= 7: %s" % ("ok" if good else "FAILED")); ok = ok and good
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
