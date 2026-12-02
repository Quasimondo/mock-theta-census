"""Addendum v105, k = 2: the two components with al = 3 as single sums over the lattice values of k = 1.

    w+ = sum_i Q^{i^2-2i} u_{-2i}/(Q)_{2i},    w- = sum_i Q^{i^2-i} u_{-2i-1}/(Q)_{2i+1}
(the weights are Q^{(kappa-2)^2/4}/(Q)_kappa up to constants), z_00, z_01, z_10, z_11 Rogers' series of v104,
N-(al, be) the negative cone sum of the component (normalised as in v101), N(r, s) the numerators of the characters of M(5,7).

A. Theorem 114 with Observation M15:  N-(3,3) = z_01 w+ - Q^{-1} z_00 w-,   N-(3,1) = -z_10 w+ + z_11 w-;
   the inverse:  w+ = -Q z_11 N-(3,3) - z_00 N-(3,1),   w- = -Q z_10 N-(3,3) - Q z_01 N-(3,1).
B. Theorem 115: the same sums with a_kappa, b_kappa in place of u_{-kappa} are N(1,2), N(3,2), Q^3 N(4,2), N(2,2) over (Q)_inf.
C. Lemma P84: the four finite identities, for all kappa up to about 2 sqrt(order) + 12.
D. The three kernels are dilates of one function: with omega(x) = sum_s Q^{s^2/4} x^s/(Q)_s the weights of F_1 (al = 5), of
   al = 3 and of F_3 (al = 1) are the Taylor coefficients of Q^{1/4} omega(x/Q^{1/2}), Q omega(x/Q), Q x omega(x/Q) (checked on exponents).

python3 alpha3.py [order]      (default 300; seconds)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 300
W = ORD + 30
ctx.cap = W + 1
ONE = fmpq_series([1]); ZERO = fmpq_series([0]); Qv = fmpq_series([0, 1])
def mono(e):
    assert e >= 0, e
    return ZERO if e > W else fmpq_series([0]*e + [1])
_po = {0: ONE}; _ip = {}
def poch(n):
    if n not in _po: _po[n] = poch(n - 1)*(ONE - mono(n))
    return _po[n]
def ipoch(n):
    if n not in _ip: _ip[n] = ONE/poch(n)
    return _ip[n]
def gauss(A, B):
    if B < 0 or B > A: return ZERO
    return poch(A)*ipoch(B)*ipoch(A - B)
E = poch(W)
def ints(s):
    c = s.coeffs()
    return [Fr(int(x.p), int(x.q)) for x in c[:ORD + 1]] + [Fr(0)]*(ORD + 1 - len(c))
def same(x, y):
    cx, cy = ints(x), ints(y)
    first = next((i for i in range(ORD + 1) if cx[i] != cy[i]), None)
    return "equal to Q^%d" % ORD if first is None else "DIFFER at Q^%d" % first
def cone_neg(k, al, be):
    p, pp = 2*k + 3, 2*k + 1
    Qa = Fr(al*al, 8*p) - Fr(be*be, 8*pp); co = [Fr(0)]*(W + 1)
    R = int((W*4*p*pp)**0.5/(2*pp)) + 6
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            e = Fr(Y*Y, 8*pp) - Fr(X*X, 8*p) + Qa
            if e <= W: co[int(e)] += (Fr(1) if abs(X) < abs(Y) else Fr(1, 2))*(1 if (n + v) % 2 == 0 else -1)
    return fmpq_series([fmpq(c.numerator, c.denominator) for c in co])
KM = 2*int(W**0.5) + 12
u = {0: -cone_neg(1, 3, 1), 1: -Qv*cone_neg(1, 1, 1)}
a = {0: ONE, 1: ZERO}; b = {0: ZERO, 1: ONE}
for k in range(0, KM):
    u[k + 2] = mono(k + 2)*(u[k] - ONE) + Qv*u[k + 1]
    a[k + 2] = mono(k + 2)*a[k] + Qv*a[k + 1]
    b[k + 2] = mono(k + 2)*b[k] + Qv*b[k + 1]
def z(i, j):
    tot = ZERO; n = 0
    while n*n + (i + j)*n <= W:
        tot = tot + mono(n*n + (i + j)*n)*ipoch(2*n + j); n += 1
    return tot
def wsum(seq, par):
    """Q * w+ (par = 0) or w- (par = 1) with seq in place of u"""
    tot = ZERO; i = 0
    while 2*i + par <= KM:
        e = (i - 1)**2 if par == 0 else i*i - i
        if e > W: break
        tot = tot + mono(e)*seq[2*i + par]*ipoch(2*i + par); i += 1
    return tot
def N57(r, s_):
    co = [0]*(W + 1)
    for n in range(-12, 13):
        e1 = 35*n*n + (7*r - 5*s_)*n; e2 = 35*n*n + (7*r + 5*s_)*n + r*s_
        if 0 <= e1 <= W: co[e1] += 1
        if 0 <= e2 <= W: co[e2] -= 1
    return fmpq_series(co)
z00, z01, z10, z11 = z(0, 0), z(0, 1), z(1, 0), z(1, 1)
Qwp, wm = wsum(u, 0), wsum(u, 1)
C33, C31 = cone_neg(2, 3, 3), cone_neg(2, 3, 1)
print("A. the components with al = 3 (k = 2), order %d" % ORD)
print("   Q N-(3,3) = z01 (Q w+) - z00 w-          :", same(Qv*C33, z01*Qwp - z00*wm))
print("   Q N-(3,1) = -z10 (Q w+) + Q z11 w-       :", same(Qv*C31, -z10*Qwp + Qv*z11*wm))
print("   Q w+ = -Q^2 z11 N-(3,3) - Q z00 N-(3,1)  :", same(Qwp, -Qv*Qv*z11*C33 - Qv*z00*C31))
print("   w-  = -Q z10 N-(3,3) - Q z01 N-(3,1)     :", same(wm, -Qv*z10*C33 - Qv*z01*C31))
print("B. the pairings (Theorem 115)")
print("   (Q)_inf sum Q^{i^2-2i} a_{2i}/(Q)_{2i}     = N(1,2)     :", same(E*wsum(a, 0), Qv*N57(1, 2)))
print("   (Q)_inf sum Q^{i^2-2i} b_{2i}/(Q)_{2i}     = N(3,2)     :", same(E*wsum(b, 0), Qv*N57(3, 2)))
print("   (Q)_inf sum Q^{i^2-i} a_{2i+1}/(Q)_{2i+1}  = Q^3 N(4,2) :", same(E*wsum(a, 1), mono(3)*N57(4, 2)))
print("   (Q)_inf sum Q^{i^2-i} b_{2i+1}/(Q)_{2i+1}  = N(2,2)     :", same(E*wsum(b, 1), N57(2, 2)))
print("C. the finite identities (Lemma P84), a_kappa = Q^kappa e_kappa, b_kappa = Q^{kappa-1} D_kappa")
ok = True; top = 0
for i in range(0, (KM - 1)//2):
    rng = range(-i - 2, i + 3)
    E1 = sum((mono(10*n*n - 3*n)*gauss(2*i, i - 5*n) - mono(10*n*n + 7*n + 1)*gauss(2*i, i - 5*n - 1) for n in rng), ZERO)
    E2 = sum((mono(10*n*n + n)*gauss(2*i, i - 5*n - 1) - mono(10*n*n + 11*n + 3)*gauss(2*i, i - 5*n - 2) for n in rng), ZERO)
    O1 = sum((mono(10*n*n - 3*n)*gauss(2*i + 1, i - 5*n + 2) - mono(10*n*n + 7*n + 1)*gauss(2*i + 1, i - 5*n - 2) for n in rng), ZERO)
    O2 = sum((mono(10*n*n + n)*gauss(2*i + 1, i - 5*n + 1) - mono(10*n*n + 11*n + 3)*gauss(2*i + 1, i - 5*n - 3) for n in rng), ZERO)
    for lhs, rhs in ((a[2*i], mono(2*i)*E1), (Qv*b[2*i], mono(2*i)*E2), (a[2*i + 1], mono(2*i + 1)*O1), (b[2*i + 1], mono(2*i)*O2)):
        ok = ok and same(lhs, rhs).startswith("equal")
    top = 2*i + 1
print("   (E1'), (E2'), (O1'), (O2') hold for kappa <= %d (as series to Q^%d): %s" % (top, ORD, ok))
print("D. the weights as Taylor coefficients of dilates of omega (exponents in units of 1/4), kappa <= 40")
def om(kap, shift4):        # coefficient of x^kappa in omega(x Q^{shift4/4}): exponent kappa^2/4 + shift4*kappa/4, in quarters
    return kap*kap + shift4*kap
okD = all(om(kap, -2) + 1 == (kap - 1)**2 for kap in range(41))              # F_1: Q^{(kappa-1)^2/4} = Q^{1/4} [omega(x/Q^{1/2})]_kappa
okD = okD and all(om(kap, -4) + 4 == (kap - 2)**2 for kap in range(41))      # al = 3: Q^{(kappa-2)^2/4} = Q [omega(x/Q)]_kappa
okD = okD and all(om(kap - 1, -4) + 4 == (kap - 3)**2 for kap in range(1, 41))   # F_3: Q^{(kappa-3)^2/4}/(Q)_{kappa-1} = Q [x omega(x/Q)]_kappa
print("   %s" % okD)
