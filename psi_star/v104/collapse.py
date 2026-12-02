"""Addendum v104: for k = 2 the rule of v101 collapses to single sums (Theorem 111), and the coefficients of v103 factor.

Notation: u_j the lattice values of k = 1; u_{-kappa} = a_kappa u_0 + b_kappa u_{-1} + c_kappa (v103);
    Z_{chi,eps} = sum_{s >= 0, s = eps mod 2} Q^{s^2/4 + chi s/2}/(Q)_s      (chi = l - 1; Rogers' four series),
    U+  = sum_{kappa even} Q^{(kappa-1)^2/4} u_{-kappa}/(Q)_kappa,            U-  the same over odd kappa,
    U3+ = sum_{kappa even >= 2} Q^{(kappa-3)^2/4} u_{-kappa}/(Q)_{kappa-1},   U3- the same over odd kappa >= 1.
Theorem 111:
    R_{2,l}     =  (-1)^chi Q^{-(1-chi)^2/4}     [ Z_{chi,chi} U+  - Z_{chi,1-chi} U-  ],
    R^(3)_{2,l} = -(-1)^chi Q^{-(1-chi)^2/4 - 2} [ Z_{chi,chi} U3+ - Z_{chi,1-chi} U3- ].
Powers Q^{1/4} are carried as exponents in units of 1/4.

A. Theorem 111 against the cone sums of k = 2 (so, with Observation M11, against R).
B. The Taylor coefficients h_kappa of the kernel: the closed form against the double sum of v102.
C. Theorem 112: the pairings S = sum Q^{(kappa-1)^2/4} x_kappa/(Q)_kappa (x = a, b; kappa even, odd), and those of
   F_3, are numerators of characters of the minimal model M(5,7) over (Q)_inf.
D. Rogers' series as products: the pair (a, b) is found by trying all sixteen.
E. The four finite identities (E1), (E2), (O1), (O2) of the addendum, for all kappa up to about 2 sqrt(order) + 12.
F. Lemma P83 (the determinant of Rogers' four series is 1) and the inverted form of Theorem 111.
G. The coefficients A*, B* of v103 computed from Theorem 111, against the theta series of Observation M14.
H. Theorem 111 in the integer-power form of the addendum, against the cone sums.

python3 collapse.py [order]      (default 200: under a minute; the log is order 400)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 200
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
def ints(s, n):
    c = s.coeffs()
    return [Fr(int(x.p), int(x.q)) for x in c[:n]] + [Fr(0)]*(n - len(c))
def same(x, y):
    cx, cy = ints(x, ORD + 1), ints(y, ORD + 1)
    first = next((i for i in range(ORD + 1) if cx[i] != cy[i]), None)
    return "equal to Q^%d" % ORD if first is None else "DIFFER at Q^%d" % first
def sparse(s, n=None):
    c = ints(s, (n or ORD) + 1)
    return [(i, int(v)) for i, v in enumerate(c) if v != 0]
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
# lattice values and the three sequences
u = {0: -cone_neg(1, 3, 1), 1: -Qv*cone_neg(1, 1, 1)}          # u[kappa] = u_{-kappa}
a = {0: ONE, 1: ZERO}; b = {0: ZERO, 1: ONE}
for k in range(0, KM):
    u[k + 2] = mono(k + 2)*(u[k] - ONE) + Qv*u[k + 1]
    a[k + 2] = mono(k + 2)*a[k] + Qv*a[k + 1]
    b[k + 2] = mono(k + 2)*b[k] + Qv*b[k + 1]
# quarter-integer exponents: a pair (series, e4) stands for series * Q^{e4/4}
def Z(chi, eps):
    """sum_{s = eps (2)} Q^{s^2/4 + chi s/2}/(Q)_s  as (series, e4) with e4 = eps (1 + 2 chi) mod 4"""
    e4 = (eps*eps + 2*chi*eps) % 4
    tot = ZERO
    s = eps
    while (s*s + 2*chi*s) // 4 <= W:
        tot = tot + mono((s*s + 2*chi*s - e4)//4)*ipoch(s); s += 2
    return tot, e4
def Usum(seq, par, f3=False):
    """sum over kappa = par (2) of Q^{(kappa-1)^2/4} x_kappa/(Q)_kappa, or for F_3 of Q^{(kappa-3)^2/4} x_kappa/(Q)_{kappa-1}, kappa >= 1"""
    sh = 3 if f3 else 1
    e4 = ((par - sh)**2) % 4
    tot = ZERO
    kap = par if not (f3 and par == 0) else 2
    while kap <= KM and ((kap - sh)**2)//4 <= W:
        tot = tot + mono(((kap - sh)**2 - e4)//4)*seq[kap]*(ipoch(kap - 1) if f3 else ipoch(kap)); kap += 2
    return tot, e4
def theorem(chi, seq, f3=False):
    """(-1)^chi Q^{-(1-chi)^2/4 (-2)} [Z_{chi,chi} U+ - Z_{chi,1-chi} U-] as an integer-power series"""
    z0, e0 = Z(chi, chi); z1, e1 = Z(chi, 1 - chi)
    up, ep = Usum(seq, 0, f3); um, em = Usum(seq, 1, f3)
    base = -(1 - chi)**2 - (8 if f3 else 0)
    t1 = e0 + ep + base; t2 = e1 + em + base
    assert t1 % 4 == 0 and t2 % 4 == 0, (t1, t2)
    def sh(s, e):
        if e >= 0: return mono(e)*s
        c = s.coeffs(); assert all(x == 0 for x in c[:-e]), "negative power"
        return fmpq_series(list(c[-e:]))
    res = sh(z0*up, t1//4) - sh(z1*um, t2//4)
    sg = (1 if chi == 0 else -1)*(-1 if f3 else 1)
    return res if sg == 1 else -res

print("A. Theorem 111 against the cone sums of k = 2, order %d" % ORD)
for l in (1, 2):
    chi = l - 1
    print("   F_1(2,%d): %s" % (l, same(theorem(chi, u), -cone_neg(2, 5, 5 - 2*l))))
    print("   F_3(2,%d): %s" % (l, same(theorem(chi, u, True), cone_neg(2, 1, 5 - 2*l))))
print("B. h_kappa = (-1)^{kappa-chi} Q^{((kappa-1)^2-(chi-1)^2)/4} Z_{chi,[kappa-chi]}/(Q)_kappa against the double sum, kappa <= 12")
for chi in (0, 1):
    ok = True
    for kap in range(0, 13):
        tot = ZERO
        for m in range(0, 2*int(W**0.5) + 4):
            c = 2*m + chi; s = c - kap
            if s < 0: continue
            e = m*m + (chi - 1)*m + s*(s - 1)//2 + (1 - m)*s
            if e > W: continue
            t = mono(e)*gauss(c, s)*ipoch(c)
            tot = tot + t if s % 2 == 0 else tot - t
        z, e4 = Z(chi, (kap - chi) % 2)
        ex = (kap - 1)**2 - (chi - 1)**2 + e4
        assert ex % 4 == 0 and ex >= 0
        cl = mono(ex//4)*z*ipoch(kap)
        if (kap - chi) % 2: cl = -cl
        ok = ok and same(tot, cl).startswith("equal")
    print("   chi = %d: %s" % (chi, "all equal to Q^%d" % ORD if ok else "DIFFER"))
print("C. Theorem 112: (Q)_inf times the pairings are numerators of characters of M(5,7),")
print("   N(r,s) = sum_n (Q^{35n^2+(7r-5s)n} - Q^{35n^2+(7r+5s)n+rs})")
def N57(r, s_):
    co = [0]*(W + 1)
    for n in range(-12, 13):
        e1 = 35*n*n + (7*r - 5*s_)*n; e2 = 35*n*n + (7*r + 5*s_)*n + r*s_
        if 0 <= e1 <= W: co[e1] += 1
        if 0 <= e2 <= W: co[e2] -= 1
    return fmpq_series(co)
# (f3, sequence, parity) -> (power of Q, r, s);  the factor Q^{e4/4} is carried separately
claims = {(False, "a", 0): (0, 1, 1), (False, "a", 1): (4, 4, 1), (False, "b", 0): (1, 3, 1), (False, "b", 1): (0, 2, 1),
          (True, "a", 0): (2, 1, 3), (True, "a", 1): (3, 1, 4), (True, "b", 0): (1, 2, 4), (True, "b", 1): (1, 2, 3)}
for (f3, nm, par), (pw, r, s_) in claims.items():
    S_, e4 = Usum(a if nm == "a" else b, par, f3)
    print("   %s S^%s_%s = Q^{%d/4} Q^%d N(%d,%d)/(Q)_inf: %s" % ("F_3" if f3 else "F_1", nm, "+-"[par], e4, pw, r, s_, same(S_*E, mono(pw)*N57(r, s_))))
print("D. Rogers' series as products (a, b):  Z = Q^{e4/4} (Q^a, Q^{10-a}, Q^10; Q^10)_inf (Q^b, Q^{20-b}; Q^20)_inf/(Q)_inf")
def prod(a_, b_):
    r = ONE
    n = 0
    while 10*n <= W + 10:
        for e in (10*n + a_, 10*n + 10 - a_, 10*n + 10): r = r*(ONE - mono(e)) if e <= W else r
        n += 1
    n = 0
    while 20*n <= W + 20:
        for e in (20*n + b_, 20*n + 20 - b_): r = r*(ONE - mono(e)) if e <= W else r
        n += 1
    return r
for chi in (0, 1):
    for eps in (0, 1):
        z, e4 = Z(chi, eps)
        hits = [(a_, b_) for a_ in (1, 2, 3, 4) for b_ in (2, 4, 6, 8) if same(z*E, prod(a_, b_)).startswith("equal")]
        print("   Z_{%d,%d} = Q^{%d/4} sum_j Q^{j^2+%dj}/(Q)_{2j+%d}: (a, b) = %s" % (chi, eps, e4, chi + eps, eps, hits))
print("E. the four finite identities behind the pairings of F_1")
def T(L, m, lam):
    tot = ZERO
    for j in range(-8, 9):
        e = 10*j*j + lam*j
        if e > W or m - 5*j < 0 or m - 5*j > L: continue
        tot = tot + mono(e)*gauss(L, m - 5*j)
    return tot
okE = True
for i in range(0, (KM - 1)//2 + 1):
    okE = okE and same(a[2*i], mono(i)*(T(2*i, i, 2) - T(2*i, i - 1, 2))).startswith("equal")
    okE = okE and same(b[2*i], mono(i)*(T(2*i, i - 1, 6) - T(2*i, i - 2, 6))).startswith("equal")
    okE = okE and same(a[2*i + 1], mono(i + 2)*(T(2*i + 1, i - 1, 8) - T(2*i + 1, i - 2, 8))).startswith("equal")
    okE = okE and same(b[2*i + 1], mono(i)*(T(2*i + 1, i, 4) - T(2*i + 1, i - 1, 4))).startswith("equal")
print("   (E1), (E2), (O1), (O2) for kappa <= %d, compared up to Q^%d: %s" % (2*((KM - 1)//2) + 1, ORD, "all hold" if okE else "FAIL"))
print("F. Lemma P83 and the inverted form of Theorem 111")
z00, _ = Z(0, 0); z01, _ = Z(0, 1); z10, _ = Z(1, 0); z11, _ = Z(1, 1)       # the integer-power parts
print("   z00 z10 - Q z01 z11 = 1: %s" % same(z00*z10 - Qv*z01*z11, ONE))
up, _ = Usum(u, 0); um, _ = Usum(u, 1)                                         # sum Q^{i^2-i} u_{-2i}/(Q)_{2i},  sum Q^{i^2} u_{-2i-1}/(Q)_{2i+1}
T1 = -cone_neg(2, 5, 3); T2 = -cone_neg(2, 5, 1)
print("   sum_i Q^{i^2-i} u_{-2i}/(Q)_{2i}     = z10 T_{2,1} + z01 T_{2,2}:   %s" % same(up, z10*T1 + z01*T2))
print("   sum_i Q^{i^2} u_{-2i-1}/(Q)_{2i+1}   = Q z11 T_{2,1} + z00 T_{2,2}: %s" % same(um, Qv*z11*T1 + z00*T2))
print("G. the coefficients of v103 from Theorem 111: (Q)_inf A*, (Q)_inf B* against Observation M14")
def fth(al):
    co = [0]*(W + 1)
    for s_ in range(-60, 61):
        e2 = 35*s_*s_ + al*s_
        if 0 <= e2//2 <= W: co[e2//2] += 1 if s_ % 2 == 0 else -1
    return fmpq_series(co)
m14 = {(False, 0): (fth(1) + mono(3)*fth(29), -fth(15)), (False, 1): (-Qv*fth(15), fth(13) - mono(2)*fth(27))}
for (f3, chi), (ca, cb) in m14.items():
    print("   %s, l = %d: A*: %s;  B*: %s" % ("F_3" if f3 else "F_1", chi + 1, same(theorem(chi, a, f3)*E, ca), same(theorem(chi, b, f3)*E, cb)))
print("   (for F_3 the two terms have negative powers of Q that cancel; all eight cases are in theta_identities.py)")
print("H. Theorem 111 in integer powers")
vp, _ = Usum(u, 0, True); vm, _ = Usum(u, 1, True)                                 # sum_{i>=1} Q^{(i-1)(i-2)} u_{-2i}/(Q)_{2i-1},  sum_i Q^{(i-1)^2} u_{-2i-1}/(Q)_{2i}
def div2(s):
    c = s.coeffs(); assert all(x == 0 for x in c[:2]); return fmpq_series(list(c[2:]))
print("   R_{2,1} = z00 u+ - z01 u-:                    %s" % same(z00*up - z01*um, T1))
print("   R_{2,2} = z10 u- - Q z11 u+:                  %s" % same(z10*um - Qv*z11*up, T2))
print("   R^(3)_{2,1} = -Q^-2 (z00 v+ - z01 v-):        %s" % same(div2(z01*vm - z00*vp), cone_neg(2, 1, 3)))
print("   R^(3)_{2,2} = Q^-2 (Q z11 v+ - z10 v-):       %s" % same(div2(Qv*z11*vp - z10*vm), cone_neg(2, 1, 1)))
