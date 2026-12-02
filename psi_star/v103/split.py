"""Addendum v103: the rule of v101 split along the three-term relation of k = 1 (Observation M14).

u_{-kappa} = a_kappa u_0 + b_kappa u_{-1} + c_kappa   (kappa >= 0), from u_{-kappa-2} = Q^{kappa+2}(u_{-kappa} - 1) + Q u_{-kappa-1}:
    a_0 = 1, a_1 = 0;  b_0 = 0, b_1 = 1;  c_0 = c_1 = 0;
    x_{kappa+2} = Q^{kappa+2} x_kappa + Q x_{kappa+1}   (x = a, b),   c_{kappa+2} = Q^{kappa+2}(c_kappa - 1) + Q c_{kappa+1}.
A*, B*, C*: the formula for R_{k,l} (and R^(3)_{k,l}) of v101 with u_{-kappa} replaced by a_kappa, b_kappa, c_kappa. Then
    R = A* u_0 + B* u_{-1} + C*.

A. k = 2: A* u_0 + B* u_{-1} + C* against the cone sums (u_0 = -P_1, u_{-1} = -Q P_3), F_1 and F_3, l = 1, 2.
B. Observation M14: with f(a) = sum_s (-1)^s Q^{(35 s^2 + a s)/2} = (Q^{(35-a)/2}, Q^{(35+a)/2}, Q^35; Q^35)_inf,
     F_1, l = 1:  (Q)_inf A* = f(1) + Q^3 f(29),      (Q)_inf B* = -f(15);
     F_1, l = 2:  (Q)_inf A* = -Q f(15),              (Q)_inf B* = f(13) - Q^2 f(27);
     F_3, l = 1:  (Q)_inf A* = -f(11) + Q^3 f(31),    (Q)_inf B* = Q f(25);
     F_3, l = 2:  (Q)_inf A* = Q^2 f(25),             (Q)_inf B* = -Q^{-1} f(3) + f(17).
   (Q)_inf C* is not of this kind: the number of its nonzero coefficients is printed.
C. (with a second argument) k = 3: (Q)_inf^2 A*, (Q)_inf^2 B*: number of nonzero coefficients and the largest one.
D. The remainder by steps: C* = -sum_{i >= 2} Q^i G*(i), G*(i) the same sum with the solution G_{kappa,i} of the
   homogeneous relation that is 0 for kappa < i and 1 at kappa = i.  (Q)_inf G*(i) for i = 2, ..., 6 (k = 2, F_1).

python3 split.py [order] [3]      (default 150: about a minute; the log is `300` and, separately, `140 3`)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 150
SH = 40                      # the three parts are stored multiplied by Q^SH (a single part can have negative powers)
W = ORD + SH + 20
ctx.cap = W + 1
ONE = fmpq_series([1]); ZERO = fmpq_series([0]); Qv = fmpq_series([0, 1])
def mono(e): return ZERO if e > W else fmpq_series([0]*e + [1])
_po = {0: ONE}; _ip = {}
def poch(n):
    if n not in _po: _po[n] = poch(n - 1)*(ONE - mono(n))
    return _po[n]
def ipoch(n):
    if n not in _ip: _ip[n] = ONE/poch(n)
    return _ip[n]
_g = {}
def gauss(A, B):
    if B < 0 or B > A: return ZERO
    if (A, B) not in _g: _g[A, B] = poch(A)*ipoch(B)*ipoch(A - B)
    return _g[A, B]
E = poch(W)
def ints(s, n):
    c = s.coeffs()
    return [Fr(int(x.p), int(x.q)) for x in c[:n]] + [Fr(0)]*(n - len(c))

# a_kappa, b_kappa, c_kappa, stored at the index -kappa
S = {0: (ONE, ZERO, ZERO), -1: (ZERO, ONE, ZERO)}
j = 0
while j - 2 >= -(2*W + 8):
    S[j - 2] = tuple(mono(2 - j)*(S[j][i] - (ONE if i == 2 else ZERO)) + Qv*S[j - 1][i] for i in range(3)); j -= 1

def shifted(s, e):
    if e >= 0: return mono(e)*s
    c = s.coeffs(); assert all(x == 0 for x in c[:-e]), "negative power below Q^-SH"
    return fmpq_series(list(c[-e:]))
def inner(c, m, b, table):
    ex = lambda j: j*(j - 1)//2 + (1 - m)*j + (b*(j - c - 1))
    off = min(ex(j) for j in range(c + 1))
    tot = [ZERO]*len(table[0])
    for j in range(c + 1):
        e = ex(j) - off
        if e > W: continue
        co = mono(e)*gauss(c, j)
        row = table[j - c - b]
        for i in range(len(tot)):
            tot[i] = tot[i] + co*row[i] if j % 2 == 0 else tot[i] - co*row[i]
    sg = 1 if b == 0 else -1
    return off, [sg*t*ipoch(c) for t in tot]
def rule(k, l, b=0, table=S):
    """the parts of R_{k,l} (b = 0) or R^(3)_{k,l} (b = 1), each multiplied by Q^SH"""
    chi = [1 if l > r else 0 for r in range(1, k)]
    width = len(table[0])
    total = [ZERO]*width
    def rec(idx, ns, coef, e_acc, c_acc):
        if idx == k - 1:
            m = ns[-1]; c = c_acc
            if c < 0: return False
            off, s = inner(c, m, b, table)
            e = e_acc + m*c + off
            hit = False
            for i in range(width):
                sc = s[i].coeffs(); val = next((x for x, y in enumerate(sc) if y != 0), None)
                if val is None or e + val + SH > W: continue
                total[i] = total[i] + shifted(coef*s[i], e + SH); hit = True
            return hit
        start = ns[-1] if ns else 0
        any_hit = False; n = start
        while True:
            c_new = c_acc + 2*n + chi[idx] - b
            e_new = e_acc - (n*n + (1 - b)*n)
            co = coef
            if ns:
                if c_acc < 0:
                    if n > start + 3 and n*n > 4*W + 40: break
                    n += 1; continue
                co = coef*gauss(n - ns[-1] + c_acc, c_acc); e_new -= (n - ns[-1])*c_acc
            hit = rec(idx + 1, ns + [n], co, e_new, c_new)
            any_hit = any_hit or hit
            if not hit and n > start + 3 and n*n > 4*W + 40: break
            if n > 3*int(W**0.5) + 12: break
            n += 1
        return any_hit
    rec(0, [], ONE, 0, 0)
    return total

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
def f(a):
    co = [0]*(W + 1)
    for s in range(-60, 61):
        e2 = 35*s*s + a*s
        assert e2 % 2 == 0
        if 0 <= e2//2 <= W: co[e2//2] += 1 if s % 2 == 0 else -1
    return fmpq_series(co)
def same(x, y, lo=0):
    """x, y stored with the factor Q^SH; compare the coefficients of Q^lo .. Q^ORD"""
    cx, cy = ints(x, SH + ORD + 1), ints(y, SH + ORD + 1)
    assert all(v == 0 for v in cx[:SH + lo]) and all(v == 0 for v in cy[:SH + lo]), "unexpected low terms"
    first = next((i - SH for i in range(SH + lo, SH + ORD + 1) if cx[i] != cy[i]), None)
    return "equal to Q^%d" % ORD if first is None else "DIFFER at Q^%d" % first
sh = mono(SH)

u0 = -cone_neg(1, 3, 1); um1 = -Qv*cone_neg(1, 1, 1)
print("A. k = 2: A* u_0 + B* u_{-1} + C* against the cone sums, order %d" % ORD)
parts = {}
for b in (0, 1):
    for l in (1, 2):
        t = rule(2, l, b); parts[b, l] = t
        tot = t[0]*u0 + t[1]*um1 + t[2]
        ref = -cone_neg(2, 5, 5 - 2*l) if b == 0 else cone_neg(2, 1, 5 - 2*l)
        print("   %s(2,%d): %s" % ("F_1" if b == 0 else "F_3", l, same(tot, sh*ref)), flush=True)
print("B. Observation M14")
claims = {(0, 1): (f(1) + mono(3)*f(29), -f(15), 0, 0),
          (0, 2): (-Qv*f(15), f(13) - mono(2)*f(27), 0, 0),
          (1, 1): (-f(11) + mono(3)*f(31), Qv*f(25), 0, 0),
          (1, 2): (mono(2)*f(25), None, 0, -1)}
for (b, l), (ca, cb, la, lb) in claims.items():
    t = parts[b, l]
    nm = "F_1" if b == 0 else "F_3"
    print("   %s, l = %d: (Q)_inf A* = theta: %s" % (nm, l, same(t[0]*E, sh*ca, la)))
    if cb is not None:
        print("   %s, l = %d: (Q)_inf B* = theta: %s" % (nm, l, same(t[1]*E, sh*cb, lb)))
    else:   # -Q^{-1} f(3) + f(17): compare after multiplication by Q
        print("   %s, l = %d: Q (Q)_inf B* = -f(3) + Q f(17): %s" % (nm, l, same(Qv*t[1]*E, sh*(-f(3) + Qv*f(17)), 0)))
    cc = ints(t[2]*E, SH + ORD + 1)
    print("   %s, l = %d: (Q)_inf C*: %d nonzero coefficients up to Q^%d, largest %d" % (nm, l, sum(1 for v in cc if v != 0), ORD, max(abs(v) for v in cc)))
print("D. the remainder by steps, k = 2, F_1")
KM = 2*W + 8
for l in (1, 2):
    tabs = []
    for i in range(2, 7):
        G = {kk: ZERO for kk in range(0, i)}; G[i] = ONE
        kk = i - 1
        while kk + 2 <= min(KM, 2*int(W**0.5)*3 + 40):
            G[kk + 2] = mono(kk + 2)*G[kk] + Qv*G[kk + 1]; kk += 1
        tabs.append(G)
    top = max(tabs[0])
    table = {-kk: tuple(G.get(kk, ZERO) for G in tabs) for kk in range(0, top + 1)}
    t = rule(2, l, 0, table)
    chk = ZERO
    for n, i in enumerate(range(2, 7)):
        cc = ints(t[n]*E, SH + ORD + 1)
        nz = [(x - SH, int(v)) for x, v in enumerate(cc) if v != 0]
        print("   l = %d, i = %d: (Q)_inf G*(i) has %d nonzero coefficients up to Q^%d, largest %d; first: %s" % (l, i, len(nz), ORD, max(abs(v) for _, v in nz), nz[:8]))
if len(sys.argv) > 2:
    print("C. k = 3")
    for b in (0, 1):
        for l in (1, 2, 3):
            t = rule(3, l, b)
            for i, nm in enumerate(("A*", "B*", "C*")):
                for pw in (1, 2):
                    cc = ints(t[i]*E**pw, SH + ORD + 1)
                    nz = [v for v in cc if v != 0]
                    print("   %s(3,%d) %s (Q)_inf^%d: %d nonzero coefficients up to Q^%d, largest %d" % ("F_1" if b == 0 else "F_3", l, nm, pw, len(nz), ORD, max(abs(v) for v in nz)), flush=True)
