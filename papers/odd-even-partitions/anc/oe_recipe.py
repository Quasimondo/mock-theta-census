"""The coefficients a_j, b_j of the paper 'The number of odd-even partitions: a parity term governed by
the volume of the ideal tetrahedron' (Section 7.1, formulas (7.1), (7.2)), in exact arithmetic.

     sum_j c_j tau^j = < exp(S(X, tau)) >,   <X^{2m}> = (2m-1)!! (tau/Phi'')^m,   <X^{2m+1}> = 0,
     S = (1/tau) sum_{m>=3} (1/2) Li_{2-m}(w0) X^m/m!  +  X/2  +  (1/2) sum_{m>=1} Li_{1-m}(w0) X^m/m!  +  tau/8
         + sum_{k>=1} B_2k (2 tau)^{2k-1}/(2k)! sum_{m>=0} Li_{2-2k-m}(w0) X^m/m!,          Phi'' = -1 - y0/2,
   with y = w/(1 - w), w d/dw y = y(1 + y), Li_0 = y, Li_{-k} = (w d/dw)^k y.  Arithmetic in Q(sqrt d).
     w0 = 1/phi,       y0 = phi = (1 + sqrt 5)/2             -> a_j   (q = 1)
     w0 = e^{i pi/3},  y0 = e^{2 pi i/3} = (-1 + sqrt -3)/2  -> b_j   (q = -1)

python3 oe_recipe.py [order]     no arguments: order 12, about 5 seconds; standard library only.
The other programs import this file."""
import sys
from fractions import Fraction as Fr
from math import factorial

class QF:                                    # a + b sqrt(d)
    d = 5
    def __init__(s, a=0, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): o = QF.c(o); return QF(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __sub__(s, o): o = QF.c(o); return QF(s.a - o.a, s.b - o.b)
    def __neg__(s): return QF(-s.a, -s.b)
    def __mul__(s, o): o = QF.c(o); return QF(s.a*o.a + QF.d*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__
    def inv(s): n = s.a*s.a - QF.d*s.b*s.b; return QF(s.a/n, -s.b/n)
    def __truediv__(s, o): return s*QF.c(o).inv()
    def iszero(s): return s.a == 0 and s.b == 0
    @staticmethod
    def c(o): return o if isinstance(o, QF) else QF(o)
    def __repr__(s): return f"{s.a} + {s.b}*sqrt({QF.d})"

def bernoulli(n):
    B = [Fr(0)]*(n + 1); B[0] = Fr(1)
    for m in range(1, n + 1):
        B[m] = -sum(Fr(factorial(m + 1), factorial(k)*factorial(m + 1 - k))*B[k] for k in range(m))/(m + 1)
    return B[n]
def pdiff(p):                                # p: polynomial in y (list of Fractions); returns D p = p'(y) y (1 + y)
    dp = [k*p[k] for k in range(1, len(p))] + [Fr(0)]
    out = [Fr(0)]*(len(dp) + 2)
    for k, c in enumerate(dp): out[k + 1] += c; out[k + 2] += c
    return out
def peval(p, y):
    v = QF(0)
    for c in reversed(p): v = v*y + c
    return v

def coefficients(y0, order):
    """[c_0 = 1, c_1, ..., c_order] for the saddle with y = y0 (QF.d must be set)"""
    S = 2*order
    lip = [Fr(0), Fr(1)]; Li = {0: peval(lip, y0)}             # Li_{-k}(w0), k = 0, 1, ...
    for k in range(1, 2*S + 4): lip = pdiff(lip); Li[k] = peval(lip, y0)
    E = {}                                                            # {(i, j): coefficient of s^i X'^j}, tau = s^2, X = s X'
    def add(i, j, c):
        if i <= S: E[(i, j)] = E.get((i, j), QF(0)) + c
    for m in range(3, S + 3): add(m - 2, m, Li[m - 2]*Fr(1, 2*factorial(m)))
    add(1, 1, QF(Fr(1, 2)))
    for m in range(1, S + 1): add(m, m, Li[m - 1]*Fr(1, 2*factorial(m)))
    add(2, 0, QF(Fr(1, 8)))
    k = 1
    while 4*k - 2 <= S:
        cf = bernoulli(2*k)*2**(2*k - 1)/factorial(2*k)
        for m in range(0, S - (4*k - 2) + 1): add(4*k - 2 + m, m, Li[2*k - 2 + m]*(cf/factorial(m)))
        k += 1
    def mul(P, Q):
        out = {}
        for (i1, j1), c1 in P.items():
            for (i2, j2), c2 in Q.items():
                if i1 + i2 <= S: out[(i1 + i2, j1 + j2)] = out.get((i1 + i2, j1 + j2), QF(0)) + c1*c2
        return out
    ex = {(0, 0): QF(1)}; term = {(0, 0): QF(1)}
    for n in range(1, S + 1):
        term = {k_: v/n for k_, v in mul(term, E).items()}
        for k_, v in term.items(): ex[k_] = ex.get(k_, QF(0)) + v
    P2 = QF(-1) - y0/2                                               # Phi''
    out = []
    for n in range(0, order + 1):
        val = QF(0)
        for (i, j), c in ex.items():
            if i == 2*n and j % 2 == 0:
                df = 1
                for m in range(1, j, 2): df *= m
                val = val + c*df/(P2**(j//2) if j else QF(1))
        out.append(val)
    return out
def qpow(x, n):
    r = QF(1)
    for _ in range(n): r = r*x
    return r
QF.__pow__ = qpow

def both(order):
    QF.d = 5; a = [(v.a, v.b) for v in coefficients(QF(Fr(1, 2), Fr(1, 2)), order)]
    QF.d = -3; b = [(v.a, v.b) for v in coefficients(QF(Fr(-1, 2), Fr(1, 2)), order)]
    return a, b


PRINTED_A = [(Fr(1), Fr(0)), (Fr(0), Fr(-1, 40)), (Fr(69, 3200), Fr(0)), (Fr(0), Fr(-1669, 384000)), (Fr(155187, 20480000), Fr(0))]
PRINTED_B = [(Fr(1), Fr(0)), (Fr(0), Fr(-17, 216)), (Fr(-4321, 31104), Fr(0)), (Fr(0), Fr(16874869, 100776960)), (Fr(25218124997, 29023764480), Fr(0))]

if __name__ == '__main__':
    order = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    a, b = both(order)
    fmt = lambda u, w, d: ('%s' % u if w == 0 else ('(%s)*sqrt(%d)' % (w, d) if u == 0 else '%s + (%s)*sqrt(%d)' % (u, w, d)))
    print('a_j (q = 1, field Q(sqrt 5)):')
    for j, (u, w) in enumerate(a): print('   a_%d = %s' % (j, fmt(u, w, 5)))
    print('b_j (q = -1, field Q(sqrt -3)):')
    for j, (u, w) in enumerate(b): print('   b_%d = %s' % (j, fmt(u, w, -3)))
    ok1 = a[:5] == PRINTED_A and b[:5] == PRINTED_B
    ok2 = all((w == 0) if j % 2 == 0 else (u == 0) for j, (u, w) in enumerate(a)) and all((w == 0) if j % 2 == 0 else (u == 0) for j, (u, w) in enumerate(b))
    print('   [%s] the first five a_j and b_j are the values printed in Section 7.1' % ('ok' if ok1 else 'FAILED'))
    print('   [%s] for j <= %d: a_j is rational for even j and a rational multiple of sqrt 5 for odd j; b_j likewise with sqrt(-3)' % ('ok' if ok2 else 'FAILED', order))
    print('ALL CHECKS PASSED' if ok1 and ok2 else 'SOME CHECK FAILED')
