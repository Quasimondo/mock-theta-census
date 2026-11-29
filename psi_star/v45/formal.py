"""Addendum v45.  Formal saddle-point expansion of  F_s(e^(-h)) = sum_m s^m Q^(A m^2/2 + B m)/(Q;Q)_m,  Q = e^(-h):
     F_s ~ e^(Phi0/h) (g0/sqrt D) (1 + a_1 h + a_2 h^2 + ...),
   exact arithmetic in Q(sqrt d).  Everything is a polynomial in y = X/(1-X) (X the saddle, 1 - X = s X^A), since d/du y = y(1+y), u = log x.
   Ingredients (see the addendum):  log of the summand = Phi(u)/h - (1/2) log(2 pi/h) + B u - (1/2) log(1 - x) - h/24 - sum_k B_2k h^(2k-1) Li_(2-2k)(x)/(2k)!,
   sum over m -> integral over u = log x, Gaussian integration around the saddle with -Phi'' = D = A + y.
Usage: python3 formal.py [order]"""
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

def coeffs(A, B, y0, order):
    """returns [a_1, ..., a_order] and D = A + y0"""
    S = 2*order                               # truncate at s^S, s = sqrt(h)
    # derivative tables at the saddle
    ph = [Fr(-A), Fr(-1)]; phi = {2: peval(ph, y0)}
    for j in range(3, S + 3): ph = pdiff(ph); phi[j] = peval(ph, y0)
    Lp = [Fr(B), Fr(1, 2)]; L = {1: peval(Lp, y0)}
    for j in range(2, S + 1): Lp = pdiff(Lp); L[j] = peval(Lp, y0)
    lip = [Fr(0), Fr(1)]; Lis = {0: lip}
    for k in range(1, 2*S + 2): lip = pdiff(lip); Lis[-k] = lip
    E = {}                                    # exponent: {(i, j): coefficient of s^i t^j}
    def addE(i, j, c):
        if i <= S and not QF.c(c).iszero(): E[(i, j)] = E.get((i, j), QF(0)) + c
    for j in range(3, S + 3): addE(j - 2, j, phi[j]/factorial(j))
    for j in range(1, S + 1): addE(j, j, L[j]/factorial(j))
    addE(2, 0, QF(Fr(-1, 24)))
    k = 1
    while 4*k - 2 <= S:
        deg = 4*k - 2; cf = -bernoulli(2*k)/factorial(2*k); p = Lis[2 - 2*k]
        for j in range(0, S - deg + 1):
            addE(deg + j, j, peval(p, y0)*cf/factorial(j)); p = pdiff(p)
        k += 1
    def mul(P, Q):
        out = {}
        for (i1, j1), c1 in P.items():
            for (i2, j2), c2 in Q.items():
                if i1 + i2 <= S: out[(i1 + i2, j1 + j2)] = out.get((i1 + i2, j1 + j2), QF(0)) + c1*c2
        return out
    ex = {(0, 0): QF(1)}; term = {(0, 0): QF(1)}
    for n in range(1, S + 1):
        term = {k: v/n for k, v in mul(term, E).items()}
        for k, v in term.items(): ex[k] = ex.get(k, QF(0)) + v
    D = QF(A) + y0; out = []
    for n in range(1, order + 1):
        val = QF(0)
        for (i, j), c in ex.items():
            if i == 2*n and j % 2 == 0:
                df = 1
                for m in range(1, j, 2): df *= m
                Dm = QF(1)
                for _ in range(j//2): Dm = Dm*D
                val = val + c*df/Dm
        out.append(val)
    return out, D

def a1_closed(A, B, y):
    """the first coefficient in closed form (computed once with a computer algebra system from the Laplace formula)"""
    num = (-A**3 + 12*A**2*B**2 + y*y*(3*A**2 + 12*A*B - 6*A + 12*B**2 - 12*B + 2)
           + y*(-2*A**3 + 12*A**2*B + 3*A**2 + 24*A*B**2 - 12*A*B - 3*A))
    den = QF(A) + y
    return num/(den*den*den*24)

def points(order):
    """the two saddles of addendum v45 (A = 1/2, B = 1/4): returns {name: (d, [a_1 .. a_order])}"""
    A = Fr(1, 2); B = Fr(1, 4); out = {}
    QF.d = 5; out["s = 1"] = (5, [(v.a, v.b) for v in coeffs(A, B, QF(Fr(-1, 2), Fr(1, 2)), order)[0]])        # y0 = (sqrt 5 - 1)/2
    QF.d = -3; out["s = i"] = (-3, [(v.a, v.b) for v in coeffs(A, B, QF(Fr(-1, 2), Fr(-1, 2)), order)[0]])     # y0 = e^(-2 pi i/3)
    return out                                # each coefficient as a pair (a, b) meaning a + b sqrt(d)

if __name__ == "__main__":
    import sys
    order = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print(f"formal expansion F_s(e^(-h)) ~ e^(Phi0/h) (g0/sqrt D) (1 + a_1 h + a_2 h^2 + ...), exact coefficients to order {order}")
    print("A = 1/2, B = 1/4 (the series of v43 in the nome Q = q^2, h = 2 eps); the last column is 2^k a_k, the coefficient of eps^k")
    for name, (d, a) in points(order).items():
        print(f"   {name}  (field Q(sqrt({d}))):")
        fmt = lambda u, w: (f"{u}" if w == 0 else f"{w}*sqrt({d})")
        for k, (u, w) in enumerate(a, 1): print(f"      a_{k} = {fmt(u, w)};   2^k a_k = {fmt(u*2**k, w*2**k)}")
    print("checks:")
    A = Fr(1, 2); B = Fr(1, 4)
    QF.d = 5; y0 = QF(Fr(-1, 2), Fr(1, 2)); print("   a_1 against the closed formula, s = 1:", (coeffs(A, B, y0, 1)[0][0] - a1_closed(A, B, y0)).iszero())
    QF.d = -3; y0 = QF(Fr(-1, 2), Fr(-1, 2)); print("   a_1 against the closed formula, s = i:", (coeffs(A, B, y0, 1)[0][0] - a1_closed(A, B, y0)).iszero())
    # Rogers-Ramanujan: A = 2, X = (sqrt 5 - 1)/2, y0 = (sqrt 5 + 1)/2;  G(q) = q^(1/60) x modular, H(q) = q^(-11/60) x modular
    QF.d = 5; y0 = QF(Fr(1, 2), Fr(1, 2))
    for B, c, nm in ((Fr(0), Fr(-1, 60), "G"), (Fr(1), Fr(11, 60), "H")):
        a = coeffs(Fr(2), B, y0, 6)[0]
        ok = all((a[k - 1] - QF(c**k/factorial(k))).iszero() for k in range(1, 7))
        print(f"   Rogers-Ramanujan function {nm} (A = 2, B = {B}): a_k = ({c})^k/k! for k = 1..6:", ok)
