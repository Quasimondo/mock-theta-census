"""Addendum v190: the coefficients a_j, b_j of Lemma P192, exactly, from the recipe (R):
     sum_j c_j tau^j = < exp(S(X, tau)) >,   <X^{2m}> = (2m-1)!! (tau/Phi'')^m,   <X^{2m+1}> = 0,
     S = (1/tau) sum_{m>=3} (1/2) Li_{2-m}(w0) X^m/m!  +  X/2  +  (1/2) sum_{m>=1} Li_{1-m}(w0) X^m/m!  +  tau/8
         + sum_{k>=1} B_2k (2 tau)^{2k-1}/(2k)! sum_{m>=0} Li_{2-2k-m}(w0) X^m/m!,          Phi'' = -1 - y0/2,
   with y = w/(1 - w), w d/dw y = y(1 + y), Li_0 = y, Li_{-k} = (w d/dw)^k y.  Exact arithmetic in Q(sqrt d)
   (the class QF and the helpers of ../v45/formal.py).
     c = 1:  w0 = 1/phi,       y0 = phi = (1 + sqrt 5)/2          -> a_j   (the function O(e^{-tau}) at q = 1)
     c = i:  w0 = e^{i pi/3},  y0 = e^{2 pi i/3} = (-1 + sqrt -3)/2 -> b_j   (the function g_i at q = -1)
python3 recipe.py [order]     prints the coefficients and compares them with those of the formal expansion of v45"""
import sys, os
from fractions import Fraction as Fr
from math import factorial
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v45'))
import formal
QF = formal.QF

def coefficients(y0, order):
    """[c_0 = 1, c_1, ..., c_order] for the saddle with y = y0 (QF.d must be set)"""
    S = 2*order
    lip = [Fr(0), Fr(1)]; Li = {0: formal.peval(lip, y0)}             # Li_{-k}(w0), k = 0, 1, ...
    for k in range(1, 2*S + 4): lip = formal.pdiff(lip); Li[k] = formal.peval(lip, y0)
    E = {}                                                            # {(i, j): coefficient of s^i X'^j}, tau = s^2, X = s X'
    def add(i, j, c):
        if i <= S: E[(i, j)] = E.get((i, j), QF(0)) + c
    for m in range(3, S + 3): add(m - 2, m, Li[m - 2]*Fr(1, 2*factorial(m)))
    add(1, 1, QF(Fr(1, 2)))
    for m in range(1, S + 1): add(m, m, Li[m - 1]*Fr(1, 2*factorial(m)))
    add(2, 0, QF(Fr(1, 8)))
    k = 1
    while 4*k - 2 <= S:
        cf = formal.bernoulli(2*k)*2**(2*k - 1)/factorial(2*k)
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

if __name__ == '__main__':
    order = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    a, b = both(order)
    old = formal.points(order)
    al = [(Fr(1), Fr(0))] + [(u*2**k, w*2**k) for k, (u, w) in enumerate(old['s = 1'][1], 1)]
    be = [(Fr(1), Fr(0))] + [(u*2**k, w*2**k) for k, (u, w) in enumerate(old['s = i'][1], 1)]
    fmt = lambda u, w, d: ('%s' % u if w == 0 else ('%s*sqrt(%d)' % (w, d) if u == 0 else '%s + %s*sqrt(%d)' % (u, w, d)))
    print('a_j (q = 1, field Q(sqrt 5)):')
    for j, (u, w) in enumerate(a): print('   a_%d = %s' % (j, fmt(u, w, 5)))
    print('b_j (q = -1, field Q(sqrt -3)):')
    for j, (u, w) in enumerate(b): print('   b_%d = %s' % (j, fmt(u, w, -3)))
    print('a_j = alpha_j of v45 for j <= %d: %s' % (order, a == al))
    print('b_j = beta_j of v45 for j <= %d: %s;   b_j = conjugate of beta_j: %s' % (order, b == be, b == [(u, -w) for u, w in be]))
