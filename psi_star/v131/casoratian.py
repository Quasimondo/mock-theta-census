"""Checks for docs/addendum-v131.md (Theorem 126: det Z = -1 for k = 3, by a Casoratian).

Everything is exact: power series in r (Q = r^2) with rational coefficients, truncated at r^CAP,
and polynomials in x truncated at x^K (the coefficients of x^0 .. x^K of every product are complete).

 1. the three difference equations (7), (8), (9) for E, O, C, coefficient by coefficient in x;
 2. the matrix Z of v125 from its definitions against the matrix of D(1) (after the row operation);
 3. D(x) = -1: the coefficient of x^0 is -1 and those of x^1 .. x^K vanish;
 4. det Z = -1 directly from the definitions of v125.
Run time: a few seconds.  python3 casoratian.py > run_log.txt
"""
from flint import fmpq_series, fmpq, ctx
M = 40; CAP = 2 * M + 2; K = 10; NT = 12          # Q-order, r-order, x-degree, number of terms of the series
ctx.cap = CAP
r = fmpq_series([0, 1]); Q = r * r; one = fmpq_series([1]); zero = fmpq_series([0])
def qp(a, n):                                      # (a; Q)_n
    p = one
    for i in range(n): p = p * (1 - a * Q**i)
    return p
def co(s): c = [s[i] for i in range(CAP)]; return c
def ser(c): return fmpq_series(c[:CAP] + [0] * 0)
def shift(s, k):                                   # s * r^k, k may be negative (exact division checked)
    c = co(s)
    if k >= 0: return ser([fmpq(0)] * k + c[:CAP - k])
    assert all(x == 0 for x in c[:-k]), "negative shift not exact"
    return ser(c[-k:] + [fmpq(0)] * (-k))
def parts(s):                                      # s = e + r*o, e and o even in r
    c = co(s)
    return ser([c[i] if i % 2 == 0 else fmpq(0) for i in range(CAP)]), ser([c[i + 1] if i % 2 == 0 and i + 1 < CAP else fmpq(0) for i in range(CAP)])
# coefficients in x
a = [Q**(n * n) * qp(-r, n) / qp(Q, 2 * n) for n in range(NT)]
e, o = zip(*[parts(s) for s in a])
c = [Q**(n * n) * qp(-Q, n) / qp(Q, 2 * n + 1) for n in range(NT)]
class P:                                           # polynomial in x, truncated at x^K
    def __init__(s, cs): s.c = (list(cs) + [zero] * (K + 1))[:K + 1]
    def __add__(s, t): return P([u + v for u, v in zip(s.c, t.c)])
    def __sub__(s, t): return P([u - v for u, v in zip(s.c, t.c)])
    def __mul__(s, t):
        if not isinstance(t, P): return P([u * t for u in s.c])
        out = [zero] * (K + 1)
        for i in range(K + 1):
            for j in range(K + 1 - i): out[i + j] = out[i + j] + s.c[i] * t.c[j]
        return P(out)
    def sub(s, j): return P([shift(s.c[n], 2 * j * n) for n in range(K + 1)])   # x -> Q^j x
    def iszero(s, lo=0): return all(all(v == 0 for v in co(u)[:CAP - 4 * K]) for u in s.c[lo:])
    def at1(s):
        t = zero
        for u in s.c: t = t + u
        return t
E, O, C = P(e[:K + 1]), P(o[:K + 1]), P(c[:K + 1])
X = P([zero, one])
ok = True
def rep(name, val):
    global ok; ok = ok and bool(val); print("%-74s %s" % (name, "true" if val else "FALSE"))
print("Exact series in r to r^%d (Q^%d), in x to x^%d.\n" % (CAP - 4 * K - 1, (CAP - 4 * K - 1) // 2, K))
print("1. The difference equations")
one_p = P([one])
rep("(7)  E(x) - O(Qx) - (1 + Qx) E(Q^2 x) + O(Q^3 x) = 0", (E - O.sub(1) - (one_p + X * Q) * E.sub(2) + O.sub(3)).iszero())
rep("(8)  Q O(x) - E(Qx) - Q (1 + Qx) O(Q^2 x) + E(Q^3 x) = 0", (O * Q - E.sub(1) - (one_p + X * Q) * O.sub(2) * Q + E.sub(3)).iszero())
rep("(9)  C(x) - C(Qx) - Q (1 + x) C(Q^2 x) + Q C(Q^3 x) = 0", (C - C.sub(1) - (one_p + X) * C.sub(2) * Q + C.sub(3) * Q).iszero())
def det(m):
    (a1, a2, a3), (b1, b2, b3), (c1, c2, c3) = m
    return a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
print("\n2. The matrix of v125 from its definitions")
NN = 14
Z1 = sum((r**(2 * t * t) * qp(-r, t) / qp(Q, 2 * t) for t in range(NN)), zero)
Z2 = r * sum((r**(2 * t * t - 2 * t) * qp(-r, t) / qp(Q, 2 * t - 1) for t in range(1, NN)), zero)
Z3 = r * sum((r**(2 * t * t + 2 * t) * qp(-r, t) / qp(Q, 2 * t) for t in range(NN)), zero)
z1 = sum((Q**(n * n + n) * qp(-Q, n) / qp(Q, 2 * n + 1) for n in range(NN)), zero)
z2 = sum((Q**(n * n) * qp(-Q, n) / qp(Q, 2 * n) for n in range(NN)), zero)
z3 = Q * sum((Q**(n * n + 2 * n) * qp(-Q, n) / qp(Q, 2 * n + 1) for n in range(NN)), zero)
rows = [parts(Z1) + (z1,), parts(Z2) + (z2,), parts(Z3) + (z3,)]
# the same from E, O, C with all NT terms (x = 1): the truncation in x is harmless, the terms beyond are O(Q^(NT^2 - NT))
EE = lambda j: sum((shift(e[n], 2 * j * n) for n in range(NT)), zero)
OO = lambda j: sum((shift(o[n], 2 * j * n) for n in range(NT)), zero)
CC = lambda j: sum((shift(c[n], 2 * j * n) for n in range(NT)), zero)
lim = CAP - 2
same = lambda u, v: co(u)[:lim] == co(v)[:lim]
rep("row 1 = (E(1), O(1), C(Q))", same(rows[0][0], EE(0)) and same(rows[0][1], OO(0)) and same(rows[0][2], CC(1)))
lim2 = CAP - 16                                    # a shift by Q^(-n) loses the top 2n coefficients; only n <= 6 contribute below r^CAP
same2 = lambda u, v: co(u)[:lim2] == co(v)[:lim2]
rep("row 2 + row 3 = (Q O(1/Q), E(1/Q), C(1))   (to r^%d)" % (lim2 - 1), same2(rows[1][0] + rows[2][0], Q * OO(-1)) and same2(rows[1][1] + rows[2][1], EE(-1)) and same2(rows[1][2] + rows[2][2], CC(0)))
rep("row 3 = (Q O(Q), E(Q), Q C(Q^2))", same(rows[2][0], Q * OO(1)) and same(rows[2][1], EE(1)) and same(rows[2][2], Q * CC(2)))
print("\n3. D(x) = -1")
D = det([[E, O, C.sub(1)], [O.sub(-1) * Q, E.sub(-1), C], [O.sub(1) * Q, E.sub(1), C.sub(2) * Q]])
c0 = co(D.c[0])[:CAP - 4 * K]
rep("coefficient of x^0 is -1", c0[0] == -1 and all(v == 0 for v in c0[1:]))
rep("coefficients of x^1 .. x^%d vanish" % K, D.iszero(lo=1))
print("\n4. det Z = -1 from the definitions of v125")
dz = co(det(rows))[:lim]
rep("det Z = -1 to r^%d" % (lim - 1), dz[0] == -1 and all(v == 0 for v in dz[1:]))
print("\nALL CHECKS PASS" if ok else "\nSOME CHECK FAILED")
