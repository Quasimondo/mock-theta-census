# A route to M11 for k = 2 that was tried and does not work as stated (Claude Opus, 6 Dec 2026).
#
# Proposal (from another model, passed on by Mario Klingemann): the forms of v103 §2,
#   q_A = <5, -7, 3>  ((Q)inf * T_{2,l}: cone of (7,5) times (Q)inf)   and
#   q_B = <3, -5, 35> ((Q)inf * (A* u0 + B* u_-1): f(a) times the cone sums P1, P3 of k = 1),
# are not equivalent over Q, but q_A + <10> and q_B + <2> are equivalent over Z by the unimodular M below.
# Idea: theta_10 * Theta_A and theta_2 * Theta_B are then sums over one lattice; if the cones matched, the
# extra coordinate could be summed out.
#
# What this script checks (exactly; series to Q^E):
#   1. det M = 1 and M^T diag(5,-7,3,10) M = diag(3,-5,35,2).
#   2. Sign characters: M^T (1,1,1,0) = (1,1,1,0) mod 2, so (-1)^(n+nu+m) goes to (-1)^(n'+nu'+s), unary without sign.
#   3. Cosets: which terms of Theta_B land on the shifted lattice of T_{2,l} (with sign changes of coordinates), and with
#      which unary shift. The constants in the exponents agree (151/840 for F1, l = 1).
#   4. The chamber test: theta * Theta_A against theta' * (the terms of Theta_B that land on the same coset).
#      Equal cones would give difference 0.
#   5. Control: Theta_A - Theta_B(all terms) = (Q)inf C*, dense with coefficients <= 10 as in v103.
# Result: 1-3 fit; 4 fails badly (difference dense, larger than either side). The boundary vectors of the cone of T
# are (1, +-1, 0, 0), those of the B cones after M are (11, 10, 1, 3) and (-11, -10, 1, -3). No automorphism of
# <5,-7,3,10> (not even a real isometry) can repair this: B(c1,c2)^2/(B(c1,c1)B(c2,c2)) is 36 for A and 16 for B (part 6).
from fractions import Fraction as F
from itertools import product
import math, sys

E = int(sys.argv[1]) if len(sys.argv) > 1 else 400
M = [[0, -11, -28, -2], [0, -10, -25, -2], [1, 0, 0, 0], [0, -3, -7, -1]]
DA, DB = [5, -7, 3, 10], [3, -5, 35, 2]

def det(m):
    if len(m) == 1: return m[0][0]
    return sum((-1)**j*m[0][j]*det([r[:j] + r[j+1:] for r in m[1:]]) for j in range(len(m)))
G = [[sum(M[k][i]*DA[k]*M[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
print('1. det M =', det(M), '; M^T diag(5,-7,3,10) M =', G, ':', G == [[DB[i] if i == j else 0 for j in range(4)] for i in range(4)])
chi = [sum(M[k][j]*(1, 1, 1, 0)[k] for k in range(4)) % 2 for j in range(4)]
print('2. M^T (1,1,1,0) mod 2 =', chi, ':', chi == [1, 1, 1, 0])

# shifted lattices, exponent q/2: A: (nu + beta/10, n + 5/14, m - 1/6), beta = 5 - 2l;
# B: (nu' + 1/6, n' + alpha/10, s + a/70), alpha = 3 (P1) or 1 (P3).
def cA(l): return [F(5 - 2*l, 10), F(5, 14), F(-1, 6)]
def cB(a, P): return [F(1, 6), F(3 if P == 'P1' else 1, 10), F(a, 70)]
frac = lambda x: x - math.floor(x)
# Theta_B = (Q)inf A* u0 + (Q)inf B* u_-1, u0 = -P1, u_-1 = -Q P3; table M14 (F1):
TERMS = {1: [(1, 0, 1, 'P1'), (1, 3, 29, 'P1'), (-1, 1, 15, 'P3')],   # A* = f1 + Q^3 f29, B* = -f15
         2: [(-1, 1, 15, 'P1'), (1, 1, 13, 'P3'), (-1, 3, 27, 'P3')]}  # A* = -Q f15, B* = f13 - Q^2 f27
signs = list(product([1, -1], repeat=4))
def align(l, a, P):
    c, found = cA(l), set()
    for SA in signs:
        for SB in signs:
            Mt = [[SA[i]*M[i][j]*SB[j] for j in range(4)] for i in range(4)]
            v0 = cB(a, P) + [F(0)]
            base = [sum(Mt[i][j]*v0[j] for j in range(4)) for i in range(4)]; col = [Mt[i][3] for i in range(4)]
            for k in range(2):
                d = (c[0] - base[0] + k)/col[0]; v = [base[i] + col[i]*d for i in range(4)]
                if all(frac(v[i] - c[i]) == 0 for i in range(3)): found.add((str(frac(d)), str(frac(v[3]))))
    return sorted(found)
print('3. cosets: (unary shift on the B side, unary shift on the A side) for which the term lands on the lattice of T_{2,l}')
for l in (1, 2):
    for (sg, qp, a, P) in TERMS[1] + TERMS[2]:
        r = align(l, a, P)
        print(f'   l = {l}, f({a})*{P}: {r if r else "does not land"}')
A_const = -F(9, 40) + F(25, 56) - F(1, 24); B_const = [-F(1, 24) + F(9, 40) - F(a*a, 280) + qp for (a, qp) in ((1, 0), (29, 3))]
print('   constants of the exponents, F1 l = 1: A', A_const, ' B (f1, f29)', B_const)

# ---- series
def cone(alpha, beta, p, pp):  # 2 x cone sum: weight 2 inside |X| < |Y|, 1 on |X| = |Y|
    S = [0]*(E + 1); R = int((8*pp*E)**0.5) + 40
    for n in range(-R//(2*p) - 3, R//(2*p) + 4):
        X = abs(2*p*n + alpha)
        for nu in range(-R//(2*pp) - 3, R//(2*pp) + 4):
            Y = abs(2*pp*nu + beta)
            if X > Y: continue
            e = -(n*(alpha + p*n) - nu*(beta + pp*nu))//2
            if 0 <= e <= E: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return S
def mul(a, b):
    r = [0]*(E + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(E + 1 - i): r[i + j] += x*b[j]
    return r
def sh(a, k): return ([0]*k + a)[:E + 1]
def neg(a): return [-x for x in a]
def add(a, b, s=1): return [x + s*y for x, y in zip(a, b)]
def f(a):
    r = [0]*(E + 1)
    for s in range(-40, 41):
        e2 = 35*s*s + a*s
        if e2 % 2 == 0 and 0 <= e2//2 <= E: r[e2//2] += (-1)**(s % 2)
    return r
def th(c, lin):
    r = [0]*(E + 1)
    for w in range(-60, 61):
        e = c*w*w + lin*w
        if 0 <= e <= E: r[e] += 1
    return r
def stats(a): return f'{sum(1 for x in a if x)} nonzero, max |coeff| {max(abs(x) for x in a)}'
qi = [1] + [0]*E
for i in range(1, E + 1):
    for k in range(E, i - 1, -1): qi[k] -= qi[k - i]
P1, P3 = cone(3, 1, 5, 3), cone(1, 1, 5, 3)        # 2 P1, 2 P3
def ThA(l): return neg(mul(qi, cone(5, 5 - 2*l, 7, 5)))   # 2 (Q)inf T_{2,l}
def term(sg, qp, a, P): return sh(neg(mul([sg*x for x in f(a)], P1 if P == "P1" else P3)), qp)   # u0 = -P1, u_-1 = -Q P3 (the Q is in qp)
def ThB(l, which):
    out = [0]*(E + 1)
    for (sg, qp, a, P) in TERMS[l]:
        if which(a): out = add(out, term(sg, qp, a, P))
    return out
print(f'4. chamber test to Q^{E} (all series times 2): theta = sum Q^(5(w+d)^2), theta\' = sum Q^((W+d)^2), d = 0 or 1/2')
diag = {1: (1, 29), 2: (13, 27)}
for l in (1, 2):
    A, B = ThA(l), ThB(l, lambda a: a in diag[l])
    for d, (tA, tB, s) in (('0', (th(5, 0), th(1, 0), 0)), ('1/2', (th(5, 5), th(1, 1), 1))):
        X, Y = sh(mul(tA, A), s), mul(tB, B)
        print(f'   l = {l}, d = {d}: theta*Theta_A {stats(X)}; theta\'*Theta_B (diagonal terms) {stats(Y)}; difference {stats(add(X, Y, -1))}')
print('5. control: Theta_A - Theta_B (all terms) = (Q)inf C*  (v103: dense, coefficients <= 10)')
for l in (1, 2):
    C = add(ThA(l), ThB(l, lambda a: True), -1)
    print(f'   l = {l}: 2(Q)inf C*: {stats(C)}')
print('cone boundary vectors: A (1,1,0,0), (1,-1,0,0); B after M:',
      [[sum(M[i][j]*v[j] for j in range(4)) for i in range(4)] for v in ((1, -1, 0, 0), (1, 1, 0, 0))])
B_ = lambda u, v: sum(d*x*y for d, x, y in zip(DA, u, v))
ca, cb = ((1, 1, 0, 0), (1, -1, 0, 0)), ((11, 10, 1, 3), (-11, -10, 1, -3))
inv = lambda c: F(B_(c[0], c[1])**2, B_(c[0], c[0])*B_(c[1], c[1]))
print('6. angle invariant B(c1,c2)^2/(B(c1,c1)B(c2,c2)) of the two cones:', inv(ca), 'against', inv(cb), '-> no isometry maps one cone to the other')
