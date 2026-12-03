"""Addendum v108, Theorem 119: Observation M16 by an exact computation in the cyclotomic field Q(zeta), zeta = e(1/140).

theta_a(z) = sum_s (-1)^s e(z (70 s + a)^2/280) for odd a.  theta_{-a} = theta_a, theta_{a+70} = -theta_a, theta_{70-a} = -theta_a,
so the 17 series with a = 1, 3, ..., 33 span everything, and they are linearly independent (their exponents M^2/280, M = +-a mod 70,
are pairwise different).  Classical transformations:
    eta(-1/z) = sqrt(z/i) eta(z),      theta_a(-1/z) = sqrt(z/i) (2/sqrt 35) sum_{k odd, 1 <= k <= 33} cos(pi a k/70) theta_k(z).
With m = C theta/eta (C a 6 x 2 x 17 array of integers, from the tables of Theorems 116, 117 of v106) the claim
m(z) W_1 = W_2 m(-1/z) is the identity of constant arrays
    sum_{j'} C[a, j', k] W_1[j', j]  =  sum_{a', b} W_2[a, a'] C[a', j, b] S[b, k],       S[b, k] = (2/sqrt 35) cos(pi b k/70),
W_1 = (2/sqrt 5) cos(pi al al'/10) (al, al' in {3, 1}),  W_2 = (4/sqrt 35) cos(pi al al'/14) cos(pi be be'/10).

 1. every term of m is a theta_a/eta without a power of Q in front (exact fractions);
 2. the identity of arrays, exactly: both sides as elements of Q[x]/(x^140 - 1), the difference reduced modulo the 140th
    cyclotomic polynomial;
 3. numerical checks of the two classical formulas and of S^2 = 1 (mpmath, 30 digits).

python3 exact.py      (seconds; needs python-flint, sympy, mpmath)
"""
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq
import sympy as sp
N = 140
PHI = fmpq_poly([int(c) for c in sp.Poly(sp.cyclotomic_poly(N, sp.Symbol('x'))).all_coeffs()[::-1]])
class El:
    """element of Q[x]/(x^140 - 1)"""
    def __init__(self, d=None): self.d = {e % N: c for e, c in (d or {}).items() if c}
    def __add__(self, o):
        r = dict(self.d)
        for e, c in o.d.items(): r[e] = r.get(e, 0) + c
        return El(r)
    def __sub__(self, o): return self + o.scale(-1)
    def scale(self, c): return El({e: v*c for e, v in self.d.items()})
    def __mul__(self, o):
        r = {}
        for e1, c1 in self.d.items():
            for e2, c2 in o.d.items():
                r[(e1 + e2) % N] = r.get((e1 + e2) % N, 0) + c1*c2
        return El(r)
    def is_zero(self):
        co = [Fr(0)]*N
        for e, c in self.d.items(): co[e] += c
        p = fmpq_poly([fmpq(c.numerator, c.denominator) for c in co])
        return (p % PHI) == fmpq_poly([0])
def cos2pi(n):            # cos(2 pi n/140)
    return El({n: Fr(1, 2), -n: Fr(1, 2)})
SQRT5 = El({28: Fr(1), 56: Fr(-1), 84: Fr(-1), 112: Fr(1)})      # zeta_5 - zeta_5^2 - zeta_5^3 + zeta_5^4 = +sqrt 5
assert (SQRT5*SQRT5 - El({0: Fr(5)})).is_zero()
INV_SQRT5 = SQRT5.scale(Fr(1, 5))

def Qa(k, al, be): return Fr(al*al, 8*(2*k + 3)) - Fr(be*be, 8*(2*k + 1))
TAB = {(5, 3): ([(1, 0, 1), (1, 3, 29)], [(-1, 0, 15)]),
       (5, 1): ([(-1, 1, 15)], [(1, 0, 13), (-1, 2, 27)]),
       (3, 3): ([(1, 0, 9), (1, 1, 19)], [(-1, -1, 5)]),
       (3, 1): ([(-1, 0, 5)], [(1, 1, 23), (1, 3, 33)]),
       (1, 3): ([(-1, 0, 11), (1, 3, 31)], [(1, 1, 25)]),
       (1, 1): ([(1, 2, 25)], [(-1, -1, 3), (1, 0, 17)])}
rows = [(5, 3), (5, 1), (3, 3), (3, 1), (1, 3), (1, 1)]
cols = [(3, 1), (1, 1)]
KS = list(range(1, 34, 2))
print("1. the exponents: every term of m(z) is +-theta_a(z)/eta(z)")
C = {}
ok1 = True
for i, a in enumerate(rows):
    eps = -1 if a[0] == 5 else 1
    for j in (0, 1):
        ex = (Qa(1, 3, 1) - Qa(2, *a)) if j == 0 else (Qa(1, 1, 1) + 1 - Qa(2, *a))
        for sg, pw, aa in TAB[a][j]:
            # Q^pw f(aa)/(Q)_inf = Q^{pw - aa^2/280 + 1/24} theta_aa/eta
            ok1 = ok1 and ex + pw - Fr(aa*aa, 280) + Fr(1, 24) == 0 and aa in KS
            C[i, j, aa] = C.get((i, j, aa), 0) - eps*sg
print("   %s; entries of C: %d nonzero, all +-1: %s" % ("all exponents are 0" if ok1 else "FAIL", len(C), all(abs(v) == 1 for v in C.values())))

print("2. the identity of arrays in Q(zeta_140)")
W1 = [[INV_SQRT5.scale(2)*cos2pi(7*cols[i][0]*cols[j][0]) for j in range(2)] for i in range(2)]       # (2/sqrt5) cos(pi al al'/10)
def W2s(a, a2):       # W_2 * sqrt(35)/4 = cos(pi al al'/14) cos(pi be be'/10)
    return cos2pi(5*a[0]*a2[0])*cos2pi(7*a[1]*a2[1])
ok2 = True; nchecked = 0
for i, a in enumerate(rows):
    for j in (0, 1):
        for k in KS:
            lhs = El()
            for j2 in (0, 1):
                c = C.get((i, j2, k), 0)
                if c: lhs = lhs + W1[j2][j].scale(c)
            rhs = El()
            for i2, a2 in enumerate(rows):
                w = W2s(a, a2)
                inner = El()
                for b in KS:
                    c = C.get((i2, j, b), 0)
                    if c: inner = inner + cos2pi(b*k).scale(c)           # cos(pi b k/70) = cos(2 pi b k/140)
                rhs = rhs + w*inner
            rhs = rhs.scale(Fr(8, 35))                                   # (4/sqrt35)(2/sqrt35)
            ok2 = ok2 and (lhs - rhs).is_zero(); nchecked += 1
print("   %d identities (6 rows, 2 columns, 17 theta series): %s" % (nchecked, "all hold exactly" if ok2 else "FAIL"))
# controls
Cbad = dict(C); Cbad[2, 0, 11] = Cbad.pop((2, 0, 9))
def check(Cx):
    for i, a in enumerate(rows):
        for j in (0, 1):
            for k in KS:
                lhs = El()
                for j2 in (0, 1):
                    c = Cx.get((i, j2, k), 0)
                    if c: lhs = lhs + W1[j2][j].scale(c)
                rhs = El()
                for i2, a2 in enumerate(rows):
                    inner = El()
                    for b in KS:
                        c = Cx.get((i2, j, b), 0)
                        if c: inner = inner + cos2pi(b*k).scale(c)
                    rhs = rhs + W2s(a, a2)*inner
                if not (lhs - rhs.scale(Fr(8, 35))).is_zero(): return False
    return True
print("   control, f(9) replaced by f(11): %s" % ("fails, as it must" if not check(Cbad) else "PASSES (wrong)"))
ok2 = ok2 and check(C) and not check(Cbad)

print("3. the classical formulas, numerically (30 digits)")
import mpmath as mp
mp.mp.dps = 30
z = mp.mpc(0.3, 0.7)
th = lambda a, w: sum((-1)**(s % 2)*mp.exp(2j*mp.pi*w*mp.mpf((70*s + a)**2)/280) for s in range(-30, 31))
eta = lambda w: mp.exp(2j*mp.pi*w/24)*mp.qp(mp.exp(2j*mp.pi*w))
e1 = abs(eta(-1/z) - mp.sqrt(z/1j)*eta(z))
e2 = max(abs(th(a, -1/z) - mp.sqrt(z/1j)*2/mp.sqrt(35)*sum(mp.cos(mp.pi*a*k/70)*th(k, z) for k in KS)) for a in KS)
S = mp.matrix(17, 17)
for i, a in enumerate(KS):
    for j, k in enumerate(KS): S[i, j] = 2/mp.sqrt(35)*mp.cos(mp.pi*a*k/70)
e3 = max(abs((S*S - mp.eye(17))[i, j]) for i in range(17) for j in range(17))
print("   eta: %s;  theta_a, all 17: %s;  S^2 - 1: %s" % (mp.nstr(e1, 3), mp.nstr(e2, 3), mp.nstr(e3, 3)))
ok3 = e1 < mp.mpf(10)**(-25) and e2 < mp.mpf(10)**(-25) and e3 < mp.mpf(10)**(-25)
print("as stated" if ok1 and ok2 and ok3 else "FAILURE")
