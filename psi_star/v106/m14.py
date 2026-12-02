"""Addendum v106: Observation M14 of v103 is true (Theorem 116), and the same for the components with al = 3 (Theorem 117).
The finite computation of the proofs.

Every factor is a unary theta series (a power of Q times a difference of two sums over residue classes):
  Rogers' series:  (Q)_inf z = T_a := sum_n (Q^{15n^2+(5-3a)n} - Q^{15n^2+(5+3a)n+a}),  a = 2, 3, 1, 4 for z_00, z_01, z_10, z_11
                   = Q^{-(5-3a)^2/60} [ sum_{M = 5-3a (30)} - sum_{M = 5+3a (30)} ] Q^{M^2/60};
  N(r,s)           = Q^{-(7r-5s)^2/140} [ sum_{S = 7r-5s (70)} - sum_{S = 7r+5s (70)} ] Q^{S^2/140};
  (Q)_inf          = Q^{-1/24} [ sum_{M = -1 (12)} - sum_{M = 5 (12)} ] Q^{M^2/24};
  f(a)             = Q^{-a^2/280} [ sum_{M = a (140)} - sum_{M = a+70 (140)} ] Q^{M^2/280}.
So every term of the eight identities is Q^c times a difference of theta series of cosets of the lattice Z^2 with the form
15 m^2 + 35 s^2 (level 420; left sides) or 6 m^2 + 70 s^2 (level 840; right sides): modular forms of weight 1 on Gamma(840).

Parts:
 1. T_a against the product (Q^a, Q^{10-a}, Q^10; Q^10)_inf (Q^{10-2a}, Q^{10+2a}; Q^20)_inf (quintuple product identity), order 3000;
    T_a against (Q)_inf times Rogers' series, order 3000 (needs python-flint).
 2. For each identity: the exponents c of all terms (exact fractions) are equal.
 3. The levels of the two lattices; the index of Gamma(840) and the bound of the valence formula.
 4. The eight identities of Theorem 116 and the four of Theorem 117 (the components with al = 3), exact integer
    coefficients, up to Q^ORD (default 18500 > 18432 + 1), from the theta series only.

python3 m14.py [order]      (default 18500; a few seconds)
"""
import sys
from fractions import Fraction as Fr
from math import gcd
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 18500

def unary(cp, cm, mod, d, c0, N):
    """{e: coeff} for sum_{M = cp (mod)} Q^{(M^2-c0^2)/d} - sum_{M = cm (mod)} Q^{(M^2-c0^2)/d}, exponents 0..N"""
    out = {}
    for cl, sg in ((cp, 1), (cm, -1)):
        t = 0
        while True:
            hit = False
            for M in {mod*t + cl, -mod*t + cl}:
                num = M*M - c0*c0
                assert num % d == 0, (cl, mod, d, c0)
                e = num//d
                if e <= N:
                    hit = True
                    assert e >= 0
                    out[e] = out.get(e, 0) + sg
            if not hit and t > 2: break
            t += 1
    return {e: c for e, c in out.items() if c}
def T(a, N):  return unary(5 - 3*a, 5 + 3*a, 30, 60, 5 - 3*a, N), Fr(-(5 - 3*a)**2, 60)
def NN(r, s, N): return unary(7*r - 5*s, 7*r + 5*s, 70, 140, 7*r - 5*s, N), Fr(-(7*r - 5*s)**2, 140)
def EE(N):    return unary(-1, 5, 12, 24, 1, N), Fr(-1, 24)
def ff(a, N): return unary(a, a + 70, 140, 280, a, N), Fr(-a*a, 280)
def conv(x, y, N, shift=0, sign=1, acc=None):
    acc = acc if acc is not None else [0]*(N + 1)
    for e1, c1 in x.items():
        for e2, c2 in y.items():
            e = e1 + e2 + shift
            if 0 <= e <= N: acc[e] += sign*c1*c2
    return acc

# the identities (eight of Theorem 116, four of Theorem 117): left terms (sign, power of Q, a of T_a, (r, s)); right terms (sign, power of Q, a of f(a))
IDS = [("F_1, l=1, A*", [(1, 0, 2, (1, 1)), (-1, 4, 3, (4, 1))], [(1, 0, 1), (1, 3, 29)]),
       ("F_1, l=1, B*", [(1, 1, 2, (3, 1)), (-1, 0, 3, (2, 1))], [(-1, 0, 15)]),
       ("F_1, l=2, A*", [(-1, 1, 4, (1, 1)), (1, 4, 1, (4, 1))], [(-1, 1, 15)]),
       ("F_1, l=2, B*", [(-1, 2, 4, (3, 1)), (1, 0, 1, (2, 1))], [(1, 0, 13), (-1, 2, 27)]),
       ("F_3, l=1, A*", [(-1, 0, 2, (1, 3)), (1, 1, 3, (1, 4))], [(-1, 0, 11), (1, 3, 31)]),
       ("F_3, l=1, B*", [(-1, 0, 2, (2, 4)), (1, 0, 3, (2, 3))], [(1, 2, 25)]),
       ("F_3, l=2, A*", [(1, 1, 4, (1, 3)), (-1, 1, 1, (1, 4))], [(1, 2, 25)]),
       ("F_3, l=2, B*", [(1, 1, 4, (2, 4)), (-1, 0, 1, (2, 3))], [(-1, 0, 3), (1, 1, 17)]),
       # Theorem 117: the components with al = 3 (v105, Theorems 114, 115); the second multiplied by Q
       ("al=3, l=1, A*", [(1, 0, 3, (1, 2)), (-1, 2, 2, (4, 2))], [(1, 0, 9), (1, 1, 19)]),
       ("al=3, l=1, B*", [(1, 1, 3, (3, 2)), (-1, 0, 2, (2, 2))], [(-1, 0, 5)]),
       ("al=3, l=2, A*", [(-1, 0, 1, (1, 2)), (1, 3, 4, (4, 2))], [(-1, 0, 5)]),
       ("al=3, l=2, B*", [(-1, 0, 1, (3, 2)), (1, 0, 4, (2, 2))], [(1, 1, 23), (1, 3, 33)])]

print("1. the unary theta series T_a (order 3000)")
try:
    from flint import fmpz_series, ctx
    W = 3000; ctx.cap = W + 1
    def ser(d):
        co = [0]*(W + 1)
        for e, c in d.items():
            if 0 <= e <= W: co[e] += c
        return fmpz_series(co)
    def triple(a, m): return ser({m*n*(n - 1)//2 + a*n: (-1)**(n % 2) for n in range(-80, 81)})
    eul = lambda m: ser({m*n*(3*n - 1)//2: (-1)**(n % 2) for n in range(-80, 81)})
    one = ser({0: 1})
    def zser(i, j):
        tot = ser({}); po = one; idx = 0; n = 0
        while n*n + (i + j)*n <= W:
            while idx < 2*n + j:
                idx += 1; po = po*(one - ser({idx: 1}))
            tot = tot + ser({n*n + (i + j)*n: 1})/po; n += 1
        return tot
    for a, (i, j) in ((2, (0, 0)), (3, (0, 1)), (1, (1, 0)), (4, (1, 1))):
        t = ser(T(a, W)[0])
        prod = triple(a, 10)*triple(10 - 2*a, 20)/eul(20)
        print("   a = %d: T_a = product: %s;  T_a = (Q)_inf z_%d%d: %s" % (a, list(t.coeffs()) == list(prod.coeffs()), i, j, list(t.coeffs()) == list((eul(1)*zser(i, j)).coeffs())))
except ImportError:
    print("   (python-flint not available: skipped)")

print("2. the exponents c of the terms (Q^c times a product of two theta series)")
for name, left, right in IDS:
    cs = [Fr(e) + T(a, 0)[1] + NN(r, s, 0)[1] for (sg, e, a, (r, s)) in left] + [Fr(e) + EE(0)[1] + ff(a, 0)[1] for (sg, e, a) in right]
    assert len(set(cs)) == 1, (name, cs)
    print("   %s: c = %s for all %d terms" % (name, cs[0], len(cs)))

print("3. levels and the valence bound")
def lcm(a, b): return a*b//gcd(a, b)
lev1 = lcm(60, 140); lev2 = lcm(24, 280)       # N Q(x) integral on the dual: Q = a^2/60 + b^2/140, resp. a^2/24 + b^2/280
Nlev = lcm(lev1, lev2)
mu = Nlev**3
for pr in (2, 3, 5, 7): mu = mu*(pr*pr - 1)//(pr*pr)
mu //= 2
assert mu % (12*Nlev) == 0
bound = mu//(12*Nlev)
print("   levels %d and %d; index of Gamma(%d) in PSL_2(Z): %d; a nonzero form of weight 1 has order at infinity at most %d/12 = %d in q^{1/%d}, that is Q^%d"
      % (lev1, lev2, Nlev, mu, mu, mu//12, Nlev, bound))
assert ORD >= bound + 1, "order too small for the proof"

print("4. the twelve identities to Q^%d (exact)" % ORD)
allok = True
for name, left, right in IDS:
    acc = [0]*(ORD + 1)
    for (sg, e, a, (r, s)) in left: conv(T(a, ORD)[0], NN(r, s, ORD)[0], ORD, e, sg, acc)
    for (sg, e, a) in right: conv(EE(ORD)[0], ff(a, ORD)[0], ORD, e, -sg, acc)
    ok = not any(acc)
    allok = allok and ok
    print("   %s: %s" % (name, "all coefficients of the difference vanish up to Q^%d" % ORD if ok else "FAILS at Q^%d" % next(i for i, v in enumerate(acc) if v)))
print("all twelve hold to Q^%d, beyond the bound Q^%d" % (ORD, bound) if allok else "FAILURE")
