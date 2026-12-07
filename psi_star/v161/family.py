"""The q-difference relations between the members of a class, and the class of d1151 (addendum v161, Lemma P156, Corollary 32).

python3 family.py [M]        default 160; exact integer power series; half a minute
  1. Lemma P156: (R1), (R2) for members of three classes with two factors 1/(-q), and the single-sum relation.
  2. Corollary 32: the class (2, -1, 2) of d1151: F(-2, 2) = 2 f1, and the five other census members in terms of
     D = d1151, F(2, 2) = d1243, the fifth-order f0, f1 and 1.
"""
import sys, time
from fractions import Fraction
M = int(sys.argv[1]) if len(sys.argv) > 1 else 160
L = M + 1; t0 = time.time(); ok = True
def mul(a, b):
    c = [0]*L
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= L: break
                if y: c[i + j] += x*y
    return c
def add(*ps):
    return [sum(t) for t in zip(*ps)]
def sc(k, a): return [k*x for x in a]
def shift(a, e):                      # q^e * a, e may be negative (the lost coefficients must vanish)
    if e >= 0: return ([0]*e + a)[:L]
    assert all(x == 0 for x in a[:-e]); return a[-e:] + [0]*(-e)
ONE = [1] + [0]*M
IP = [ONE]                            # 1/(-q)_k
def inv1p(a, k):                      # a/(1 + q^k)
    b = a[:]
    for i in range(k, L): b[i] -= b[i - k]
    return b
for k in range(1, 80): IP.append(inv1p(IP[-1], k))
def F(a, b, c, d, e, s1=1, s2=1):     # sum s1^m s2^n q^{(a m^2 + 2b mn + c n^2 + d m + e n)/2}/((-q)_m (-q)_n), to q^M
    tot = [0]*L
    for m in range(80):
        for n in range(80):
            E2 = a*m*m + 2*b*m*n + c*n*n + d*m + e*n
            assert E2 % 2 == 0
            E = E2//2
            if E < 0: raise ValueError('negative exponent')
            if E > M: continue
            t = mul(([0]*E + IP[m])[:L], IP[n]); sg = (s1**m)*(s2**n)
            tot = [x + sg*y for x, y in zip(tot, t)]
    return tot
def Phi(c, e, s=1):                   # sum s^n q^{(c n^2 + e n)/2}/(-q)_n
    tot = [0]*L
    for n in range(80):
        E2 = c*n*n + e*n; assert E2 % 2 == 0
        if 0 <= E2//2 <= M: tot = [x + (s**n)*y for x, y in zip(tot, ([0]*(E2//2) + IP[n])[:L])]
    return tot
def same(x, y, upto=None):
    u = upto or L; return x[:u] == y[:u]
print('1. Lemma P156, to q^%d' % (M - 12))
for (a, b, c, s1, s2), des in (((2, -1, 2, 1, 1), [(0, 0), (0, 2), (2, 2), (-2, 2), (2, 4)]),
                               ((1, -1, 2, -1, 1), [(1, 0), (1, 2), (3, 2)]), ((1, 1, 2, 1, 1), [(1, 0), (1, 2), (3, 4)])):
    for d, e in des:
        res = []
        for which in (1, 2):
            try:
                if which == 1:   # (R1): F(d, e) + F(d + 2, e) = 2 Phi_c(e) + s1 q^{(a + d)/2} F(d + 2a, e + 2b)
                    lhs = add(F(a, b, c, d, e, s1, s2), F(a, b, c, d + 2, e, s1, s2))
                    rhs = add(sc(2, Phi(c, e, s2)), sc(s1, shift(F(a, b, c, d + 2*a, e + 2*b, s1, s2), (a + d)//2)))
                else:            # (R2): F(d, e) + F(d, e + 2) = 2 Phi_a(d) + s2 q^{(c + e)/2} F(d + 2b, e + 2c)
                    lhs = add(F(a, b, c, d, e, s1, s2), F(a, b, c, d, e + 2, s1, s2))
                    rhs = add(sc(2, Phi(a, d, s1)), sc(s2, shift(F(a, b, c, d + 2*b, e + 2*c, s1, s2), (c + e)//2)))
                r = same(lhs, rhs, L - 12); ok &= r; res.append(str(r))
            except ValueError: res.append('skipped (a negative exponent)')
        print('   class (%d, %d, %d; %+d, %+d), (d, e) = (%d, %d): (R1) %s  (R2) %s' % (a, b, c, s1, s2, d, e, res[0], res[1]))
f0 = Phi(2, 0); f1 = Phi(2, 2)
r = same(add(Phi(2, -2), f0), add(sc(2, ONE), f1)); ok &= r
print('   single sums: Phi(1/q) + f0 = 2 + f1: %s;  f0 + f1 = 2 + q Phi(q^2): %s' % (r, same(add(f0, f1), add(sc(2, ONE), shift(Phi(2, 4), 1)))))
print('2. the class (2, -1, 2; +, +) of d1151:  F(d, e) = sum q^{m^2 - mn + n^2 + (d m + e n)/2}/((-q)_m (-q)_n)')
G = lambda d, e: F(2, -1, 2, d, e)
D = G(0, 0); X = G(2, 2)
r = same(G(-2, 2), sc(2, f1)); ok &= r; print('   F(-2, 2) = 2 f1:', r)
r = same(add(G(-2, 0), D), add(sc(2, f0), sc(2, f1))); ok &= r; print('   F(-2, 0) + D = 2 f0 + 2 f1:', r)
# d1176 = F(0, 2):  2 F(0, 2) = 4 f0 + 4 f1 - 4 - D - (1 - q) F(2, 2)
rhs = add(sc(4, f0), sc(4, f1), sc(-4, ONE), sc(-1, D), sc(-1, X), shift(X, 1))
r = same(sc(2, G(0, 2)), rhs); ok &= r; print('   d1176: 2 F(0, 2) = 4 f0 + 4 f1 - 4 - D - (1 - q) F(2, 2):', r)
# d1201 = F(0, 4):  q F(0, 4) = F(0, 2) + F(2, 2) - 2 f1
r = same(shift(G(0, 4), 1), add(G(0, 2), X, sc(-2, f1))); ok &= r; print('   d1201: q F(0, 4) = F(0, 2) + F(2, 2) - 2 f1:', r)
# d1268 = F(2, 4):  (1 - q) q F(2, 4) = 2 (f0 + f1 - 2) - q F(0, 4)
lhs = add(shift(G(2, 4), 1), sc(-1, shift(G(2, 4), 2)))
r = same(lhs, add(sc(2, f0), sc(2, f1), sc(-4, ONE), sc(-1, shift(G(0, 4), 1)))); ok &= r; print('   d1268: (1 - q) q F(2, 4) = 2 f0 + 2 f1 - 4 - q F(0, 4):', r)
# d1328 = F(4, 4):  (1 - q^3) F(4, 4) = 4 Phi(q^2) + 4 f1 - 4 - F(2, 2) - 2 F(2, 4),   q Phi(q^2) = f0 + f1 - 2
P2 = Phi(2, 4)
lhs = add(G(4, 4), sc(-1, shift(G(4, 4), 3)))
r = same(lhs, add(sc(4, P2), sc(4, f1), sc(-4, ONE), sc(-1, X), sc(-2, G(2, 4)))); ok &= r
print('   d1328: (1 - q^3) F(4, 4) = 4 Phi(q^2) + 4 f1 - 4 - F(2, 2) - 2 F(2, 4), with q Phi(q^2) = f0 + f1 - 2:', r)
# the compact form (5) of the note of ChatGPT (7 Dec):  D = (1 + q) F(2, 2) + 2 q (1 - q) F(2, 4) - 4 (f1 - 1)
G24 = G(2, 4)
rhs = add(X, shift(X, 1), sc(2, shift(G24, 1)), sc(-2, shift(G24, 2)), sc(-4, f1), sc(4, ONE))
r = same(D, rhs); ok &= r; print('   D = (1 + q) F(2, 2) + 2 q (1 - q) F(2, 4) - 4 (f1 - 1):', r)
# Lemma P157: the saddle points of the class: x + y + 1 = 0, 2 x^2 + 2 x + 1 = 0, y the complex conjugate of x
x = complex(-0.5, 0.5); y = x.conjugate()
r = abs(x*x/y - (1 + x)) < 1e-14 and abs(y*y/x - (1 + y)) < 1e-14; ok &= r
print('   x = (-1 + i)/2, y = conj(x) solve x^2/y = 1 + x, y^2/x = 1 + y:', r)
# the two generators D and F(2, 2) are not related by polynomials of low degree modulo f0, f1, 1 (a search, not a proof)
from flint import fmpz_mat
def rank_test(gens, deg):
    cols = []
    for g in gens:
        for k in range(deg + 1): cols.append(([0]*k + g)[:L])
    rows = L - deg - 4
    A = fmpz_mat(rows, len(cols), [cols[j][i] for i in range(rows) for j in range(len(cols))])
    return A.rank(), len(cols)
rk, nc = rank_test([D, X, f0, f1, ONE], 6)
ok &= rk == nc
print('   D, F(2, 2), f0, f1, 1 times 1, q, ..., q^6: rank %d of %d (no relation with polynomial coefficients of degree <= 6)' % (rk, nc))
print('3. the single sums of the other classes: Phi_{1,+}(1) = sum q^{m(m+1)/2}/(-q)_m =', Phi(1, 1)[:16], '(sigma of Andrews, Dyson and Hickerson, from memory)')
print('   Phi_{1,-}(1) = sum (-1)^m q^{m(m+1)/2}/(-q)_m =', Phi(1, 1, -1)[:16])
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
