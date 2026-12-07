"""Independent check of addendum v161, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from family.py or
reduce24.py. Exact series in q (python-flint), as Laurent series with an offset.
  1. Lemma P156: (R1), (R2) and the relation for Phi at many points (d, e) of the four classes with two factors 1/(-q)
     (the three of v160 §2 and one class with saddle volume, (1, -1, 3; +, +) of d429), below q^200.
  2. Corollary 32: every line, the compact form (f), and q Phi(4) = f0 + f1 - 2, below q^200; the ids d1151, d1243, d1176,
     d1201, d1268, d1328 identified with F(d, e) from census2/cands2.json.
  3. Lemma P157: the solutions of the saddle-point equations of the class of d1151 (sympy, exactly).
  4. "Two generators": no relation sum_j P_j(q) G_j = 0 with deg P_j <= 6 among D, X, f0, f1, 1 (exact rank over Q, 151 coefficients).
  5. Remark 2: Phi_{1,+}(1) is sigma of Andrews-Dyson-Hickerson by definition; Phi_{1,-}(1) has its non-zero coefficients
     (all +-1) at generalized pentagonal numbers, below q^200 (an observation of the addendum; checked, not proved).
Not reproduced: the reduction test over F_p (reduce24.py, 8,905 columns); see the note in the addendum.
"""
import json
from flint import fmpz_poly, fmpq_mat, fmpq
import sympy as sp
P = 200; OFF = 20
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def tr(p, n=P + OFF): c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
def mono(e): return fmpz_poly([0]*e + [1])
def inv(p, n=P + OFF):
    c = p.coeffs(); out = [0]*n; out[0] = 1
    for k in range(1, n): out[k] = -sum(c[i]*out[k - i] for i in range(1, min(k, len(c) - 1) + 1))
    return fmpz_poly(out)
MM = 60
mq = [fmpz_poly([1])]
for m in range(1, MM): mq.append(tr(mq[-1]*(1 + mono(m))))
imq = [inv(p) for p in mq]                                # 1/(-q)_m
def F(a, b, c, s1, s2, d, e):                             # offset series: q^-OFF * poly
    acc = fmpz_poly(0)
    for m in range(MM):
        for n in range(MM):
            E2 = a*m*m + 2*b*m*n + c*n*n + d*m + e*n
            assert E2 % 2 == 0
            E = E2//2 + OFF
            if E >= P + OFF: continue
            assert E >= 0
            acc += (s1**m)*(s2**n)*tr(mono(E)*tr(imq[m]*imq[n]))
    return tr(acc)
def Phi(c, s, e):
    acc = fmpz_poly(0)
    for n in range(MM):
        E = (c*n*n + e*n)//2 + OFF
        if E < P + OFF: acc += (s**n)*tr(mono(E)*imq[n])
    return tr(acc)
def shift(p, k):                                          # q^k p for offset series (k may be negative)
    if k >= 0: return tr(mono(k)*p)
    c = p.coeffs(); assert all(x == 0 for x in c[:-k]); return fmpz_poly(c[-k:])
def cut(p): return tr(p, P)                               # compare below q^(P - OFF) in true exponents
ONE = mono(OFF)
# 1. Lemma P156
ok = True; cnt = 0
for (a, b, c, s1, s2) in ((2, -1, 2, 1, 1), (1, -1, 2, -1, 1), (1, 1, 2, 1, 1), (1, -1, 3, 1, 1)):
    for d in range(-a % 2, 7, 2):
        for e in range(-c % 2 if c % 2 else 0, 7, 2):
            if (d - a) % 2 or (e - c) % 2: continue
            lhs1 = F(a, b, c, s1, s2, d, e) + F(a, b, c, s1, s2, d + 2, e)
            rhs1 = 2*Phi(c, s2, e) + s1*shift(F(a, b, c, s1, s2, d + 2*a, e + 2*b), (a + d)//2)
            lhs2 = F(a, b, c, s1, s2, d, e) + F(a, b, c, s1, s2, d, e + 2)
            rhs2 = 2*Phi(a, s1, d) + s2*shift(F(a, b, c, s1, s2, d + 2*b, e + 2*c), (c + e)//2)
            ok &= cut(lhs1) == cut(rhs1) and cut(lhs2) == cut(rhs2); cnt += 1
    for e in range(0, 8):
        if (e - c) % 2: continue
        ok &= cut(Phi(c, s2, e) + Phi(c, s2, e + 2)) == cut(2*ONE + s2*shift(Phi(c, s2, e + 2*c), (c + e)//2))
report(f'1. Lemma P156: (R1), (R2) at {cnt} points of four classes (one with saddle volume), and the relation for Phi, below q^{P - 2*OFF}', ok)
# 2. Corollary 32
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
Fc = lambda d, e: F(2, -1, 2, 1, 1, d, e)
ids = {1151: (0, 0), 1243: (2, 2), 1176: (0, 2), 1201: (0, 4), 1268: (2, 4), 1328: (4, 4)}
okid = all((C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'], C[i]['f1'], C[i]['f2'], C[i]['cp'], C[i]['d'], C[i]['e']) ==
           (2, -1, 2, 1, 1, '1/(-q)', '1/(-q)', '', *de) for i, de in ids.items())
report('2. the six ids of the class of d1151 are F(d, e) at the listed (d, e)', okid)
D, X = Fc(0, 0), Fc(2, 2); f0, f1 = Phi(2, 1, 0), Phi(2, 1, 2); Ph4 = Phi(2, 1, 4)
one = ONE; Q = lambda p, k=1: shift(p, k)
lines = {
 'F(-2,2) = 2 f1': (Fc(-2, 2), 2*f1),
 'F(-2,0) = 2f0 + 2f1 - D': (Fc(-2, 0), 2*f0 + 2*f1 - D),
 'd1176': (2*Fc(0, 2), 4*f0 + 4*f1 - 4*one - D - (X - Q(X))),
 'd1201': (Q(Fc(0, 4)), Fc(0, 2) + X - 2*f1),
 'd1268': (Q(Fc(2, 4)) - Q(Fc(2, 4), 2), 2*f0 + 2*f1 - 4*one - Q(Fc(0, 4))),
 'd1328': (Fc(4, 4) - Q(Fc(4, 4), 3), 4*Ph4 + 4*f1 - 4*one - X - 2*Fc(2, 4)),
 'q Phi(4) = f0 + f1 - 2': (Q(Ph4), f0 + f1 - 2*one),
 '(f) D = (1+q)X + 2q(1-q)F(2,4) - 4(f1 - 1)': (D, X + Q(X) + 2*(Q(Fc(2, 4)) - Q(Fc(2, 4), 2)) - 4*(f1 - one)),
}
bad = [k for k, (l, r) in lines.items() if cut(l) != cut(r)]
report(f'   Corollary 32: all {len(lines)} lines, below q^{P - 2*OFF} (failing: {bad})', not bad)
# 3. Lemma P157
x, y = sp.symbols('x y')
sol = sp.solve([x**2 - y*(1 + x), y**2 - x*(1 + y)], [x, y], dict=True)
sol = [s for s in sol if s[x] != 0 and s[y] != 0]
ok = set(sp.expand(s[x]) for s in sol) == {sp.Rational(-1, 2) + sp.I/2, sp.Rational(-1, 2) - sp.I/2}
ok &= all(sp.simplify(s[y] - sp.conjugate(s[x])) == 0 for s in sol) and len(sol) == 2
ok &= all(r.is_real for r in sp.solve(x**2 - 1 - x, x))
report('3. Lemma P157: x^2/y = 1 + x, y^2/x = 1 + y with xy != 0 has exactly x = (-1 +- i)/2, y = conj(x); x^2 = 1 + x has real roots', ok)
# 4. two generators
G = [D, X, f0, f1, one]; NC = 151; cols = []
for g in G:
    for k in range(7): cols.append((tr(mono(k)*g).coeffs() + [0]*(P + OFF))[OFF:OFF + NC])
M = fmpq_mat(NC, len(cols), [cols[j][i] for i in range(NC) for j in range(len(cols))])
report(f'4. D, X, f0, f1, 1 with polynomial multipliers of degree <= 6: rank {M.rank()} of {len(cols)} on {NC} coefficients (no relation)', M.rank() == 35)
# 5. Remark 2
sig = (Phi(1, 1, 1).coeffs() + [0]*(P + OFF))[OFF:OFF + 9]
pm = (Phi(1, -1, 1).coeffs() + [0]*(P + OFF))[OFF:P - OFF]
pent = set(k*(3*k - 1)//2 for k in range(-20, 21))
report('5. Phi_{1,+}(1) = 1 + q - q^2 + 2q^3 - 2q^4 + q^5 + q^7 - 2q^8 + ...; Phi_{1,-}(1) has coefficients +-1 exactly at pentagonal numbers below q^180',
       sig == [1, 1, -1, 2, -2, 1, 0, 1, -2] and all((v != 0) == (i in pent) and abs(v) <= 1 for i, v in enumerate(pm)))
print('ALL OK' if ok_all else 'SOME FAILED')
