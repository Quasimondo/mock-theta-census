"""Addendum v175: the members of the class of d1151 and of its sign twist, reduced to free members over Q(q), modulo single sums.
python3 module.py     a few seconds; sympy; reads nothing, writes nothing

F(i,j) stands for F(2i,2j).  Relations (Lemma P156 of v161), single sums set to 0:
   R1: F(i,j) + F(i+1,j) = s1 q^{1+i} F(i+2,j-1),   R2: F(i,j) + F(i,j+1) = q^{1+j} F(i-1,j+2),   and F(i,j) = F(j,i) if s1 = +1.
All relations with their three members in the box |i|, |j| <= B are row-reduced over Q(q); a member is printed if it reduces to the basis alone.
"""
import sys, time
import sympy as sp
from sympy.polys.matrices import DomainMatrix
t0 = time.time(); ok = True
q = sp.symbols('q'); K = sp.QQ.frac_field(q)
def reduce(B, s1, basis):
    pts = [(i, j) for i in range(-B, B + 1) for j in range(-B, B + 1)]
    order = [pt for pt in pts if pt not in basis] + list(basis); idx = {pt: k for k, pt in enumerate(order)}; n = len(order); nb = len(basis); rows = []
    def row(d):
        r = [K.zero]*n
        for pt, c in d.items(): r[idx[pt]] = r[idx[pt]] + K.convert(c)
        return r
    for (i, j) in pts:
        if (i + 1, j) in idx and (i + 2, j - 1) in idx: rows.append(row({(i, j): 1, (i + 1, j): 1, (i + 2, j - 1): -s1*q**(1 + i)}))
        if (i, j + 1) in idx and (i - 1, j + 2) in idx: rows.append(row({(i, j): 1, (i, j + 1): 1, (i - 1, j + 2): -q**(1 + j)}))
        if s1 == 1 and i < j: rows.append(row({(i, j): 1, (j, i): -1}))
    R, piv = DomainMatrix(rows, (len(rows), n), K).rref(); R = R.to_Matrix(); res = {}
    for k, c in enumerate(piv):
        nz = [cc for cc in range(n) if cc != c and R[k, cc] != 0]
        if all(cc >= n - nb for cc in nz): res[order[c]] = [sp.factor(-R[k, n - nb + t]) for t in range(nb)]
    return res
def gb(s, a, p):
    if a < 0 or a > s: return sp.Integer(0)
    num = sp.Integer(1); den = sp.Integer(1)
    for r in range(1, a + 1): num *= (1 - p**(s - a + r)); den *= (1 - p**r)
    return sp.cancel(num/den)
print('Class of d1151 (s1 = +1), basis D = F(0,0), B = F(0,1) [= F(0,2) of the addendum], box 4', flush=True)
res = reduce(4, 1, [(0, 0), (0, 1)]); p = 1/q; bad = 0; n = 0
for (i, j) in sorted(res):
    if max(abs(i), abs(j)) <= 2 and i <= j: print('   F(%d,%d) = (%s) D + (%s) B' % (i, j, res[(i, j)][0], res[(i, j)][1]))
for (i, j), (al, be) in res.items():
    if i + j <= 0 and max(abs(i), abs(j)) <= 3:
        s = -(i + j); P = (-1)**s*sum((-1)**l*p**(l*l)*gb(s, -i - 2*l, p) for l in range(-6, 7)); n += 1; bad += (be != 0) or sp.cancel(al - P) != 0
print('   weight <= 0, |i|, |j| <= 3: %d members, all equal to (-1)^s T_s(-i; 1/q) D with no B: %s   [%.0f s]' % (n, bad == 0, time.time() - t0), flush=True); ok &= bad == 0 and n >= 20
ok &= sp.cancel(res[(1, 1)][0] - 1/(q - 1)) == 0 and sp.cancel(res[(1, 1)][1] - 2/(q - 1)) == 0
ok &= sp.cancel(res[(2, 2)][0] - (q**2 - q + 2)/(q*(q - 1)**3*(q**2 + q + 1))) == 0 and sp.cancel(res[(2, 2)][1] - 2*(q**2 + 1)/(q*(q - 1)**3*(q**2 + q + 1))) == 0
ok &= sp.cancel(res[(1, 3)][0] - (q**2 - 1)*res[(2, 3)][0]) == 0 and sp.cancel(res[(1, 3)][1] - (q**2 - 1)*res[(2, 3)][1]) == 0
print('   F(1,1) = (D + 2B)/(q-1);  F(2,2) as in the addendum;  F(1,3) = (q^2-1) F(2,3): %s' % ok)
print('Sign twist (s1 = -1), basis F(0,0), F(0,1), F(1,0), box 4', flush=True)
res = reduce(4, -1, [(0, 0), (0, 1), (1, 0)])
for (i, j) in sorted(res):
    if max(abs(i), abs(j)) <= 2: print('   F(%d,%d) = %s' % (i, j, res[(i, j)]))
ok &= all(sp.cancel(c + 1/(q + 1)) == 0 for c in res[(1, 1)])
print('   (1+q) F(1,1) = -(F(0,0) + F(0,1) + F(1,0)): %s   [%.0f s]' % (all(sp.cancel(c + 1/(q + 1)) == 0 for c in res[(1, 1)]), time.time() - t0))
print('all checks passed:', ok)
sys.exit(0 if ok else 1)
