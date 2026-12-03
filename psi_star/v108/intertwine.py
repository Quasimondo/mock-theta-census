"""Addendum v108: the matrix of theta quotients of k = 2 intertwines the transformation matrices of k = 1 and k = 2.

For z in the upper half plane, Q = e(z) = exp(2 pi i z). Components a = (al, be) of k = 2 (rows) and b = (3,1), (1,1) of k = 1
(columns). With eps_a = -1 for al = 5 and +1 for al = 3, 1, and A*_a, B*_a the theta quotients of Theorems 116, 117 of v106:
    m(z)_{a,(3,1)} = -eps_a e((Q_1(3,1) - Q_2(a)) z) A*_a(Q),      m(z)_{a,(1,1)} = -eps_a e((Q_1(1,1) + 1 - Q_2(a)) z) B*_a(Q),
Q_k(al, be) = al^2/(8p) - be^2/(8p'), p = 2k+3, p' = 2k+1. (Then N-_2 = m N-_1 + remainder for the series N-_a = Q^{-Q(a)} * (negative
cone sum), by Observation M15.)  W_k = (4/sqrt(p p')) cos(pi al al'/(2p)) cos(pi be be'/(2p')) (v99).

 1. Observation M16:  m(z) W_1 = W_2 m(-1/z), at three points z on the unit circle, 80 digits.
 2. m(z+1) = D_2 m(z) D_1^{-1} with D_k = diag(e(-Q_k(a))).
 3. Controls: the same test after changing one sign (eps of al = 3) or one theta characteristic (9 -> 11).

python3 intertwine.py      (seconds; needs mpmath)
"""
import mpmath as mp
from fractions import Fraction as Fr
mp.mp.dps = 80
def fser(a, z):       # f(a) = sum_s (-1)^s Q^{(35 s^2 + a s)/2}
    return sum((-1)**(s % 2)*mp.exp(2j*mp.pi*z*mp.mpf(35*s*s + a*s)/2) for s in range(-40, 41))
def euler(z):
    Q = mp.exp(2j*mp.pi*z); r = mp.mpc(1)
    for n in range(1, 500): r *= (1 - Q**n)
    return r
def Qa(k, al, be): return Fr(al*al, 8*(2*k + 3)) - Fr(be*be, 8*(2*k + 1))
# (alpha, beta) -> terms (sign, power of Q, a) of (Q)_inf A*, (Q)_inf B*   (v106, Theorems 116, 117)
TAB = {(5, 3): ([(1, 0, 1), (1, 3, 29)], [(-1, 0, 15)]),
       (5, 1): ([(-1, 1, 15)], [(1, 0, 13), (-1, 2, 27)]),
       (3, 3): ([(1, 0, 9), (1, 1, 19)], [(-1, -1, 5)]),
       (3, 1): ([(-1, 0, 5)], [(1, 1, 23), (1, 3, 33)]),
       (1, 3): ([(-1, 0, 11), (1, 3, 31)], [(1, 1, 25)]),
       (1, 1): ([(1, 2, 25)], [(-1, -1, 3), (1, 0, 17)])}
rows = [(5, 3), (5, 1), (3, 3), (3, 1), (1, 3), (1, 1)]
cols = [(3, 1), (1, 1)]
def m(z, tab=TAB, eps3=1):
    E = euler(z); e = lambda x: mp.exp(2j*mp.pi*z*x)
    M = mp.matrix(6, 2)
    for i, a in enumerate(rows):
        eps = -1 if a[0] == 5 else (eps3 if a[0] == 3 else 1)
        A, B = tab[a]
        valA = sum(sg*e(pw)*fser(aa, z) for sg, pw, aa in A)/E
        valB = sum(sg*e(pw)*fser(aa, z) for sg, pw, aa in B)/E
        ex0 = Qa(1, 3, 1) - Qa(2, *a); ex1 = Qa(1, 1, 1) + 1 - Qa(2, *a)
        M[i, 0] = -eps*e(mp.mpf(ex0.numerator)/ex0.denominator)*valA
        M[i, 1] = -eps*e(mp.mpf(ex1.numerator)/ex1.denominator)*valB
    return M
def W(k, comps):
    p, pp = 2*k + 3, 2*k + 1
    M = mp.matrix(len(comps), len(comps))
    for i, (al, be) in enumerate(comps):
        for j, (al2, be2) in enumerate(comps):
            M[i, j] = 4/mp.sqrt(p*pp)*mp.cos(mp.pi*al*al2/(2*p))*mp.cos(mp.pi*be*be2/(2*pp))
    return M
W1 = W(1, cols); W2 = W(2, rows)
dist = lambda X, Y: max(abs(X[i, j] - Y[i, j]) for i in range(X.rows) for j in range(X.cols))
# points with |z| = 1 and small imaginary part: Im z = Im(-1/z), so that |Q| is not small on either side
# (|Q| = 0.15, 0.08, 0.02: at 80 digits the terms up to Q^97, Q^73, Q^49 of the theta series are tested)
pts = tuple(mp.mpc(mp.sqrt(1 - y*y)*sg, y) for y, sg in ((mp.mpf('0.3'), 1), (mp.mpf('0.4'), -1), (mp.mpf('0.6'), 1)))
print("W_1^2 = 1, W_2^2 = 1: %s, %s" % (mp.nstr(dist(W1*W1, mp.eye(2)), 3), mp.nstr(dist(W2*W2, mp.eye(6)), 3)))
print("1. Observation M16: max |m(z) W_1 - W_2 m(-1/z)|, 80 digits")
ok = True
for z in pts:
    Mz, Ms = m(z), m(-1/z)
    d = dist(Mz*W1, W2*Ms); ok = ok and d < mp.mpf(10)**(-70)
    print("   z = %s: %s   (largest |m(z)|: %s)" % (mp.nstr(z, 3), mp.nstr(d, 3), mp.nstr(max(abs(Mz[i, j]) for i in range(6) for j in range(2)), 3)))
print("2. m(z+1) = D_2 m(z) D_1^{-1}")
z = pts[0]; Mz, M1 = m(z), m(z + 1)
D = mp.matrix(6, 2)
for i, a in enumerate(rows):
    for j, b in enumerate(cols):
        ph = Qa(1, *b) - Qa(2, *a)
        D[i, j] = mp.exp(2j*mp.pi*mp.mpf(ph.numerator)/ph.denominator)*Mz[i, j]
d = dist(M1, D); ok = ok and d < mp.mpf(10)**(-70)
print("   %s" % mp.nstr(d, 3))
print("3. controls (must fail)")
z = pts[0]
d1 = dist(m(z, eps3=-1)*W1, W2*m(-1/z, eps3=-1))
TAB2 = dict(TAB); TAB2[(3, 3)] = ([(1, 0, 11), (1, 1, 19)], [(-1, -1, 5)])
d2 = dist(m(z, TAB2)*W1, W2*m(-1/z, TAB2))
print("   sign of the rows al = 3 changed: %s;   f(9) replaced by f(11): %s" % (mp.nstr(d1, 3), mp.nstr(d2, 3)))
ok = ok and d1 > mp.mpf(10)**(-3) and d2 > mp.mpf(10)**(-20)     # the second changes m only from the order Q^13 on
print("as stated" if ok else "FAILURE")
