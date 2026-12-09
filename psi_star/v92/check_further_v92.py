"""Further check of addendum v92 (Claude Opus, 9 Dec 2026): Lemma P68 (exactly, as polynomials in Q) and Lemma P69 (every claim on
a box of the lattice). Own code from the text; nothing from forms.py, m8.py, structure.py."""
import sympy as sp
from fractions import Fraction
ok = True
# Lemma P68: sum_{m,j>=0, m+j<=L} (-1)^j Q^{m(N+1)+j(j+1)/2}/((Q)_m (Q)_j) = (Q)_N, as power series in Q to order M
M = 120
def inv_poch_series(n):            # 1/(Q;Q)_n as integer power series to Q^M
    s = [0]*(M + 1); s[0] = 1
    for k in range(1, n + 1):      # divide by (1 - Q^k)
        for i in range(k, M + 1): s[i] += s[i - k]
    return s
def mul(a, b):
    c = [0]*(M + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(M + 1 - i): c[i + j] += x*b[j]
    return c
def shift(a, e, sign=1):
    c = [0]*(M + 1)
    for i in range(M + 1 - e): c[i + e] = sign*a[i]
    return c
IP = [inv_poch_series(n) for n in range(40)]
def poch_poly(N):
    p = [0]*(M + 1); p[0] = 1
    for k in range(1, N + 1): p = [p[i] - (p[i - k] if i >= k else 0) for i in range(M + 1)]
    return p
cnt = 0
for N in range(0, 9):
    for L in (N, N + 1, N + 3, N + 7):
        tot = [0]*(M + 1)
        for m in range(L + 1):
            for j in range(L + 1 - m):
                e = m*(N + 1) + j*(j + 1)//2
                if e > M: continue
                t = shift(mul(IP[m], IP[j]), e, (-1)**j)
                tot = [a + b for a, b in zip(tot, t)]
        good = tot == poch_poly(N); ok &= good; cnt += 1
        if not good: print('Lemma P68 FAIL at', N, L)
print(f'v92 Lemma P68: the identity holds exactly to Q^{M} for {cnt} pairs (N, L), N <= 8, L in N, N+1, N+3, N+7:', 'ok' if ok else 'FAIL')
# Lemma P69
R1 = lambda n, v: (-4*n - 3*v - 2, 5*n + 4*v + 2)
R2 = lambda n, v: (-4*n + 3*v - 1, -5*n + 4*v - 1)
XY = lambda n, v: (10*n + 3, 6*v + 1)
expo = lambda n, v: Fraction(3*v*v + v, 2) - Fraction(5*n*n + 3*n, 2)
bad = []
Bx = 60
for n in range(-Bx, Bx + 1):
    for v in range(-Bx, Bx + 1):
        X, Y = XY(n, v)
        if expo(n, v) != Fraction(5*Y*Y - 3*X*X + 22, 120): bad.append(('exponent', n, v))
        for name, Rf, act, fixc in (('R1', R1, lambda X, Y: (-4*X - 5*Y, 3*X + 4*Y), lambda X, Y: X == -Y),
                                    ('R2', R2, lambda X, Y: (-4*X + 5*Y, -3*X + 4*Y), lambda X, Y: X == Y)):
            n2, v2 = Rf(n, v)
            if Rf(n2, v2) != (n, v): bad.append((name, 'involution', n, v))
            X2, Y2 = XY(n2, v2)
            if (X2, Y2) != act(X, Y): bad.append((name, 'action', n, v))
            if 3*X2*X2 - 5*Y2*Y2 != 3*X*X - 5*Y*Y: bad.append((name, 'form', n, v))
            if (n2 + v2 - n - v) % 2: bad.append((name, 'parity', n, v))
            if expo(n2, v2) != expo(n, v): bad.append((name, 'summand', n, v))
            if ((n2, v2) == (n, v)) != fixc(X, Y): bad.append((name, 'fixed points', n, v))
            if 5*Y*Y > 3*X*X and (Y2 > 0) != (Y > 0): bad.append((name, 'sign of Y', n, v))
            if abs(X) < abs(Y) and not abs(X2) > abs(Y2): bad.append((name, 'cone', n, v))
for Rm in (sp.Matrix([[-4, -3], [5, 4]]), sp.Matrix([[-4, 3], [-5, 4]])):
    if Rm.det() != -1 or Rm*Rm != sp.eye(2): bad.append(('matrix', Rm))
print(f'v92 Lemma P69: involutions, action on (X, Y), 3X^2 - 5Y^2, parity, summand, fixed points X = -Y / X = Y, sign of Y on 5Y^2 > 3X^2, '
      f'cone to complement, on |n|, |nu| <= {Bx}, determinants -1:', 'ok' if not bad else f'FAIL {bad[:5]}')
ok &= not bad
print('ALL OK' if ok else 'SOME FAILED')
