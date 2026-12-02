"""Addendum v105, section 5: the two products of (star) of v104 live in one ternary quadratic space.

A side:  P(.)*T_{2,l}:  points (M; Y, X), exponent M^2/60 + Y^2/40 - X^2/56 (+ const),
         M = 2 (+), 22 (-) mod 30 with (Y, X) = (3 mod 10, 5 mod 14)   [P(1,8) T_{2,1}],
         M = 4 (+), 16 (-) mod 30 with (Y, X) = (1 mod 10, 5 mod 14)   [P(3,4) T_{2,2}],   sign (-1)^{n+nu}.
B side:  N(.)*P_j:      points (S; Y', X'), exponent S^2/140 + Y'^2/24 - X'^2/40 (+ const),
         S = 2 (+), 12 (-) mod 70 with (Y', X') = (1 mod 6, 3 mod 10)  [N(1,1) P_1],
         S = 16 (+), 26 (-) mod 70 with (Y', X') = (1 mod 6, 1 mod 10) [Q^2 N(3,1) P_3],   sign (-1)^{n+nu}.
Both measures are symmetrised over the sign changes of their three coordinates (which fix the functions).
The map  Y' = M - 3(X-Y)/2,  X' = 5(X-Y)/2 - M,  S = (7Y-5X)/2  is an isometry:
         14 M^2 + 21 Y^2 - 15 X^2 = 6 S^2 + 35 Y'^2 - 21 X'^2      (840 times the exponents),
and Y - X = -(Y' + X'): the wall Y = X of the cone |X| <= |Y| is the wall Y' = -X' of the cone |X'| <= |Y'|.

Output: 0. P(1,8), P(3,4) (the products of v104 section 4) as theta series in M;
        1. the identity of forms on random integer points;
        2. over a box of points (M, Y, X): how often the two symmetrised measures are both nonzero, and with which signs.

python3 ternary.py [R]      (default 60: a minute)
"""
import sys, random
from fractions import Fraction as Fr
from collections import Counter
R = int(sys.argv[1]) if len(sys.argv) > 1 else 60
def chiA(M, Y, X):
    tot = 0
    for sM in (1, -1):
        for sY in (1, -1):
            for sX in (1, -1):
                m, y, x = sM*M, sY*Y, sX*X
                if (x - 5) % 14: continue
                n = (x - 5)//14
                for (beta, cls) in ((3, ((2, 1), (22, -1))), (1, ((4, 1), (16, -1)))):
                    if (y - beta) % 10: continue
                    nu = (y - beta)//10
                    for (c, sg) in cls:
                        if (m - c) % 30 == 0: tot += sg*(1 if (n + nu) % 2 == 0 else -1)
    return tot
def chiB(S, Yp, Xp):
    tot = 0
    for sS in (1, -1):
        for sY in (1, -1):
            for sX in (1, -1):
                s, y, x = sS*S, sY*Yp, sX*Xp
                if (y - 1) % 6: continue
                nu = (y - 1)//6
                for (al, cls) in ((3, ((2, 1), (12, -1))), (1, ((16, 1), (26, -1)))):
                    if (x - al) % 10: continue
                    n = (x - al)//10
                    for (c, sg) in cls:
                        if (s - c) % 70 == 0: tot += sg*(1 if (n + nu) % 2 == 0 else -1)
    return tot
# 0. Rogers' products as theta series (order 300)
def mul(a, b, N):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:N + 1 - i]):
                if y: c[i + j] += x*y
    return c
def triple(a, m, N):       # (Q^a, Q^{m-a}, Q^m; Q^m)_inf = sum_n (-1)^n Q^{m n(n-1)/2 + a n}
    c = [0]*(N + 1)
    for n in range(-60, 61):
        e = m*n*(n - 1)//2 + a*n
        if 0 <= e <= N: c[e] += (-1)**n
    return c
def inv_euler(m, N):       # 1/(Q^m; Q^m)_inf
    c = [0]*(N + 1); c[0] = 1
    for k in range(m, N + 1, m):
        for i in range(k, N + 1): c[i] += c[i - k]
    return c
def P(a, b, N=300): return mul(mul(triple(a, 10, N), triple(b, 20, N), N), inv_euler(20, N), N)
def th(cp, cm, c0, N=300):
    c = [0]*(N + 1)
    for t in range(-40, 41):
        for (cl, sg) in ((cp, 1), (cm, -1)):
            M = 30*t + cl; e = (M*M - c0*c0)//60
            assert (M*M - c0*c0) % 60 == 0
            if 0 <= e <= N: c[e] += sg
    return c
print("0. P(1,8) and P(3,4) as theta series, to Q^300:", P(1, 8) == th(2, 22, 2), P(3, 4) == th(4, 16, 4))
random.seed(7)
ok = True
for _ in range(1000):
    M, Y, X = (random.randint(-50, 50) for _ in range(3))
    S = Fr(7*Y - 5*X, 2); Yp = M - Fr(3*(X - Y), 2); Xp = Fr(5*(X - Y), 2) - M
    ok = ok and 14*M*M + 21*Y*Y - 15*X*X == 6*S*S + 35*Yp*Yp - 21*Xp*Xp and (Y - X) == -(Yp + Xp)
print("1. isometry and common wall on 1000 random points:", ok)
stat = Counter()
for M in range(-R, R + 1):
    for Y in range(-R, R + 1):
        for X in range(-R, R + 1):
            a = chiA(M, Y, X)
            if (X - Y) % 2 == 0:
                b = chiB((7*Y - 5*X)//2, M - 3*(X - Y)//2, 5*(X - Y)//2 - M)
            else: b = 0
            if a or b: stat[(a > 0) - (a < 0), (b > 0) - (b < 0)] += 1
print("2. box |M|, |Y|, |X| <= %d: (sign of the A measure, sign of the B measure): number of points" % R)
for kk in sorted(stat): print("   ", kk, stat[kk])
both = sum(v for kk, v in stat.items() if kk[0] and kk[1]); opp = sum(v for kk, v in stat.items() if kk[0]*kk[1] < 0)
print("   both nonzero: %d, of these with opposite signs: %d; A only: %d; B only: %d" % (both, opp, sum(v for kk, v in stat.items() if kk[0] and not kk[1]), sum(v for kk, v in stat.items() if kk[1] and not kk[0])))
