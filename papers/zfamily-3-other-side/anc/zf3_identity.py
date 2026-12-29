#!/usr/bin/env python3
"""Checks for Section 14 (the identity (13.1)) of
'A two-variable family containing the fifth-order mock theta functions, III', version 2.
Standard library only; run without arguments; under a second.

A  exact rational arithmetic at q = 1/3, 2/5, -3/7, n up to 14:
   A1 the classical Bailey pair (14.1) (relative to a = q^2, base q^2)
   A2 Lemma 14.2 (i)
   A3 Lemma 14.2 (ii), the Bailey pair with the pole
B  power series with integer coefficients to q^400:
   B1 (14.4):  L(q) (q^2;q^2)_inf = the double sum
   B2 (14.5):  the double sum = (1/2) sum over the lattice with sg(2N - 3J)
   B3 Proposition 14.4: 2 * double sum = h(q^2) A(q) + g(q^2) B(q)
C  the finite computation in the proof of Proposition 14.4:
   C1 the periods of c_L^0 and c_R (on a window; they are proved in the text)
   C2 the comparison (14.6) on all 3600 pairs of residue classes  -- part of the proof
"""
from fractions import Fraction as Fr
import time
t0 = time.time()
results = []
def report(name, ok, note=''):
    results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name + ('   ' + note if note else ''))

T = lambda j: j * (j + 1) // 2

# ---------------------------------------------------------------- A
def poch(a, Q, n):
    r = Fr(1)
    for i in range(n):
        r *= 1 - a * Q**i
    return r
def U(n, r, Q):
    if r > n or r < 0:
        return Fr(0)
    return 1 / (poch(Q, Q, n - r) * poch(Q * Q, Q, n + r))
okA1 = okA2 = okA3 = True
for q in (Fr(1, 3), Fr(2, 5), Fr(-3, 7)):
    Q = q * q
    S = lambda r: sum(q**T(j) for j in range(2 * r + 1))
    alpha0 = lambda r: (-1)**r * Q**(r * (3 * r + 1) // 2) * (1 - Q**(2 * r + 1)) / (1 - Q)
    alpha = lambda r: (-1)**r * q**(r * r) * (1 + q**(2 * r + 1)) * S(r) / (1 - Q)
    for n in range(15):
        if sum(alpha0(r) * U(n, r, Q) for r in range(n + 1)) != 1 / poch(Q, Q, n):
            okA1 = False
        if sum(alpha(r) * U(n, r, Q) for r in range(n + 1)) != 1 / (poch(Q, Q, n) * (1 - q * Q**n)):
            okA3 = False
        for r in range(n + 1):
            lhs = (1 - q * Q**n) * (U(n, r, Q) - Q**(2 * r + 2) * U(n, r + 1, Q))
            rhs = (1 - q * Q**r) * U(n, r, Q) + q * Q**r * (1 - q * Q**(r + 1)) * U(n, r + 1, Q)
            if lhs != rhs:
                okA2 = False
report('A1 the pair (14.1), exact at q = 1/3, 2/5, -3/7, n <= 14', okA1)
report('A2 Lemma 14.2 (i), exact at the same q, 0 <= r <= n <= 14', okA2)
report('A3 Lemma 14.2 (ii), exact at the same q, n <= 14', okA3)

# ---------------------------------------------------------------- B
NN = 400
def mul(a, b):
    c = [0] * (NN + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > NN:
                    break
                if y:
                    c[i + j] += x * y
    return c
def inv(a):
    b = [0] * (NN + 1); b[0] = 1
    for n in range(1, NN + 1):
        b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1))
    return b
def mono(e, c=1):
    v = [0] * (NN + 1)
    if 0 <= e <= NN:
        v[e] = c
    return v
add = lambda a, b: [x + y for x, y in zip(a, b)]
one = mono(0)
onem = lambda e: add(one, mono(e, -1))

L = [0] * (NN + 1); k = 0; den = one[:]
while 2 * k * k + 2 * k <= NN:
    if k > 0:
        den = mul(den, onem(2 * k))
    L = add(L, mul(mono(2 * k * k + 2 * k), inv(mul(den, onem(2 * k + 1)))))
    k += 1
P = one[:]
for i in range(1, NN // 2 + 1):
    P = mul(P, onem(2 * i))
D = [0] * (NN + 1); n = 0
while 3 * n * n + 2 * n <= NN:
    for j in range(2 * n + 1):
        for e in (3 * n * n + 2 * n + T(j), 3 * n * n + 4 * n + 1 + T(j)):
            if e <= NN:
                D[e] += (-1)**n
    n += 1
report('B1 (14.4) to q^%d' % NN, mul(L, P) == D, 'first terms ' + str(D[:12]))

# (ii): (1/2) sum over N = 2 mod 6, J odd of sg(2N - 3J) (-1)^((N-2)/6) q^((2N^2 + 3J^2 - 11)/24)
D2 = [0] * (NN + 1)
for n in range(-14, 15):
    N = 6 * n + 2
    for J in range(-81, 82, 2):
        e24 = 2 * N * N + 3 * J * J - 11
        assert e24 % 24 == 0
        e = e24 // 24
        if 0 <= e <= NN:
            D2[e] += (1 if 2 * N - 3 * J > 0 else -1) * (-1)**n
report('B2 (14.5) to q^%d' % NN, D2 == [2 * x for x in D])

chiA = {1: 1, 11: 1, 19: 1, 29: 1, 31: -1, 41: -1, 49: -1, 59: -1}
chiB = {7: 1, 13: 1, 17: 1, 23: 1, 37: -1, 43: -1, 47: -1, 53: -1}
A = [0] * (NN + 1); B = [0] * (NN + 1)
for b in range(1, 300):
    if b % 60 in chiA and (b * b - 1) // 120 <= NN:
        A[(b * b - 1) // 120] += chiA[b % 60]
    if b % 60 in chiB and (b * b - 49) // 120 <= NN:
        B[(b * b - 49) // 120] += chiB[b % 60]
tH = [0] * (NN + 1); tG = [0] * (NN + 1)
for a in range(-12, 13):
    if 0 <= 5 * a * a + 3 * a <= NN:
        tH[5 * a * a + 3 * a] += (-1)**a
    if 0 <= 5 * a * a + a <= NN:
        tG[5 * a * a + a] += (-1)**a
report('B3 Proposition 14.4 to q^%d' % NN, [2 * x for x in D] == add(mul(tH, A), mul(tG, B)),
       'A = ' + str(A[:9]) + ', B = ' + str(B[:12]))

# ---------------------------------------------------------------- C
def cL0(M, b):
    """coefficient of the left side at the point (M, b) = (N + J, 2N - 3J), without sg(b)"""
    if (3 * M + b) % 5:
        return 0
    N = (3 * M + b) // 5; J = (2 * M - b) // 5
    if N % 6 != 2 or J % 2 == 0:
        return 0
    return (-1)**((N - 2) // 6)
cL = lambda M, b: cL0(M, b) - cL0(M, -b)            # for b > 0
def cR(M, b):
    if M % 10 == 3:
        return (-1)**((M - 3) // 10) * chiA.get(b % 60, 0)
    if M % 10 == 1:
        return (-1)**((M - 1) // 10) * chiB.get(b % 60, 0)
    return 0
rng = range(-90, 91)
okC1 = all(cL0(M + 60, b) == cL0(M, b) == cL0(M, b + 60) and cR(M + 20, b) == cR(M, b) == cR(M, b + 60)
           for M in rng for b in rng)
report('C1 periods: c_L^0 has period 60 in M and in b; c_R period 20 in M, 60 in b', okC1)
bad = sum(1 for M in range(60) for b in range(1, 61) if cL(M, b) + cL(-M, b) != cR(M, b) + cR(-M, b))
nonzero = sum(1 for M in range(60) for b in range(1, 61) if cR(M, b) + cR(-M, b) != 0)
report('C2 (14.6): c_L(M,b) + c_L(-M,b) = c_R(M,b) + c_R(-M,b) on a full period (3600 classes)', bad == 0,
       '%d classes with a non-zero value' % nonzero)
# how many classes need the cancellation between (M, b) and (-M, b) or between b and -b
canc = sum(1 for M in range(60) for b in range(1, 61) if (cL0(M, b) != 0 or cL0(M, -b) != 0) and cL(M, b) + cL(-M, b) == 0)
print('      classes where terms of the left side cancel: %d' % canc)

print('%d checks, %d passed; %.1f s' % (len(results), sum(results), time.time() - t0))
