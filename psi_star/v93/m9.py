"""Addendum v93, Observation M9: the companion, exact comparison of power series.

  P3(Q) = sum_{(n,nu)} w (-1)^{n+nu} Q^{(3nu^2+nu)/2 - (5n^2+n)/2},  w = 1, 1/2, 0 for |10n+1| <, =, > |6nu+1|
  Ghat(-1/Q) = (Q)_inf { sum_{a>=1} Q^{1-a} [ (1/2) sum_{b=a}^{a+2} + sum_{b>=a+3} ] Q^{ab}/(Q)_{a+b-1} - Q/2 - Q/(2(1-Q)) }
               (Theorem 94 (b) of v92 at k = -1)

Checked: P3 = -Ghat(-1/Q)/Q, after division by (Q)_inf, for all coefficients below the order.
Also: with P1 = P of v85 and u_k = Ghat(-Q^k): u_1 = 1 + P1 - P3 (the three-term relation).

Run: python3 m9.py [order]     (order 3000: 15 seconds; needs python-flint)
"""
import sys, time
from flint import fmpz_poly
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
t0 = time.time()
def trunc(p): return fmpz_poly(p.coeffs()[:ORD + 2])
N = ORD + 2
# 2*P3 (integer coefficients)
P3 = [0]*N
B = int((2*N)**0.5) + 10
for n in range(-B, B+1):
    X = abs(10*n + 1); en = (5*n*n + n)//2
    for nu in range(-2*B, 2*B+1):
        Y = abs(6*nu + 1)
        if X > Y: continue
        e = (3*nu*nu + nu)//2 - en
        if 0 <= e < N:
            P3[e] += (2 if X < Y else 1)*(1 if (n + nu) % 2 == 0 else -1)
pinv = [1] + [0]*(N-1)
for k in range(1, N):
    for i in range(k, N): pinv[i] += pinv[i-k]
pinv = fmpz_poly(pinv)
# 2*Ghat(-1/Q)/(Q)_inf
r = [1] + [0]*(N-1)             # 1/(Q)_m
S = fmpz_poly([0])
for m in range(1, N):           # m = a + b - 1
    for i in range(m, N): r[i] += r[i-m]
    c = {}
    for a in range(1, m+1):
        b = m + 1 - a
        if b < a: break
        e = 1 - a + a*b
        if e < N: c[e] = c.get(e, 0) + (1 if b <= a + 2 else 2)
    if c:
        cc = [0]*N
        for e, v in c.items(): cc[e] = v
        S += trunc(fmpz_poly(cc)*fmpz_poly(r))
geo = [0] + [1]*(N-1)           # Q/(1-Q)
S = S - fmpz_poly([0, 1]) - fmpz_poly(geo)
lhs = trunc(fmpz_poly([0] + P3[:N-1])*pinv)      # Q * 2 P3 / (Q)_inf
a = lhs.coeffs() + [0]*N; b = (-S).coeffs() + [0]*N
print("order", ORD)
print("2 P3 = %s ..." % P3[:14])
print("Q * 2 P3/(Q)_inf = -2 Ghat(-1/Q)/(Q)_inf, all coefficients up to Q^%d:" % ORD, a[:ORD+1] == b[:ORD+1])
print("largest |coefficient| of 2 P3 below Q^%d: %d;  zeros %.1f%%" % (ORD, max(abs(x) for x in P3[:ORD]), 100.0*sum(1 for x in P3[:ORD] if x == 0)/ORD))
print("time %.0f s" % (time.time() - t0))
