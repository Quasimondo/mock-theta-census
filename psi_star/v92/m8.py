"""Addendum v92, Observation M8: exact comparison of power series.

  P(Q) = sum_{(n,nu)} w (-1)^{n+nu} Q^{(3nu^2+nu)/2 - (5n^2+3n)/2},  w = 1, 1/2, 0 for |10n+3| <, =, > |6nu+1|
  M(Q) = (Q)_inf sum_{a,b>=1} Q^{ab}/(Q)_{a+b-1}

Checked: 2P/(Q)_inf = -sum_{N>=1} p_N/(Q)_N with p_N = sum_{a=1}^N Q^{a(N+1-a)} (so 2P = -M), exactly, to the order given.
Also: the coefficients of 2P (maximum, share of zeros), and the same comparison for the open cone and the diagonal.

Run: python3 m8.py [order]     (order 3000: about 1 minute; needs python-flint)
"""
import sys, time
from flint import fmpz_poly
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
t0 = time.time()

def trunc(p): 
    return fmpz_poly(p.coeffs()[:ORD])

# the cone sum, twice (integer coefficients), and its parts
P2 = [0]*ORD; OPEN = [0]*ORD; BND = [0]*ORD
B = int((2*ORD)**0.5) + 10
for n in range(-B, B+1):
    X = abs(10*n+3)
    en = (5*n*n+3*n)//2
    for nu in range(-2*B, 2*B+1):
        Y = abs(6*nu+1)
        if X > Y: continue
        e = (3*nu*nu+nu)//2 - en
        if 0 <= e < ORD:
            s = 1 if (n+nu) % 2 == 0 else -1
            if X < Y: P2[e] += 2*s; OPEN[e] += s
            else: P2[e] += s; BND[e] += s

# 1/(Q)_inf
pinv = [1] + [0]*(ORD-1)
for k in range(1, ORD):
    for i in range(k, ORD): pinv[i] += pinv[i-k]
pinv = fmpz_poly(pinv)

def over_eta(c): return trunc(fmpz_poly(c)*pinv)

# sum_N p_N/(Q)_N, split into a<b (= a>b), a=b
r = [1] + [0]*(ORD-1)             # 1/(Q)_N as list, updated in place
S_off = fmpz_poly([0]); S_diag = fmpz_poly([0])
for N in range(1, ORD):
    for i in range(N, ORD): r[i] += r[i-N]
    off = {}; diag = {}
    for a in range(1, N+1):
        b = N + 1 - a
        if a > b: break
        e = a*b
        if e >= ORD: 
            continue
        if a < b: off[e] = off.get(e, 0) + 1
        else: diag[e] = 1
    if not off and not diag: continue
    rp = fmpz_poly(r)
    if off:
        c = [0]*ORD
        for e, v in off.items(): c[e] = v
        S_off += trunc(fmpz_poly(c)*rp)
    if diag:
        c = [0]*ORD
        for e, v in diag.items(): c[e] = v
        S_diag += trunc(fmpz_poly(c)*rp)

def eq(p, q):
    a = p.coeffs() + [0]*ORD; b = q.coeffs() + [0]*ORD
    return a[:ORD] == b[:ORD]

lhs = over_eta(P2)
print("order", ORD)
print("2P = %s ..." % P2[:16])
print("2P/(Q)_inf = -(2 sum_{a<b} + sum_{a=b}) Q^{ab}/(Q)_{a+b-1}   :", eq(lhs, -(2*S_off + S_diag)))
print("open cone/(Q)_inf = -(sum_{a<=b}) Q^{ab}/(Q)_{a+b-1}         :", eq(over_eta(OPEN), -(S_off + S_diag)))
print("boundary/(Q)_inf = sum_a Q^{a^2}/(Q)_{2a-1}                  :", eq(over_eta(BND), S_diag))
mx = max(abs(c) for c in P2); z = sum(1 for c in P2 if c == 0)
print("coefficients of 2P up to Q^%d: largest |c| = %d, zeros %.1f%%" % (ORD-1, mx, 100.0*z/ORD))
print("largest coefficient of sum Q^{ab}/(Q)_{a+b-1} in this range has %d digits" % len(str(max(abs(c) for c in (2*S_off + S_diag).coeffs()[:ORD]))))
print("time %.0f s" % (time.time() - t0))
