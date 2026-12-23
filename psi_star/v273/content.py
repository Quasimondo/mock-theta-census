"""addendum v273: is R_r divisible by a prime? The content of the resultant R_r in Z[rho].

R_r = Res_T(A_r, B_r) in Z[rho] (v261). By Theorem 303 of v272 a zero of W_[h] on the unit circle, h = l^a r, forces
l | R_r in Z[rho]. For l prime to r this is: l divides every trace Tr(R_r rho^(-i)), 0 <= i < r (the trace form of
Z[rho] is non-degenerate modulo l). So with g_r := gcd_i Tr(R_r rho^(-i)), the primes l (not dividing r) with l | R_r
are the prime divisors of g_r that do not divide r.

The traces are computed with ball arithmetic (python-flint, acb_mat.det of the Sylvester matrix at each embedding);
every trace is certified as the unique integer in its ball. Usage: python3 content.py [rmax] [rmin]
"""
import sys, time
from math import gcd
import flint
from sympy import factorint, totient
RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 45
RMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 3
def coeffs(p, d):
    one = flint.acb(1); co = []; poch = one
    for n in range(d + 1):
        co.append((-1)**n*p**(n*(n + 1))*poch); poch = poch*(one - p**(2*n + 1))
    return co
def sylvester(A, B):                      # A, B ascending coefficient lists, degrees m, n
    m = len(A) - 1; n = len(B) - 1; M = [[flint.acb(0)]*(m + n) for _ in range(m + n)]
    for i in range(n):
        for j, c in enumerate(A[::-1]): M[i][i + j] = c
    for i in range(m):
        for j, c in enumerate(B[::-1]): M[n + i][i + j] = c
    return flint.acb_mat(M)
def traces(r):
    d = (r - 1)//2
    digits = 80 + int(0.15*r*r)
    while True:
        flint.ctx.prec = int(3.33*digits)
        pi = flint.arb.pi(); vals = {}
        for m in range(1, r):
            if gcd(m, r) != 1 or m in vals: continue
            p = (flint.acb(0, 2*m)*pi/r).exp()
            v = sylvester(coeffs(p, d), coeffs(1/p, d)[::-1]).det()
            vals[m] = v; vals[r - m] = v.conjugate()
        ts = []; good = True
        for i in range(r):
            s = flint.acb(0)
            for m, v in vals.items(): s += v*(flint.acb(0, -2*m*i)*pi/r).exp()
            if not s.imag.contains(0): good = False; break
            z = s.real.unique_fmpz()
            if z is None: good = False; break
            ts.append(int(z))
        if good: return ts, digits, vals
        digits *= 2
t0 = time.time(); nonempty = []
print("  r: g_r = gcd of the traces Tr(R_r rho^-i); odd primes of g_r prime to r; log10 of the largest |sigma(R_r)|; digits used; seconds")
for r in range(RMIN | 1, RMAX + 1, 2):
    t1 = time.time(); ts, digits, vals = traces(r)
    g = 0
    for t in ts: g = gcd(g, t)
    assert g != 0
    fac = factorint(g) if g < 10**40 else factorint(g, limit=10**6)
    S = sorted(q for q in fac if q % 2 == 1 and r % q != 0)
    big = max(float(abs(v).log().mid())/2.302585 for v in vals.values())
    if S: nonempty.append((r, S))
    print("  %3d: g_r = %s; %s; %.1f; %d; %.1f" % (r, " * ".join("%d^%d" % kv if kv[1] > 1 else str(kv[0]) for kv in sorted(fac.items())) or "1", S or "none", big, digits, time.time() - t1), flush=True)
print("odd r from %d to %d: the pairs (r, primes l not dividing r with l | R_r): %s; %.0f s" % (RMIN | 1, RMAX, nonempty or "none", time.time() - t0))
