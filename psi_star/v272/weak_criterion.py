"""addendum v272: the criterion of Theorem 293 of v261 with one prime above l instead of all (Theorem 303).

1. For the 14 pairs (r, l) of v261 section 3 at which l | N_r: the number of Frobenius orbits of primitive r-th roots
   of unity rho in characteristic l, and the number of orbits at which A_r and B_r have a common root. Theorem 303
   needs one orbit without a common root. (The Lean session proved this for the 14 pairs with kernel-checked
   certificates, commit e6ae0ff2; this is a separate computation with python-flint, and it records the counts.)
2. The same count for all 3600 pairs (r, l) that occur for odd h <= 9999 would repeat v261; not done.
3. N_r for odd 5 <= r <= 15 (as in v261, by the product over the embeddings, rounded): no odd prime l not dividing r
   has l^phi(r) | N_r. Since l | R_r in Z[rho] implies l^phi(r) | N_r, Theorem 303 applies to every h = r l^a.
Exact arithmetic in finite fields (python-flint), mpmath for the norms, sympy for trial division. About 10 seconds.
"""
import random, time
from math import gcd
import flint, mpmath as mp
from sympy import factorint, totient, isprime
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
def coeffs(p, d, one=1):
    co = []; poch = one
    for n in range(d + 1):
        co.append((-one)**n*p**(n*(n + 1))*poch); poch = poch*(one - p**(2*n + 1))
    return co
def mult_order(l, r):
    f = 1; x = l % r
    while x != 1: x = x*l % r; f += 1
    return f
def orbits(r, l):
    """(number of Frobenius orbits of primitive r-th roots in char l, number of them with gcd(A_r, B_r) != 1)"""
    f = mult_order(l, r); F = flint.fq_default_ctx(l, f); P = flint.fq_default_poly_ctx(F)
    e = (l**f - 1)//r; rnd = random.Random(7*r + l); primes_r = list(factorint(r))
    while True:
        g = F([rnd.randrange(l) for _ in range(f)])
        if g == 0: continue
        rho0 = g**e
        if all(rho0**(r//q) != 1 for q in primes_r): break
    d = (r - 1)//2; seen = set(); tot = bad = 0
    for m in range(1, r):
        if gcd(m, r) != 1 or m in seen: continue
        x = m
        while x not in seen: seen.add(x); x = x*l % r
        rho = rho0**m; tot += 1
        A = P(coeffs(rho, d, F(1))); B = P(coeffs(rho**(r - 1), d, F(1))[::-1])
        bad += (A.gcd(B).degree() > 0)
    return tot, bad
t0 = time.time()
PAIRS = [(5, 29), (15, 419), (21, 41), (21, 167), (21, 211), (23, 47), (25, 349), (27, 53), (27, 109), (27, 271),
         (41, 163), (49, 197), (57, 7), (69, 137)]
allpass = True; allfail_old = True
print("   (r, l): orbits of rho, orbits with a common root of A_r, B_r")
for r, l in PAIRS:
    tot, bad = orbits(r, l)
    print("     (%2d, %3d): %2d orbits, %d with a common root" % (r, l, tot, bad))
    allpass = allpass and bad < tot; allfail_old = allfail_old and bad > 0
ok(allfail_old, "1a. at each of the 14 pairs some orbit has a common root (the criterion of Theorem 293 fails, as in v261)")
ok(allpass, "1b. at each of the 14 pairs some orbit has no common root (the criterion of Theorem 303 holds)")
ok(orbits(3, 5) == (1, 0) and orbits(5, 3) == (1, 0), "1c. control: (3, 5) and (5, 3), one orbit, no common root")
def resultant(A, B):
    m = len(A) - 1; n = len(B) - 1; M = mp.zeros(m + n)
    for i in range(n):
        for j, c in enumerate(A[::-1]): M[i, i + j] = c
    for i in range(m):
        for j, c in enumerate(B[::-1]): M[n + i, i + j] = c
    return mp.det(M)
good = True
print("   r: phi(r), N_r^(1/phi(r)), the odd primes below 10^7 in N_r with their exponents, digits of the cofactor")
for r in (5, 7, 9, 11, 13, 15):
    d = (r - 1)//2; mp.mp.dps = 60 + 12*r*d; N = mp.mpc(1); e = int(totient(r))
    for m in range(1, r):
        if gcd(m, r) != 1: continue
        p = mp.expjpi(mp.mpf(2*m)/r); N *= resultant(coeffs(p, d, mp.mpc(1)), coeffs(1/p, d, mp.mpc(1))[::-1])
    Ni = abs(int(mp.nint(N.real))); assert abs(abs(N) - Ni) < mp.mpf(10)**-40 and Ni > 0
    small = {}; c = Ni
    for q, v in factorint(Ni, limit=10**7).items():
        if q < 10**7: small[q] = v; c //= q**v
    okr = all(v < e for q, v in small.items() if q % 2 == 1 and r % q != 0) and c < 10**(7*e)
    good = good and okr
    mp.mp.dps = 15
    print("     r = %2d: phi = %2d, N_r^(1/phi) = %s, %s, cofactor %s" % (r, e, mp.nstr(mp.mpf(Ni)**(mp.mpf(1)/e), 4),
          ", ".join("%d^%d" % kv for kv in sorted(small.items())) or "none", "1" if c == 1 else "of %d digits" % len(str(c))))
ok(good, "3. for odd 5 <= r <= 15 no odd prime l prime to r has l^phi(r) | N_r (primes below 10^7 by trial division; a larger prime would need N_r >= 10^(7 phi(r)) in the cofactor)")
print("%d of %d checks pass, %.0f s" % (N_OK, N_ALL, time.time() - t0))
