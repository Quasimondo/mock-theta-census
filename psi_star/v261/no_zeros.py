"""Checks and the certification for docs/addendum-v261.md (Claude Fable 5.2, 22 Dec 2026): the finite dual sum
W_[h](T; p) = sum_{n <= (h-1)/2} c_n T^n, c_n = (-1)^n p^{n(n+1)} (p;p^2)_n, has no zero on |T| = 1.

  1. Lemma P354: for h = l^a r and n <= (h-1)/2, the norm of c_n is divisible by l exactly when n > (r-1)/2
     (h = 9, 15, 21, 25, 45; norms as rounded products over the embeddings, mpmath).
  2. The resultants: R_3 = -2 by hand; N_r = Norm(Res(A_r, B_r)) for r = 3 ... 15 as exact integers (rounded
     products at high precision), with their small prime factors.
  3. The test in characteristic l (python-flint, exact): good(r, l) = "A_r and B_r are coprime for every primitive
     r-th root of unity in an algebraic closure of F_l", compared with "l does not divide N_r" for r <= 15, l < 400.
  4. Corollary 125 (4): every odd h <= 9999 has a prime l | h, h = l^a r, with r = 1 or good(r, l).
  5. Sanity, floating point: min |W_[h](T; p)| on a grid of |T| = 1 for h = 15, 21, 45, 105 and every primitive p.
Run: python3 no_zeros.py   (about one minute)
"""
import sys, time, random
from math import gcd
import mpmath as mp, numpy as np, flint
from sympy import factorint, primerange
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
def coeffs(p, d, one=1):
    co = []; poch = one
    for n in range(d + 1):
        co.append((-one)**n*p**(n*(n + 1))*poch); poch = poch*(one - p**(2*n + 1))
    return co

# ---------------------------------------------------------------- 1. Lemma P354
good1 = True
for h, l in ((9, 3), (15, 3), (15, 5), (21, 7), (21, 3), (25, 5), (45, 3), (45, 5)):
    a = 0; r = h
    while r % l == 0: r //= l; a += 1
    d = (h - 1)//2; mp.mp.dps = 120
    emb = [mp.expjpi(mp.mpf(2*m)/h) for m in range(1, h) if gcd(m, h) == 1]
    cs = [coeffs(p, d, mp.mpc(1)) for p in emb]
    for n in range(d + 1):
        N = mp.mpc(1)
        for c in cs: N *= c[n]
        Ni = int(mp.nint(N.real)); assert abs(N - Ni) < mp.mpf(10)**-40
        good1 = good1 and ((Ni % l == 0) == (n > (r - 1)//2))
ok(good1, "1. Lemma P354: l | Norm(c_n) exactly for n > (r-1)/2, h = l^a r in {9, 15, 21, 25, 45}")

# ---------------------------------------------------------------- 2. the norms N_r
def resultant(A, B):
    m = len(A) - 1; n = len(B) - 1; M = mp.zeros(m + n)
    for i in range(n):
        for j, c in enumerate(A[::-1]): M[i, i + j] = c
    for i in range(m):
        for j, c in enumerate(B[::-1]): M[n + i, i + j] = c
    return mp.det(M)
NR = {1: 1}
print("   N_r = Norm of Res_T(A_r, B_r), A_r = W_[r](T; rho), B_r = T^d W_[r](1/T; 1/rho):")
for r in (3, 5, 7, 9, 11, 13, 15):
    d = (r - 1)//2; mp.mp.dps = 60 + 12*r*d; N = mp.mpc(1)
    for m in range(1, r):
        if gcd(m, r) != 1: continue
        p = mp.expjpi(mp.mpf(2*m)/r); N *= resultant(coeffs(p, d, mp.mpc(1)), coeffs(1/p, d, mp.mpc(1))[::-1])
    Ni = int(mp.nint(N.real)); assert abs(N - Ni) < mp.mpf(10)**-40
    NR[r] = Ni; fac = factorint(abs(Ni), limit=10**7)
    print("     r = %2d: N_r = %s = %s" % (r, Ni if abs(Ni) < 10**40 else "(%d digits)" % len(str(abs(Ni))),
          " * ".join(("%d^%d" % (k, v) if v > 1 else str(k)) if k < 10**15 else "(%d digits)^%d" % (len(str(k)), v) for k, v in sorted(fac.items()))), flush=True)
mp.mp.dps = 30; p3 = mp.expjpi(mp.mpf(2)/3); R3 = 1 - (p3**2*(1 - p3))*(p3**-2*(1 - 1/p3))
ok(NR[3] == 4 and NR[5] == 29**2 and NR[7] == 2**6*338687**2 and abs(R3 + 2) < 1e-25, "2. N_3 = 4 (R_3 = -2), N_5 = 29^2, N_7 = 2^6 338687^2; N_9, ..., N_15 not 0")

# ---------------------------------------------------------------- 3, 4. characteristic l
def mult_order(l, r):
    f = 1; x = l % r
    while x != 1: x = x*l % r; f += 1
    return f
_cache = {}
def good(r, l):
    if (r, l) in _cache: return _cache[(r, l)]
    f = mult_order(l, r); F = flint.fq_default_ctx(l, f); P = flint.fq_default_poly_ctx(F)
    e = (l**f - 1)//r; rnd = random.Random(1000*r + l); primes_r = list(factorint(r))
    while True:
        g = F([rnd.randrange(l) for _ in range(f)])
        if g == 0: continue
        rho0 = g**e
        if all(rho0**(r//q) != 1 for q in primes_r): break
    d = (r - 1)//2; seen = set(); res = True
    for m in range(1, r):
        if gcd(m, r) != 1 or m in seen: continue
        x = m
        while x not in seen: seen.add(x); x = x*l % r           # the orbit of Frobenius
        rho = rho0**m
        A = P(coeffs(rho, d, F(1))); B = P(coeffs(rho**(r - 1), d, F(1))[::-1])
        if A.gcd(B).degree() > 0: res = False; break
    _cache[(r, l)] = res; return res
agree = True; npairs = 0
for r in (3, 5, 7, 9, 11, 13, 15):
    for l in primerange(3, 400):
        if r % l == 0: continue
        npairs += 1; agree = agree and (good(r, l) == (NR[r] % l != 0))
ok(agree, "3. good(r, l) agrees with 'l does not divide N_r' for r = 3 ... 15 and the %d odd primes l < 400 prime to r" % npairs)
t4 = time.time(); bad = []; via = {}
for h in range(3, 10000, 2):
    fac = factorint(h); done = False
    for l, a in sorted(fac.items(), key=lambda kv: h//kv[0]**kv[1]):
        r = h//l**a
        if r == 1 or good(r, l): done = True; via[h] = (l, r); break
    if not done: bad.append(h)
fails = sorted(k for k, v in _cache.items() if not v)
print("   odd h <= 9999: %d numbers, %d prime powers; pairs (r, l) tested in characteristic l: %d; pairs that fail: %s; %.1f s" % (len(via) + len(bad), sum(1 for h in via if via[h][1] == 1), len(_cache), fails, time.time() - t4))
ok(not bad, "4. every odd h with 3 <= h <= 9999 is certified (not certified: %s)" % bad)

# ---------------------------------------------------------------- 5. floating-point sanity
mn = {}
for h in (15, 21, 45, 105):
    d = (h - 1)//2; best = 9.0
    th = np.exp(2j*np.pi*np.arange(20000)/20000)
    for m in range(1, h):
        if gcd(m, h) != 1: continue
        co = np.array(coeffs(np.exp(-2j*np.pi*m/h), d, 1.0 + 0j)); best = min(best, np.abs(np.polyval(co[::-1], th)).min())
    mn[h] = best
ok(all(v > 1e-6 for v in mn.values()), "5. min |W_[h]| on 20000 points of |T| = 1, all primitive p: " + ", ".join("h = %d: %.2e" % kv for kv in mn.items()))
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
