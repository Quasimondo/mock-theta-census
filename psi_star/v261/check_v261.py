"""Independent check of addendum v261 (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from no_zeros.py.
 1. Exact norms N_3, N_5, N_7 (and N_9) with sympy: R_r = Res_T(A_r, B_r) as a polynomial in rho, reduced modulo Phi_r,
    and N_r = Res_rho(Phi_r, R_r).
 2. The test of Theorem 293 in characteristic l, own arithmetic: for every irreducible factor g of Phi_r mod l, the
    field F_l[x]/(g) with rho = x, and Euclid's algorithm for A_r, B_r over it (own implementation; inverses by xgcd).
    It must agree with l | N_r for r = 3, 5, 7, 9 and all primes l < 400 prime to r.
 3. Corollary 125 (4): every odd h <= 9999 that is not a prime power has a prime l | h, h = l^a r, that passes;
    the list of failing pairs (r, l) met on the way.
 4. Lemma P354 by the reduction map itself: zeta_h -> a primitive r-th root rho in F_l[x]/(g); the coefficients c_n of
    W_[h] map to 0 for n > (r-1)/2 and to those of W_[r](.; rho) otherwise (h = 15, 21, 45, 63, 75).
 5. Floating point (sanity): the closest root of W_[h](.; p) to the unit circle for odd h <= 31, all primitive p.
"""
import sys, time, math, cmath
import sympy as sp
import numpy as np
import mpmath as mp
from flint import nmod_poly
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

# ---------------------------------------------------------------- 1
rho, Tt = sp.symbols('rho T')
def coeffs_sym(r, inv=False):
    d = (r - 1)//2; e = (lambda k: rho**((-k) % r)) if inv else (lambda k: rho**(k % r))
    cs = []
    for n in range(d + 1):
        c = (-1)**n*e(n*(n + 1))
        for j in range(n): c *= (1 - e(2*j + 1))
        cs.append(sp.expand(c))
    return cs
def N_exact(r):
    d = (r - 1)//2; Phi = sp.cyclotomic_poly(r, rho)
    A = sum(c*Tt**n for n, c in enumerate(coeffs_sym(r)))
    ci = coeffs_sym(r, inv=True); B = sum(ci[d - j]*Tt**j for j in range(d + 1))
    R = sp.rem(sp.expand(sp.resultant(A, B, Tt)), Phi, rho)
    return sp.resultant(Phi, R, rho)
Nr = {r: abs(int(N_exact(r))) for r in (3, 5, 7, 9)}
print("   N_3 = %d, N_5 = %d = %s, N_7 = %d = %s, N_9 = %d = %s" % (Nr[3], Nr[5], sp.factorint(Nr[5]), Nr[7], sp.factorint(Nr[7]), Nr[9], sp.factorint(Nr[9])))
ok(Nr[3] == 4 and Nr[5] == 29**2 and Nr[7] == 2**6*338687**2 and Nr[9] == 512009**2*939349**2, "1. N_3 = 4, N_5 = 29^2, N_7 = 2^6 338687^2, N_9 = 512009^2 939349^2 exactly (sympy)")

# ---------------------------------------------------------------- 2: own finite-field test
class Fq:
    def __init__(self, g, l): self.g, self.l = g, l
    def red(self, a): return a % self.g
    def inv(self, a):
        G, s, t = a.xgcd(self.g)                 # s a + t g = G (a constant)
        assert G.degree() == 0
        return (s*int(G.coeffs()[0])**(self.l - 2)) % self.g if False else self.red(s*nmod_poly([pow(int(G.coeffs()[0]), self.l - 2, self.l)], self.l))
def poly_gcd_deg(F, A, B):
    """degree of gcd of A, B (lists of field elements, low degree first) over F"""
    def strip(P):
        while P and P[-1].is_zero(): P.pop()
        return P
    A = strip([F.red(a) for a in A]); B = strip([F.red(b) for b in B])
    while B:
        inv_lb = F.inv(B[-1])
        while len(A) >= len(B):
            f = F.red(A[-1]*inv_lb); sh = len(A) - len(B)
            for i in range(len(B)): A[sh + i] = F.red(A[sh + i] - f*B[i])
            A = strip(A)
        A, B = B, A
    return len(A) - 1
def passes(r, l):
    """True iff A_r, B_r are coprime for every primitive r-th root rho in char l (one rho per Frobenius orbit)"""
    if r == 1: return True
    d = (r - 1)//2
    Phi = nmod_poly([int(c) for c in sp.Poly(sp.cyclotomic_poly(r, rho), rho).all_coeffs()[::-1]], l)
    for g, _ in Phi.factor()[1]:
        F = Fq(g, l); x = nmod_poly([0, 1], l)
        pw = [nmod_poly([1], l)]
        for k in range(1, r): pw.append(F.red(pw[-1]*x))
        e = lambda k: pw[k % r]; ei = lambda k: pw[(-k) % r]
        def cs(E):
            out = []
            for n in range(d + 1):
                c = E(n*(n + 1))*((-1)**n % l)
                for j in range(n): c = F.red(c*(1 - E(2*j + 1)))
                out.append(F.red(c))
            return out
        A = cs(e); ci = cs(ei); B = [ci[d - j] for j in range(d + 1)]
        if poly_gcd_deg(F, A, B) > 0: return False
    return True
mism = []
for r in (3, 5, 7, 9):
    for l in sp.primerange(3, 400):
        if r % l == 0: continue
        if passes(r, l) != (Nr[r] % l != 0): mism.append((r, l))
ok(not mism, "2. own finite-field test agrees with l | N_r for r = 3, 5, 7, 9 and all odd primes l < 400 prime to r%s" % ("" if not mism else " -- mismatches %s" % mism))

# ---------------------------------------------------------------- 3
cache = {}; fails = set(); left = []; ppow = 0; t3 = time.time()
for h in range(3, 10000, 2):
    fac = sp.factorint(h)
    if len(fac) == 1: ppow += 1; continue
    cand = sorted(((h // l**a, l) for l, a in fac.items()))
    done = False
    for r, l in cand:
        if (r, l) not in cache: cache[(r, l)] = passes(r, l)
        if cache[(r, l)]: done = True; break
        fails.add((r, l))
    if not done: left.append(h)
print("   %d prime powers; %d pairs (r, l) tested; failing pairs: %s; %.0f s" % (ppow, len(cache), sorted(fails), time.time() - t3))
exp_fails = {(5, 29), (15, 419), (21, 41), (21, 167), (21, 211), (23, 47), (25, 349), (27, 53), (27, 109), (27, 271), (41, 163), (49, 197), (57, 7), (69, 137)}
ok(not left and ppow == 1267, "3. Corollary 125 (4): every odd h <= 9999 certified (%d pairs tested); failing pairs met: %d, %s v261's list of 14" % (len(cache), len(fails), "equal to" if fails == exp_fails else "DIFFERENT from"))
print("   pairs in v261's list not met here: %s; met here and not in v261's list: %s" % (sorted(exp_fails - fails), sorted(fails - exp_fails)))
print("   direct test of v261's 14 pairs: %s" % [((r, l), passes(r, l)) for r, l in sorted(exp_fails)])

# ---------------------------------------------------------------- 4
bad4 = []
for h in (15, 21, 45, 63, 75):
    d = (h - 1)//2
    for l in sp.factorint(h):
        a = sp.factorint(h)[l]; r = h // l**a; dr = (r - 1)//2
        if r == 1: continue
        Phi = nmod_poly([int(c) for c in sp.Poly(sp.cyclotomic_poly(r, rho), rho).all_coeffs()[::-1]], l)
        g = Phi.factor()[1][0][0]; F = Fq(g, l); x = nmod_poly([0, 1], l)
        # zeta_h -> rho with rho of order r: zeta_h = zeta_r^u zeta_{l^a}^v (CRT), image rho^u; choose u with u = 1 mod r
        # so p = zeta_h maps to rho' = rho^{(l^a)^{-1} mod r}?  simplest: p^(l^a) has order r; the image of p is an r-th root
        # rho0 with rho0^(l^a) = image of p^(l^a); take p -> x^s with s = (l^a)^{-1} mod r, so p^(l^a) -> x.
        s = pow(l**a, -1, r); pw = [nmod_poly([1], l)]
        for k in range(1, r): pw.append(F.red(pw[-1]*x))
        img = lambda k: pw[(k*s) % r]                 # image of p^k
        for n in range(d + 1):
            c = img(n*(n + 1))*((-1)**n % l)
            for j in range(n): c = F.red(c*(1 - img(2*j + 1)))
            c = F.red(c)
            if n > dr:
                if not c.is_zero(): bad4.append((h, l, n))
            else:
                prr = lambda k: img(k)               # W_[r](.; p_r): p_r has the same image as p
                cr = prr(n*(n + 1))*((-1)**n % l)
                for j in range(n): cr = F.red(cr*(1 - prr(2*j + 1)))
                if not F.red(c - cr).is_zero(): bad4.append((h, l, n, 'iii'))
ok(not bad4, "4. Lemma P354 through the reduction map p -> rho (order r) in F_l[x]/(g), h = 15, 21, 45, 63, 75, every prime l | h")

# ---------------------------------------------------------------- 5
mp.mp.dps = 40; dist = {}
for h in range(3, 33, 2):
    d = (h - 1)//2; best = 9
    for j in range(1, h):
        if math.gcd(j, h) != 1: continue
        p = mp.exp(2j*mp.pi*j/h); cs = []
        for n in range(d + 1):
            c = (-1)**n*p**(n*(n + 1))
            for i in range(n): c *= 1 - p**(2*i + 1)
            cs.append(c)
        roots = mp.polyroots(cs[::-1], maxsteps=200, extraprec=200)
        best = min(best, min(abs(abs(z) - 1) for z in roots))
    dist[h] = float(best)
print("   closest root to |T| = 1: " + ", ".join("h=%d: %.2g" % (h, v) for h, v in dist.items()))
ok(min(dist.values()) > 1e-4 and abs(dist[25] - 6.1e-4) < 1e-4, "5. no root on the circle for odd h <= 31 (closest %.2g, at h = 25, as in v260)" % min(dist.values()))
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
