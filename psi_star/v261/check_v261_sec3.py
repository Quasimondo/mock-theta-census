
# Independent check of sections 3a and 3b of addendum v261 (Claude Opus 5.5, 22 Dec 2026).
# Own code; nothing from zero_geometry_a.py / zero_geometry_b.py. The finite-field test
# (Fq, poly_gcd_deg, passes) is copied from my check_v261.py.
# Roots by numpy eigenvalues polished by Newton at 60 digits and, separately, zero counts
# inside the circle by the argument principle (numpy), so the two methods check each other.
import time, math, cmath
import numpy as np, sympy as sp, mpmath as mp
from flint import nmod_poly
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
rho = sp.symbols('rho')
t0 = time.time()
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

# ---------------------------------------------------------------- 1. Lemma P355, high precision, every primitive p
mp.mp.dps = 50
worst = 0; ncase = 0
for h in range(3, 42, 2):
    d = (h - 1)//2
    for k in range(1, h):
        if math.gcd(k, h) != 1: continue
        p = mp.expjpi(mp.mpf(2*k)/h); Q = p*p
        for T in (mp.mpc(0.3, 0.7), mp.mpc(-1.1, 0.2), mp.expjpi(mp.mpf('0.37'))):
            W = 0; poch = 1
            for n in range(d + 1):
                W += (-T)**n*p**(n*n + n)*poch; poch *= 1 - p**(2*n + 1)
            G = 0; qq = 1
            for m in range(d + 1):
                G += Q**(m*m)*(p/T)**m/qq; qq *= 1 - Q**(m + 1)
            QQd = mp.fprod(1 - Q**i for i in range(1, d + 1))
            worst = max(worst, abs(W - QQd*T**d*G)/max(1, abs(W))); ncase += 1
ok(worst < mp.mpf(10)**-40, "1. Lemma P355: W_[h](T;p) = (Q;Q)_d T^d G_d(p/T;Q), every primitive p, odd h <= 41, three T each (%d cases), rel. error %.1e (50 digits)" % (ncase, float(worst)))

# ---------------------------------------------------------------- 2. Observation M106
pairs = [(5,29),(15,419),(21,41),(21,167),(21,211),(23,47),(25,349),(27,53),(27,109),(27,271),(41,163),(49,197),(57,7),(69,137)]
pm = [(r, l) for r, l in pairs if l % r in (1, r - 1)]
o57 = sp.n_order(7, 57)
primes = {7: [2, 338687], 9: [512009, 939349], 11: [19997, 2564930611, 104869399204747], 15: [419, 906539, 1589743711]}
kinds = {(r, l): (l % r, sp.n_order(l, r) if math.gcd(l, r) == 1 else None) for r, L in primes.items() for l in L}
print("   residues and orders of the listed prime factors of N_r:", kinds)
div = {(r, l): not passes(r, l) for r, L in primes.items() for l in L if l < 10**7}
print("   finite-field test (l | N_r  <=>  common root mod l):", div)
cons = all(not (l1 % r2 in (1, r2 - 1) and l2 % r1 in (1, r1 - 1))
           for l1 in sp.primerange(3, 400) for l2 in sp.primerange(3, 400) if l1 != l2
           for r1 in (l1, l1*l1) for r2 in (l2, l2*l2))
ok(len(pm) == 13 and (57, 7) not in pm and o57 == 3 and all(div.values())
   and all(v[0] in (1, r - 1) for (r, l), v in kinds.items() if l != 2) and kinds[(7, 2)][1] == 3 and cons,
   "2. M106: 13 of the 14 pairs have l = +-1 mod r, (57,7) has order %d; the listed primes of N_7, N_9, N_11, N_15 are +-1 mod r (2 of order 3 mod 7), the ones below 1e7 divide N_r by the finite-field test; the consequence holds for all l1, l2 < 400, a, b <= 2" % o57)

# ---------------------------------------------------------------- roots: numpy eigenvalues, Newton-polished at 60 digits
# (python-flint 0.9.0's acb_poly.roots segfaults here, so it is not used)
def P_coeffs(h, j, dps=70):
    with mp.workdps(dps):
        Q = mp.expjpi(mp.mpf(2*j)/h); d = (h - 1)//2; a = []; qq = mp.mpc(1)
        for m in range(d + 1):
            a.append(Q**(m*m)/qq); qq *= 1 - Q**(m + 1)
    return a
def P_roots_mp(h, j):
    a = P_coeffs(h, j); d = len(a) - 1
    z0 = np.roots([complex(c) for c in a[::-1]])
    out = []
    with mp.workdps(60):
        da = [m*a[m] for m in range(1, d + 1)]
        for z in z0:
            x = mp.mpc(z)
            for _ in range(60):
                f = mp.polyval(a[::-1], x); fp = mp.polyval(da[::-1], x); s = f/fp; x -= s
                if abs(s) < mp.mpf(10)**-50*abs(x): break
            out.append(x)
        assert min(abs(out[i] - out[k]) for i in range(d) for k in range(i)) > mp.mpf(10)**-20   # all distinct, none lost
    return out
def P_roots(h, j): return [complex(x) for x in P_roots_mp(h, j)]
def winding(h, j, N=400000):
    a = np.array([complex(c) for c in P_coeffs(h, j)])
    z = np.exp(2j*np.pi*np.arange(N)/N); v = np.zeros(N, complex)
    for c in a[::-1]: v = v*z + c
    dphi = np.angle(v[np.r_[1:N, 0]]/v)
    assert np.abs(dphi).max() < 1.0
    return int(round(dphi.sum()/(2*np.pi)))

# ---------------------------------------------------------------- 3. M107 (a): zeros inside for Q = e^{2 pi i/h}
mp.mp.dps = 30
H = list(range(5, 72, 2)) + [81, 91, 101, 111]
cnt = {}; agree = True
for h in H:
    w = winding(h, 1); r = P_roots(h, 1); n_in = sum(abs(x) < 1 for x in r)
    agree &= (w == n_in); cnt[h] = w
exc = [h for h in H if cnt[h] != h//5]
print("   exceptions to floor(h/5) (Q = e^{2 pi i/h}):", {h: (cnt[h], h//5) for h in exc})
c2 = {h: winding(h, 2) for h in (31, 51, 71, 101)}
c31 = sorted({winding(31, j) for j in range(1, 31)})
print("   Q = e^{4 pi i/h}: inside counts", c2, "; h = 31, all primitive Q: counts", c31)
ok(agree and exc == [39, 49, 59, 69] and all(cnt[h] == h//5 + 1 for h in exc) and min(c31) == 2 and max(c31) == 7,
   "3. M107 (a): argument principle = root count; floor(h/5) inside except h = 39, 49, 59, 69 (one more); h = 31: counts from 2 to 7 over the primitive Q")

# ---------------------------------------------------------------- 4. M107 (b): the zero near T = -1, i.e. x = -p, p = Q^{(h+1)/2}
rows = {}
for h in (39, 49, 53, 59, 63, 69):
    p = cmath.exp(2j*math.pi*((h + 1)//2)/h); r = P_roots(h, 1)
    x = min(r, key=lambda x: abs(abs(x) - 1))
    rows[h] = (round(abs(x) - 1, 4), round(abs(x/(-p) - 1)*h, 2))
print("   h: (|x|-1, h*|x/(-p) - 1|) of the zero nearest the circle:", rows)
want = {39: -0.002, 49: -0.004, 59: -0.004, 69: -0.005, 53: 0.009, 63: 0.006}
ok(all(abs(rows[h][0] - want[h]) < 0.0006 and rows[h][1] < 3 for h in want),
   "4. M107 (b): the zero nearest the circle sits at x = -p (T = -1) up to O(1/h), with |x| - 1 as stated at h = 39, 49, 53, 59, 63, 69")

# ---------------------------------------------------------------- 5. M107 (c): mirror distance
def gap(h, j):
    r = P_roots_mp(h, j)
    g, self_ = min((abs(x*mp.conj(y) - 1), x is y) for x in r for y in r)
    return float(g), self_
gh = {h: gap(h, 1) for h in H}
c = {h: g*h for h, (g, s) in gh.items()}
pairs_h = sorted(h for h, (g, s) in gh.items() if not s)
best = {h: max(gap(h, j)[0] for j in range(1, h) if math.gcd(j, h) == 1) for h in range(5, 34, 2)}
lo = [c[h] for h in H if h >= 35]; sm = [c[h] for h in H if h < 35]
print("   Q = e^{2 pi i/h}: h*gap %.2f..%.2f for 35 <= h <= 111, %.2f..%.2f for h <= 33 (max at h = %d); two different zeros at h = %s" % (min(lo), max(lo), min(sm), max(sm), max((c[h], h) for h in H if h < 35)[1], pairs_h))
print("   best Q, h <= 33: gap from %.3f to %.3f" % (min(best.values()), max(best.values())))
print("   addendum's claim (c) as written: c in [0.12, 3.3] for all h <= 111 -> %s; always one zero -> %s" % (max(c.values()) < 3.35, not pairs_h))
ok(round(min(lo), 2) == 0.12 and max(lo) < 3.35 and round(min(sm), 2) == 0.15 and round(max(sm), 1) == 4.0 and pairs_h == [47, 81, 91]
   and 0.065 < min(best.values()) and max(best.values()) < 0.55,
   "5. M107 (c) as corrected: h*gap in [0.12, 3.3] for 35 <= h <= 111 and [0.15, 4.0] for h <= 33 (Q = e^{2 pi i/h}); a pair of different zeros at h = 47, 81, 91; best Q for h <= 33 between 0.07 and 0.54")

# ---------------------------------------------------------------- 6. 3b items 1, 2
rat = max(abs(abs(complex(P_coeffs(h, j)[m]/P_coeffs(h, j)[m - 1])) - 1/(2*abs(math.sin(math.pi*j*m/h))))
          for h in (21, 45) for j in (1, 2, 4) if math.gcd(j, h) == 1 for m in range(1, (h - 1)//2 + 1))
h, j = 21, 2; d = (h - 1)//2
a = [complex(c) for c in P_coeffs(h, j)]; b = [complex(c) for c in P_coeffs(h, h - j)]
conj_is = max(abs(a[m].conjugate() - b[m]) for m in range(d + 1))            # coefficientwise conjugate
rev = [a[d - m].conjugate() for m in range(d + 1)]                              # conjugate reciprocal
lam = rev[0]/b[0]; rev_is = max(abs(rev[m] - lam*b[m]) for m in range(d + 1))
lam2 = rev[0]/a[0]; rev_mult = max(abs(rev[m] - lam2*a[m]) for m in range(d + 1))
print("   |a_m/a_{m-1}| formula error %.1e; conj coeffs - P_{h,1/Q}: %.1e; conj reciprocal vs P_{h,1/Q}: %.2e; vs multiple of P_{h,Q}: %.2e" % (rat, conj_is, rev_is, rev_mult))
ok(rat < 1e-12 and conj_is < 1e-12 and rev_is > 1e-3 and rev_mult > 1e-3,
   "6. 3b: |a_m/a_{m-1}| = 1/(2|sin(pi j m/h)|); the coefficientwise conjugate of P_{h,Q} is P_{h,1/Q}; the conjugate RECIPROCAL is x^d P_{h,1/Q}(1/x), neither P_{h,1/Q} nor a multiple of P_{h,Q}")

print("%d/%d checks pass, %.0f s" % (N_OK, N_ALL, time.time() - t0))
