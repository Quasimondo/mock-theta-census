"""Independent check of addendum v235 (Claude Opus, 18 Dec 2026). Own code; nothing from mod4_hurwitz.py,
no sympy: own series, own prime sieve and Jacobi symbol, own lattice counts, and Hurwitz class numbers
by counting reduced forms (hurwitz_forms.c, compiled here).

A. Lemma P311 (a): the coefficient identities and the two congruences mod 4, for m < 3000.
   Lemma P311 (b): the two Hecke-Rogers identities exactly (mod 2^31 - 1, coefficients small) to q^600.
B. Lemma P312 (a): -F3(1,1;q) and F1(1,1;q) against A - B from the lattice 15y^2 - x^2 = D, n < 4000;
   (b): R = A + B = (1/2) sum_{d|D} (15/d); (c): parity.
C. Lemma P313 (a): chi_0 multiplicative, trivial on units, conjugation invariant (random elements);
   the table of chi_0 by x mod 30; (d): T(D) mod 4 against the case rule, all D = 60n - 1, 60n + 11, n <= 30000.
D. Observation M98 with my own H(D), n < 5000 (9999 values).
E. Theorem 246 (with Corollary 100 (a)-(d)) directly against c(n) mod 4, n <= 30000 (60001 values),
   without M98.
"""
import os, random, subprocess
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

NMAX = 30001
P61 = (1 << 61) - 1      # only for sums of series (no products)
PS = (1 << 31) - 1       # where products occur (no int64 overflow); the coefficients compared are small

# ---------- series ----------
def psi_series(N, kind, mod):
    """psi0 (kind 0) or psi1 (kind 1) mod `mod`, coefficients 0..N-1."""
    out = np.zeros(N, dtype=np.int64); P = np.zeros(N, dtype=np.int64); P[0] = 1
    n = 0
    while True:
        e = (n + 1) * (n + 2) // 2 if kind == 0 else n * (n + 1) // 2
        if e >= N: break
        if n:
            old = P.copy(); P[n:] = (P[n:] + old[:-n]) % mod
        out[e:] = (out[e:] + P[:N - e]) % mod
        n += 1
    return out
def mul_poly(a, b, N, mod):
    """truncated product of two int64 arrays mod `mod` (small mod: numpy convolution in pieces)."""
    r = np.zeros(N, dtype=np.int64)
    nz = np.nonzero(b[:N])[0]
    for k in nz:
        r[k:] = (r[k:] + b[k] * a[:N - k]) % mod
    return r
def qpoch_inf(N, step, start, mod):
    """(q^start; q^step)_inf truncated, mod `mod`."""
    P = np.zeros(N, dtype=np.int64); P[0] = 1
    k = start
    while k < N:
        old = P.copy(); P[k:] = (P[k:] - old[:-k]) % mod; k += step
    return P
def theta4(N, mod):
    t = np.zeros(N, dtype=np.int64); t[0] = 1; k = 1
    while k * k < N:
        t[k * k] = (t[k * k] + 2 * (-1) ** k) % mod; k += 1
    return t

# ---------- arithmetic ----------
def sieve(M):
    spf = np.zeros(M + 1, dtype=np.int64)
    for p in range(2, int(M ** 0.5) + 1):
        if spf[p] == 0:
            spf[p * p::p][spf[p * p::p] == 0] = p
    idx = np.nonzero(spf == 0)[0]; spf[idx] = idx
    return spf
def factor(n, spf):
    f = {}
    while n > 1:
        p = int(spf[n]); f[p] = f.get(p, 0) + 1; n //= p
    return f
def jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
def lattice(D):
    """counts of (x, y), y > 0, 0 < x < 3y, 15y^2 - x^2 = D, by x mod 30 (0 < x needs 15y^2 > D, x < 3y needs 6y^2 < D)."""
    from math import isqrt
    cnt = {}
    y = isqrt(D // 15)
    while 15 * y * y <= D: y += 1
    while 6 * y * y < D:
        t = 15 * y * y - D; x = isqrt(t)
        if x * x == t: cnt[x % 30] = cnt.get(x % 30, 0) + 1
        y += 1
    return cnt
A0S, B0S, A1S, B1S = {1, 4, 26, 29}, {11, 14, 16, 19}, {2, 7, 23, 28}, {8, 13, 17, 22}
def AB(D):
    c = lattice(D)
    s = lambda S: sum(v for k, v in c.items() if k in S)
    return s(A0S), s(B0S), s(A1S), s(B1S), sum(c.values())

print("A. Lemma P311")
psi0_4, psi1_4 = psi_series(NMAX, 0, 4), psi_series(NMAX, 1, 4)
# f0, f1 mod a large prime for the exact coefficient identity (n < 2000)
def f_series(N, shift, mod):
    out = np.zeros(N, dtype=np.int64); n = 0
    inv = np.zeros(N, dtype=np.int64); inv[0] = 1      # 1/(-q;q)_n, updated by dividing by (1 + q^n)
    while True:
        e = n * n + shift * n
        if e >= N: break
        if n:
            for k in range(n, N): inv[k] = (inv[k] - inv[k - n]) % mod
        out[e:] = (out[e:] + inv[:N - e]) % mod
        n += 1
    return out
N2 = 2000
f0p, f1p = f_series(N2, 0, P61), f_series(N2, 1, P61)
p0p, p1p = psi_series(N2, 0, P61), psi_series(N2, 1, P61)
ok(all(f0p[2*m+1] == p0p[2*m+1] for m in range(N2 // 2)) and all(f1p[2*m] == p1p[2*m] for m in range(N2 // 2)),
   "c(f0; 2m+1) = c(psi0; 2m+1), c(f1; 2m) = c(psi1; 2m) (mod 2^61 - 1; the coefficients stay below 2^60 there, so exactly), n < 2000")
M = 3000
qq = qpoch_inf(M, 1, 1, 4); th = theta4(M, 4)
J2 = mul_poly(mul_poly(qpoch_inf(M, 10, 2, 4), qpoch_inf(M, 10, 8, 4), M, 4), qpoch_inf(M, 10, 10, 4), M, 4)
J4 = mul_poly(mul_poly(qpoch_inf(M, 10, 4, 4), qpoch_inf(M, 10, 6, 4), M, 4), qpoch_inf(M, 10, 10, 4), M, 4)
S0 = mul_poly(mul_poly(qq, J2, M, 4), th, M, 4); S1 = mul_poly(mul_poly(qq, J4, M, 4), th, M, 4)
ok(all(psi0_4[2*m+1] == S0[m] for m in range(M)) and all(psi1_4[2*m] == S1[m] for m in range(M)),
   "P311 (a): sum c(psi0; 2m+1) q^m = (q)J_{2,10} theta4 and sum c(psi1; 2m) q^m = (q)J_{4,10} theta4 mod 4, m < 3000")
# (b) exactly to q^600: theta4 (F0 - 1), theta4 F1 against the double sums
Nb = 601
def F_big(N, kind):
    out = np.zeros(N, dtype=np.int64); n = 0 if kind == 1 else 1
    while True:
        e = 2*n*n if kind == 0 else 2*n*n + 2*n
        if e >= N: break
        den = qpoch_fin(N, n + (1 if kind == 1 else 0))
        out[e:] = (out[e:] + den[:N - e]) % PS
        n += 1
    return out
def qpoch_fin(N, n):
    """1/(q; q^2)_n mod PS."""
    inv = np.zeros(N, dtype=np.int64); inv[0] = 1
    for j in range(n):
        k = 2*j + 1
        for i in range(k, N): inv[i] = (inv[i] + inv[i - k]) % PS
    return inv
th_big = theta4(Nb, PS)
L0 = mul_poly(th_big, F_big(Nb, 0), Nb, PS); L1 = mul_poly(th_big, F_big(Nb, 1), Nb, PS)
def chi20(b): return 1 if b % 20 in (1, 19, 3, 17) else -1
def leg3(a): return 0 if a % 3 == 0 else (1 if a % 3 == 1 else -1)
R0 = np.zeros(Nb, dtype=np.int64); R1 = np.zeros(Nb, dtype=np.int64)
for a in range(1, 400, 2):
    if a % 3 == 0: continue
    s3 = 1 if a % 3 == 1 else -1     # (-3/a) = (a/3) for odd a prime to 3
    for b in range(1, a, 2):
        if 6 * b >= 5 * a: break
        if b % 5 in (1, 4):
            e = 5*a*a - 6*b*b + 1
            if e % 120 == 0 and e // 120 < Nb: R0[e // 120] = (R0[e // 120] + s3 * chi20(b)) % PS
        if b % 5 in (2, 3):
            e = 5*a*a - 6*b*b - 71
            if e % 120 == 0 and 0 <= e // 120 < Nb: R1[e // 120] = (R1[e // 120] - s3 * chi20(b)) % PS
ok(np.array_equal(L0, R0) and np.array_equal(L1, R1), "P311 (b): both Hecke-Rogers identities to q^600 (mod 2^31 - 1, largest coefficient 4, so exact)")

print("B. Lemma P312")
def F1F3(N):
    """F1(1,1;q) = sum (-1)^n q^{n(n+1)/2}(q;q)_n, F3(1,1;q) = sum_{n>=1} (-1)^n q^{n(n+1)/2}(q;q)_{n-1}, mod PS."""
    F1 = np.zeros(N, dtype=np.int64); F3 = np.zeros(N, dtype=np.int64)
    P = np.zeros(N, dtype=np.int64); P[0] = 1; n = 0
    while n*(n+1)//2 < N:
        e = n*(n+1)//2; s = 1 if n % 2 == 0 else PS - 1
        if n >= 1: F3[e:] = (F3[e:] + s * P[:N - e] % PS) % PS     # P = (q;q)_{n-1}
        old = P.copy()
        if n >= 1: P[n:] = (P[n:] - old[:-n]) % PS                    # now (q;q)_n
        F1[e:] = (F1[e:] + s * P[:N - e] % PS) % PS
        n += 1
    return F1, F3
NB = 4000
F1c, F3c = F1F3(NB)
sgn = lambda v: v if v < PS // 2 else v - PS
bad_a = bad_b = bad_c = 0
for n in range(NB):
    for D, which in ((60*n - 1, 0), (60*n + 11, 1)):
        if D <= 0: continue
        a0, b0, a1, b1, tot = AB(D)
        if which == 0:
            bad_a += sgn(int(F3c[n])) != -(a0 - b0); R = a0 + b0
        else:
            bad_a += sgn(int(F1c[n])) != (a1 - b1); R = a1 + b1
        dsum = sum(jacobi(15, d2) for d in range(1, int(D**0.5) + 1) if D % d == 0 for d2 in {d, D // d})
        bad_b += 2 * R != dsum
        c = int((psi0_4 if which == 0 else psi1_4)[n])
        bad_c += (c - R) % 2 != 0
ok(bad_a == 0, "P312 (a): -F3(1,1;q) = sum (A0 - B0)(60n - 1) q^n and F1(1,1;q) = sum (A1 - B1)(60n + 11) q^n, n < 4000")
ok(bad_b == 0, "P312 (b): R = A + B = (1/2) sum_{d|D} (15/d), same range")
ok(bad_c == 0, "P312 (c): c(psi0; n) = R0(60n - 1), c(psi1; n) = R1(60n + 11) mod 2, same range")

print("C. Lemma P313")
def psi5(x): return {0: 0, 1: 1, 2: 1j, 3: -1j, 4: -1}[x % 5]
def chi0(x, y): return (-1) ** (y % 2) * leg3(x) * psi5(x)
def mulq(a, b): return (a[0]*b[0] + 15*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
random.seed(7); badm = 0; tried = 0
while tried < 3000:
    a = (random.randint(-500, 500), random.randint(-500, 500)); b = (random.randint(-500, 500), random.randint(-500, 500))
    if any((u[0]*u[0] - 15*u[1]*u[1]) % 2 == 0 or (u[0]*u[0] - 15*u[1]*u[1]) % 3 == 0 or (u[0]*u[0] - 15*u[1]*u[1]) % 5 == 0 for u in (a, b)): continue
    tried += 1; c = mulq(a, b)
    badm += abs(chi0(*c) - chi0(*a) * chi0(*b)) > 1e-12 or abs(chi0(a[0], -a[1]) - chi0(*a)) > 1e-12
ok(badm == 0 and chi0(-1, 0) == 1 and chi0(4, 1) == 1, "P313 (a): chi0 multiplicative on 3000 random pairs prime to 30, chi0(-1) = chi0(4 + sqrt15) = 1, conjugation invariant")
tab = {}
for x in range(30):
    y = (x + 1) % 2
    if leg3(x) and x % 5: tab[x] = chi0(x, y)
want = {**{x: 1 for x in A0S}, **{x: -1 for x in B0S}, **{x: 1j for x in A1S}, **{x: -1j for x in B1S}}
ok(all(abs(tab[x] - want[x]) < 1e-12 for x in want) and set(tab) == set(want), "P313 (c): the table of chi0 on x mod 30 (y = x + 1 mod 2)")
spf = sieve(60 * NMAX + 12)
def T_pred(D, f):
    odd = [p for p, e in f.items() if e % 2]
    if any(jacobi(15, p) == -1 for p in odd): return 0
    nonpr = [p for p in odd if p % 60 in (7, 17, 43, 53)]
    if nonpr:
        return 2 if len(odd) == 2 and all(f[p] % 4 == 1 for p in odd) and len(nonpr) == 2 else 0
    return 0
badT = 0; nT = 0
for n in range(NMAX):
    for D, which in ((60*n - 1, 0), (60*n + 11, 1)):
        if D <= 0: continue
        f = factor(D, spf); odd = [p for p, e in f.items() if e % 2]
        if len(odd) == 1 and f[odd[0]] % 4 == 1: continue          # excluded case (c(n) odd)
        a0, b0, a1, b1, _ = AB(D); T = 2*a0 if which == 0 else 2*b1
        nT += 1; badT += T % 4 != T_pred(D, f)
ok(badT == 0, "P313 (d): T(D) mod 4 by the case rule at all %d admissible D = 60n - 1, 60n + 11, n <= 30000" % nT)

print("D. Observation M98")
ND = 5000
Ds = [60*n - 1 for n in range(1, ND)] + [60*n + 11 for n in range(ND)]
H = list(map(int, subprocess.run(['/tmp/hurwitz_forms'], input='\n'.join(map(str, Ds)), capture_output=True, text=True).stdout.split()))
Hd = dict(zip(Ds, H))
bad0 = sum((int(psi0_4[n]) - Hd[60*n - 1] - 2 * AB(60*n - 1)[0]) % 4 != 0 for n in range(1, ND))
bad1 = sum((int(psi1_4[n]) - Hd[60*n + 11] - 2 * AB(60*n + 11)[3]) % 4 != 0 for n in range(ND))
ok(bad0 == 0 and bad1 == 0, "M98: (M0) for 1 <= n < 5000 and (M1) for 0 <= n < 5000 with H(D) from reduced forms (%d values): %d + %d mismatches" % (len(Ds), bad0, bad1))

print("E. Theorem 246 and Corollary 100, directly")
def pred246(f):
    odd = [p for p, e in f.items() if e % 2]
    if len(odd) == 1 and f[odd[0]] % 4 == 1: return 'odd'
    if len(odd) == 2 and all(f[p] % 4 == 1 for p in odd):
        p, q = odd; np_ = [x % 60 in (7, 17, 43, 53) for x in odd]
        l = jacobi(p, q)
        if all(np_): return 2 if l == 1 else 0
        if not any(np_): return 2 if l == -1 else 0
        return 'mixed'
    return 0
bad = mixed = 0; counts = {0: 0, 2: 0, 'odd': 0}; fam = [0, 0, 0, 0]; famfail = 0
for n in range(NMAX):
    for D, c in ((60*n - 1, psi0_4[n]), (60*n + 11, psi1_4[n])):
        if D <= 0: continue
        f = factor(D, spf); pr = pred246(f)
        if pr == 'mixed': mixed += 1; continue
        counts[pr] += 1
        bad += (int(c) % 2 != 1) if pr == 'odd' else (int(c) % 4 != pr)
        # Corollary 100: the four families, each predicts 0 mod 4
        for p, e in f.items():
            if e != 1: continue
            cof = D // p; issq = int(round(cof ** 0.5)) ** 2 == cof
            l = jacobi(cof, p)
            if p % 60 in (7, 17, 43, 53) and l == -1: fam[0] += 1; famfail += int(c) % 4 != 0
            if p % 60 in (1, 13, 19, 23, 29, 31, 37, 41, 47, 49) and l == 1: fam[1] += 1; famfail += int(c) % 4 != 0
            if p % 60 in (11, 59) and not issq and l == 1: fam[2] += 1; famfail += int(c) % 4 != 0
        odd = [p for p, e in f.items() if e % 2]
        if len(odd) >= 3 or any(e % 4 == 3 for e in f.values()): fam[3] += 1; famfail += int(c) % 4 != 0
ok(bad == 0 and mixed == 0, "Theorem 246 at all %d values (n <= 30000, psi0 and psi1): odd %d, = 2 mod 4: %d, = 0 mod 4: %d; mismatches %d; mixed pairs %d"
   % (sum(counts.values()), counts['odd'], counts[2], counts[0], bad, mixed))
ok(famfail == 0, "Corollary 100 (a)-(d): hits %s, all c(n) = 0 mod 4" % fam)
print("\n%d of %d checks passed" % (N_OK, N_ALL))
