"""Independent check of addendum v244 (Claude Opus, 20 Dec 2026). Own code; nothing from proof_m98.py, no sympy.
Hurwitz class numbers from hurwitz12.c (counting reduced forms with the weights 1/2, 1/3; compiled by this script).

A. Lemma P329 (a): S_r = R_r^(1), T_r = R_r^(0) as polynomials (python-flint) for r <= 40, and the two Bailey-pair sums
   as power series to q^400 for n <= 25. (b): the four Hecke-Rogers identities as power series to q^3000, the cone
   sums enumerated directly (no r-loop formulas), the q-series from their definitions.
B. Lemma P330: the exact identity for every D = 3 (mod 4) with (D/5) = +1, D <= 200000 (Fractions); and, for
   comparison, the same identity at D = 3 (mod 4) with (D/5) = -1.
C. Step 3 of P330: for each orbit, the sum of (-1)^y (sqrt15 |y| - |x|) over 2K+1 points of the orbit against
   (-1)^y0 (3 y0 - x0), and the fold of the full lattice sum (1/4) sum (-1)^y (sqrt15|y| - |x|) to F(D).
D. Step 1 of P330: G(tau) = theta_4(15 tau) Hhat(tau) with my own Hhat (Zagier's completion via the incomplete gamma
   function) at gamma tau for six gamma in Gamma_0(240), against chi_60(d) (c tau + d)^2 G(tau).
E. Lemma P331 for every D = 11, 59 (mod 60), D <= 200000 and every odd y; and Hurwitz's formula as used in its proof
   (H(d0 f^2) from h(-d0) and the local factors) against the form count, N <= 20000.
F. Theorem 263: (M0), (M1), (M0'), (M1') end to end for n <= 3000 (D up to 180011), with psi_0, psi_1, F_1(1,1),
   F_3(1,1) from their definitions mod 4 and A_0, B_1, R_0, R_1 by enumerating F(D).
G. Corollary 106 (1): the parity classification of c(psi_0; n), c(psi_1; n) for n <= 3000 from the factorisation of D.
"""
import os, subprocess, math
from fractions import Fraction as Fr
import flint
from flint import fmpz_poly as P
from mpmath import mp, mpf, mpc, sqrt, exp, pi, gammainc, nstr, log
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------- A. Lemma P329 ----------
print("A. Lemma P329")
def mono(k): return P([0]*k + [1])
def qpoch(n):   # (q;q)_n
    r = P([1])
    for i in range(1, n+1): r *= P([1]) - mono(i)
    return r
def laurent_sum(lo, hi, shift):   # q^shift * sum_{s=lo}^{hi} (-1)^s q^{-s(3s+1)/2}, as a polynomial (shift large enough)
    r = P([0])
    for s in range(lo, hi+1):
        e = shift - s*(3*s+1)//2
        assert e >= 0
        r += (1 if s % 2 == 0 else -1) * mono(e)
    return r
bad = 0
for r in range(0, 41):
    S = sum(((-1)**k * mono(k*(k-1)//2) * qpoch(2*r - k) // qpoch(k) for k in range(r+1)), P([0]))   # exact division
    bad += S != laurent_sum(-r, r, 2*r*r + r)
    if r >= 1:
        T = sum(((-1)**k * mono(k*(k-1)//2) * qpoch(2*r - 1 - k) // qpoch(k) for k in range(r)), P([0]))
        bad += T != -laurent_sum(-r, r-1, 2*r*r - r)
ok(bad == 0, "P329 (a): S_r = R_r^(1) (r <= 40) and T_r = R_r^(0) (1 <= r <= 40) as exact polynomials")
# Bailey sums as power series mod q^NB
NB = 400
def ser_mul(a, b):
    c = [0]*NB
    for i, x in enumerate(a):
        if x:
            for j in range(NB - i):
                if b[j]: c[i+j] += x * b[j]
    return c
def ser_inv(a):   # a[0] = 1
    b = [0]*NB; b[0] = 1
    for n in range(1, NB):
        b[n] = -sum(a[k] * b[n-k] for k in range(1, n+1) if a[k])
    return b
def poly_ser(p):
    c = [int(x) for x in p.coeffs()][:NB]; return c + [0]*(NB - len(c))
def inv_poch(start, n):   # 1/(q^start; q)_n
    p = P([1])
    for i in range(n): p *= P([1]) - mono(start + i)
    return ser_inv(poly_ser(p))
def alpha1(r):   # q^{2r^2+r} (1-q^{2r+1})/(1-q) sum_s ...
    p = laurent_sum(-r, r, 2*r*r + r) * sum((mono(i) for i in range(2*r+1)), P([0]))
    return poly_ser(p)
def alpha0(r):
    if r == 0: return [0]*NB
    return poly_ser(-laurent_sum(-r, r-1, 2*r*r - r) * (P([1]) - mono(2*r)))
bad = 0
for n in range(0, 26):
    s1 = [0]*NB; s0 = [0]*NB
    for r in range(n+1):
        t1 = ser_mul(ser_mul(alpha1(r), inv_poch(1, n-r)), inv_poch(2, n+r))
        t0 = ser_mul(ser_mul(alpha0(r), inv_poch(1, n-r)), inv_poch(1, n+r))
        s1 = [x+y for x, y in zip(s1, t1)]; s0 = [x+y for x, y in zip(s0, t0)]
    bad += s1 != [1] + [0]*(NB-1)
    bad += s0 != ([0] if n == 0 else [1]) + [0]*(NB-1)
ok(bad == 0, "P329 (a): both Bailey-pair sums equal beta_n (1, resp. 0 then 1) to q^%d for n <= 25" % NB)

NQ = 3000
def mul_trunc(a, b, n=NQ):
    c = [0]*(n+1)
    for i, x in enumerate(a):
        if x and i <= n:
            for j, y in enumerate(b):
                if i + j > n: break
                if y: c[i+j] += x*y
    return c
def series_sum(term_exp, factor_update, start):
    """sum_n q^{e(n)} X_n with X_n a polynomial updated by factor_update"""
    tot = [0]*(NQ+1); X = [1]; n = start
    while True:
        e = term_exp(n)
        if e > NQ: break
        for i, x in enumerate(X):
            if e + i > NQ: break
            tot[e+i] += x
        n += 1
        X = factor_update(X, n)
        if len(X) > NQ + 1: X = X[:NQ+1]
    return tot
def times(X, f):   # X * f (f a short list)
    return mul_trunc(X, f, NQ)
def onepq(k, sgn): f = [0]*(k+1); f[0] = 1; f[k] += sgn; return f
# psi_0 = sum q^{(n+1)(n+2)/2} (-q;q)_n ; psi_1 = sum q^{n(n+1)/2} (-q;q)_n
psi0 = series_sum(lambda n: (n+1)*(n+2)//2, lambda X, n: times(X, onepq(n, 1)), 0)
psi1 = series_sum(lambda n: n*(n+1)//2, lambda X, n: times(X, onepq(n, 1)), 0)
# F_1(1,1) = sum (-1)^n q^{n(n+1)/2} (q;q)_n ; F_3(1,1) = sum_{n>=1} (-1)^n q^{n(n+1)/2} (q;q)_{n-1}
F1 = series_sum(lambda n: n*(n+1)//2, lambda X, n: [-x for x in times(X, onepq(n, -1))], 0)
F3 = series_sum(lambda n: n*(n+1)//2, lambda X, n: [-x for x in times(X, onepq(n-1, -1))], 1)
F3 = [-x for x in F3]   # sign (-1)^n with n starting at 1
theta4 = [0]*(NQ+1)
k = 0
while k*k <= NQ:
    theta4[k*k] += 1 if k == 0 else 2*(-1)**k; k += 1
def cone(alpha, signed_by_r):
    out = [0]*(NQ+1)
    R = int(math.isqrt(2*NQ)) + 50
    for r in range(-R, R+1):
        X = 10*r + alpha
        for s in range(-R, R+1):
            Y = 6*s + 1
            if 3*abs(X) > 5*abs(Y):
                e = 5*r*r + alpha*r - 3*s*s - s
                assert e % 2 == 0
                e //= 2
                if 0 <= e <= NQ:
                    out[e] += (1 - 2*((r+s) % 2)) if signed_by_r else ((1 if X > 0 else -1) * (1 - 2*(s % 2)))
    return out
t0 = mul_trunc(theta4, psi0); t1 = mul_trunc(theta4, psi1)
ok(t0 == cone(1, False), "P329 (b): theta_4 psi_0 = the cone sum with sgn(10r+1)(-1)^s, to q^%d" % NQ)
ok(t1 == cone(3, False), "P329 (b): theta_4 psi_1 = the cone sum with sgn(10r+3)(-1)^s, to q^%d" % NQ)
ok([-x for x in F3] == cone(1, True), "P329 (b): -F_3(1,1) = N+_(1,1), to q^%d" % NQ)
ok(F1 == cone(3, True), "P329 (b): F_1(1,1) = N+_(3,1), to q^%d" % NQ)

# ---------- Hurwitz class numbers ----------
NH = 200000
exe = "/tmp/hurwitz12_v244"
subprocess.run(["gcc", "-O3", "-o", exe, os.path.join(HERE, "hurwitz12.c")], check=True)
H12 = [0]*(NH+1)
for line in subprocess.run([exe, str(NH)], capture_output=True, text=True, check=True).stdout.split("\n"):
    if line:
        a, b = line.split(); H12[int(a)] = int(b)
def H(n):   # Fraction; H(0) = -1/12
    if n < 0: return Fr(0)
    if n == 0: return Fr(-1, 12)
    return Fr(H12[n], 12)
ok(H12[3] == 4 and H12[4] == 6 and H12[23] == 36 and H12[59] == 36 and H12[71] == 84,
   "class numbers: H(3) = 1/3, H(4) = 1/2, H(23) = 3, H(59) = 3, H(71) = 7")

def FD(D):   # fundamental domain points (x, y): 15y^2 - x^2 = D, y > 0, 0 < x < 3y
    pts = []
    y = math.isqrt(D // 15)          # 0 < x < 3y  <=>  D/15 < y^2 < D/6
    while 6*y*y < D:
        x2 = 15*y*y - D
        if x2 > 0:
            x = math.isqrt(x2)
            if x*x == x2 and 0 < x < 3*y: pts.append((x, y))
        y += 1
    return pts
def leg5(D): return [0, 1, -1, -1, 1][D % 5]
assert FD(59) == [(1, 2)] and FD(11) == [(2, 1)] and FD(119) == [(4, 3), (11, 4)]

print("B. Lemma P330")
bad = 0; cnt = 0; other = {'(D/5) = -1': [0, 0]}
for D in range(3, NH + 1):
    if D % 4 not in (1, 3) or D % 5 == 0: continue
    lhs = H(D) + 2*sum(((-1)**y * H(D - 15*y*y) for y in range(1, math.isqrt(D//15) + 1)), Fr(0))
    rhs = sum(((-1)**(y-1) * (3*y - x) for x, y in FD(D)), 0)
    if D % 4 == 3 and leg5(D) == 1:
        cnt += 1; bad += lhs != rhs
    elif D <= 20000 and D % 4 == 3:
        other['(D/5) = -1'][0] += 1; other['(D/5) = -1'][1] += lhs != rhs
print("   off the stated range (D <= 20000): (cases, failures):", other)
ok(bad == 0, "P330: sum_y (-1)^y H(D - 15y^2) = sum_F(D) (-1)^(y-1)(3y - x) exactly, all %d D = 3 (4), (D/5) = +1, D <= %d" % (cnt, NH))

print("C. Step 3 of P330")
mp.dps = 50
eps = 4 + sqrt(15)
worst = 0; worst_fold = 0
for D in [59, 119, 179, 11, 71, 131, 1019, 4799, 19979]:
    for (x0, y0) in FD(D):
        tot = mpf(0)
        x, y = x0, y0
        pts = [(x, y)]
        for _ in range(25):   # forward: (x + y s)(4 + s) = (4x + 15y) + (x + 4y) s
            x, y = 4*x + 15*y, x + 4*y; pts.append((x, y))
        x, y = x0, y0
        for _ in range(25):   # backward: multiply by 4 - s
            x, y = 4*x - 15*y, -x + 4*y; pts.append((x, y))
        assert all(15*b*b - a*a == D and b > 0 for a, b in pts)
        tot = sum((1 - 2*(b % 2)) * (sqrt(15)*abs(b) - abs(a)) for a, b in pts)
        worst = max(worst, abs(tot - (-1)**y0 * (3*y0 - x0)))
    # fold: all (x, y) with y != 0 in a large window, both signs
    full = mpf(0)
    for (x0, y0) in FD(D):
        for sx in (1, -1):
            for sy in (1, -1):
                x, y = sx*x0, y0
                orbit = []
                xx, yy = x, y
                for _ in range(25): orbit.append((xx, yy)); xx, yy = 4*xx + 15*yy, xx + 4*yy
                xx, yy = 4*x - 15*y, -x + 4*y
                for _ in range(25): orbit.append((xx, yy)); xx, yy = 4*xx - 15*yy, -xx + 4*yy
                full += sum((1 - 2*(b % 2)) * (sqrt(15)*abs(b) - abs(a)) for a, b in [(a, sy*b) for a, b in orbit])
    worst_fold = max(worst_fold, abs(full/4 - sum((-1)**y * (3*y - x) for x, y in FD(D))))
ok(worst < mpf(10)**-20 and worst_fold < mpf(10)**-20, "Step 3: orbit sums = (-1)^y0 (3y0 - x0) (%s) and the full lattice sum folds to F(D) (%s)" % (nstr(worst, 3), nstr(worst_fold, 3)))

print("D. Step 1 of P330 (modularity of G)")
mp.dps = 30
def Hhat(tau, nmax):
    q = exp(2j*pi*tau); v = tau.imag
    s = mpc(-mpf(1)/12); qn = mpc(1)
    for n in range(1, nmax + 1):
        qn *= q
        if H12[n]: s += mpf(H12[n]) / 12 * qn
    nonhol = 1 / (8*pi*sqrt(v))
    n = 1
    while True:
        t = n * gammainc(-0.5, 4*pi*n*n*v) * q**(-n*n) / (4*sqrt(pi))
        nonhol += t
        if abs(t) < mpf(10)**-25: break
        n += 1
    return s + nonhol
def theta4(z):   # sum (-1)^n e^{2 pi i n^2 z}
    s = mpc(1); n = 1
    while True:
        t = 2*(-1)**n * exp(2j*pi*n*n*z); s += t
        if abs(t) < mpf(10)**-28: return s
        n += 1
def chi60(d):
    d %= 60
    if math.gcd(d, 60) != 1: return 0
    # Kronecker symbol (60/d) = (15/d) for odd d > 0
    a, n, t = 15, d, 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: t = -t
        a %= n
    return t if n == 1 else 0
def G(tau, nmax): return theta4(15*tau) * Hhat(tau, nmax)
worst = 0; rows = []
def complete(c, d):   # a, b with a d - b c = 1
    a = pow(d, -1, c); b = (a*d - 1) // c
    return a, b, c, d
for (a, b, c, d) in [complete(240, 1), complete(240, 37), complete(480, 77), complete(240, -43), complete(960, 173), complete(720, 7)]:
    assert a*d - b*c == 1 and c % 240 == 0
    tau = mpc(-mpf(d)/c + mpf(1)/(7*c), mpf(1)/(2*c))           # gamma tau then has Im = ... moderate
    g_tau = (a*tau + b) / (c*tau + d)
    nmax = int(40 / (2*math.pi*float(min(tau.imag, g_tau.imag)))) + 50
    nmax = min(nmax, NH)
    lhs = G(g_tau, nmax); rhs = chi60(d) * (c*tau + d)**2 * G(tau, nmax)
    err = abs(lhs - rhs) / abs(rhs)
    rows.append((a, b, c, d, chi60(d), nstr(err, 3))); worst = max(worst, err)
print("   (a, b, c, d, chi60(d), relative error):", rows)
ok(worst < 1e-10, "G = theta_4(15 tau) Hhat(tau) satisfies G(gamma tau) = chi_60(d)(c tau + d)^2 G(tau) at six gamma in Gamma_0(240)")

print("E. Lemma P331")
bad = cnt = 0
for D in range(11, NH + 1, 60):
    for DD in (D, D + 48):   # 11 and 59 mod 60
        if DD > NH: continue
        for y in range(1, math.isqrt(DD // 15) + 2, 2):
            if 15*y*y < DD:
                cnt += 1
                if H12[DD - 15*y*y] % 24: bad += 1   # H even integer  <=>  12 H = 0 mod 24
ok(bad == 0, "P331: H(D - 15y^2) is an even integer for all %d pairs (D = 11, 59 mod 60, D <= %d, y odd)" % (cnt, NH))
# Hurwitz's formula as used: H(d0 f^2) = h(-d0)/(w/2) * prod F(q^a)
def is_fund(d0):   # -d0 fundamental discriminant
    if d0 % 4 == 3:
        m = d0
    elif d0 % 4 == 0 and (d0 // 4) % 4 in (1, 2):
        m = d0 // 4
    else: return False
    p = 2
    while p*p <= m:
        if m % (p*p) == 0: return False
        p += 1
    return True
def kron(D, p):   # (D/p) for a discriminant D < 0, prime p
    if p == 2:
        if D % 2 == 0: return 0
        return 1 if D % 8 in (1, 7) or D % 8 == -7 or D % 8 == 1 else -1
    r = pow(D % p, (p - 1)//2, p)
    return 0 if r == 0 else (1 if r == 1 else -1)
bad = cnt = 0
for N in range(3, 20001):
    if N % 4 not in (0, 3): continue
    # write N = d0 f^2 with -d0 fundamental
    for f in range(math.isqrt(N), 0, -1):
        if N % (f*f) == 0 and is_fund(N // (f*f)):
            d0 = N // (f*f); break
    w = 6 if d0 == 3 else (4 if d0 == 4 else 2)
    h = Fr(H12[d0], 12) * (Fr(w, 2))   # h(-d0) = H(d0) * w/2 for fundamental d0
    val = h / Fr(w, 2)
    ff = f; p = 2
    while ff > 1:
        if ff % p == 0:
            a = 0
            while ff % p == 0: ff //= p; a += 1
            if p == 2: chi = {1: 1, 5: -1}.get((-d0) % 8, 0)
            else: chi = kron(-d0, p)
            val *= 1 + sum(p**(k-1) * (p - chi) for k in range(1, a+1))
        p += 1
    cnt += 1; bad += val != Fr(H12[N], 12)
ok(bad == 0, "Hurwitz's formula as written in the proof of P331 agrees with the form count for all %d N <= 20000" % cnt)

print("F. Theorem 263")
NT = 3000
def ser_mod4(term_exp, upd, start):
    tot = [0]*(NT+1); X = [1]; n = start
    while True:
        e = term_exp(n)
        if e > NT: break
        for i, x in enumerate(X):
            if e + i > NT: break
            tot[e+i] = (tot[e+i] + x) % 4
        n += 1; X = upd(X, n)
    return tot
def mulf(X, k, sgn):   # X * (1 + sgn q^k) mod 4, truncated
    Y = X + [0]*k
    for i in range(len(X)): Y[i+k] = (Y[i+k] + sgn*X[i]) % 4
    return [y % 4 for y in Y[:NT+1]]
p0 = ser_mod4(lambda n: (n+1)*(n+2)//2, lambda X, n: mulf(X, n, 1), 0)
p1 = ser_mod4(lambda n: n*(n+1)//2, lambda X, n: mulf(X, n, 1), 0)
f1 = ser_mod4(lambda n: n*(n+1)//2, lambda X, n: [(-x) % 4 for x in mulf(X, n, -1)], 0)
f3 = ser_mod4(lambda n: n*(n+1)//2, lambda X, n: [(-x) % 4 for x in mulf(X, n-1, -1)], 1)
f3 = [(-x) % 4 for x in f3]
def counts(D, res_A, res_B):
    A = B = 0
    for x, y in FD(D):
        if x % 30 in res_A: A += 1
        elif x % 30 in res_B: B += 1
    return A, B
A0s = {1, 4, 26, 29}; B0s = {11, 14, 16, 19}; A1s = {2, 7, 23, 28}; B1s = {8, 13, 17, 22}
bad = {'M0': 0, 'M1': 0, "M0'": 0, "M1'": 0}; other_res = 0
for n in range(0, NT + 1):
    if n >= 1:
        D = 60*n - 1
        A, B = counts(D, A0s, B0s); other_res += len(FD(D)) - A - B
        h = Fr(H12[D], 12); assert h.denominator == 1; h = int(h)
        bad['M0'] += (p0[n] - h - 2*A) % 4 != 0
        bad["M0'"] += (p0[n] + f3[n] - h - (A + B)) % 4 != 0
    D = 60*n + 11
    A, B = counts(D, A1s, B1s); other_res += len(FD(D)) - A - B
    h = int(Fr(H12[D], 12))
    bad['M1'] += (p1[n] - h - 2*B) % 4 != 0
    bad["M1'"] += (p1[n] + f1[n] - h - (A + B)) % 4 != 0
print("   failures:", bad, "; points of F(D) outside the eight residues:", other_res)
ok(all(v == 0 for v in bad.values()) and other_res == 0, "Theorem 263: (M0), (M1), (M0'), (M1') for all n <= %d (D up to %d)" % (NT, 60*NT + 11))

print("G. Corollary 106 (1)")
def factor(n):
    f = {}; p = 2
    while p*p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
bad = 0
for n in range(0, NT + 1):
    for (D, c) in ([(60*n - 1, p0[n])] if n >= 1 else []) + [(60*n + 11, p1[n])]:
        fac = factor(D)
        odd_primes = [p for p, e in fac.items() if e % 2 == 1]
        pred_odd = len(odd_primes) == 1 and fac[odd_primes[0]] % 4 == 1
        bad += (c % 2 == 1) != pred_odd
ok(bad == 0, "Corollary 106 (1): c(n) odd iff D_0 = p prime with v_p(D) = 1 mod 4, all n <= %d" % NT)
print("\n%d of %d checks passed" % (N_OK, N_ALL))
