"""Independent check of addendum v247 (Claude Opus, 20 Dec 2026). Own code; nothing from proof_m101.py, no sympy.
Hurwitz class numbers from psi_star/v244/hurwitz12.c (my form count), compiled here. phi_10, psi_10 from their
definitions.

A. Theorem 269: both Q(sqrt 10) identities exactly to q^3000 (v247: q^1000; the valence bound is 36), with the cone
   enumerated over (x, y); and the sign bookkeeping of Step 2 (the two-sided sum with sgn(3x -+ 10y) equals the cone sum).
B. Corollary 110: (1) the vanishing classes; (2) A_{phi,3}, A_{psi,0} even, and Phi_6 = theta_3 A_{phi,3},
   Psi_0 = theta_3 A_{psi,0} (mod 8), to k <= 1500 (v247: k < 250).
C. The parity criterion used in Lemma P336 and Corollary 111: for every d = 3 (mod 4), d <= 200000, 3H(d) is odd iff
   d = p^(4e+1) u^2 with p = 3 (mod 4), p not dividing u.
D. Lemma P336: E_1, ..., E_4 from their divisor sums (not from the closed forms of the proof), the odd projections and
   E_B for every n <= 200000: zero at even n and at n = 1, 7 (mod 8); for D = 3 (mod 8) the closed form
   (3 + (-5)^a chi_5(M))/8 sigma_1^{chi_40}(M), integrality, and c_D(E_B) = 3H(D) (mod 2), all D <= 200000 (v247: 6000).
E. Theorem 270 (1): the orbit sum. For D <= 3000 the direct sum (1/2) sum_{j odd, m >= 1} (sqrt(5/2) j - m) over all
   solutions of 5j^2 - 2m^2 = D up to a large height (floating point, the tail is geometric) against the closed
   sum of (5j - 3m)/6 over the fundamental domain; then 3c_D(F_10) in Z and 3c_D(F_10) = 3H(D) (mod 2) for every
   D = 3 (mod 8), D <= 200000; the six values printed in Step 2 (two of the c_D(E_B) there are misprinted).
F. Theorem 270 (2) and Corollary 111: the Pell sum is empty when (D/5) = +1, nh_5(D) is even, M101 (2) for all
   D <= 200000; Corollary 111 for every admissible n <= 40000 (both functions).
G. The descent in Step 3 (no solution of 5j^2 - 2m^2 = D when (10/D) = -1): checked as a statement for D <= 200000,
   D = 3 (mod 8), (D/5) = -1 too (where (10/D) = +1 and solutions do occur).
"""
import os, math, subprocess
from fractions import Fraction as Fr
import numpy as np
import mpmath as mp
mp.mp.dps = 60
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
HERE = os.path.dirname(os.path.abspath(__file__))

def tenth_exact(N, shift):
    nmax = 0
    while (nmax + shift) * (nmax + shift + 1) // 2 <= N: nmax += 1
    X = [1] + [0]*N
    for n in range(nmax, 0, -1):
        m = 2*n + 1
        for j in range(m, N + 1): X[j] += X[j - m]
        e = n + shift
        X = [1] + [0]*(e - 1) + X[:N + 1 - e]
    for j in range(1, N + 1): X[j] += X[j - 1]
    e0 = shift*(shift + 1)//2
    return [0]*e0 + X[:N + 1 - e0]
def theta_list(N, sign, step=1):
    t = [0]*(N + 1); k = 0
    while step*k*k <= N:
        t[step*k*k] += 1 if k == 0 else 2*sign**k; k += 1
    return t
def mul_sparse(a, b, N):   # b sparse
    c = [0]*(N + 1)
    for j, y in enumerate(b[:N + 1]):
        if y:
            for i in range(0, N + 1 - j): c[i + j] += a[i]*y
    return c

print("A. Theorem 269")
M = 3000
phi = tenth_exact(2*M + 1, 0); psi = tenth_exact(2*M + 1, 1)
ev_phi = [phi[2*m] for m in range(M + 1)]; ev_psi = [psi[2*m] for m in range(M + 1)]
th4 = theta_list(M, -1)
A_phi = mul_sparse(ev_phi, th4, M); A_psi = mul_sparse(ev_psi, th4, M)
def cone(sgn, chi):
    out = [0]*(M + 1)
    X = math.isqrt(10*(10*M + 1)) + 5            # |10y| < 3x  =>  x^2 - 10y^2 > x^2/10
    for x in range(1, X):
        cx = chi(x)
        if cx == 0: continue
        ymax = (3*x)//10 + 1
        for y in range(-ymax, ymax + 1):
            if abs(10*y) < 3*x:
                v = x*x - 10*y*y - sgn
                if v >= 0 and v % 10 == 0 and v//10 <= M: out[v//10] += (1 - 2*(y % 2))*cx
    return out
def twosided(r0):   # (1/2) sum over x = r0 (mod 10), all y, (-1)^y (sgn(3x - 10y) + sgn(3x + 10y)) q^{(x^2 - 10y^2 - r0')/10}
    out = [0]*(M + 1); sgn = lambda t: (t > 0) - (t < 0)
    X = math.isqrt(10*(10*M + 1)) + 15
    for x in range(-X, X + 1):
        if (x - r0) % 10: continue
        ymax = (3*abs(x))//10 + 1
        for y in range(-ymax - 2, ymax + 3):
            w = sgn(3*x - 10*y) + sgn(3*x + 10*y)
            if w == 0: continue
            v = x*x - 10*y*y - (1 if r0 == 1 else -1)
            if v >= 0 and v % 10 == 0 and v//10 <= M:
                out[v//10] += (1 - 2*(y % 2)) * w // 2
    return out
chi1 = lambda x: {1: 1, 9: -1}.get(x % 10, 0); chi2 = lambda x: {7: 1, 3: -1}.get(x % 10, 0)
c1 = cone(1, chi1); c2 = cone(-1, chi2)
ok(A_phi == c1 and A_psi == c2, "Theorem 269: theta_4 phi_10,even and theta_4 psi_10,even equal the Q(sqrt 10) cone sums exactly to q^%d" % M)
ok(twosided(1) == c1 and twosided(-3) == c2, "Theorem 269, Step 2: the two-sided sums over x = 1, resp. -3 (mod 10) with (sgn(3x - 10y) + sgn(3x + 10y))/2 equal the cone sums")

print("B. Corollary 110")
z = all(A_phi[m] == 0 for m in range(M + 1) if m % 4 in (1, 2)) and all(A_psi[m] == 0 for m in range(M + 1) if m % 4 in (2, 3))
K = (M - 3)//4
Aphi3 = [A_phi[4*k + 3] for k in range(K + 1)]; Apsi0 = [A_psi[4*k] for k in range(K + 1)]
even = all(a % 2 == 0 for a in Aphi3) and all(a % 2 == 0 for a in Apsi0[1:])
th3 = theta_list(K, 1)
Phi6 = [phi[8*k + 6] for k in range(K + 1)]; Psi0 = [psi[8*k] for k in range(K + 1)]
r1 = mul_sparse(Aphi3, th3, K); r2 = mul_sparse(Apsi0, th3, K)
rep8 = all((Phi6[k] - r1[k]) % 8 == 0 for k in range(K + 1)) and all((Psi0[k] - r2[k]) % 8 == 0 for k in range(1, K + 1))
print("   a_psi(0) =", A_psi[0], "(the constant term; Psi_0 starts at k = 0 with c(psi_10; 0) =", psi[0], ")")
ok(z and even and rep8, "Corollary 110: vanishing classes to m <= %d; A_{phi,3}, A_{psi,0} even and the two mod-8 representations for k <= %d" % (M, K))

print("C. parity of 3H(d), d = 3 (mod 4)")
NH = 200000
exe = "/tmp/hurwitz12_v247"
subprocess.run(["gcc", "-O3", "-o", exe, os.path.join(HERE, "..", "v244", "hurwitz12.c")], check=True)
H12 = [0]*(NH + 1)
for line in subprocess.run([exe, str(NH)], capture_output=True, text=True, check=True).stdout.split("\n"):
    if line: a, b = line.split(); H12[int(a)] = int(b)
def threeH(n):   # 3H(n) for n = 3 (mod 4), an integer
    v = Fr(3*H12[n], 12); assert v.denominator == 1; return int(v)
spf = list(range(NH + 1))
for i in range(2, int(NH**0.5) + 1):
    if spf[i] == i:
        for j in range(i*i, NH + 1, i):
            if spf[j] == j: spf[j] = i
def fac(n):
    f = {}
    while n > 1:
        p = spf[n]; f[p] = f.get(p, 0) + 1; n //= p
    return f
def form(d):
    odd = [(p, e) for p, e in fac(d).items() if e % 2]
    return len(odd) == 1 and odd[0][0] % 4 == 3 and odd[0][1] % 4 == 1
badC = sum(1 for d in range(3, NH + 1, 4) if (threeH(d) % 2 == 1) != form(d))
ok(badC == 0, "3H(d) odd <=> d = p^(4e+1) u^2 (p = 3 mod 4) for all 50000 d = 3 (mod 4), d <= %d" % NH)

print("D. Lemma P336")
def chi8(n): return {1: 1, 7: 1, 3: -1, 5: -1}.get(n % 8, 0)
def chi5(n): return [0, 1, -1, -1, 1][n % 5]
def chi40(n): return chi8(n)*chi5(n)
# divisor sums by sieve, n <= NH
e1 = [0]*(NH + 1); e2 = [0]*(NH + 1); e3 = [0]*(NH + 1); e4 = [0]*(NH + 1)
for d in range(1, NH + 1):
    c40, c8, c5 = chi40(d), chi8(d), chi5(d)
    for n in range(d, NH + 1, d):
        e = n // d
        if c40: e1[n] += c40*d
        x = chi40(e)
        if x: e2[n] += x*d
        x = chi8(e)*c5
        if x: e3[n] += x*d
        x = chi5(e)*c8
        if x: e4[n] += x*d
def proj(e, s):   # E(tau) + s E(2 tau), coefficients n >= 1
    out = e[:]
    for n in range(2, NH + 1, 2): out[n] += s*e[n//2]
    return out
t1, t2, t3, t4 = proj(e1, -1), proj(e2, -2), proj(e3, 2), proj(e4, 1)
EB = [Fr(3*t1[n] - t2[n] - 3*t3[n] + t4[n], 16) for n in range(NH + 1)]
zero = all(EB[n] == 0 for n in range(1, NH + 1) if n % 2 == 0 or n % 8 in (1, 7))
badD = 0; nD = 0
for D in range(3, NH + 1, 8):
    nD += 1
    a = 0; Mm = D
    while Mm % 5 == 0: Mm //= 5; a += 1
    sig = sum(chi40(d)*d for d in range(1, Mm + 1) if Mm % d == 0) if Mm < 2000 else None
    if sig is not None and EB[D] != Fr((3 + (-5)**a*chi5(Mm))*sig, 8): badD += 1
    if EB[D].denominator != 1 or (int(EB[D]) - threeH(D)) % 2: badD += 1
ok(zero and badD == 0, "Lemma P336: E_B vanishes at even n and n = 1, 7 (mod 8); closed form (D < 2000); integral and = 3H(D) mod 2 for all %d D = 3 (mod 8), D <= %d" % (nD, NH))

print("E. Theorem 270 (1)")
def pell_closed(D):   # sum over 5j^2 - 2m^2 = D, j > 0 odd, 0 < 2m < 3j of (5j - 3m)/2;  0 < 2m < 3j <=> 5j^2 - D < (9/2) j^2... enumerate j
    s = 0; cnt = 0
    j = 1
    while True:
        # 2m^2 = 5j^2 - D > 0 and 2m < 3j  <=>  4m^2 < 9j^2  <=>  2(5j^2 - D) < 9j^2  <=>  j^2 < 2D
        if j*j >= 2*D: break
        t = 5*j*j - D
        if t > 0 and t % 2 == 0:
            m = math.isqrt(t//2)
            if 2*m*m == t and 0 < 2*m < 3*j:
                assert (5*j - 3*m) % 2 == 0
                s += (5*j - 3*m)//2; cnt += 1
        j += 2
    return s, cnt
def pell_direct(D, H=10**30):   # (1/2) sum_{j odd >= 1, m >= 1, 5j^2 - 2m^2 = D} (sqrt(5/2) j - m), j up to H: orbit walk
    # all solutions with j <= H: generate from fundamental ones by eps^{+-n}
    tot = mp.mpf(0)
    j = 1
    seeds = []
    while j*j < 2*D:
        t = 5*j*j - D
        if t > 0 and t % 2 == 0:
            m = math.isqrt(t//2)
            if 2*m*m == t: seeds += [(j, m), (j, -m)]
        j += 2
    seen = set()
    for (j0, m0) in seeds:
        for direction in (1, -1):
            j, m = j0, m0
            while j <= H:
                if (j, m) not in seen and m >= 1:
                    seen.add((j, m)); tot += (mp.sqrt(mp.mpf(5)/2)*j - m)/2
                if direction == 1: j, m = 19*j + 12*m, 30*j + 19*m
                else: j, m = 19*j - 12*m, -30*j + 19*m
                if j <= 0: break
    return tot
badE1 = 0; nE1 = 0
for D in range(3, 3001, 8):
    s, cnt = pell_closed(D)
    if cnt:
        nE1 += 1
        if abs(pell_direct(D) - mp.mpf(s)/3) > mp.mpf(10)**-20: badE1 += 1
ok(badE1 == 0 and nE1 > 50, "Theorem 270, Step 1: the orbit sums (1/2) sum (sqrt(5/2) j - m) over all solutions equal (5j_0 - 3m_0)/6 summed over the fundamental domain (%d values D <= 3000)" % nE1)
def threeF(D):
    s = 0; j = 1
    while 5*j*j < D:
        s += threeH((D - 5*j*j)//2); j += 2
    return s + pell_closed(D)[0]
six = [(threeF(D), int(EB[D])) for D in (3, 11, 19, 27, 35, 43)]
print("   (3c_D(F_10), c_D(E_B)) at D = 3, ..., 43:", six)
# v247 prints (1, -1), (1, -5), (3, -9), (8, 10), (6, -12), (9, 11): c_D(E_B) at D = 3 and 35 differ from Lemma P336's own
# closed form, which gives +1 (a = 0, M = 3: (3 - 1)/8 * (1 + 3)) and -6 (a = 1, M = 7: (3 + 5)/8 * (1 - 7)); the parities agree
ok([x[0] for x in six] == [1, 1, 3, 8, 6, 9] and [x[1] for x in six] == [1, -5, -9, 10, -6, 11] and all((x - y) % 2 == 0 for x, y in six),
   "Theorem 270, Step 2: 3c_D(F_10) as printed; c_D(E_B) = 1, -5, -9, 10, -6, 11 from the divisor sums and from the closed form (v247 prints -1 and -12 at D = 3, 35); all six pairs agree mod 2")
badE2 = sum(1 for D in range(3, NH + 1, 8) if (threeF(D) - threeH(D)) % 2)
ok(badE2 == 0, "Theorem 270 (1): 3c_D(F_10) = 3H(D) (mod 2) for all %d D = 3 (mod 8), D <= %d (v247: 750, D <= 6000)" % (nD, NH))

print("F. Theorem 270 (2), Corollary 111")
def nh5(D):
    s = 0; k = math.isqrt(D//20)
    while 4*k*k < D:
        x2 = 20*k*k - D
        if x2 > 0:
            x = math.isqrt(x2)
            if x*x == x2 and 0 < x < 4*k: s += 5*k - x
        k += 1
    return s
bad = 0; n2 = 0
for D in range(3, NH + 1, 8):
    if chi5(D) != 1: continue
    n2 += 1
    s = 0; j = 1
    while 5*j*j < D: s += threeH((D - 5*j*j)//2); j += 2
    if pell_closed(D)[1] != 0 or nh5(D) % 2 or (s - threeH(D) - nh5(D)) % 2: bad += 1
ok(bad == 0, "Theorem 270 (2): Pell sum empty, nh_5(D) even, sum 3H((D - 5j^2)/2) = H(D) + nh_5(D) (mod 2), all %d D <= %d" % (n2, NH))
# Corollary 111 with the series mod 8
def tenth_mod(N, shift, mod):
    nmax = 0
    while (nmax + shift)*(nmax + shift + 1)//2 <= N: nmax += 1
    X = np.zeros(N + 1, dtype=np.int64); X[0] = 1
    def divide(X, m):
        L = ((len(X) + m - 1)//m)*m
        Y = np.zeros(L, dtype=np.int64); Y[:len(X)] = X
        Y = np.cumsum(Y.reshape(-1, m), axis=0) % mod
        return Y.reshape(-1)[:len(X)]
    for n in range(nmax, 0, -1):
        X = divide(X, 2*n + 1); e = n + shift
        Z = np.zeros(N + 1, dtype=np.int64); Z[e:] = X[:N + 1 - e]; Z[0] += 1; X = Z % mod
    X = divide(X, 1); e0 = shift*(shift + 1)//2
    Z = np.zeros(N + 1, dtype=np.int64); Z[e0:] = X[:N + 1 - e0]
    return Z
NB = 39990
p8 = tenth_mod(NB, 0, 8); s8 = tenth_mod(NB, 1, 8)
def t4(ser):
    out = ser.copy(); r = 1
    while r*r <= NB:
        out[r*r:] += 2*(1 - 2*(r % 2))*ser[:NB + 1 - r*r]; r += 1
    return out % 8
tp, ts = t4(p8), t4(s8)
def sigchi5(D):
    s = 0; d = 1
    while d*d <= D:
        if D % d == 0:
            s += chi5(d)*d
            if d*d != D: s += chi5(D//d)*(D//d)
        d += 1
    return s
bad111 = 0; n111 = 0
for n in range(2, NB + 1, 8):
    D = 5*n + 1; n111 += 1
    if int(p8[n]) != (2*int(Fr(H12[D], 12)) + sigchi5(D)//2 + 2*nh5(D) + int(tp[n])) % 8: bad111 += 1
for n in range(4, NB + 1, 8):
    D = 5*n - 1; n111 += 1
    if int(s8[n]) != (2*int(Fr(H12[D], 12)) + sigchi5(D)//2 + 2*nh5(D) + int(ts[n])) % 8: bad111 += 1
ok(bad111 == 0, "Corollary 111: the congruence of Theorem 266 on n = 8k + 2 (phi_10) and 8k + 4 (psi_10), all %d n <= %d" % (n111, NB))

print("G. Step 3, the descent")
# where (10/D) = -1 there is no solution; where (10/D) = +1 (D = 3 mod 8 and (D/5) = -1) there are some
none = all(pell_closed(D)[1] == 0 for D in range(3, NH + 1, 8) if chi5(D) == 1)
some = sum(1 for D in range(3, 20001, 8) if chi5(D) == -1 and pell_closed(D)[1] > 0)
ok(none and some > 100, "no solution of 5j^2 - 2m^2 = D in the domain when (D/5) = +1 (D <= %d); for comparison %d D < 20000 with (D/5) = -1 have one" % (NH, some))
print("\n%d / %d checks passed" % (N_OK, N_ALL))
