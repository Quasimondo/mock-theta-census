"""Independent check of addendum v245 (Claude Opus, 20 Dec 2026). Own code; nothing from proof_tenth_order.py, no
sympy. Hurwitz class numbers from psi_star/v244/hurwitz12.c (my form count), compiled here.

A. Lemma P332: phi_10, psi_10 from their definitions (Horner form, exact integers) to q^4000; theta_4 phi_10 and
   theta_4 psi_10 against Choi's double sums over (a, b) and against the norm-cone sums over (x, y), all enumerated.
B. Theorem 264 and Corollary 107: c(f; n) mod 4 against the classification from the factorisation of M(n) for
   n <= 40000 (series mod 8 with numpy), and the two corollaries on the same range.
C. Theorem 265: all ten 8-dissection product identities exactly to q^1000 (coefficients of phi_10, psi_10 to
   q^8007); and as a control, the three mock components of each are not of the same product form.
   Corollary 108 (1)-(4) as congruences to q^5000.
D. Lemma P333 exactly for every D = 3 (mod 4), (D/5) = +1, D <= 200000; the Eisenstein side computed from divisors.
E. Theorem 266 for every n with D <= 200000 (both functions); the two parity facts of its proof
   (H(D) odd iff D = p^(4e+1) u^2 iff #{(k, x)} odd, for D = 7 mod 8); Observation M101 (2) on the same range.
F. Observation M101 (1): both Q(sqrt 10) cone sums exactly to q^1000, and the vanishing classes.
G. The progressions of Corollary 108 (1), the inert-prime case of (3), and #{(k, x)} = N_+(D) exactly.
"""
import os, math, subprocess
from fractions import Fraction as Fr
import numpy as np
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
HERE = os.path.dirname(os.path.abspath(__file__))

def tenth_exact(N, shift):
    """phi_10 (shift 0) or psi_10 (shift 1) to q^N, exact: sum_n q^{(n+s)(n+s+1)/2} / (q; q^2)_{n+1}, by Horner"""
    # term_n / term_{n-1} = q^{n+s} / (1 - q^{2n+1});  term_0 = q^{s(s+1)/2} / (1 - q)
    nmax = 0
    while (nmax + shift) * (nmax + shift + 1) // 2 <= N: nmax += 1
    X = [1] + [0]*N
    for n in range(nmax, 0, -1):
        # X <- 1 + q^{n+s} X / (1 - q^{2n+1})
        m = 2*n + 1
        for j in range(m, N + 1): X[j] += X[j - m]
        e = n + shift
        X = [1] + [0]*(e - 1) + X[:N + 1 - e] if e >= 1 else X
        if e == 0: X[0] += 1
    for j in range(1, N + 1): X[j] += X[j - 1]          # / (1 - q)
    e0 = shift * (shift + 1) // 2
    return [0]*e0 + X[:N + 1 - e0]
def tenth_mod(N, shift, mod):
    nmax = 0
    while (nmax + shift) * (nmax + shift + 1) // 2 <= N: nmax += 1
    X = np.zeros(N + 1, dtype=np.int64); X[0] = 1
    def divide(X, m):   # X / (1 - q^m): cumulative sums along each residue class
        L = ((len(X) + m - 1) // m) * m
        Y = np.zeros(L, dtype=np.int64); Y[:len(X)] = X
        Y = np.cumsum(Y.reshape(-1, m), axis=0) % mod
        return Y.reshape(-1)[:len(X)]
    for n in range(nmax, 0, -1):
        X = divide(X, 2*n + 1)
        e = n + shift
        Z = np.zeros(N + 1, dtype=np.int64); Z[e:] = X[:N + 1 - e]; Z[0] += 1
        X = Z % mod
    X = divide(X, 1)
    e0 = shift * (shift + 1) // 2
    Z = np.zeros(N + 1, dtype=np.int64); Z[e0:] = X[:N + 1 - e0]
    return Z
def mul(a, b, N):
    c = [0]*(N + 1)
    for i, x in enumerate(a[:N + 1]):
        if x:
            for j in range(0, N + 1 - i):
                y = b[j]
                if y: c[i + j] += x*y
    return c
def inv(a, N):
    b = [0]*(N + 1); b[0] = 1
    assert a[0] == 1
    for n in range(1, N + 1):
        s = 0
        for k in range(1, n + 1):
            if a[k]: s += a[k] * b[n - k]
        b[n] = -s
    return b
def theta(N, sign, step=1):   # sum_k sign^k q^{step k^2}
    t = [0]*(N + 1)
    k = 0
    while step*k*k <= N:
        t[step*k*k] += 1 if k == 0 else 2 * sign**k; k += 1
    return t
def psi_ser(N, step=1):   # sum_j q^{step j(j+1)/2}
    t = [0]*(N + 1); j = 0
    while step*j*(j+1)//2 <= N: t[step*j*(j+1)//2] += 1; j += 1
    return t

print("A. Lemma P332")
NA = 4000
phi = tenth_exact(NA, 0); psi = tenth_exact(NA, 1)
th4 = theta(NA, -1)
tphi = mul(th4, phi, NA); tpsi = mul(th4, psi, NA)
def choi(lin):   # (sum_{a,b>=0} - sum_{a,b<0}) (-1)^{a+b} q^{a^2+3ab+b^2+lin(a+b)}
    out = [0]*(NA + 1); R = int(math.isqrt(NA)) + 5
    for a in range(-2*R, 2*R):
        for b in range(-2*R, 2*R):
            if (a >= 0 and b >= 0) or (a < 0 and b < 0):
                e = a*a + 3*a*b + b*b + lin*(a + b)
                if 0 <= e <= NA:
                    out[e] += (1 if a >= 0 else -1) * (1 - 2*((a + b) % 2))
    return out
def cone(sgnM):   # sum over x^2 - 5y^2 = 4(5n + sgnM), x > 0, |5y| < x of (-1)^floor(x/5)
    out = [0]*(NA + 1)
    for x in range(1, int(math.isqrt(5*(5*NA + 1))) + 10):   # |5y| < x  =>  x^2 - 5y^2 > 4x^2/5
        for y in range(-(x // 5) - 1, x // 5 + 2):
            if abs(5*y) < x:
                v = x*x - 5*y*y
                if v > 0 and v % 4 == 0 and (v // 4 - sgnM) % 5 == 0:
                    n = (v // 4 - sgnM) // 5
                    if 0 <= n <= NA: out[n] += 1 - 2*((x // 5) % 2)
    return out
c1 = choi(1); c2 = [0] + choi(2)[:NA]
ok(tphi == c1 and tphi == cone(1), "P332: theta_4 phi_10 = Choi's double sum = the norm-cone sum, to q^%d" % NA)
ok(tpsi == c2 and tpsi == cone(-1), "P332: theta_4 psi_10 = q * Choi's double sum = the norm-cone sum, to q^%d" % NA)

print("B. Theorem 264, Corollary 107")
NB = 40000
phi8 = tenth_mod(NB, 0, 8); psi8 = tenth_mod(NB, 1, 8)
ok(all(int(phi8[i]) == phi[i] % 8 for i in range(NA + 1)) and all(int(psi8[i]) == psi[i] % 8 for i in range(NA + 1)),
   "the mod-8 series agree with the exact ones to q^%d" % NA)
SP = 5*NB + 10
spf = list(range(SP + 1))
for i in range(2, int(SP**0.5) + 1):
    if spf[i] == i:
        for j in range(i*i, SP + 1, i):
            if spf[j] == j: spf[j] = i
def fac(n):
    f = {}
    while n > 1:
        p = spf[n]; f[p] = f.get(p, 0) + 1; n //= p
    return f
def chi4(m): return 1 if m % 4 == 1 else -1
def predict(M):
    s = math.isqrt(M)
    if s*s == M:
        so = s
        while so % 2 == 0: so //= 2
        return ((1 - 2*((2*s // 5) % 2)) * chi4(so)) % 4
    f = fac(M); f.pop(2, None)
    oddexp = [p for p, e in f.items() if e % 2]
    if len(oddexp) == 1 and oddexp[0] % 4 == 3 and f[oddexp[0]] % 4 == 1: return 2
    return 0
bad = {'phi': 0, 'psi': 0}; c107 = 0
for n in range(0, NB + 1):
    for name, ser, M in (('phi', phi8, 5*n + 1), ('psi', psi8, 5*n - 1)):
        if M < 1: continue
        c = int(ser[n]) % 4
        if c != predict(M): bad[name] += 1
        # Corollary 107
        f = fac(M); f.pop(2, None)
        if any(p % 4 == 1 and p != 5 and e == 1 for p, e in f.items()) or any(p % 4 == 3 and e == 3 for p, e in f.items()) \
           or len([p for p, e in f.items() if e % 2]) >= 2:
            c107 += c != 0
print("   mismatches:", bad)
ok(bad['phi'] == 0 and bad['psi'] == 0, "Theorem 264: c(phi_10; n), c(psi_10; n) mod 4 as classified, all n <= %d" % NB)
ok(c107 == 0, "Corollary 107 (1), (2): c = 0 mod 4 in all the stated cases, n <= %d" % NB)

print("C. Theorem 265, Corollary 108")
K = 1000
NC = 8*K + 7
phiC = tenth_exact(NC, 0); psiC = tenth_exact(NC, 1)
def comp(ser, r): return [ser[8*k + r] for k in range(K + 1)]
th3 = theta(K, 1); th4K = theta(K, -1); th3_2 = theta(K, 1, 2)
ps1 = psi_ser(K); ps2 = psi_ser(K, 2); ps4 = psi_ser(K, 4)
inv_th4sq = inv(mul(th4K, th4K, K), K)
def prodser(res, mod, N):   # prod over n = res (mod) of (1 - q^n), n >= 1
    p = [1] + [0]*N
    for n in range(1, N + 1):
        if n % mod in res:
            for j in range(N, n - 1, -1): p[j] -= p[j - n]
    return p
P1 = prodser({2, 3, 0}, 5, K); P2 = prodser({1, 4, 0}, 5, K)
pref = {
    0: mul(mul(th3, th3, K), inv_th4sq, K),
    2: [2*x for x in mul(mul(ps2, th3, K), inv_th4sq, K)],
    4: [4*x for x in mul(mul(ps2, ps2, K), inv_th4sq, K)],
    1: [2*x for x in mul(mul(ps1, th3_2, K), inv_th4sq, K)],
    5: [4*x for x in mul(mul(ps1, ps4, K), inv_th4sq, K)],
}
bad = []
for r, pr in pref.items():
    if comp(phiC, r) != mul(pr, P1, K): bad.append(('Phi', r))
for (r, base) in ((2, 0), (4, 2), (6, 4), (3, 1), (7, 5)):
    if comp(psiC, r) != mul(pref[base], P2, K): bad.append(('Psi', r))
ok(not bad, "Theorem 265: all ten product identities (Phi_0,1,2,4,5 and Psi_2,3,4,6,7) exactly to q^%d %s" % (K, bad))
# control: the mock components are not divisible in Z[[q]] by the products in the same way (quotient by P is not
# of the prefactor forms): just check they differ from every one of the five forms
ctrl = all(comp(phiC, r) != mul(pr, P1, K) for r in (3, 6, 7) for pr in pref.values()) and \
       all(comp(psiC, r) != mul(pr, P2, K) for r in (0, 1, 5) for pr in pref.values())
ok(ctrl, "control: the components Phi_3, Phi_6, Phi_7, Psi_0, Psi_1, Psi_5 match none of the five product forms")
K8 = 5000
ph = tenth_mod(8*K8 + 7, 0, 8); ps = tenth_mod(8*K8 + 7, 1, 8)
def comp8(ser, r): return [int(ser[8*k + r]) % 8 for k in range(K8 + 1)]
def sermod(a, m): return [x % m for x in a]
def mul8(a, b, N):
    A = np.array(a[:N + 1], dtype=np.int64) % 8; B = np.array(b[:N + 1], dtype=np.int64) % 8
    return [int(x) % 8 for x in np.convolve(A, B)[:N + 1]]
P1b = prodser({2, 3, 0}, 5, K8); P2b = prodser({1, 4, 0}, 5, K8)
th3b = theta(K8, 1); ps1b = psi_ser(K8); ps2b = psi_ser(K8, 2); ps4b = psi_ser(K8, 4)
c108 = []
c108.append(comp8(ph, 0) == sermod(P1b, 8) and comp8(ps, 2) == sermod(P2b, 8))
c108.append(comp8(ph, 2) == mul8([2*x for x in mul8(th3b, ps2b, K8)], P1b, K8) and comp8(ps, 4) == mul8([2*x for x in mul8(th3b, ps2b, K8)], P2b, K8))
c108.append(comp8(ph, 4) == mul8([4*x for x in ps4b], P1b, K8) and comp8(ps, 6) == mul8([4*x for x in ps4b], P2b, K8))
c108.append(comp8(ph, 5) == mul8([4*x for x in mul8(ps1b, ps4b, K8)], P1b, K8) and comp8(ps, 7) == mul8([4*x for x in mul8(ps1b, ps4b, K8)], P2b, K8))
# (1): zero mod 8 off the squares; (3): the representation counts
z1 = all(comp8(ph, 0)[k] == 0 for k in range(K8 + 1) if math.isqrt(40*k + 1)**2 != 40*k + 1) and \
     all(comp8(ps, 2)[k] == 0 for k in range(K8 + 1) if math.isqrt(40*k + 9)**2 != 40*k + 9)
def rep(Nv):
    cnt = 0; a = 1
    while a*a < Nv:
        b2 = Nv - a*a
        if b2 % 5 == 0:
            b = math.isqrt(b2 // 5)
            if b > 0 and b*b*5 == b2 and b % 2 == 0: cnt += 1
        a += 2
    return cnt
z3 = all(comp8(ph, 4)[k] == (4*rep(40*k + 21)) % 8 for k in range(1001)) and all(comp8(ps, 6)[k] == (4*rep(40*k + 29)) % 8 for k in range(1001))
ok(all(c108) and z1 and z3, "Corollary 108 (1)-(4) as congruences mod 8 to q^%d; the zeros off the squares; the counts of (3) for k <= 1000 %s" % (K8, c108))

print("D. Lemma P333")
NH = 200000
exe = "/tmp/hurwitz12_v245"
subprocess.run(["gcc", "-O3", "-o", exe, os.path.join(HERE, "..", "v244", "hurwitz12.c")], check=True)
H12 = [0]*(NH + 1)
for line in subprocess.run([exe, str(NH)], capture_output=True, text=True, check=True).stdout.split("\n"):
    if line: a, b = line.split(); H12[int(a)] = int(b)
def H(n): return Fr(0) if n < 0 else (Fr(-1, 12) if n == 0 else Fr(H12[n], 12))
def leg5(d): return [0, 1, -1, -1, 1][d % 5]
def sigchi(D):
    s = 0; d = 1
    while d*d <= D:
        if D % d == 0:
            s += leg5(d)*d
            if d*d != D: s += leg5(D // d)*(D // d)
        d += 1
    return s
def nh5(D):   # sum over 20k^2 - x^2 = D, k > 0, 0 < x < 4k of (5k - x);  0 < x < 4k  <=>  D/20 < k^2 < D/4
    s = 0; cnt = 0
    k = math.isqrt(D // 20)
    while 4*k*k < D:
        x2 = 20*k*k - D
        if x2 > 0:
            x = math.isqrt(x2)
            if x*x == x2 and 0 < x < 4*k: s += 5*k - x; cnt += 1
        k += 1
    return s, cnt
assert nh5(11) == (2, 1) and nh5(31) == (3, 1)   # 20 - 9 = 11 (k=1, x=3); 80 - 49 = 31 (k=2, x=7)

badP = 0; nP = 0
for D in range(3, NH + 1, 4):
    if leg5(D) != 1: continue
    nP += 1
    lhs = Fr(0); y = 0
    while 5*y*y <= D:
        lhs += (1 if y == 0 else 2) * (1 - 2*(y % 2)) * H(D - 5*y*y); y += 1
    lhs += nh5(D)[0]
    if lhs != Fr(sigchi(D), 4): badP += 1
ok(badP == 0, "Lemma P333 exactly for all %d D = 3 (mod 4), (D/5) = +1, D <= %d (%d mismatches)" % (nP, NH, badP))
# control: the identity is specific to (D/5) = +1
ctl = sum(1 for D in range(3, 4000, 4) if leg5(D) == -1 and
          sum((1 if y == 0 else 2)*(1 - 2*(y % 2))*H(D - 5*y*y) for y in range(0, math.isqrt(D//5) + 1)) + nh5(D)[0] != Fr(sigchi(D), 4))
ok(ctl > 100, "control: at (D/5) = -1 the same identity fails (%d of 500 D < 4000)" % ctl)

print("E. Theorem 266, its parity steps, Observation M101 (2)")
def theta4_times(ser, N):   # (theta_4 f) mod 8, coefficients 0..N
    out = np.array(ser[:N + 1], dtype=np.int64).copy(); r = 1
    while r*r <= N:
        out[r*r:] += 2*(1 - 2*(r % 2)) * np.array(ser[:N + 1 - r*r], dtype=np.int64); r += 1
    return out % 8
tphi8 = theta4_times(phi8, NB); tpsi8 = theta4_times(psi8, NB)
ok(all(int(tphi8[i]) == tphi[i] % 8 for i in range(NA + 1)) and all(int(tpsi8[i]) == tpsi[i] % 8 for i in range(NA + 1)),
   "theta_4 f mod 8 agrees with the exact products to q^%d" % NA)
def form_p4e1(D):   # D odd = p^(4e+1) u^2, p = 3 mod 4, p not dividing u
    f = fac(D); odd = [(p, e) for p, e in f.items() if e % 2]
    return len(odd) == 1 and odd[0][0] % 4 == 3 and odd[0][1] % 4 == 1
def rhs266(D, tf):
    h = H(D); assert h.denominator == 1
    sc = sigchi(D); assert sc % 2 == 0
    return (2*int(h) + sc // 2 + 2*nh5(D)[0] + tf) % 8
bad266 = {'phi': 0, 'psi': 0}; cnt266 = 0; par = 0; badM = 0; cntM = 0; bad_ext = 0; cnt_ext = 0
for n in range(0, NB + 1):
    for name, ser, tser, M, r7, r3 in (('phi', phi8, tphi8, 5*n + 1, 6, 2), ('psi', psi8, tpsi8, 5*n - 1, 0, 4)):
        if M < 3 or leg5(M) != 1: continue
        if n % 8 == r7 and n > 0:
            cnt266 += 1
            if int(ser[n]) != rhs266(M, int(tser[n])): bad266[name] += 1
            hodd = H(M).numerator % 2 == 1
            par += not (hodd == form_p4e1(M) == (nh5(M)[1] % 2 == 1) and (H(M) + nh5(M)[0]) % 2 == 0)
        if n % 8 == r3:
            cnt_ext += 1
            if int(ser[n]) != rhs266(M, int(tser[n])): bad_ext += 1
# M101 (2) as the parity identity, every D = 3 (mod 8), (D/5) = +1, D <= NH
for D in range(3, NH + 1, 8):
    if leg5(D) != 1: continue
    cntM += 1
    lhs = Fr(0); j = 1
    while 5*j*j < D:
        lhs += 3*H((D - 5*j*j)//2); j += 2
    assert lhs.denominator == 1
    if (int(lhs) - int(H(D)) - nh5(D)[0]) % 2: badM += 1
print("   mismatches:", bad266)
ok(bad266['phi'] == 0 and bad266['psi'] == 0, "Theorem 266 on all %d admissible n <= %d (D <= %d)" % (cnt266, NB, 5*NB + 1))
ok(par == 0, "proof of Theorem 266: H(D) odd <=> D = p^(4e+1)u^2 <=> #{(k, x)} odd, and H(D) + nh_5(D) even, on the same D")
ok(bad_ext == 0, "Observation M101 (2): the congruence also on n = 8k+2 (phi_10), 8k+4 (psi_10): %d values, %d mismatches" % (cnt_ext, bad_ext))
ok(badM == 0, "Observation M101 (2): the Hurwitz parity identity for all %d D = 3 (mod 8), (D/5) = +1, D <= %d" % (cntM, NH))

print("F. Observation M101 (1)")
Mx = 1000
def q10(sgn, chi):
    out = [0]*(Mx + 1)
    X = int(math.isqrt(10*(10*Mx + 1))) + 5
    for x in range(1, X):
        if chi(x) == 0: continue
        for y in range(-(3*x)//10 - 1, (3*x)//10 + 2):
            if abs(10*y) < 3*x:
                v = x*x - 10*y*y - sgn
                if v >= 0 and v % 10 == 0 and v // 10 <= Mx: out[v // 10] += (1 - 2*(y % 2)) * chi(x)
    return out
chi1 = lambda x: {1: 1, 9: -1}.get(x % 10, 0); chi2 = lambda x: {7: 1, 3: -1}.get(x % 10, 0)
th4M = theta(Mx, -1)
ev_phi = mul(th4M, [phi[2*m] for m in range(Mx + 1)], Mx); ev_psi = mul(th4M, [psi[2*m] for m in range(Mx + 1)], Mx)
ok(ev_phi == q10(1, chi1) and ev_psi == q10(-1, chi2), "Observation M101 (1): both Q(sqrt 10) identities exactly to q^%d" % Mx)
zero = all(ev_phi[m] == 0 for m in range(Mx + 1) if m % 4 in (1, 2)) and all(ev_psi[m] == 0 for m in range(Mx + 1) if m % 4 in (2, 3))
ok(zero, "theta_4 f_even vanishes on m = 1, 2 (mod 4) (phi_10) and m = 2, 3 (mod 4) (psi_10), m <= %d" % Mx)

print("G. Consequences stated in Corollary 108 (1), (3), and the count identity in the proof of Theorem 266")
prog = all(int(ph[24*n + 8]) == 0 for n in range((8*K8)//24 - 1)) and all(int(ps[24*n + 18]) == 0 for n in range((8*K8)//24 - 1))
nr = 0
for p in (3, 7, 11, 13, 17, 19, 23):
    nonres = {r for r in range(1, p)} - {x*x % p for x in range(1, p)}
    for a in range(0, 8*p, 8):
        if (5*a + 1) % p in nonres:
            nr += sum(int(ph[8*p*n + a]) != 0 for n in range((8*K8 - a)//(8*p)))
    for b in range(2, 8*p, 8):
        if (5*b - 1) % p in nonres:
            nr += sum(int(ps[8*p*n + b]) != 0 for n in range((8*K8 - b)//(8*p)))
def inert_odd(Nv):
    f = fac(Nv); return any(p % 20 in (11, 13, 17, 19) and e % 2 for p, e in f.items())
c3 = all(comp8(ph, 4)[k] == 0 for k in range(K8) if inert_odd(40*k + 21)) and all(comp8(ps, 6)[k] == 0 for k in range(K8) if inert_odd(40*k + 29))
ok(prog and nr == 0 and c3, "Corollary 108: c = 0 mod 8 on 24n+8, 24n+18, on the nonresidue progressions for p <= 23, and in the inert-prime case of (3)")
def Nplus(Mv):
    c = 0; y = 1
    while 25*y*y < 5*y*y + 4*Mv:       # 5y < x  <=>  25y^2 < x^2 = 4M + 5y^2
        x2 = 4*Mv + 5*y*y; x = math.isqrt(x2)
        if x*x == x2 and 5*y < x: c += 1
        y += 1
    return c
badN = sum(1 for D in range(7, NH + 1, 8) if leg5(D) == 1 and nh5(D)[1] != Nplus(D))
ok(badN == 0, "proof of Theorem 266: #{(k, x): 20k^2 - x^2 = D, 0 < x < 4k} = N_+(D) exactly for all D = 7 (mod 8), (D/5) = +1, D <= %d" % NH)

print("\n%d / %d checks passed" % (N_OK, N_ALL))
