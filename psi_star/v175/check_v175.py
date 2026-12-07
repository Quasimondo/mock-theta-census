"""Independent check of addendum v175, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from constants.py, module.py.
  1. Lemma P169 exactly: (a) T_0, the recurrence and the symmetry as Laurent polynomials in p (s <= 9, |k| <= 14);
     (b), (c) exactly in Z[zeta_N] (fmpz_poly mod the cyclotomic polynomial) for even N <= 24; the q-Lucas form of Remark 2 of §3.
  2. Theorem 172 as exact Laurent series (offset 70, below q^150): (a) for k = -5..4, (c) both identities, and (b) for all 45 pairs
     i + j <= 0, |i|, |j| <= 4: F(2i,2j) - (-1)^s T_s(-i; 1/q) F(0,0) lies in S, tested as consistency of a linear system over Q
     in the coefficients of A + B f0 + C f1 (A, B, C Laurent polynomials of degree |.| <= 30); control: T_s(-i+1) or the sign
     flipped must make the system inconsistent wherever that changes the polynomial. The examples F(-6,6), P_{-3,-1}, ...
  3. Theorem 173 numerically (complex128) at all primitive roots of even order N <= 16: (ii) from the definition of Xi, (iii),
     sum Xi = N^2, the values at -1 and i, |Xi_00(e(1/N))|, (v) for the sign twist.
  4. Theorem 174: d1243, F(4,6), F(2,4), d1151 at q = -e^{-t} from the double sums (float64 with log magnitudes, the method of
     my v174 check), the table of §4, identity (c) at these q, the limits after extrapolation.
  5. Observation M51 (a): T_s(k; conj zeta) mod a prime P = 1 mod N, at a primitive N-th root mod P, for all even N <= 120:
     nonzero mod P proves nonzero in Z[zeta_N]; the zeros found are those of Theorem 173 (iv) (1,890); the census members.
     (b): the free members of the relations (R1), (R2) on the box |i|, |j| <= 7 modulo 2^61 - 1 at q = 3, single sums set to 0.
"""
import math, cmath, json, collections, itertools
import numpy as np
from flint import fmpz_poly, fmpq_mat, fmpq, nmod_mat
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
# ---------------- Laurent polynomials in p as dicts
def lmul(a, b):
    r = collections.defaultdict(int)
    for i, x in a.items():
        for j, y in b.items(): r[i + j] += x*y
    return {k: v for k, v in r.items() if v}
def ladd(a, b, c=1):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + c*v
    return {k: v for k, v in r.items() if v}
GB = {}
def gbin(s, a):                                  # Gaussian binomial [s choose a]_p as dict
    if a < 0 or a > s: return {}
    if (s, a) in GB: return GB[(s, a)]
    if a == 0 or a == s: r = {0: 1}
    else: r = ladd(gbin(s - 1, a - 1), lmul({a: 1}, gbin(s - 1, a)))
    GB[(s, a)] = r; return r
def T(s, k):
    r = {}
    for l in range(-(abs(k) + s), abs(k) + s + 1):
        g = gbin(s, k - 2*l)
        if g: r = ladd(r, lmul({l*l: (-1)**(l % 2)}, g))
    return r
ok = all(T(0, k) == ({k*k//4: (-1)**((k//2) % 2)} if k % 2 == 0 else {}) for k in range(-14, 15))
for s in range(1, 10):
    for k in range(-14, 15):
        ok &= T(s, k) == ladd(T(s - 1, k - 1), lmul({k - 1: 1}, T(s - 1, k - 2)), -1) and T(s, s - k) == T(s, k)
report('1. Lemma P169 (a): T_0(k), T_s(k) = T_{s-1}(k-1) - p^{k-1} T_{s-1}(k-2), T_s(s-k) = T_s(k), exactly for s <= 9, |k| <= 14', ok)
# exact in Z[zeta_N]
def cyc_eval(d, N, h):                           # dict in p -> fmpz_poly mod Phi_N, p = x^h
    cy = fmpz_poly.cyclotomic(N); r = fmpz_poly(0)
    for e, c in d.items(): r += c*fmpz_poly([0]*((h*e) % N) + [1])
    return r % cy
ok = True; okc = True; okl = True
for N in range(2, 25, 2):
    h = N - 1                                   # p = conj(zeta) with zeta = x
    cy = fmpz_poly.cyclotomic(N)
    g = cyc_eval({l*l: (-1)**(l % 2) for l in range(N//2)}, N, h)
    for s in range(0, N + 2):
        Ts = [cyc_eval(T(s, k), N, h) for k in range(-N, 2*N)]
        ok &= all(Ts[k] == Ts[k + N] for k in range(2*N))
        H = cyc_eval(sum((collections.Counter(gbin(s, a)) for a in range(s + 1)), collections.Counter()), N, h)
        ok &= sum(Ts[N:2*N], fmpz_poly(0)) % cy == (g*H) % cy
    if N % 4 == 0:
        okc &= cyc_eval(T(N - 1, N//2), N, h) == 0 and cyc_eval(T(N - 1, N//2 - 1), N, h) == 0
    for s in range(0, N):                       # Remark 2 of §3: T_{s+N} = 2 T_s at p = conj zeta
        okl &= all(cyc_eval(T(s + N, k), N, h) == (2*cyc_eval(T(s, k), N, h)) % cy for k in range(0, N))
report('   Lemma P169 (b) T_s(k+N) = T_s(k), sum_k T_s(k) = g H_s; (c) T_{N-1}(N/2) = T_{N-1}(N/2-1) = 0 for 4 | N; Remark 2 of §3: T_{s+N} = 2 T_s; exactly in Z[zeta_N], even N <= 24', ok and okc and okl)
# ---------------- 2. Theorem 172 as Laurent series
OFF, P = 70, 260; L = OFF + P + 1                # coefficient index = exponent + OFF, valid for exponents < P
# 1/(-q)_m as fmpz_poly truncated at L + 40 (exponents >= 0)
TR = L + 40
invs = [fmpz_poly([1])]
for j in range(1, 60):
    f = invs[-1]; c = f.coeffs() + [0]*(TR - len(f.coeffs()))
    for k in range(j, TR): c[k] -= c[k - j]            # multiply by 1/(1 + q^j)
    invs.append(fmpz_poly(c[:TR]))
def ser_add(a, b, sh=0, c=1):                      # a + c q^sh b on the index array
    r = list(a)
    for k, v in enumerate(b):
        if v and 0 <= k + sh < len(r): r[k + sh] += c*v
    return r
def F(d, e, s1=1):
    """F(d, e) for the class (2, -1, 2; s1, +) as a list of coefficients of q^{k - OFF}, k < L."""
    S = [0]*L
    for m in range(60):
        for n in range(60):
            E2 = 2*m*m - 2*m*n + 2*n*n + d*m + e*n
            if E2 % 2: raise ValueError
            E = E2//2
            if E + OFF >= L: continue
            assert E + OFF >= 0
            pr = invs[m].mul_low(invs[n], L - (E + OFF)).coeffs()
            sg = (-1)**m if s1 < 0 and m % 2 else 1
            for k, v in enumerate(pr): S[E + OFF + k] += sg*int(v)
    return S
def Phi(e):
    S = [0]*L
    for n in range(60):
        E = n*n + e*n//2
        if E + OFF >= L: continue
        pr = invs[n].coeffs()[:L - (E + OFF)]
        for k, v in enumerate(pr): S[E + OFF + k] += int(v)
    return S
def qmul(poly, S):                                 # (Laurent polynomial dict in q) * series
    r = [0]*L
    for e, c in poly.items(): r = ser_add(r, S, e, c)
    return r
VALID = P - 70 + OFF                               # compare indices below this (shifts by up to 70 lose the top)
eq = lambda a, b: all(a[k] == b[k] for k in range(VALID))
FF = {}
def Fm(i, j):
    if (i, j) not in FF: FF[(i, j)] = F(2*i, 2*j)
    return FF[(i, j)]
PH = {e: Phi(e) for e in range(-20, 21, 2)}
ok = True
for k in range(-5, 5):
    lhs = ser_add(Fm(-k, k), Fm(-k - 2, k + 2), 1 + k)
    rhs = ser_add([2*x for x in PH[-2*k]], PH[2*k + 4], 1 + k, 2)
    ok &= eq(lhs, rhs)
okc = True
for i in range(-3, 4):
    co = collections.Counter({1 + i: 1}); co[0] -= 1                  # q^{1+i} - 1 (a dict literal would lose a term at i = -1)
    rhs = ser_add(qmul({k: v for k, v in co.items() if v}, Fm(i + 1, i + 2)), PH[2*i + 4], 0, 2)
    okc &= eq(Fm(i, i + 2), rhs)
rhs = qmul({7: 1, 5: -1, 4: -1, 2: 1}, Fm(2, 3))               # q^2 (q^3 - 1)(q^2 - 1) = q^7 - q^5 - q^4 + q^2
rhs = ser_add(rhs, qmul({0: -1, 3: -1}, Fm(1, 2)))
rhs = ser_add(ser_add(ser_add(rhs, PH[2], 0, 2), PH[4], 3, 2), PH[6], 5, 2)
okc &= eq(Fm(1, 1), rhs)
ctl = not eq(Fm(1, 1), ser_add(rhs, PH[6], 5, -2))
report('2. Theorem 172 (a) for k = -5..4 and (c): F(2i,2i+4) = (q^{1+i} - 1) F(2i+2,2i+4) + 2 Phi(2i+4) (i = -3..3) and the identity for d1243, as exact Laurent series (control without 2q^5 Phi(6) fails)', ok and okc and ctl)
# (b): membership in S by a linear system
f0, f1 = PH[0], PH[2]
DEG = 30
cols = []
for a in range(-DEG, DEG + 1):
    cols.append(qmul({a: 1}, [1 if k == OFF else 0 for k in range(L)])); cols.append(qmul({a: 1}, f0)); cols.append(qmul({a: 1}, f1))
ROWS = range(0, VALID)
PRb = 2**61 - 1                                    # ranks mod a large prime (consistency over Q implies it mod p)
Amat = nmod_mat([[cols[c][r] % PRb for c in range(len(cols))] for r in ROWS], PRb)
rA = Amat.rank()
def in_S(G):
    M = nmod_mat([[cols[c][r] % PRb for c in range(len(cols))] + [G[r] % PRb] for r in ROWS], PRb)
    return M.rank() == rA
def Tq(s, k, sign=1):                               # (-1)^s T_s(k; 1/q) as a dict in q
    return {-e: sign*(-1)**s*c for e, c in T(s, k).items()}
okb = True; ctlb = True; nctl = 0; pairs = [(i, j) for i in range(-4, 5) for j in range(-4, 5) if i + j <= 0]
for (i, j) in pairs:
    s = -(i + j); G = ser_add(Fm(i, j), qmul(Tq(s, -i), Fm(0, 0)), 0, -1)
    okb &= in_S(G)
    for alt in (Tq(s, -i + 1), Tq(s, -i, -1)):
        if alt != Tq(s, -i):
            nctl += 1; ctlb &= not in_S(ser_add(Fm(i, j), qmul(alt, Fm(0, 0)), 0, -1))
ex = {(-3, -1): {0: 1, -4: -1}, (-1, -1): {0: 1, -1: 1}, (-1, 0): {0: -1}, (-2, -2): {0: 1, -1: -1, -2: 2, -3: 1, -4: 1}}
okx = all(Tq(-(i + j), -i) == v for (i, j), v in ex.items())
okx &= eq(Fm(-1, 1), [2*x for x in f1]) and eq(Fm(-3, 3), ser_add([2*x for x in PH[6]], ser_add([2 if k == OFF else 0 for k in range(L)], f0, 0, -1), -2, 2))
print(f'    rank of the columns q^a, q^a f0, q^a f1 (|a| <= {DEG}): {rA} of {len(cols)}, rows {len(ROWS)}; controls applied: {nctl}')
report(f'   Theorem 172 (b): for all {len(pairs)} pairs, F(2i,2j) - (-1)^s T_s(-i; 1/q) F(0,0) is in S; every control (T_s(-i+1), or the sign) is not; the examples (F(-2,0): -1, F(-2,-2): 1 + q^-1, F(-6,-2): 1 - q^-4, F(-4,-4); F(-2,2) = 2 f1, F(-6,6) = 2 Phi(6) + 2q^-2 (2 - f0))',
       okb and ctlb and okx and nctl > 50)
# ---------------- 3. Theorem 173 numerically
def Tnum(s, k, p): return sum(c*p**e for e, c in T(s, k).items())
def Xi(h, N, d, e, s1=1):
    z = cmath.exp(2j*math.pi*h/N); x = 2**(-1/N); v = [1]
    for c in range(1, N): v.append(v[-1]*x/(1 + z**c*x))
    return sum(s1**c1*z**((c1*c1 - c1*c2 + c2*c2) + (d*c1 + e*c2)//2)*v[c1]*v[c2] for c1 in range(N) for c2 in range(N))
w2 = w3 = w4 = w5 = 0
for N in range(2, 17, 2):
    x = 2**(-1/N)
    for h in [h for h in range(1, N) if math.gcd(h, N) == 1]:
        z = cmath.exp(2j*math.pi*h/N); p = 1/z; X0 = Xi(h, N, 0, 0); tot = 0
        for i in range(N):
            for j in range(N):
                s = (-(i + j)) % N; X = Xi(h, N, 2*i, 2*j); tot += X
                w2 = max(w2, abs(X - (-x)**s*Tnum(s, -i, p)*X0)/abs(X0))
                w5 = max(w5, abs(Xi(h, N, 2*i, 2*j, -1) - Xi(h, N, 2*i + N, 2*j))/abs(X0))
        g = sum((-1)**l*p**(l*l) for l in range(N//2))
        Hs = [sum(Tnum(0, 0, p)*0 + sum(c*p**e for e, c in gbin(s, a).items()) for a in range(s + 1)) for s in range(N)]
        w3 = max(w3, abs(X0 - N*N/(g*sum((-x)**s*Hs[s] for s in range(N))))/abs(X0)); w4 = max(w4, abs(tot - N*N)/N**2)
xi4 = 2**(-0.25)
ok = w2 < 1e-10 and w3 < 1e-11 and w4 < 1e-10 and w5 < 1e-11
ok &= abs(Xi(1, 2, 0, 0) - 4/(1 - 2**0.5)) < 1e-12 and abs(Xi(1, 4, 0, 0) - 16/((1 + 1j)*(1 - 2*xi4 + (3 - 1j)*xi4**2 - (2 - 2j)*xi4**3))) < 1e-11
ok &= abs(Xi(1, 4, 0, 0) - (-6.2838 - 19.8568j)) < 1e-4
mods = [abs(Xi(1, N, 0, 0)) for N in range(2, 13, 2)]
ok &= all(abs(a - b) < 1e-3 for a, b in zip(mods, (9.657, 20.827, 32.090, 43.377, 54.674, 65.977)))
print(f'    defects: (ii) {w2:.0e}, (iii) {w3:.0e}, sum Xi = N^2 {w4:.0e}, (v) {w5:.0e}; |Xi_00(e(1/N))| = {[round(m, 3) for m in mods]}')
report('3. Theorem 173 (ii), (iii), sum Xi = N^2 and (v) at all primitive roots of even order N <= 16; Xi_00(-1) = 4/(1 - sqrt 2), Xi_00(i) in closed form; the moduli of §5 (c)', ok)
# ---------------- 4. Theorem 174
def dsum_m1(t, members):
    """F(d, e) for (2, -1, 2; +, +) at q = -e^{-t}, divided by nothing; returns values and E2 (log scale handled by a shift)."""
    mm = int((0.35 + math.sqrt(400*t))/t) + 20
    j = np.arange(1, mm + 1)                          # (-q)_j with q = -e^{-t}: 1 + q^j = 1 + (-1)^j e^{-tj}
    lp = np.concatenate([[0], np.cumsum(np.log(1 + (-1.0)**j*np.exp(-t*j)))])
    m = np.arange(mm)[:, None]; n = np.arange(mm)[None, :]
    Q = m*m - m*n + n*n
    base = -t*Q - lp[:mm][:, None] - lp[:mm][None, :]
    sh = base.max(); W = np.exp(base - sh)
    out = []
    for (d, e) in members:
        Ex = Q + (d*m + e*n)//2
        out.append((W*np.where(Ex % 2, -1.0, 1.0)*np.exp(-t*(d*m + e*n)/2)).sum())
    E2 = (W*np.where(Q % 2, -1.0, 1.0))[::2, ::2].sum()
    return out, E2, sh
def phi_m1(t, e, sh):
    n = np.arange(int((0.25 + math.sqrt(60*t))/t) + 50); j = np.arange(1, len(n))
    lp = np.concatenate([[0], np.cumsum(np.log(1 + (-1.0)**j*np.exp(-t*j)))])
    Ex = n*n + e*n//2
    return (np.where(Ex % 2, -1.0, 1.0)*np.exp(-t*Ex - lp - sh)).sum()
tab = {0.01: (-2.43330, 1.25346, 2.44536, 0.25252, 0.4089), 0.005: (-2.42373, 1.23012, 2.42977, 0.25125, 0.4100), 0.0025: (-2.41897, 1.21857, 2.42198, 0.25063, 0.4106)}
r = 1 + 2**0.5; ok = True; rows = []; defect = 0
for t, tv in tab.items():
    (d22, d46, d24, d00), E2, sh = dsum_m1(t, [(2, 2), (4, 6), (2, 4), (0, 0)])
    q = -math.exp(-t)
    idn = q**2*(q**3 - 1)*(q**2 - 1)*d46 - (1 + q**3)*d24 + 2*phi_m1(t, 2, sh) + 2*q**3*phi_m1(t, 4, sh) + 2*q**5*phi_m1(t, 6, sh)
    defect = max(defect, abs(idn - d22)/abs(d22))
    row = (d22/(t*E2), d46/E2, d24/E2, d22/(t*d00), t*(sh + math.log(abs(d22))))
    rows.append(row); ok &= all(abs(a - b) < 2e-5 for a, b in zip(row[:4], tv[:4])) and abs(row[4] - tv[4]) < 1e-4
ext = [2*rows[2][k] - rows[1][k] for k in range(4)]
ok2 = abs(ext[0] + r) < 2e-4 and abs(ext[1] - r/2) < 2e-4 and abs(ext[2] - r) < 2e-4 and abs(ext[3] - 0.25) < 2e-4 and rows[0][4] < rows[1][4] < rows[2][4] < math.pi**2/24
print(f'    rows: {[[round(x, 5) for x in rw] for rw in rows]}; extrapolated {[round(x, 5) for x in ext]}; identity (c) relative defect {defect:.0e}')
report('4. Theorem 174: the table of §4 to the printed digits (float64 double sums); identity (c) at q = -e^{-t}; linear extrapolation to -(1+sqrt 2), r/2, r, 1/4; t log|d1243| rising towards pi^2/24', ok and ok2 and defect < 1e-9)
# ---------------- 5. Observation M51 (a)
def isprime(n): return n > 1 and all(n % p for p in range(2, int(n**0.5) + 1))
def prime_root(N):
    P = (2**30//N + 1)*N + 1
    while not isprime(P): P += N
    for g in range(2, P):
        w = pow(g, (P - 1)//N, P)
        if all(pow(w, N//pr, P) != 1 for pr in {p for p in range(2, N + 1) if N % p == 0 and isprime(p)}): return P, w
tot = 0; ok = True; zeros = {}
for N in range(2, 121, 2):
    Pm, w = prime_root(N); p = pow(w, N - 1, Pm)        # p = conj zeta
    G = [[1]]
    for s in range(1, N):
        prev = G[-1]; row = [1]
        for a in range(1, s): row.append((prev[a - 1] + pow(p, a, Pm)*prev[a]) % Pm)
        row.append(1); G.append(row)
    sgn_sq = [((-1)**(l % 2))*pow(p, (l*l) % N, Pm) % Pm for l in range(-N, 2*N)]
    Z = set()
    for s in range(N):
        for k in range(N):
            v = 0
            for l in range(-((s - k)//2), k//2 + 1):          # 0 <= k - 2l <= s
                v += sgn_sq[l + N]*G[s][k - 2*l]
            if v % Pm == 0: Z.add((s, k))
    want = {(0, k) for k in range(1, N, 2)} | ({(N - 1, N//2), (N - 1, N//2 - 1)} if N % 4 == 0 else set())
    ok &= Z == want; tot += len(Z); zeros[N] = Z
mem = {1151: (0, 0, 1), 1176: (0, 2, 1), 1201: (0, 4, 1), 1243: (2, 2, 1), 1268: (2, 4, 1), 1328: (4, 4, 1)}
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
tw = {i: (C[i]['d'], C[i]['e'], -1) for i in C if (C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'], C[i]['f1'], C[i]['f2'], C[i]['cp']) == (2, -1, 2, -1, 1, '1/(-q)', '1/(-q)', '')}
ok &= all((C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['d'], C[i]['e']) == (2, -1, 2, 1, d, e) for i, (d, e, _) in mem.items()) and len(tw) == 9
found = []
for i, (d, e, s1) in list(mem.items()) + list(tw.items()):
    for N in range(2, 121, 2):
        dd = d + (N if s1 < 0 else 0)                 # Theorem 173 (v)
        ii, jj = (dd//2) % N, (e//2) % N; s = (-(ii + jj)) % N; k = (-ii) % N
        if (s, k) in zeros[N]: found.append((i, N))
want = [(1243, 2), (1187, 2), (1315, 2), (1254, 4), (1279, 4), (1315, 6)]
print(f'    zeros among the 15 members, N <= 120: {sorted(found)}')
report(f'5. Observation M51 (a): T_s(k; conj zeta) mod a prime P = 1 mod N for all even N <= 120 (nonzero mod P is nonzero in Z[zeta_N]): zeros exactly those of Theorem 173 (iv), {tot} in all; among the census members only d1243 (N = 2) and, for the twist, d1187, d1315 (2), d1254, d1279 (4), d1315 (6)',
       ok and tot == 1890 and sorted(found) == sorted(want))
# (b): free members on the box
PR = 2**61 - 1; q = 3; R7 = range(-7, 8)
def free_members(twist, gens):
    if twist:
        var = {(i, j): n for n, (i, j) in enumerate(itertools.product(R7, R7))}
        key = lambda i, j: (i, j)
    else:
        reps = sorted({tuple(sorted((i, j))) for i in R7 for j in R7}); var = {r: n for n, r in enumerate(reps)}
        key = lambda i, j: tuple(sorted((i, j)))
    s1 = -1 if twist else 1
    rel = []
    for i in R7:
        for j in R7:
            # (R1) at (2i, 2j): F(2i,2j) + F(2i+2,2j) - s1 q^{1+i} F(2i+4, 2j-2) = single sums
            # (R2) at (2i, 2j): F(2i,2j) + F(2i,2j+2) - s1^{?}: the shift n -> n+1 has exponent 2n - m + (2+2j)/2: q^{1+j} F(2i-2, 2j+4), sign s2 = +
            for (u, cu), (v, cv), (w_, cw) in ((((i, j), 1), ((i + 1, j), 1), ((i + 2, j - 1), -s1*pow(q, 1 + i, PR) if 1 + i >= 0 else -s1*pow(pow(q, -(1 + i), PR), PR - 2, PR))),
                                              (((i, j), 1), ((i, j + 1), 1), ((i - 1, j + 2), -pow(q, 1 + j, PR) if 1 + j >= 0 else -pow(pow(q, -(1 + j), PR), PR - 2, PR)))):
                if all(-7 <= a <= 7 and -7 <= b <= 7 for (a, b) in (u, v, w_)):
                    row = [0]*len(var)
                    for (a, b), c in ((u, cu), (v, cv), (w_, cw)): row[var[key(a, b)]] = (row[var[key(a, b)]] + c) % PR
                    rel.append(row)
    for g in gens:
        row = [0]*len(var); row[var[key(*g)]] = 1; rel.append(row)
    return len(var) - nmod_mat(rel, PR).rank()      # the dimension left free
def corners_twist():
    used = set()
    for i in R7:
        for j in R7:
            for tri in (((i, j), (i + 1, j), (i + 2, j - 1)), ((i, j), (i, j + 1), (i - 1, j + 2))):
                if all(-7 <= a <= 7 and -7 <= b <= 7 for (a, b) in tri): used |= set(tri)
    return sum(1 for i in R7 for j in R7 if (i, j) not in used)
corners = corners_twist()
f2 = free_members(False, [(0, 0), (0, 1)]); f1_ = free_members(False, [(0, 0)])
t3 = free_members(True, [(0, 0), (0, 1), (1, 0)]); t2 = [free_members(True, g) for g in ([(0, 0), (0, 1)], [(0, 0), (1, 0)], [(0, 1), (1, 0)])]
print(f'    dimension left free: modulo F(0,0), F(0,2): {f2}; modulo F(0,0) alone: {f1_}; twist modulo its three: {t3}; modulo two of them: {t2}; corners in no relation: {corners}')
report('   M51 (b): on the box, modulo F(0,0), F(0,2) the free dimension is 2 (the two corners), modulo F(0,0) alone 3; the sign twist modulo F-(0,0), F-(0,2), F-(2,0): only its corners in no relation, and one more modulo any two of them',
       f2 == 2 and f1_ == 3 and t3 == corners and all(x == t3 + 1 for x in t2))
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
