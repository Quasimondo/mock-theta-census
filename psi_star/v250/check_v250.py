"""Independent check of addendum v250 (Claude Opus, 20 Dec 2026). Own code; nothing from proof_blr_habiro.py,
no sympy. Laurent polynomials in q as dicts {exponent: integer}; bivariate series as dicts {(q-exponent, x-exponent)}.

A. Lemma P338 (1)-(3), the closed forms of R_1(i, M), R_2(i, M) and the identity sum_j (q)_M/(q)_j q^{j^2} [M; j] = 1,
   exactly for 1 <= M <= 14 and every i (v250: M <= 9).
B. Theorem 274 (1) in Z[q, 1/q, x] and the two quotient identities of (2) (against v249's quotients), M <= 14.
C. Theorem 275 (1): the single sums G_1, G_3 against the double sums and the row sums R_a^(1), R_a^(3) against their
   closed forms, in Z[x][[Q]] to Q^70 (v250: Q^28, a <= 8).
D. Lemma P339 (1): log|(Q^n)_oo| <= -e^{-mnt}/(m^2 t) + 1_{m>=2} c_m^{-1} log(1/(1 - e^{-nt})) for m <= 12, every
   primitive m-th root, t in {0.2, 0.05, 0.01, 0.002}, n in a grid up to well past S_0(t); the product summed
   directly.
E. Theorem 275 (2), (3) numerically along Q = zeta e^{-t}, t = 10^-2, 10^-3, 10^-4, for every primitive zeta of order
   m <= 4: G_1(x) and G_3(x) at x = 1/2, 9/10 approach the terminating sums, at x = 1 twice them; the sums are
   taken in full (n up to 60/t), with g_n = (Q)_n H_n(x) from the Rogers-Szego recurrence.
"""
import math, cmath
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

def lmul(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            c[i + j] = c.get(i + j, 0) + x*y
    return {k: v for k, v in c.items() if v}
def ladd(*args):
    c = {}
    for sgn, a in args:
        for k, v in a.items(): c[k] = c.get(k, 0) + sgn*v
    return {k: v for k, v in c.items() if v}
def mono(e, c=1): return {e: c}
ONE = {0: 1}
_p = {0: ONE}
def poch(n):
    if n not in _p: _p[n] = lmul(poch(n - 1), {0: 1, n: -1})
    return _p[n]
_qb = {}
def QB(m, i):
    if i < 0 or i > m: return {}
    if (m, i) not in _qb:
        _qb[(m, i)] = ONE if m == 0 else ladd((1, QB(m - 1, i)), (1, lmul(mono(m - i), QB(m - 1, i - 1))))
    return _qb[(m, i)]
def pquot(i, j):     # (q)_i/(q)_j = (q^{j+1})_{i-j}
    r = ONE
    for k in range(j + 1, i + 1): r = lmul(r, {0: 1, k: -1})
    return r

print("A. Lemma P338")
bad = []
for M in range(1, 15):
    S1 = {}
    for i in range(M + 1):
        S1[i] = {}
        for n in range(i, M): S1[i] = ladd((1, S1[i]), (1, lmul(lmul(poch(n), mono(n + 1)), QB(n, i))))
    S2 = {}
    for i in range(1, M + 1):
        S2[i] = {}
        for n in range(i, M + 1): S2[i] = ladd((1, S2[i]), (1, lmul(lmul(poch(n - 1), mono(n)), QB(n, i))))
    pM = poch(M)
    if S1[0] != ladd((1, ONE), (-1, pM)): bad.append((M, '1:0'))
    for i in range(1, M + 1):
        rhs = ladd((1, lmul(lmul({0: 1, i: -1}, mono(-2*i)), S1[i - 1])), (-1, lmul(lmul(pM, mono(-i)), QB(M, i))))
        if S1[i] != rhs: bad.append((M, '1', i))
    for i in range(M + 1):
        R1 = {}
        for j in range(i + 1): R1 = ladd((1, R1), (1, lmul(lmul(pquot(i, j), mono(-i*(i + 1) + j*j)), QB(M, j))))
        if S1[i] != ladd((1, lmul(poch(i), mono(-i*(i + 1)))), (-1, lmul(pM, R1))): bad.append((M, '2', i))
    for i in range(1, M + 1):
        R2 = dict(QB(M, i))
        for j in range(i): R2 = ladd((1, R2), (1, lmul(lmul(pquot(i - 1, j), mono(-i*i + j*j)), QB(M, j))))
        if S2[i] != ladd((1, lmul(mono(i), S1[i])), (1, S1[i - 1])): bad.append((M, '3a', i))
        if S2[i] != ladd((1, lmul(poch(i - 1), mono(-i*i))), (-1, lmul(pM, R2))): bad.append((M, '3b', i))
    tot = {}
    for j in range(M + 1): tot = ladd((1, tot), (1, lmul(lmul(pquot(M, j), mono(j*j)), QB(M, j))))
    if tot != ONE: bad.append((M, 'bonus'))
ok(not bad, "Lemma P338 (1), (2), (3) with R_1, R_2 as defined, and sum_j (q)_M/(q)_j q^{j^2} [M; j] = 1, all 1 <= M <= 14 %s" % bad[:4])

print("B. Theorem 274")
def H(m, xexp):
    r = {}
    for i in range(m + 1): r = ladd((1, r), (1, lmul(QB(m, i), mono(xexp*i))))
    return r
badB = []
for M in range(1, 15):
    pM = poch(M)
    R1s = {}; R2s = dict(ONE)
    for i in range(M):
        R1 = {}
        for j in range(i + 1): R1 = ladd((1, R1), (1, lmul(lmul(pquot(i, j), mono(-i*(i + 1) + j*j)), QB(M, j))))
        R1s = ladd((1, R1s), (1, R1))
        # two-variable: coefficient of x^i of the first sum is S_1(i, M), tested in A; here the main term and quotient
    for i in range(1, M + 1):
        R2 = dict(QB(M, i))
        for j in range(i): R2 = ladd((1, R2), (1, lmul(lmul(pquot(i - 1, j), mono(-i*i + j*j)), QB(M, j))))
        R2s = ladd((1, R2s), (1, R2))
    v1 = {}
    for j in range(M): v1 = ladd((1, v1), (1, lmul(mono(-j*(j + 1)), H(M - 1 - j, -j))))
    v2 = {}
    for j in range(M + 1): v2 = ladd((1, v2), (1, lmul(mono(-j*j), H(M - j, -j))))
    if R1s != v1: badB.append((M, 1))
    if R2s != v2: badB.append((M, 2))
    # the coefficient of x^0 of the second sum: 1 - (q)_M
    c0 = {}
    for n in range(1, M + 1): c0 = ladd((1, c0), (1, lmul(poch(n - 1), mono(n))))
    if c0 != ladd((1, ONE), (-1, pM)): badB.append((M, 'x0'))
ok(not badB, "Theorem 274: the x^0 coefficient, and sum_i R_1(i, M), 1 + sum_i R_2(i, M) equal v249's quotients, M <= 14 %s" % badB)

print("C. Theorem 275 (1)")
K = 70
def smul(a, b):          # series in Q (dict exp -> poly in x as dict), truncated at Q^K
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= K:
                d = c.setdefault(i + j, {})
                for p, u in x.items():
                    for r, v in y.items(): d[p + r] = d.get(p + r, 0) + u*v
    return {k: {p: v for p, v in d.items() if v} for k, d in c.items() if any(d.values())}
def sadd(a, b, s=1):
    c = {k: dict(v) for k, v in a.items()}
    for k, d in b.items():
        e = c.setdefault(k, {})
        for p, v in d.items(): e[p] = e.get(p, 0) + s*v
    return {k: {p: v for p, v in d.items() if v} for k, d in c.items() if any(d.values())}
def sc(e, xe=0, c=1): return {e: {xe: c}}
def from_l(l, xe=0): return {e: {xe: v} for e, v in l.items() if e <= K}
qinf = {0: {0: 1}}
for k in range(1, K + 1): qinf = smul(qinf, {0: {0: 1}, k: {0: -1}})
def tailprod(s):         # (Q^s)_oo
    r = {0: {0: 1}}
    for k in range(s, K + 1): r = smul(r, {0: {0: 1}, k: {0: -1}})
    return r
G1 = {}; G3 = {}
for n in range(0, K + 1):
    Hx = {}
    for i in range(n + 1):
        for e, v in QB(n, i).items():
            if e <= K: Hx = sadd(Hx, sc(e, i, v))
    if n + 1 <= K: G1 = sadd(G1, smul(smul(from_l(poch(n)), sc(n + 1)), Hx))
    if n >= 1 and n <= K: G3 = sadd(G3, smul(smul(from_l(poch(n - 1)), sc(n)), Hx))
D1 = {}; D3 = sadd({0: {0: 1}}, qinf, -1)
TP = {s: tailprod(s) for s in range(1, K + 2)}
for a in range(1, K + 1):
    for b in range(1, K + 1):
        if a*b > K: break
        D1 = sadd(D1, smul(sc(a*b, a - 1), TP[min(a + b, K + 1)]))
        D3 = sadd(D3, smul(sc(a*b, a), TP[min(a + b + 1, K + 1)]))
okC1 = G1 == D1 and G3 == D3
# row sums against their closed forms (multiplied by Q^{a(a-1)}, resp. Q^{a^2}, to stay in Z[[Q]])
badR = []
for a in range(1, 9):
    R1 = {}; R3 = {}
    for b in range(1, K + 1):
        if a*b > K: break
        R1 = sadd(R1, smul(sc(a*b), TP[min(a + b, K + 1)])); R3 = sadd(R3, smul(sc(a*b), TP[min(a + b + 1, K + 1)]))
    # sum_{r<a} Q^{ar}/(Q)_r: 1/(Q)_r as a series
    def inv_poch(r):
        s = {0: {0: 1}}
        for k in range(1, r + 1):
            g = {k*j: {0: 1} for j in range(K//k + 1)}
            s = smul(s, g)
        return s
    T1 = {}; T3 = {}
    for r in range(a): T1 = sadd(T1, smul(sc(a*r), inv_poch(r)))
    for r in range(a + 1): T3 = sadd(T3, smul(sc(a*r), inv_poch(r)))
    lhs1 = smul(sc(a*(a - 1)), R1); rhs1 = sadd(from_l(poch(a - 1)), smul(qinf, T1), -1)
    lhs3 = smul(sc(a*a), R3); rhs3 = sadd(from_l(poch(a - 1)), smul(qinf, T3), -1)
    trunc = lambda s, L: {k: v for k, v in s.items() if k <= L}
    if trunc(lhs1, K) != trunc(rhs1, K) or trunc(lhs3, K) != trunc(rhs3, K): badR.append(a)
ok(okC1 and not badR, "Theorem 275 (1): G_1 = sum x^{a-1} Q^{ab} (Q^{a+b})_oo, G_3 = 1 - (Q)_oo + sum x^a Q^{ab} (Q^{a+b+1})_oo in Z[x][[Q]] to Q^%d; row sums R_a^(1), R_a^(3) closed forms for a <= 8 %s" % (K, badR))

print("D. Lemma P339 (1)")
def logabs_tail(Q, n):
    s = 0.0; k = n; Qk = Q**n
    while abs(Qk) > 1e-18:
        s += math.log(abs(1 - Qk)); Qk *= Q; k += 1
    return s
worst = -1e9; npts = 0
for m in range(1, 13):
    cm = 1.0 if m <= 4 else math.sin(2*math.pi/m)
    for h in range(m):
        if math.gcd(h, m) != 1: continue
        zeta = cmath.exp(2j*math.pi*h/m)
        for t in (0.2, 0.05, 0.01, 0.002):
            Q = zeta*math.exp(-t)
            S0 = math.log(1/(3*m*m*t*math.log(1/t)))/(m*t) if 3*m*m*t*math.log(1/t) < 1 else 1
            for n in sorted(set([1, 2, 3, 5, 8, 13] + [max(1, int(f*max(S0, 2))) for f in (0.25, 0.5, 0.75, 1.0, 1.5, 2.5, 4)])):
                lhs = logabs_tail(Q, n)
                rhs = -math.exp(-m*n*t)/(m*m*t) + ((1/cm)*math.log(1/(1 - math.exp(-n*t))) if m >= 2 else 0)
                worst = max(worst, lhs - rhs); npts += 1
print("   %d points, max(lhs - rhs) = %.3g" % (npts, worst))
ok(worst <= 1e-12, "Lemma P339 (1) at %d points, m <= 12, all primitive roots" % npts)

print("E. Theorem 275 (2), (3)")
def G(x, Q, nmax):
    # g_n = (Q)_n H_n(x): g_{n+1} = (1 - Q^{n+1}) [ (1 + x) g_n - x (1 - Q^n)^2 g_{n-1} ];  G_1 = sum g_n Q^{n+1},
    # G_3 = sum_{n>=1} (Q)_{n-1} Q^n H_n(x) = sum_{n>=1} g_n Q^n/(1 - Q^n).  In the middle range g_n falls below the
    # double-precision range (|(Q)_n| ~ e^{-pi^2/(6 m^2 t)}) and then grows back (the second copy), so g_{n-1}, g_n
    # are kept with a common binary scale 2^E.
    gm1 = 0j; g = 1 + 0j; E = 0; Qn = 1 + 0j; s1 = 0j; s3 = 0j
    for n in range(nmax):
        f = math.ldexp(1.0, E) if E > -1070 else 0.0
        if n >= 1: s3 += f*g*Qn/(1 - Qn)
        s1 += f*g*Qn*Q
        Qn1 = Qn*Q
        gm1, g = g, (1 - Qn1)*((1 + x)*g - x*(1 - Qn)**2*gm1)
        Qn = Qn1
        a = max(abs(g), abs(gm1))
        if a and (a < 1e-150 or a > 1e150):
            k = math.frexp(a)[1]
            g = math.ldexp(g.real, -k) + 1j*math.ldexp(g.imag, -k); gm1 = math.ldexp(gm1.real, -k) + 1j*math.ldexp(gm1.imag, -k)
            E += k
    return s1, s3
def term_sums(x, zeta, m):
    p = 1 + 0j; T1 = 0; T3 = 1
    for i in range(m):                 # sum_{i<m} (zeta)_i zeta^{-i(i+1)} x^i
        T1 += p*zeta**(-i*(i + 1))*x**i; p *= 1 - zeta**(i + 1)
    p = 1 + 0j
    for i in range(1, m + 1):          # 1 + sum_{i=1}^m (zeta)_{i-1} zeta^{-i^2} x^i
        T3 += p*zeta**(-i*i)*x**i; p *= 1 - zeta**i
    return T1, T3
rows = []
for m in (1, 2, 3, 4):
    for h in range(m):
        if math.gcd(h, m) != 1: continue
        zeta = cmath.exp(2j*math.pi*h/m)
        for x in (0.5, 0.9, 1.0):
            T1, T3 = term_sums(x, zeta, m)
            want1 = T1 if x < 1 else 2*T1
            want3 = T3 if x < 1 else 1 - 2*(1 - T3)    # x = 1: G_3 -> 1 - 2 F_3(1/zeta), and T3 = 1 - F_3(1/zeta)
            errs = []
            for t in (1e-2, 1e-3, 1e-4):
                s1, s3 = G(x, zeta*math.exp(-t), int(60/t) + 100)
                errs.append((abs(s1 - want1), abs(s3 - want3)))
            rows.append((m, h, x, errs))
for r in rows:
    print("   m = %d, h = %d, x = %.1f: |G_1 - limit|, |G_3 - limit| at t = 1e-2, 1e-3, 1e-4: %s" % (r[0], r[1], r[2], ["%.2g/%.2g" % e for e in r[3]]))
dec = all(r[3][2][0] < r[3][0][0] and r[3][2][1] < r[3][0][1] and r[3][2][0] < 0.05 and r[3][2][1] < 0.05 for r in rows)
ok(dec, "Theorem 275 (2), (3): G_1, G_3 approach the terminating sums for x = 1/2, 9/10 and twice them (G_3: 1 - 2F_3) at x = 1, all zeta of order <= 4")
print("\n%d / %d checks passed" % (N_OK, N_ALL))
