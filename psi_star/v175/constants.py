"""Addendum v175: the class of d1151, F(d,e) = sum q^{m^2-mn+n^2+(dm+en)/2}/((-q)_m (-q)_n): exact identities, all leading
constants at the roots of even order in closed form, their zeros, and d1243 at q = -1 (Lemma P169, Theorems 172, 173, 174, Observation M51).
python3 constants.py     about 20 seconds; python-flint; reads ../../census2/cands2.json, writes nothing

Notation: F(i,j) = F(2i,2j) of the addendum (i, j integers), phi_j = Phi(2j) = sum q^{n^2+jn}/(-q)_n, p = 1/q,
T_s(k; p) = sum_l (-1)^l p^{l^2} [s choose k-2l]_p.
"""
import cmath, json, math, os, sys, time
from flint import arb, acb, ctx, fmpz_poly
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-118s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)

# ---------- Laurent polynomials in q (dict power -> integer) and Laurent series (dict, exact below TS) ----------
TS = 44; KM = 40; LEN = TS + 30
inv = [[1] + [0]*(LEN - 1)]
for k in range(1, KM + 1):
    pp = inv[-1][:]
    for j in range(k, LEN): pp[j] -= pp[j - k]
    inv.append(pp)
def F_series(i, j, s1=1):
    o = {}
    for m in range(KM + 1):
        for n in range(KM + 1):
            E = m*m - m*n + n*n + i*m + j*n
            if E < TS:
                L = TS - E; pm = inv[m]; pn = inv[n]; sg = s1**m
                for a in range(L):
                    ca = pm[a]
                    if ca:
                        for c in range(L - a):
                            if pn[c]: o[E + a + c] = o.get(E + a + c, 0) + sg*ca*pn[c]
    return o
def phi_series(j):
    o = {}
    for n in range(KM + 1):
        E = n*n + j*n
        if E < TS:
            for a in range(TS - E):
                if inv[n][a]: o[E + a] = o.get(E + a, 0) + inv[n][a]
    return o
ONE = {0: 1}
def padd(a, b, sb=1):
    o = dict(a)
    for k, v in b.items(): o[k] = o.get(k, 0) + sb*v
    return {k: v for k, v in o.items() if v}
def pmul(a, b):
    o = {}
    for k, v in a.items():
        for l, w in b.items(): o[k + l] = o.get(k + l, 0) + v*w
    return {k: v for k, v in o.items() if v}
def residual(terms):
    """sum of (Laurent polynomial)*(series); returns the nonzero coefficients below the exact range and the range"""
    low = TS + min([0] + [min(pol) for pol, ser in terms if pol]); o = {}
    for pol, ser in terms:
        for pw, c in pol.items():
            for e, v in ser.items():
                if e + pw < low: o[e + pw] = o.get(e + pw, 0) + c*v
    return {e: v for e, v in o.items() if v}, low
cacheF = {}; cachePhi = {}
def FS(i, j):
    if (i, j) not in cacheF: cacheF[(i, j)] = F_series(i, j)
    return cacheF[(i, j)]
def PS(j):
    if j not in cachePhi: cachePhi[j] = phi_series(j)
    return cachePhi[j]

print('Part 1. The identities as Laurent series (exact below q^%d, less the negative powers of the coefficients)' % TS)
good = True; low_min = 99
for k in range(-4, 4):
    r, low = residual([(ONE, FS(-k, k)), ({1 + k: 1}, FS(-k - 2, k + 2)), ({0: -2}, PS(-k)), ({1 + k: -2}, PS(k + 2))]); good &= not r; low_min = min(low_min, low)
check('(a) F(-2k,2k) + q^{1+k} F(-2k-4,2k+4) = 2 Phi(-2k) + 2 q^{1+k} Phi(2k+4) for k = -4, ..., 3 (below q^%d)' % low_min, good)
good = True
for i in range(-3, 4):
    r, low = residual([(ONE, FS(i, i + 2)), (padd({0: 1}, {1 + i: 1}, -1), FS(i + 1, i + 2)), ({0: -2}, PS(i + 2))]); good &= not r
check('F(2i,2i+4) = (q^{1+i} - 1) F(2i+2,2i+4) + 2 Phi(2i+4) for i = -3, ..., 3; i = -1 is F(-2,2) = 2 f1', good)
r, low = residual([(ONE, FS(1, 1)), ({7: -1, 5: 1, 4: 1, 2: -1}, FS(2, 3)), ({0: 1, 3: 1}, FS(1, 2)), ({0: -2}, PS(1)), ({3: -2}, PS(2)), ({5: -2}, PS(3))])
check('(c) F(2,2) = q^2 (q^3-1)(q^2-1) F(4,6) - (1+q^3) F(2,4) + 2 Phi(2) + 2 q^3 Phi(4) + 2 q^5 Phi(6)', not r)
r, low = residual([({1: 1, 0: -1}, FS(1, 1)), ({0: -1}, FS(0, 0)), ({0: -2}, FS(0, 1)), ({0: 2}, PS(0)), ({0: 2}, PS(1)), ({1: 2}, PS(2))])
check('(q-1) F(2,2) = F(0,0) + 2 F(0,2) - 2 Phi(0) - 2 Phi(2) - 2q Phi(4)   (Corollary 32 of v161, the line of d1176)', not r)

# the derivation of Theorem 172 (b), replayed: every F(i,j) with i+j <= 0 as  P*F(0,0) + c1*1 + c2*f0 + c3*f1  with Laurent polynomials
def vadd(a, b, sb=1): return tuple(padd(x, y, sb) for x, y in zip(a, b))
def vmul(pol, a): return tuple(pmul(pol, x) for x in a)
PHI = {0: ({}, {}, {0: 1}, {}), 1: ({}, {}, {}, {0: 1})}          # components (A, 1, f0, f1)
def phi_vec(j):
    if j not in PHI:
        if j > 1: PHI[j] = vmul({1 - j: 1}, vadd(vadd(phi_vec(j - 2), phi_vec(j - 1)), ({}, {0: 2}, {}, {}), -1))      # phi_j = q^{1-j}(phi_{j-2} + phi_{j-1} - 2)
        else: PHI[j] = vadd(vadd(({}, {0: 2}, {}, {}), vmul({1 + j: 1}, phi_vec(j + 2))), phi_vec(j + 1), -1)           # phi_j = 2 + q^{1+j} phi_{j+2} - phi_{j+1}
    return PHI[j]
W = {(0, 0): ({0: 1}, {}, {}, {})}
def Z(k):
    k = abs(k)
    if (-k, k) not in W:
        if k == 1: W[(-1, 1)] = vmul({0: 2}, phi_vec(1))
        else:      W[(-k, k)] = vmul({1 - k: 1}, vadd(vadd(vmul({0: 2}, phi_vec(2 - k)), vmul({k - 1: 2}, phi_vec(k))), Z(k - 2), -1))   # (a) with k-2
    return W[(-k, k)]
def Wt(i, j):
    if i + j == 0: return Z(j)
    if (i, j) not in W: W[(i, j)] = vadd(vadd(vmul({1 + i: 1}, Wt(i + 2, j - 1)), Wt(i + 1, j), -1), vmul({0: 2}, phi_vec(j)))        # R1 at (i, j)
    return W[(i, j)]
def gauss_p(S):
    """[s choose a]_p for s <= S as polynomials in p (dict power of p -> int)"""
    g = [[{} for _ in range(S + 2)] for _ in range(S + 1)]
    for s in range(S + 1):
        g[s][0] = {0: 1}
        for a in range(1, s + 1): g[s][a] = padd(pmul({a: 1}, g[s - 1][a]) if a <= s - 1 else {}, g[s - 1][a - 1])
    return g
GP = gauss_p(8)
def T_poly(s, k):
    """T_s(k; p) as a Laurent polynomial in q (p = 1/q)"""
    o = {}
    for l in range(-10, 11):
        a = k - 2*l
        if 0 <= a <= s: o = padd(o, {-(l*l + e): c for e, c in GP[s][a].items()}, (-1)**l)
    return o
BOX = [(i, j) for i in range(-4, 5) for j in range(-4, 5) if i + j <= 0]
goodP = True; goodS = True; nS = 0; low_min = 99
for (i, j) in BOX:
    v = Wt(i, j); s = -(i + j); goodP &= v[0] == {k: (-1)**s*c for k, c in T_poly(s, -i).items()}
    r, low = residual([(ONE, FS(i, j)), ({k: -c for k, c in v[0].items()}, FS(0, 0)), ({k: -c for k, c in v[1].items()}, {0: 1}), ({k: -c for k, c in v[2].items()}, PS(0)), ({k: -c for k, c in v[3].items()}, PS(1))])
    goodS &= not r; nS += 1; low_min = min(low_min, low)
check('(b) the %d pairs with i+j <= 0, |i|, |j| <= 4: F(2i,2j) = P F(0,0) + c1 + c2 f0 + c3 f1 as series (below q^%d at least)' % (nS, low_min), goodS)
check('    and P = (-1)^s T_s(-i; 1/q), s = -(i+j), for all of them; e.g. P_{-3,-1} = 1 - q^{-4}, P_{-2,-2} = %s' % ' '.join('%+dq^%d' % (c, k) for k, c in sorted(Wt(-2, -2)[0].items())), goodP
      and Wt(-3, -1)[0] == {0: 1, -4: -1})
check('    F(-2,2) = 2 f1, F(-2,0) = 2 f0 + 2 f1 - F(0,0) (Corollary 32 of v161); F(-6,6) = 2 Phi(6) + 2 q^{-2} (2 - f0)', Wt(-1, 1) == ({}, {}, {}, {0: 2}) and Wt(-1, 0) == ({0: -1}, {}, {0: 2}, {0: 2})
      and vadd(Wt(-3, 3), vadd(vmul({0: 2}, phi_vec(3)), ({}, {-2: 4}, {-2: -2}, {})), -1) == ({}, {}, {}, {}))
print('   [%.0f s]' % (time.time() - t0), flush=True)

print('Part 2. Lemma P169 and Theorem 173 in floating point: all primitive roots of even order N <= 16')
def Xi(d, e, h, N, s1=1):
    z = cmath.exp(2j*cmath.pi*h/N); x = 0.5**(1.0/N); w = [1]
    for c in range(1, N): w.append(w[-1]*x/(1 + z**c*x))
    return sum(s1**c1*z**((c1*c1 - c1*c2 + c2*c2 + (d*c1 + e*c2)//2) % N)*w[c1]*w[c2] for c1 in range(N) for c2 in range(N))
def gauss_num(S, p):
    g = [[0j]*(S + 2) for _ in range(S + 1)]
    for s in range(S + 1):
        g[s][0] = 1
        for a in range(1, s + 1): g[s][a] = (p**a*g[s - 1][a] if a <= s - 1 else 0) + g[s - 1][a - 1]
    return g
def T_num(s, k, p, g, N):
    return sum((-1)**l*p**(l*l)*g[s][k - 2*l] for l in range(-2*N, 2*N + 1) if 0 <= k - 2*l <= s)
w_rat = w_cl = w_per = w_luc = w_four = w_sum = 0
for N in range(2, 17, 2):
    x = 0.5**(1.0/N)
    for h in range(1, N):
        if math.gcd(h, N) > 1: continue
        p = cmath.exp(-2j*cmath.pi*h/N); g = gauss_num(2*N, p); X0 = Xi(0, 0, h, N)
        gs = sum((-1)**l*p**(l*l) for l in range(N//2)); H = [sum(g[s][a] for a in range(s + 1)) for s in range(N)]
        w_cl = max(w_cl, abs(N*N/(gs*sum((-x)**s*H[s] for s in range(N))) - X0)/abs(X0)); tot = 0
        for i in range(N):
            for j in range(N):
                s = (-(i + j)) % N; k = (-i) % N; v = Xi(2*i, 2*j, h, N); tot += v
                w_rat = max(w_rat, abs(v - (-x)**s*T_num(s, k, p, g, N)*X0)/abs(X0))
        w_four = max(w_four, abs(tot - N*N))
        for s in range(N):
            w_sum = max(w_sum, abs(sum(T_num(s, k, p, g, N) for k in range(N)) - gs*H[s]))
            for k in range(N):
                w_per = max(w_per, abs(T_num(s, k + N, p, g, N) - T_num(s, k, p, g, N)), abs(T_num(s, s - k, p, g, N) - T_num(s, k, p, g, N)))
                w_luc = max(w_luc, abs(T_num(s + N, k, p, g, N) - 2*T_num(s, k, p, g, N)))
check('P169: T_s(k+N) = T_s(k), T_s(s-k) = T_s(k), T_{s+N}(k) = 2 T_s(k), sum_k T_s(k) = g H_s(1) at p = conj(zeta) (defects %.0e, %.0e, %.0e)' % (w_per, w_luc, w_sum),
      max(w_per, w_luc, w_sum) < 1e-8)
check('Theorem 173: Xi_{2i,2j} = (-x)^s T_s(-i; conj zeta) Xi_{0,0} for all (i,j) mod N (largest relative defect %.0e); sum of all Xi = N^2 (%.0e)' % (w_rat, w_four), w_rat < 1e-8 and w_four < 1e-7)
check('    Xi_{0,0} = N^2/(g(conj zeta) sum_{s<N} (-x)^s H_s(1; conj zeta)) (largest relative defect %.0e)' % w_cl, w_cl < 1e-9)
r2 = 1 + 2**0.5; x4 = 0.5**0.25
cl4 = 16/((1 + 1j)*(1 - 2*x4 + (3 - 1j)*x4**2 - (2 - 2j)*x4**3))
print('   Xi_{0,0}(-1) = %.6f = 4/(1 - sqrt 2);   Xi_{0,0}(i) = %.6f%+.6fi = 16/((1+i)(1 - 2x + (3-i)x^2 - (2-2i)x^3)), x = 2^{-1/4};   |Xi_{0,0}| at e(1/N), N = 6, 8, 10, 12: %s' % (
      Xi(0, 0, 1, 2).real, Xi(0, 0, 1, 4).real, Xi(0, 0, 1, 4).imag, ', '.join('%.3f' % abs(Xi(0, 0, 1, N)) for N in (6, 8, 10, 12))))
check('    the two closed forms at -1 and i', abs(Xi(0, 0, 1, 2) - 4/(1 - 2**0.5)) < 1e-12 and abs(Xi(0, 0, 1, 2) + 4*r2) < 1e-12 and abs(Xi(0, 0, 1, 4) - cl4) < 1e-12)
tw = max(abs(Xi(d, e, h, N, -1) - Xi(d + N, e, h, N)) for N in (2, 4, 6, 8) for h in range(1, N) if math.gcd(h, N) == 1 for d in (0, 2, 4) for e in (0, 2, 4))
check('sign twist s1 = -1: Xi^-_{d,e} = Xi_{d+N,e} (defect %.0e)' % tw, tw < 1e-10)

print('Part 3. The zeros of T_s(k; 1/zeta_N), exactly in Z[zeta_N], for the even N <= 120')
NMAX = 120; pattern = True; nz = 0; census = {}
for N in range(2, NMAX + 1, 2):
    cyc = fmpz_poly.cyclotomic(N); pinv = fmpz_poly([0]*(N - 1) + [1]) % cyc          # p = zeta^{-1}
    ppow = [fmpz_poly([1])]
    for a in range(1, N): ppow.append((ppow[-1]*pinv) % cyc)
    g = [[None]*(N + 1) for _ in range(N)]
    for s in range(N):
        g[s][0] = fmpz_poly([1])
        for a in range(1, s + 1): g[s][a] = ((ppow[a]*g[s - 1][a] if a <= s - 1 else fmpz_poly([0])) + g[s - 1][a - 1]) % cyc
    zero = set()
    for s in range(N):
        for k in range(N):
            tot = fmpz_poly([0])
            for l in range(-N, N + 1):
                a = k - 2*l
                if 0 <= a <= s:
                    term = ppow[(l*l) % N]*g[s][a]; tot = tot + term if l % 2 == 0 else tot - term
            if (tot % cyc) == 0: zero.add((s, k))
    want = {(0, k) for k in range(1, N, 2)} | ({(N - 1, N//2), (N - 1, N//2 - 1)} if N % 4 == 0 else set())
    pattern &= zero == want; nz += len(zero)
    for (d, e) in [(d, e) for d in (0, 2, 4) for e in (0, 2, 4)]:
        for tw_, lab in ((0, '+'), (N//2, '-')):
            i = d//2 + tw_; j = e//2
            if ((-(i + j)) % N, (-i) % N) in zero: census.setdefault((lab, d, e), []).append(N)
check('N <= %d: T_s(k) = 0 exactly for (s = 0, k odd) and, if 4 | N, for s = N-1, k = N/2 or N/2 - 1 (%d zeros in all)' % (NMAX, nz), pattern)
print('   members with d, e in {0, 2, 4} and a constant 0 at the roots of order N <= %d:  ' % NMAX + '; '.join('(%s; %d, %d): N = %s' % (lab, d, e, Ns) for (lab, d, e), Ns in sorted(census.items())))
check('    class of d1151: only (2,2) at N = 2; sign twist: (0,2), (4,2) at N = 2, (2,2), (2,4) at N = 4, (4,2) at N = 6; nothing else',
      census == {('+', 2, 2): [2], ('-', 0, 2): [2], ('-', 4, 2): [2, 6], ('-', 2, 2): [4], ('-', 2, 4): [4]})
print('   [%.0f s]' % (time.time() - t0), flush=True)

print('Part 4. Theorem 174: d1243 at q = -e^{-t}')
cands = {x['id']: x for x in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2', 'cands2.json')))}
for i_, (d, e) in ((1151, (0, 0)), (1243, (2, 2)), (1268, (2, 4))):
    c = cands[i_]; assert (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2'], c['f1'], c['f2']) == (2, -1, 2, d, e, 1, 1, '1/(-q)', '1/(-q)')
def sums(t):
    """F(d,e) for d in {0,2,4}, e in {0,2,4,6}, Phi(2), Phi(4), Phi(6), E2 at q = -e^{-t}"""
    ctx.prec = 400 + int(1.5/t); q = -arb(-t).exp(); q = acb(q)
    NN = int((math.log(2)/2 + (190*t)**0.5)/t) + 10
    qn = [acb(1)]
    for n in range(1, NN + 2): qn.append(qn[-1]*q)
    a = [acb(1)]
    for n in range(1, NN + 1): a.append(a[-1]*qn[n]*qn[n - 1]/(1 + qn[n]))
    F = {(d, e): acb(0) for d in (0, 2, 4) for e in (0, 2, 4, 6)}; E2 = acb(0)
    for m in range(NN + 1):
        w = 1/qn[m]; wn = acb(1); s = [acb(0)]*4; e2 = acb(0)
        s0 = acb(0); s1 = acb(0); s2 = acb(0); s3 = acb(0)
        for n in range(NN + 1):
            x_ = a[n]*wn; s0 += x_; x1 = x_*qn[n]; s1 += x1; x2 = x1*qn[n]; s2 += x2; s3 += x2*qn[n]
            if m % 2 == 0 and n % 2 == 0: e2 += x_
            wn = wn*w
        E2 += a[m]*e2
        for (d, e) in F: F[(d, e)] += a[m]*qn[m]**(d//2)*(s0, s1, s2, s3)[e//2]
    # the single sums with their own, longer range (their terms peak elsewhere)
    N1 = int(6/t**0.5 + 2/t) + 50; Ph = [acb(0)]*4; an = acb(1); qk = acb(1)
    for n in range(N1):
        if n: qk = qk*q; an = an*qk*qk/q/(1 + qk)
        z = an
        for j in range(4): Ph[j] = Ph[j] + z; z = z*qk
    return F, Ph, E2, q
r_ = 1 + 2**0.5; rows = []; TSS = (0.01, 0.005, 0.0025)
for t in TSS:
    F, Ph, E2, q = sums(t)
    lhs = F[(2, 2)]; rhs = q**2*(q**3 - 1)*(q**2 - 1)*F[(4, 6)] - (1 + q**3)*F[(2, 4)] + 2*Ph[1] + 2*q**3*Ph[2] + 2*q**5*Ph[3]
    rel = float((abs(lhs - rhs)/abs(lhs)).upper())
    rows.append((t, complex(F[(2, 2)]/E2).real/t, complex(F[(4, 6)]/E2).real, complex(F[(2, 4)]/E2).real, complex(F[(2, 2)]/F[(0, 0)]).real/t, t*float(abs(F[(2, 2)]).log()), rel,
                 float((abs(Ph[1]) + abs(Ph[2]) + abs(Ph[3])).log() - abs(E2).log())))
    print('   t = %-7g F(2,2)/(t E2) = %.5f   F(4,6)/E2 = %.5f   F(2,4)/E2 = %.5f   d1243/(t d1151) = %.5f   t log|d1243| = %.4f   identity (c): relative defect %.0e   log(single sums/E2) = %.0f  [%.0f s]' % (rows[-1] + (time.time() - t0,)), flush=True)
lin = lambda v: 2*v[2] - v[1]
ex = [lin([r[k] for r in rows]) for k in (1, 2, 3, 4)]
print('   extrapolated (linear):  F(2,2)/(t E2) -> %.5f (-(1+sqrt 2) = %.5f);  F(4,6)/E2 -> %.5f (r/2 = %.5f);  F(2,4)/E2 -> %.5f (r = %.5f);  d1243/(t d1151) -> %.5f' % (
      ex[0], -r_, ex[1], r_/2, ex[2], r_, ex[3]))
check('identity (c) holds numerically to the working precision; the single sums are exponentially smaller than E2', all(r[6] < 1e-60 for r in rows) and all(r[7] < -15 for r in rows))
check('F(2,2)/(t E2) -> 4 c_{4,6} - 3 c_{2,4} = -(1 + sqrt 2), and d1243/(t d1151) -> 1/4 (within 2e-4 after extrapolation)', abs(ex[0] + r_) < 2e-4 and abs(ex[1] - r_/2) < 2e-4 and abs(ex[2] - r_) < 2e-4 and abs(ex[3] - 0.25) < 2e-4)
check('t log|d1243| approaches pi^2/24 = %.4f (differences %.4f, %.4f, %.4f)' % ((math.pi**2/24,) + tuple(abs(r[5] - math.pi**2/24) for r in rows)),
      abs(rows[0][5] - math.pi**2/24) > abs(rows[1][5] - math.pi**2/24) > abs(rows[2][5] - math.pi**2/24) and abs(rows[2][5] - math.pi**2/24) < 0.001)

print('Part 5. How many members the relations leave free (linear algebra mod the prime 2^61 - 1 at q = 3, on the box |i|, |j| <= 7)')
PR = 2**61 - 1
def free_members(s1, basis, B=7, qv=3):
    pts = [(i, j) for i in range(-B, B + 1) for j in range(-B, B + 1)]; idx = {pt: k for k, pt in enumerate(pts)}; n = len(pts)
    qi = pow(qv, PR - 2, PR); pw = lambda k: pow(qv, k, PR) if k >= 0 else pow(qi, -k, PR); rows = []
    for (i, j) in pts:
        if (i + 1, j) in idx and (i + 2, j - 1) in idx:                                   # R1: F(i,j) + F(i+1,j) = s1 q^{1+i} F(i+2,j-1) + single sums
            r = [0]*n; r[idx[(i, j)]] += 1; r[idx[(i + 1, j)]] += 1; r[idx[(i + 2, j - 1)]] -= s1*pw(1 + i); rows.append(r)
        if (i, j + 1) in idx and (i - 1, j + 2) in idx:                                   # R2: F(i,j) + F(i,j+1) = q^{1+j} F(i-1,j+2) + single sums
            r = [0]*n; r[idx[(i, j)]] += 1; r[idx[(i, j + 1)]] += 1; r[idx[(i - 1, j + 2)]] -= pw(1 + j); rows.append(r)
        if s1 == 1 and i < j:                                                             # symmetry of the class of d1151
            r = [0]*n; r[idx[(i, j)]] = 1; r[idx[(j, i)]] = -1; rows.append(r)
    rows += [[1 if k == idx[e] else 0 for k in range(n)] for e in basis]
    piv = []; rk = 0
    for c in range(n):
        k = next((i for i in range(rk, len(rows)) if rows[i][c] % PR), None)
        if k is None: continue
        rows[rk], rows[k] = rows[k], rows[rk]; iv = pow(rows[rk][c], PR - 2, PR); rows[rk] = [v*iv % PR for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % PR:
                f = rows[i][c]; rows[i] = [(v - f*w_) % PR for v, w_ in zip(rows[i], rows[rk])]
        piv.append(c); rk += 1
    return sorted(pts[c] for c in range(n) if c not in piv)
corners = [(-7, -7), (7, 7)]
fr = {(s1, len(b)): free_members(s1, b) for s1, b in ((1, [(0, 0), (0, 1)]), (1, [(0, 0)]), (-1, [(0, 0), (0, 1), (1, 0)]), (-1, [(0, 0), (0, 1)]))}
check('class of d1151: modulo F(0,0), F(0,2) and single sums only the two corners of the box, which lie in no relation, stay free; modulo F(0,0) alone one more', fr[(1, 2)] == corners and len(fr[(1, 1)]) == 3)
check('sign twist (no symmetry): the same with the three members F(0,0), F(0,2), F(2,0); with two of them one more stays free', fr[(-1, 3)] == corners and len(fr[(-1, 2)]) == 3)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
