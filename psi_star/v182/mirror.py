"""Addendum v182: the class of d1152 (two factors (-q), form (2, -1, 2)) and the mirror of an alternating variable.
   Part A: identities in the class, searches for further relations, the expansion at q = 1 (Lemma P176, Observation M58).
   Part B: the mirror h -> -1-h of a variable with 1/(-q) and an odd coefficient: pairs of census functions that agree to all
           orders in t at every root of unity of even order (Theorems 190, 191, Corollary 48, Observation M59).
python3 mirror.py     about 2 minutes; python-flint, numpy; reads ../../census2/cands2.json, writes nothing
"""
import cmath, collections, json, math, os, sys, time
import numpy as np
from flint import arb, acb, ctx, fmpz_poly, nmod_mat
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-118s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}

print('Part 1. The class of d1152: G(d, e) = sum q^{m^2 - mn + n^2 + (dm + en)/2} (-q)_m (-q)_n, as series to q^420')
T = 420; MX = int(math.sqrt(T)) + 30
def trunc(p): return fmpz_poly(p.coeffs()[:T])
P = [fmpz_poly([1])]
for n in range(1, MX + 12): P.append(trunc(P[-1]*fmpz_poly([1] + [0]*(n - 1) + [1])))
def shift(p, k): return fmpz_poly([0]*k + p.coeffs()[:max(0, T - k)]) if k < T else fmpz_poly([0])
def G(d, e):
    tot = fmpz_poly([0])
    for m in range(MX + 1):
        for n in range(MX + 1):
            E = m*m - m*n + n*n + (d*m + e*n)//2
            if 0 <= E < T: tot += shift(trunc(P[m]*P[n]), E)
    return trunc(tot)
def one(c2, e2):
    """sum q^{(c2 n^2 + e2 n)/2} (-q)_n"""
    tot = fmpz_poly([0])
    for n in range(MX + 1):
        E = (c2*n*n + e2*n)//2
        if 0 <= E < T: tot += shift(P[n], E)
    return trunc(tot)
def A(d, j):
    """sum q^{n^2 + (d + j) n} (-q)_n (-q)_{n+d}"""
    tot = fmpz_poly([0])
    for n in range(MX + 1):
        E = n*n + d*n + j*n
        if E < T: tot += shift(trunc(P[n]*P[n + d]), E)
    return trunc(tot)
GG = {de: G(*de) for de in [(0, 0), (0, 2), (0, 4), (2, 2), (2, 4), (4, 4), (4, 0), (6, 0), (4, 2), (6, 2), (2, 0)]}; Psi = {e: one(2, e) for e in (0, 2, 4, 6)}; ONE = fmpz_poly([1])
ids = {(x['d'], x['e']): x['id'] for x in cands.values() if x['cp'] == '' and x['f1'] == x['f2'] == '(-q)' and (x['a'], x['b'], x['c'], x['s1'], x['s2']) == (2, -1, 2, 1, 1)}
check('the six census functions: %s; d1152 = G(0, 0) = 1 + 3q + 4q^2 + 3q^3 + 7q^4 + ...' % ', '.join('d%d = G%s' % (ids[k], k) for k in sorted(ids)), sorted(ids) == [(0, 0), (0, 2), (0, 4), (2, 2), (2, 4), (4, 4)] and GG[(0, 0)].coeffs()[:5] == [1, 3, 4, 3, 7])
r1 = all(GG[(d, e)] == trunc(Psi[e] + shift(GG[(d + 4, e - 2)], 1 + d//2) + shift(GG[(d + 6, e - 2)], 2 + d//2)) for (d, e) in ((0, 2), (0, 4)))
check('Lemma P176 (a): G(d, e) = Psi(e) + q^{1+d/2} G(d+4, e-2) + q^{2+d/2} G(d+6, e-2) at (0, 2), (0, 4); G(d, e) = G(e, d)', r1 and GG[(2, 0)] == GG[(0, 2)])
check('Lemma P176 (b): G(0,0) = q G(2,2) + 2 q^2 G(2,4) + q^3 G(4,4) + 2 Psi(0) - 1  (d1152, d1244, d1269, d1329)', GG[(0, 0)] == trunc(shift(GG[(2, 2)], 1) + 2*shift(GG[(2, 4)], 2) + shift(GG[(4, 4)], 3) + 2*Psi[0] - ONE))
check('Lemma P176 (c): Psi(e) = 1 + q^{1+e/2} Psi(e+4) + q^{2+e/2} Psi(e+6) for e = 0', Psi[0] == trunc(ONE + shift(Psi[4], 1) + shift(Psi[6], 2)))
diag = GG[(0, 0)] == trunc(A(0, 0) + 2*sum((shift(A(d, 0), d*d) for d in range(1, 21)), fmpz_poly([0])))
ra = all(A(d + 1, j) == trunc(A(d, j + 1) + shift(A(d, j + 2), d + 1)) for d in range(3) for j in range(3))
rb = all(A(d, j) == trunc(P[d] + shift(A(d, j + 2), 1 + d + j) + shift(A(d, j + 3), 2 + d + j) + shift(A(d, j + 3), 2 + 2*d + j) + shift(A(d, j + 4), 3 + 2*d + j)) for d in range(3) for j in range(3))
check('Lemma P176 (d): G(0,0) = S_0 + 2 sum_d q^{d^2} S_d, S_d = A_d(0); A_{d+1}(j) = A_d(j+1) + q^{d+1} A_d(j+2); A_d(j) = (-q)_d + q^{1+d+j} [A_d(j+2) + (q + q^{d+1}) A_d(j+3) + q^{d+2} A_d(j+4)]', diag and ra and rb)

print('Part 2. Observation M58: searches for relations with polynomial coefficients (rank modulo 2^31 - 1 on %d coefficients)' % T)
pmod = 2**31 - 1
def nrel(funcs, D):
    cols = []
    for b in funcs:
        for k in range(D + 1): cols.append([int(c) % pmod for c in (shift(b, k).coeffs() + [0]*T)[:T]])
    M = nmod_mat(T, len(cols), [cols[j][i] for i in range(T) for j in range(len(cols))], pmod)
    return len(cols) - M.rank()
six = [GG[k] for k in sorted(ids)]; base = [Psi[0], Psi[2], Psi[4], ONE]
n6 = [nrel(six + base, D) for D in (6, 10, 14)]; n3 = nrel([GG[(0, 0)], GG[(0, 2)], GG[(2, 2)]] + base, 14); n5 = nrel([GG[(0, 0)], GG[(0, 2)], GG[(0, 4)], GG[(2, 2)], GG[(2, 4)]] + base, 14)
check('(a) the six functions, Psi(0), Psi(2), Psi(4), 1: relations of degree <= 6, 10, 14: %s, that is one relation (of degree 3: Lemma P176 (b)); none without d1329; none among d1152, d1177, d1244' % n6, n6 == [4, 8, 12] and n3 == 0 and n5 == 0)
psi1 = one(1, 1); psi0 = shift(one(1, 3), 1)
check('    the fifth-order functions psi_1 = sum q^{n(n+1)/2} (-q)_n = 1 + q + q^2 + ..., psi_0 = sum q^{(n+1)(n+2)/2} (-q)_n = q + q^3 + q^4 + ...', psi1.coeffs()[:7] == [1, 1, 1, 1, 1, 1, 2] and psi0.coeffs()[:6] == [0, 1, 0, 1, 1, 0])
npsi = nrel([GG[(0, 0)], trunc(psi0*psi0), trunc(psi0*psi1), trunc(psi1*psi1), psi0, psi1, ONE], 16)
check('(b) d1152 with psi_0^2, psi_0 psi_1, psi_1^2, psi_0, psi_1, 1: no relation of degree <= 16 (%d)' % npsi, npsi == 0)
S = [A(d, 0) for d in range(5)]; ns4 = nrel(S[:4] + [ONE], 12); ns5 = [nrel(S + [ONE], D) for D in (8, 12)]
check('(c) the diagonals S_0, ..., S_3 and 1: no relation of degree <= 12; S_0, ..., S_4 and 1: %s relations of degree <= 8, 12 (one recurrence of five terms)' % ns5, ns4 == 0 and ns5 == [4, 8])
def Gnum(t):
    """log G(0,0)(e^{-t}) in double precision"""
    mx = int(3.0/t) + 200; n = np.arange(mx + 1); lp = np.concatenate([[0.0], np.cumsum(np.log1p(np.exp(-t*n[1:])))]); a = -t*n*n + lp; parts = []
    for m0 in range(0, mx + 1, 400):
        Z = a[m0:m0 + 400][:, None] + a[None, :] + t*n[m0:m0 + 400][:, None]*n[None, :]; mz = Z.max(); parts.append((mz, np.exp(Z - mz).sum()))
    M = max(p[0] for p in parts)
    return M + math.log(sum(p[1]*math.exp(p[0] - M) for p in parts))
phi = (1 + 5**0.5)/2; sig = 1/phi**2; Cpred = math.pi*phi/math.sqrt((1 + sig)*(3 + sig))
ts = [0.01/2**k for k in range(5)]; F = [math.exp(Gnum(t) - math.pi**2/(30*t))*t/Cpred for t in ts]
r1_ = [2*F[i + 1] - F[i] for i in range(4)]; r2_ = [(4*r1_[i + 1] - r1_[i])/3 for i in range(3)]; lim = (8*r2_[2] - r2_[1])/7
a1 = [(F[i] - F[i + 1])/(ts[i] - ts[i + 1]) for i in range(4)]; a1r = [2*a1[i + 1] - a1[i] for i in range(3)]; a1v = (4*a1r[2] - a1r[1])/3
a2 = [(F[i] - 1 - a1v*ts[i])/ts[i]**2 for i in range(5)]
print('      F(t) = d1152(e^{-t}) t e^{-pi^2/(30t)}/C, C = pi phi/sqrt((1+s)(3+s)) = %.9f, s = 1/phi^2: %s at t = 0.01/2^k' % (Cpred, ' '.join('%.10f' % v for v in F)))
print('      extrapolated limit %.12f; a_1 = %.8f; a_2 = %.6f (from t = 0.0025); a_1^2/2 = %.6f; census: gamma = %.8f' % (lim, a1v, a2[2], a1v**2/2, 0.08983446688547674))
check('(d) q = 1: d1152(e^{-t}) = (C/t) e^{pi^2/(30t)} (1 + a_1 t + a_2 t^2 + ...) with this C (within 1e-10), a_1 = 0.089915, a_2 = -0.00118; a_2 is not a_1^2/2, so F is not e^{a_1 t}',
      abs(lim - 1) < 1e-10 and abs(a1v - 0.089915) < 2e-6 and abs(a2[2] + 0.00118) < 2e-5 and abs(a2[2] - a1v**2/2) > 0.005)
def psi1num(t):
    mx = int(12/t**0.5 + 2/t); n = np.arange(mx + 1); a = -t*n*(n + 1)/2 + np.concatenate([[0.0], np.cumsum(np.log1p(np.exp(-t*n[1:])))]); m = a.max()
    return math.exp(m + math.log(np.exp(a - m).sum()) - math.pi**2/(60*t))*math.sqrt(t)
p1 = [psi1num(t)/math.sqrt(math.pi/(1 + sig)) for t in (0.001, 0.0005)]
check('    psi_1(e^{-t}) sqrt(t) e^{-pi^2/(60t)} -> sqrt(pi/(1+s)) (ratio %.8f, %.8f, extrapolated %.8f); C/(pi/(1+s)) = phi sqrt((10 - sqrt 5)/19)' % (p1[0], p1[1], 2*p1[1] - p1[0]),
      abs(2*p1[1] - p1[0] - 1) < 1e-6 and abs(Cpred/(math.pi/(1 + sig)) - phi*math.sqrt((10 - 5**0.5)/19)) < 1e-12)
N4 = (50 - 14*5**0.5); check('    (C/pi)^2 = phi^2/((1+s)(3+s)) = 4 phi^2/(50 - 14 sqrt 5); the norm of 50 - 14 sqrt 5 is 1520 = 16 * 95, and neither 95 nor 5 * 95 is a square',
                              abs((Cpred/math.pi)**2 - 4*phi**2/N4) < 1e-12 and 50*50 - 5*14*14 == 1520)

print('Part 3. The mirror: all pairs in the census   [%.0f s]' % (time.time() - t0))
FL = {'(-q)': 1, '1/(-q)': -1}
ST = {i: x for i, x in cands.items() if x['cp'] == '' and x['f1'] in FL and x['f2'] in FL}
idx = {(x['f1'], x['f2'], x['a'], x['b'], x['c'], x['d'], x['e'], x['s1'], x['s2']): i for i, x in ST.items()}
par = lambda x: (x['a'], x['d'], x['s1'], x['c'], x['e'], x['s2'], x['b'], FL[x['f1']], FL[x['f2']])
def flip(x, var):
    """the mirror of variable var (1 or 2) and the factor (c0, k): f = c0 q^k * mirror, asymptotically; None if the variable is not 1/(-q) with an odd coefficient >= 3"""
    a, b, c, d, e, s1, s2, f1, f2 = x['a'], x['b'], x['c'], x['d'], x['e'], x['s1'], x['s2'], x['f1'], x['f2']
    if var == 1:
        if f1 != '1/(-q)' or a % 2 == 0 or a < 3: return None
        return dict(f1='(-q)', f2=f2, a=a - 1, b=-b, c=c, d=2*a - 1 - d, e=e - 2*b, s1=s1, s2=s2), (-2*s1, (a - d)//2)
    if f2 != '1/(-q)' or c % 2 == 0 or c < 3: return None
    return dict(f1=f1, f2='(-q)', a=a, b=-b, c=c - 1, d=d - 2*b, e=2*c - 1 - e, s1=s1, s2=s2), (-2*s2, (c - e)//2)
def find(y):
    k = (y['f1'], y['f2'], y['a'], y['b'], y['c'], y['d'], y['e'], y['s1'], y['s2'])
    return idx.get(k) or idx.get((k[1], k[0], k[4], k[3], k[2], k[6], k[5], k[8], k[7]))
edges = []; kinds = collections.Counter(); status = collections.Counter()
for i, x in sorted(ST.items()):
    for var in (1, 2):
        r = flip(x, var)
        if r is None: continue
        y, pref = r; j = find(y); status['in the census' if j else ('mirror form not positive definite' if y['a']*y['c'] <= y['b']**2 else 'mirror not in the census')] += 1
        if j:
            other = (x['f2'], x['c']) if var == 1 else (x['f1'], x['a'])
            kind = 'a' if other[0] == '(-q)' else ('b' if other[1] % 2 else 'c'); kinds[kind] += 1; edges.append((i, var, j, pref, kind))
print('      variables with 1/(-q) and the coefficient 3 in the census: %s' % dict(status))
print('      pairs in the census: %d; the other variable has (-q): %d (Theorem 190 (a)); 1/(-q) with an odd coefficient: %d (Theorem 190 (b)); 1/(-q) with the coefficient 2: %d (Theorem 191)' % (len(edges), kinds['a'], kinds['b'], kinds['c']))
check('144 pairs: 72 + 48 + 24; 131 functions have a mirror in the census, 136 are a mirror', (len(edges), kinds['a'], kinds['b'], kinds['c']) == (144, 72, 48, 24) and len({e[0] for e in edges}) == 131 and len({e[2] for e in edges}) == 136)
both = [(i, find(flip(flip(ST[i], 1)[0], 2)[0])) for i, x in sorted(ST.items()) if flip(x, 1) and flip(x, 2) and flip(flip(x, 1)[0], 2) and find(flip(flip(x, 1)[0], 2)[0])]
m1152 = sorted((i, j) for i, j in both if j in ids.values())
check('both variables mirrored: %d pairs in the census; the six functions of the class of d1152 are the double mirrors of %s' % (len(both), ', '.join('d%d (d%d)' % ij for ij in m1152)), len(both) == 19 and len(m1152) == 6)

class Q:
    def __init__(self, h, N, t):
        self.N = N; self.t = t; self.u = arb(-t).exp(); self.zp = [(acb(0, 2*h*c)*acb.pi()/N).exp() for c in range(N)]
    def pow(self, k): return self.zp[k % self.N]*self.u**k
def prods(q, mx):
    Pq = [acb(1)]; lg = acb(0); uk = arb(1)
    for m in range(1, mx + 1): uk = uk*q.u; lg += (1 + q.zp[m % q.N]*uk).log(); Pq.append(lg.exp())
    return Pq
def fsum(p, q, mx, Pq):
    a, d, s1, c, e, s2, b, F1, F2 = p; N = q.N
    A1 = [s1**m*q.pow((a*m*m + d*m)//2)*(Pq[m] if F1 > 0 else 1/Pq[m]) for m in range(mx + 1)]
    A2 = [s2**n*q.pow((c*n*n + e*n)//2)*(Pq[n] if F2 > 0 else 1/Pq[n]) for n in range(mx + 1)]
    f = acb(0)
    for m in range(mx + 1):
        rho = q.u**(b*m); ph = (b*m) % N; rn = arb(1); s = acb(0)
        for n in range(mx + 1):
            s += A2[n]*q.zp[(ph*n) % N]*rn; rn = rn*rho
        f += A1[m]*s
    return f
res = collections.defaultdict(list)
for te in (0.04, 0.02):
    t = te/4; ctx.prec = 500 + int(8/te); q = Q(1, 2, t); mx = int(3.2*2/te) + 50; Pq = prods(q, mx); cache = {}
    def val(i):
        if i not in cache: cache[i] = fsum(par(ST[i]), q, mx, Pq)
        return cache[i]
    for (i, var, j, pref, kind) in edges:
        f = val(i); D = f - pref[0]*q.pow(pref[1])*val(j); assert D.rad() < 1e-3*abs(D).mid() + 1e-60
        res[(i, var, j, kind)].append(float(abs(D).mid())/float(abs(f).mid()))
print('      q = -e^{-t}: |f - c q^k g|/|f| at N^2 t = 0.04 and 0.02, by the kind of the other variable   [%.0f s]' % (time.time() - t0))
good = True
for kind, lbl in (('a', '(-q)'), ('b', '1/(-q), odd coefficient'), ('c', '1/(-q), coefficient 2 (f and g grow like E)')):
    L = [v for k, v in res.items() if k[3] == kind]; good &= max(v[1] for v in L) < 2e-8 and max(v[1]/v[0] for v in L) < 1e-3
    print('      %-46s %3d pairs: %.1e to %.1e at 0.04; %.1e to %.1e at 0.02' % (lbl + ':', len(L), min(v[0] for v in L), max(v[0] for v in L), min(v[1] for v in L), max(v[1] for v in L)))
check('Observation M59 (a): all 144 pairs: the relative difference is below 2e-8 at N^2 t = 0.02 and falls by more than 1000 from 0.04 to 0.02', good)

print('Part 4. Samples at other roots, N^2 t = 0.04, 0.02, 0.01   [%.0f s]' % (time.time() - t0))
def pair(x, h, N, TE=(0.04, 0.02, 0.01)):
    y, pref = flip(x, 1); out = []
    if flip(y, 2) and x['f2'] == '1/(-q)' and x['c'] % 2:
        y2, pref2 = flip(y, 2); y, pref = y2, (pref[0]*pref2[0], pref[1] + pref2[1])
    for te in TE:
        t = te/N**2; ctx.prec = 600 + int(8/te); q = Q(h, N, t); mx = int(3.2*N/te) + 50; Pq = prods(q, mx)
        f = fsum(par(x), q, mx, Pq); D = f - pref[0]*q.pow(pref[1])*fsum(par(y), q, mx, Pq); out.append((float(abs(D).mid())/float(abs(f).mid()), te))
    return out, y, pref
good = True; rates = []
for (i, h, N) in ((3821, 1, 2), (3821, 1, 4), (3844, 1, 6), (3821, 1, 3)):
    out, y, pref = pair(ST[i], h, N); j = find(y)
    print('      d%d and %d q^%d d%d at e(%d/%d): relative difference %s; N^2 t log: %s   [%.0f s]' % (i, pref[0], pref[1], j, h, N, ' '.join('%.1e' % o[0] for o in out), ' '.join('%.3f' % (o[1]*math.log(o[0])) for o in out), time.time() - t0), flush=True)
    if N % 2 == 0: good &= out[2][0] < 1e-15 and out[2][0] < out[1][0]**1.8; rates.append(out[2][1]*math.log(out[2][0]))
    else: good &= out[2][0] > 1e6
check('Observation M59 (b): at -1, i, e(1/6) the difference is below 1e-15 at N^2 t = 0.01, with N^2 t log between %.2f and %.2f (W(3) = -0.4498); at e(1/3) it is not small' % (min(rates), max(rates)), good and -0.46 < min(rates) and max(rates) < -0.35)
out1 = []
for te in (0.04, 0.02, 0.01):
    ctx.prec = 600 + int(8/te); q = Q(1, 2, te/4); mx = int(3.2*2/te) + 50; Pq = prods(q, mx)
    I = sum((q.pow((3*h*h + h)//2)/Pq[h] for h in range(mx + 1)), acb(0)); Gm = sum((q.pow(h*h + 2*h)*Pq[h] for h in range(mx + 1)), acb(0)); out1.append(float(abs(I + 2*q.pow(1)*Gm).mid()))
check('one variable: sum q^{(3h^2+h)/2}/(-q)_h + 2q sum q^{h^2+2h} (-q)_h at q = -e^{-t}: %s' % ' '.join('%.1e' % v for v in out1), out1[2] < 1e-15 and out1[1] < 1e-6)
print('all checks passed: %s   [%.0f s]' % (ok, time.time() - t0))
