"""Addendum v174: where the termwise bound of v173 is attained (Theorems 169, 170, 171; Lemmas P167, P168; Observation M50).
python3 attained.py     about 4 minutes; python-flint, numpy, scipy; reads ../../census2 (cands2.json, results/report2.json, results/stage*.jsonl), writes nothing

f = sum s1^m s2^n q^{(a m^2 + 2b mn + c n^2 + d m + e n)/2} F1(m) F2(n),  zeta = e(h/N), q = zeta e^{-t}.
Part 1  Theorem 169, q = e^{-t}, F = (1/(-q)_m, (-q)_n), s2 = +:  f/psi -> 1/(1 - s1 y^b/2),  psi = sum_n q^{(c n^2+e n)/2} (-q)_n,  y^c (1+y) = 1.
Part 2  Lemma P168: H(U,V) = -a U^2/2 + U V - V^2 - A(U) + A(V) <= pi^2/15 - U log(1/U), with equality only at (0, log phi).
Part 3  Theorem 170, even N, F = (1/(-q)_m, 1/(-q)_n), a = c = 2, b = -1 or 1:  f/E2 -> x^{(d+e)/2} Xi(zeta),  x = X^{1/N}, X^{2+b} = 1 - X.
Part 4  Theorem 171, even N = 2M, F = ((-q)_m, 1/(-q)_n), c = 2, s2 = +:  f/E -> sum_{m<M} s1^m zeta^{(a m^2+d m)/2} (-zeta; zeta)_m lambda_{e+2bm}.
"""
import cmath, collections, json, math, os, sys, time
import numpy as np
from scipy.optimize import brentq
from scipy.special import spence
from flint import arb, acb, ctx
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-112s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
phi = (1 + 5**0.5)/2; PI2 = math.pi**2
Li2 = lambda z: float(spence(1 - z))
A = lambda u: PI2/6 - Li2(math.exp(-u)) if u > 0 else 0.0
B = lambda u: Li2(-math.exp(-u)) + PI2/12
rich = lambda v: (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3          # two Richardson steps for t, t/2, t/4
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
rep = json.load(open(os.path.join(C2, 'results', 'report2.json'))); cls = {e['id']: k for k, v in rep.items() for e in v}
cells = collections.defaultdict(dict)
for st in 'ABCD':
    p = os.path.join(C2, 'results', 'stage%s.jsonl' % st)
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l); cells[int(r['name'][1:])][(r['h'], r['m'])] = r['kappa']
key = lambda x: (x['a'], x['b'], x['c'], x['s1'], x['s2'], x['f1'], x['f2'])
groups = collections.defaultdict(list)
for i, x in cands.items():
    if x['cp'] == '': groups[key(x)].append(i)

def canon(cf):
    a = [int(x) for x in cf[1:]]; nz = [i for i, x in enumerate(a) if x]; v = nz[0]; a = a[v:v + 25]
    if a[0] < 0: a = [-x for x in a]
    b = [x*(-1)**i for i, x in enumerate(a)]
    if b[0] < 0: b = [-x for x in b]
    return tuple(min(a, b))
def series(x, T=60):
    """the double sum of the census record x as a power series mod q^T (a list of integers)"""
    def mul(p, r):
        o = [0]*T
        for i, pi in enumerate(p):
            if pi:
                for j in range(T - i):
                    if r[j]: o[i + j] += pi*r[j]
        return o
    def fac(kind, K):
        out = [[1] + [0]*(T - 1)]
        for k in range(1, K + 1):
            p = out[-1][:]
            if kind == '(-q)':
                for j in range(T - 1, k - 1, -1): p[j] += p[j - k]
            else:
                for j in range(k, T): p[j] -= p[j - k]
            out.append(p)
        return out
    K = 22; F1 = fac(x['f1'], K); F2 = fac(x['f2'], K); o = [0]*T
    for m in range(K + 1):
        for n in range(K + 1):
            E2 = x['a']*m*m + 2*x['b']*m*n + x['c']*n*n + x['d']*m + x['e']*n; assert E2 % 2 == 0
            if 0 <= E2//2 < T:
                p = mul(F1[m], F2[n]); s = x['s1']**m*x['s2']**n
                for j in range(T - E2//2): o[E2//2 + j] += s*p[j]
    return o

print('Part 0. The census records')
sample = [groups[k][0] for k in sorted(groups, key=str) if (k[5], k[6]) in (('1/(-q)', '(-q)'), ('(-q)', '1/(-q)')) and k[2] in (1, 2, 3) and k[4] == 1 and k[3] == -1 and (k[6] == '(-q)' or k[2] == 2)]
sample += [groups[k][0] for k in ((2, -1, 2, -1, 1, '1/(-q)', '1/(-q)'), (2, 1, 2, 1, 1, '1/(-q)', '1/(-q)'), (2, 1, 2, -1, 1, '1/(-q)', '1/(-q)'))]
check('one function of each of the %d classes below: the double sum of the record, as a series, has the canonical coefficients of the census' % len(sample),
      all(canon(series(cands[i])) == canon([0] + list(cands[i]['coeffs'])) or canon(series(cands[i]))[:len(cands[i]['coeffs'])] == tuple(cands[i]['coeffs']) for i in sample))
def phi_series(e, T):
    o = [0]*T; p = [1] + [0]*(T - 1)
    for n in range(T):
        if n:
            for j in range(n, T): p[j] -= p[j - n]
        E1 = n*n + e*n//2
        if E1 >= T: break
        for j in range(T - E1): o[E1 + j] += p[j]
    return o
good = True; T = 36
for b in (-1, 1):
    for s1 in (1, -1):
        for (d, e) in ((0, 2), (2, 4)):
            rec = lambda d_, e_: dict(a=2, b=b, c=2, d=d_, e=e_, s1=s1, s2=1, f1='1/(-q)', f2='1/(-q)')
            L = [x_ + y_ for x_, y_ in zip(series(rec(d, e), T), series(rec(d + 2, e), T))]; R = [2*x_ for x_ in phi_series(e, T)]; G = series(rec(d + 4, e + 2*b), T)
            for j in range(T - 1 - d//2): R[j + 1 + d//2] += s1*G[j]
            good &= L == R
check('as series to q^35: F(d,e) + F(d+2,e) = 2 Phi(e) + s1 q^{1+d/2} F(d+4, e+2b) for the forms (2, -+1, 2), s1 = +-1, (d,e) = (0,2), (2,4)', good)

print('Part 1. Theorem 169: q = e^{-t}, factors 1/(-q)_m and (-q)_n, sign s1 = -1 on m')
yc = lambda c: brentq(lambda y: y**c*(1 + y) - 1, 0, 1)
kc = lambda c: (-c*math.log(yc(c))**2/2 + B(-math.log(yc(c))))/(4*PI2)
def ratio169(x, t):
    a, b, c, d, e, s1 = x['a'], x['b'], x['c'], x['d'], x['e'], x['s1']
    vc = -math.log(yc(c)); N = int((vc + (60*t)**0.5)/t) + 5; Mx = int(40/(math.log(2) - abs(b)*vc if b < 0 else 0.3)) + int(3/t**0.5)
    n = np.arange(N + 1); m = np.arange(Mx + 1)
    lp = np.concatenate(([0], np.cumsum(np.log1p(np.exp(-t*np.arange(1, max(N, Mx) + 1))))))
    lb = -(c*n*n + e*n)*t/2 + lp[:N + 1]; lm = -(a*m*m + d*m)*t/2 - lp[:Mx + 1]
    L = lm[:, None] + lb[None, :] - b*t*np.outer(m, n); mx = L.max()
    S = (((float(s1))**m)[:, None]*np.exp(L - mx)).sum(); psi = np.exp(lb - mx).sum()
    return S/psi, t*(math.log(abs(S)) + mx), t*(math.log(psi) + mx)
G169 = {k: v for k, v in groups.items() if (k[5], k[6]) == ('1/(-q)', '(-q)')}
n169 = sum(len(v) for v in G169.values())
check('%d classes, %d functions with the factors (1/(-q)_m, (-q)_n); all have s1 = -1, s2 = +1' % (len(G169), n169), len(G169) == 19 and n169 == 194 and all(k[3] == -1 and k[4] == 1 for k in G169))
hyp = all(k[1] >= 0 or ((k[0] - 0.5)*k[2] >= k[1]**2 and abs(k[1])*(-math.log(yc(k[2]))) < math.log(2)) for k in G169)
check('hypothesis of Theorem 169 in all classes: b >= 0, or (a - 1/2) c >= b^2 and |b| v_c < log 2 (v_1, v_2, v_3 = %.4f, %.4f, %.4f; log 2 = %.4f)' % (
      -math.log(yc(1)), -math.log(yc(2)), -math.log(yc(3)), math.log(2)), hyp)
print('   k_c(v_c)/(4 pi^2) for c = 1, 2, 3: %.7f (1/240 = %.7f), %.7f, %.7f' % (kc(1), 1/240, kc(2), kc(3)))
worst_k = max(abs(cells[i][(0, 1)] - kc(k[2])) for k, v in G169.items() for i in v)
check('census: the measured exponent at q = 1 of all %d functions is k_c(v_c)/(4 pi^2) (largest difference %.1e)' % (n169, worst_k), worst_k < 2e-6)
nn = collections.Counter((cls[i], k[2]) for k, v in G169.items() for i in v)
print('   census class and c: ' + ', '.join('%s, c = %d: %d' % (a_, c_, n_) for (a_, c_), n_ in sorted(nn.items())))
check('the functions with c = 2 or 3 are the 166 of the class "neither" with the exponents 0.0024569 and 0.0017469', sum(n_ for (a_, c_), n_ in nn.items() if c_ > 1) == 166
      and all(a_ == 'neither' for (a_, c_) in nn if c_ > 1))
print('   class (a, b, c): functions; f/psi at t = 0.01, 0.005, 0.0025 for the first function; extrapolated; 1/(1 + y^b/2); largest error in the class; t log|f| at 0.0025')
TS = (0.01, 0.005, 0.0025); worst = 0
for k in sorted(G169):
    lim = 1/(1 + yc(k[2])**k[1]/2); errs = []; first = None
    for i in G169[k]:
        v = [ratio169(cands[i], t) for t in TS]; ex = rich([w[0] for w in v]); errs.append(abs(ex - lim))
        if first is None: first = (v, ex)
    worst = max(worst, max(errs))
    print('      (%d, %2d, %d): %2d;  %.6f %.6f %.6f;  %.6f;  %.6f;  %.1e;  %.5f (limit %.5f)' % (k[0], k[1], k[2], len(G169[k]), first[0][0][0], first[0][1][0], first[0][2][0], first[1], lim, max(errs),
          first[0][2][1], 4*PI2*kc(k[2])))
check('all %d functions: f/psi extrapolates to 1/(1 + y_c^b/2) within %.1e' % (n169, worst), worst < 2e-5)

print('Part 2. Lemma P168: the maximum of H for the factors ((-q)_m, 1/(-q)_n), c = 2, b = -1')
pm = min(1 - 2*p + 3*p*p - p**3 for p in np.linspace(0, 1, 100001))
check('1 - 2p + 3p^2 - p^3 = (1-p)^2 + p^2 (2-p) > 0 on [0, 1] (minimum %.4f)' % pm, pm > 0.6)
check('Li2(1/phi) = pi^2/10 - log^2 phi; A(log phi) - log^2 phi = pi^2/15', abs(Li2(1/phi) - PI2/10 + math.log(phi)**2) < 1e-14 and abs(A(math.log(phi)) - math.log(phi)**2 - PI2/15) < 1e-14)
Us = np.concatenate((np.linspace(1e-6, 0.05, 200), np.linspace(0.05, 8, 400))); Vs = np.linspace(0, 8, 801)
AU = np.array([A(u) for u in Us]); AV = np.array([A(v) for v in Vs]); gap = {}
for a in (1, 2, 3):
    Hm = (-a*Us[:, None]**2/2 + Us[:, None]*Vs[None, :] - Vs[None, :]**2 - AU[:, None] + AV[None, :]).max(axis=1)
    gap[a] = float((PI2/15 - Hm - np.where(Us < 1, Us*np.log(1/Us), 0)).min())
check('a = 1, 2, 3, on a grid: max_V H(U, V) <= pi^2/15 - U log(1/U) for U < 1 and < pi^2/15 for all U > 0 (smallest gap %.2e)' % min(gap.values()), min(gap.values()) > 0)

print('Part 3. Theorem 170: even order, two factors 1/(-q), a = c = 2')
DE = [(d, e) for d in (0, 2, 4) for e in (0, 2, 4)]
saddleX = lambda b: 0.5 if b == -1 else brentq(lambda X: X**3 + X - 1, 0, 1)
def Xi(b, s1, d, e, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); x = saddleX(b)**(1.0/N); w = [1]
    for c in range(1, N): w.append(w[-1]/(1 + z**c*x))
    return sum(s1**c1*z**((c1*c1 + b*c1*c2 + c2*c2 + (d*c1 + e*c2)//2) % N)*x**((2 + b)*(c1 + c2))*w[c1]*w[c2] for c1 in range(N) for c2 in range(N))
const170 = lambda b, s1, d, e, h, N: saddleX(b)**((d + e)/(2.0*N))*Xi(b, s1, d, e, h, N)
kt170 = {b: (-(2 + b)*math.log(saddleX(b))**2 + 2*A(-math.log(saddleX(b))))/(4*PI2) for b in (-1, 1)}
print('   kappa_term: b = -1: %.7f (1/24 = %.7f), b = 1: %.7f' % (kt170[-1], 1/24, kt170[1]))
CL170 = {(b, s1): (2, b, 2, s1, 1, '1/(-q)', '1/(-q)') for b in (-1, 1) for s1 in (1, -1)}
ids170 = {bs: {(cands[i]['d'], cands[i]['e']): i for i in groups[k]} for bs, k in CL170.items()}
check('the four classes (2, -+1, 2; +-, +) have 6, 9, 6, 9 functions with d, e in {0, 2, 4}', [len(ids170[bs]) for bs in ((-1, 1), (-1, -1), (1, 1), (1, -1))] == [6, 9, 6, 9]
      and all(de in DE for v in ids170.values() for de in v))
ev = [(i, hm, kap, kt170[bs[0]]) for bs, v in ids170.items() for i in v.values() for hm, kap in cells[i].items() if hm[1] % 2 == 0]
check('census: all %d cells of these 30 functions at even order have the exponent kappa_term' % len(ev), all(abs(kap - kt) < 2e-6 for (i, hm, kap, kt) in ev) and len(ev) >= 30)
check('the 15 functions with b = 1 are of the class "neither"', all(cls[i] == 'neither' for bs, v in ids170.items() if bs[0] == 1 for i in v.values()))
bad = 0
for (b, s1) in CL170:
    r = math.sqrt((1 + saddleX(b)**0.5)/(1 - saddleX(b)**0.5))
    for (d, e) in DE:
        s_1 = s1*(-1)**((2 + d)//2); s_2 = (-1)**((2 + e)//2)
        bad += abs(Xi(b, s1, d, e, 1, 2) - (1 + s_1*r + s_2*r + (-1)**b*s_1*s_2*r*r)) > 1e-10
check('zeta = -1: Xi = 1 + sigma1 r + sigma2 r + (-1)^b sigma1 sigma2 r^2, r = sqrt((1+x)/(1-x)) (b = -1: r = 1 + sqrt 2 = %.5f; b = 1: r = %.5f)' % (
      1 + 2**0.5, math.sqrt((1 + saddleX(1)**0.5)/(1 - saddleX(1)**0.5))), bad == 0)
zeros = collections.defaultdict(list); small = {}
for (b, s1) in CL170:
    small[(b, s1)] = 9.0
    for N in range(2, 21, 2):
        for h in range(1, N):
            if math.gcd(h, N) > 1: continue
            for (d, e) in DE:
                v = abs(const170(b, s1, d, e, h, N))
                if v < 1e-9: zeros[(b, s1)].append((d, e, h, N))
                else: small[(b, s1)] = min(small[(b, s1)], v)
for bs in CL170: print('   class (2, %2d, 2; %s, +): zeros of the constant for N <= 20, as (d, e, h, N): %s; smallest other modulus %.4f' % (bs[0], '+' if bs[1] > 0 else '-', zeros[bs] or 'none', small[bs]))
check('zeros for N <= 20: b = 1: none; (+,+), b = -1: (2,2) at -1; (-,+), b = -1: (0,2), (4,2) at -1, (2,2), (2,4) at +-i, (4,2) at e(+-1/6)',
      not zeros[(1, 1)] and not zeros[(1, -1)] and zeros[(-1, 1)] == [(2, 2, 1, 2)] and
      sorted(zeros[(-1, -1)]) == sorted([(0, 2, 1, 2), (4, 2, 1, 2), (2, 2, 1, 4), (2, 4, 1, 4), (2, 2, 3, 4), (2, 4, 3, 4), (4, 2, 1, 6), (4, 2, 5, 6)]))
pat = True
for N in range(2, 15, 2):
    want = {(d, (2*N - d) % (2*N)) for d in range(2, 2*N, 4)} | ({(N, N + 2), (N + 2, N)} if N % 4 == 0 else set())
    for h in range(1, N):
        if math.gcd(h, N) == 1:
            pat &= {(d, e) for d in range(0, 2*N, 2) for e in range(0, 2*N, 2) if abs(Xi(-1, 1, d, e, h, N)) < 1e-9} == want
            pat &= not any(abs(Xi(1, 1, d, e, h, N)) < 1e-9 for d in range(0, 2*N, 2) for e in range(0, 2*N, 2))
check('N <= 14, (d, e) mod 2N: b = -1: Xi = 0 exactly for d + e = 0 mod 2N with d = 2 mod 4, and for {d, e} = {N, N+2} if 4 | N; b = 1: no zero', pat)
rel = 0
for (b, s1) in CL170:
    for N in range(2, 11, 2):
        x = saddleX(b)**(1.0/N)
        for h in range(1, N):
            if math.gcd(h, N) == 1:
                z = cmath.exp(2j*cmath.pi*h/N)
                rel = max([rel] + [abs(Xi(b, s1, d, e, h, N) + x*Xi(b, s1, d + 2, e, h, N) - s1*x**(2 + b)*z**(1 + d//2)*Xi(b, s1, d + 4, e + 2*b, h, N)) for d in range(0, 2*N, 2) for e in range(0, 2*N, 2)])
check('the four classes, N <= 10, all (d, e) mod 2N: Xi_{d,e} + x Xi_{d+2,e} = s1 x^{2+b} zeta^{1+d/2} Xi_{d+4,e+2b} (largest defect %.1e)' % rel, rel < 1e-10)

def sums170(t, h, N, b, s1):
    """F(d,e)/E2 for d, e in {0,2,4} at q = e(h/N) e^{-t}, and t log|E2|"""
    ctx.prec = 300 + int(1.5/t); u = arb(-t).exp(); q = (acb(0, 2*h)*acb.pi()/N).exp()*u
    u0 = -math.log(saddleX(b))/N; NN = int((u0 + (170*t)**0.5)/t) + 10
    qn = [acb(1)]
    for n in range(1, NN + 2): qn.append(qn[-1]*q)
    a = [acb(1)]
    for n in range(1, NN + 1): a.append(a[-1]*qn[n]*qn[n - 1]/(1 + qn[n]))
    F = {k: acb(0) for k in DE}; E2 = acb(0)
    for m in range(NN + 1):
        w = 1/qn[m] if b == -1 else qn[m]; wn = acb(1); s = [acb(0), acb(0), acb(0)]; e2 = acb(0)
        for n in range(NN + 1):
            x_ = a[n]*wn; s[0] += x_; x1 = x_*qn[n]; s[1] += x1; s[2] += x1*qn[n]
            if m % N == 0 and n % N == 0: e2 += x_
            wn = wn*w
        am = a[m]*(s1**m); E2 += a[m]*e2
        for (d, e) in DE: F[(d, e)] += am*qn[m]**(d//2)*s[e//2]
    return {k: complex(F[k]/E2) for k in DE}, t*float(abs(E2).log())
print('   F(d,e)/E2 at q = zeta e^{-t}: largest error of the extrapolated value against x^{(d+e)/2} Xi, over the functions of the class with a constant that is not 0')
slopes = {}
for (h, N), ts, classes in (((1, 2), (0.01, 0.005, 0.0025), ((-1, -1), (1, 1), (1, -1))), ((1, 4), (0.002, 0.001, 0.0005), ((-1, -1), (1, 1), (1, -1))), ((1, 6), (0.001, 0.0005, 0.00025), ((1, 1),))):
    for (b, s1) in classes:
        data = [sums170(t, h, N, b, s1) for t in ts]; worst = 0; scale = 0; tgt = 4*PI2*kt170[b]/N**2
        for k in ids170[(b, s1)]:
            v = [x[0][k] for x in data]; L = const170(b, s1, *k, h, N)
            if abs(L) > 1e-9: worst = max(worst, abs(rich(v) - L)); scale = max(scale, abs(L))
            else: slopes[(b, s1, k, h, N)] = [x[0][k]/t for x, t in zip(data, ts)]
        tl = [x[1] for x in data]
        print('      zeta = e(%d/%d), class (2, %2d, 2; %s, +): error %.1e (largest constant %.2f); t log|E2| = %.5f, %.5f, %.5f -> %.5f (4 pi^2 kappa_term/N^2 = %.5f) [%.0f s]' % (
              h, N, b, '+' if s1 > 0 else '-', worst, scale, tl[0], tl[1], tl[2], rich(tl), tgt, time.time() - t0), flush=True)
        check('      within 2e-5 of the largest constant; t log|E2| within 3 t log(1/t) of its limit at the smallest t and approaching it', worst < 2e-5*scale and abs(tl[2] - tgt) < 3*ts[2]*math.log(1/ts[2]) and abs(tl[2] - tgt) < abs(tl[0] - tgt))
print('   where the constant is 0: F(d,e)/(t E2) at the three values of t')
for (b, s1, k, h, N), v in sorted(slopes.items(), key=str):
    print('      d%d (d, e) = %s at e(%d/%d): ' % (ids170[(b, s1)][k], k, h, N) + ', '.join('%.4f%+.4fi' % (x.real, x.imag) for x in v) + ';  linear extrapolation %.4f%+.4fi' % ((2*v[2] - v[1]).real, (2*v[2] - v[1]).imag))
check('at the 4 zeros among these (d1187, d1315 at -1; d1254, d1279 at i) F/E2 = O(t): F/(t E2) changes by less than 4 percent from t/2 to t/4', len(slopes) == 4 and
      all(abs(v[2] - v[1]) < 0.04*abs(v[2]) for v in slopes.values()))
r2 = 1 + 2**0.5
print('   at -1: -(1 + sqrt 2)/sqrt 2 = %.4f, -(3/2)(1 + sqrt 2)/sqrt 2 = %.4f' % (-r2/2**0.5, -1.5*r2/2**0.5))

print('Part 4. Theorem 171: even order, factors (-q)_m and 1/(-q)_n, c = 2, sign s1 = -1 on m')
def Lam(e, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); s = 0; w = 1
    for c in range(N):
        if c: w = w/(1 + z**c*x)
        s += z**((c*c + e*c//2) % N)*x**(2*c + e/2)*w
    return s
def lam(e, h, N):
    if e >= 0: return Lam(e, h, N)
    return cmath.exp(2j*cmath.pi*h/N)**(1 + e//2)*lam(e + 4, h, N) - lam(e + 2, h, N)
def const171(a, b, d, e, s1, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); s = 0; p = 1
    for m in range(N//2):
        if m: p *= 1 + z**m
        s += s1**m*z**(((a*m*m + d*m)//2) % N)*p*lam(e + 2*b*m, h, N)
    return s
G171 = {k: v for k, v in groups.items() if (k[5], k[6]) == ('(-q)', '1/(-q)') and k[2] == 2 and k[3] == -1}
n171 = sum(len(v) for v in G171.values())
check('%d classes (a, b, 2; -, +; (-q), 1/(-q)), %d functions; (a, b) = (1,+-1), (2,+-1), (3,+-1), (3,2); e in {0, 2, 4}' % (len(G171), n171), n171 == 66 and
      sorted((k[0], k[1]) for k in G171) == [(1, -1), (1, 1), (2, -1), (2, 1), (3, -1), (3, 1), (3, 2)] and all(cands[i]['e'] in (0, 2, 4) for v in G171.values() for i in v))
ev = [(i, hm, kap) for v in G171.values() for i in v for hm, kap in cells[i].items() if hm[1] % 2 == 0]
check('census: all %d cells of these functions at even order have the exponent 1/60' % len(ev), all(abs(kap - 1/60) < 2e-6 for (i, hm, kap) in ev) and len(ev) >= 66)
check('zeta = -1: Lambda_e/Lambda_0 = 1, -phi, 1/phi for e = 0, 2, 4, and the constant of every function is Lambda_e(-1)', all(abs(Lam(e, 1, 2)/Lam(0, 1, 2) - v) < 1e-12 for e, v in ((0, 1), (2, -phi), (4, 1/phi)))
      and all(abs(const171(k[0], k[1], cands[i]['d'], cands[i]['e'], -1, 1, 2) - Lam(cands[i]['e'], 1, 2)) < 1e-12 for k, v in G171.items() for i in v))
sm = min(abs(const171(k[0], k[1], cands[i]['d'], cands[i]['e'], -1, h, N)) for k, v in G171.items() for i in v for N in range(2, 21, 2) for h in range(1, N) if math.gcd(h, N) == 1)
check('the constants of the 66 functions are not 0 at any primitive root of even order N <= 20 (smallest modulus %.4f)' % sm, sm > 0.5)
def run171(t, h, N, a, b, d, s1):
    """f/E for e = 0, 2, 4 at q = e(h/N) e^{-t}; the last term of the sum over m, divided by E"""
    ctx.prec = 300 + int(1.5/t); u = arb(-t).exp(); q = (acb(0, 2*h)*acb.pi()/N).exp()*u
    mmax = 30*N; NN = int((math.log(phi)/N + (170*t)**0.5)/t) + 10 + (mmax if b < 0 else 0)
    qn = [acb(1)]
    for n in range(1, NN + 2): qn.append(qn[-1]*q)
    an = [acb(1)]
    for n in range(1, NN + 1): an.append(an[-1]*qn[n]*qn[n - 1]/(1 + qn[n]))
    E = acb(0)
    for n in range(0, NN + 1, N): E += an[n]
    F = [acb(0)]*3; pm = acb(1); qinv = 1/q; last = 0
    for m in range(mmax + 1):
        if m: pm = pm*(1 + qn[m])
        pref = pm*q**((a*m*m + d*m)//2)*(s1**m); w = (q if b > 0 else qinv)**(abs(b)*m); wn = acb(1); s = [acb(0), acb(0), acb(0)]
        for n in range(NN + 1):
            x_ = an[n]*wn; s[0] += x_; x1 = x_*qn[n]; s[1] += x1; s[2] += x1*qn[n]; wn = wn*w
        F = [F[i] + pref*s[i] for i in range(3)]; last = max(float(abs(pref*s[i]/E).mid()) for i in range(3))
    return [complex(f/E) for f in F], last
print('   f/E at q = zeta e^{-t}: largest relative error of the extrapolated value against the constant, over the functions of the class')
for (h, N), ts, pick in (((1, 2), (0.004, 0.002, 0.001), None), ((1, 4), (0.001, 0.0005, 0.00025), {(1, -1): 1, (2, -1): 0, (3, 2): -1, (2, 1): 2}), ((1, 6), (0.001, 0.0005, 0.00025), {(1, -1): 3})):
    for k in sorted(G171):
        ds = sorted({cands[i]['d'] for i in G171[k]})
        if pick is not None:
            if (k[0], k[1]) not in pick: continue
            ds = [pick[(k[0], k[1])]]
        worst = 0; lastm = 0
        for d in ds:
            data = [run171(t, h, N, k[0], k[1], d, -1) for t in ts]; lastm = max(lastm, max(x[1] for x in data))
            for j, e in enumerate((0, 2, 4)):
                L = const171(k[0], k[1], d, e, -1, h, N); worst = max(worst, abs(rich([x[0][j] for x in data]) - L)/abs(L))
        print('      zeta = e(%d/%d), class (%d, %2d, 2), d = %s: error %.1e; last term of the sum over m, divided by E: %.0e [%.0f s]' % (h, N, k[0], k[1], ds, worst, lastm, time.time() - t0), flush=True)
        tol = 3e-5 if N <= 4 else 2e-4
        check('      within %.0e (relative)' % tol, worst < tol and lastm < 1e-12)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
