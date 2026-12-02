"""Wider reduction test for the bounded (quantum type) and mock rank-2 sums of census2 (Claude Opus, 2 Dec 2026).
Basis W = the 31 known series of reduce.py, plus
  partial theta functions  PT(a, b, s) = sum_{n>=0} s^n q^{n(an+b)/2}  (a = 1..6, a + b even, s = +-1),
  half Appell-Lerch sums   AL(A, k, c, a, s, t) = sum_{n>=0} s^n q^{(An^2 + cn)/2}/(1 - t q^{kn + a})
                           (A = 1..6, step k = 1, 2, 4, a = 1..k+1, s, t = +-1).
  A bilateral Appell-Lerch sum m(x, q^k, z) with x, z powers of q (times signs) is a sum of two half sums of this kind, so the
  classical mock theta functions and the mu-functions of Folsom-Garthwaite-Kang-Swisher-Treneer (arXiv:1604.00941) are, up to the
  theta or eta quotient in front, in the span.
Test: E(q)*T in the span of W (constant coefficients), for an eta/theta-quotient multiplier E from the list. Exact over F_p on
M coefficients. Controls: Ramanujan's third-order f, omega and the second-order A(q) must be found.
Needs series_cache_1500.npz (python3 cache_series.py 1500). Usage: python3 reduce_wide.py [M = 1500]"""
import json, sys, time, collections, numpy as np
P = 2**31 - 1
from series2 import P as P2
P = P2
t0 = time.time()
M = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
cache = np.load('series_cache_1500.npz'); ids = [int(i) for i in cache['ids']]; ser = {i: cache['ser'][k][:M + 1] % P for k, i in enumerate(ids)}
R = {r['id']: r for r in json.load(open('cands2.json'))}
def z(): return np.zeros(M + 1, dtype=np.int64)
def mul(a, b): 
    c = z()
    nz = np.nonzero(a)[0]
    for i in nz: c[i:] = (c[i:] + int(a[i])*b[:M + 1 - i]) % P
    return c
def div_fac(t, e, tt):                       # t / (1 - tt q^e)
    if e > M: return t
    t = t.copy()
    for k in range(e, M + 1): t[k] = (t[k] + tt*t[k - e]) % P
    return t
def mul_fac(t, e, tt):                       # t * (1 - tt q^e)
    if e > M: return t
    t = t.copy(); t[e:] = (t[e:] - tt*t[:M + 1 - e].copy()) % P; return t
def single(expo, factors, sgn=1):            # sum_{n>=0} sgn^n q^{expo(n)} * prod over factors(n)
    s = z(); n = 0
    while expo(n) <= M:
        t = z(); t[expo(n)] = sgn**n % P
        for kind, e, tt in factors(n): t = div_fac(t, e, tt) if kind == 'div' else mul_fac(t, e, tt)
        s = (s + t) % P; n += 1
    return s
W = {}
# the known basis of reduce.py
pq = lambda n, tt: [('mul', j, tt) for j in range(1, n + 1)]         # prod_{j<=n} (1 - tt q^j)
iq = lambda n, tt: [('div', j, tt) for j in range(1, n + 1)]
W['1'] = z(); W['1'][0] = 1
th4 = z(); n = 0
while n*n <= M: th4[n*n] = (th4[n*n] + (1 if n == 0 else 2*(-1)**n)) % P; n += 1
W['theta4'] = th4
for tw in (1, -1):
    t_ = '' if tw == 1 else '*'
    W['psi1' + t_] = single(lambda n: (n + 1)*(n + 2)//2 - 1, lambda n: pq(n, -1), tw)
    W['psi0' + t_] = single(lambda n: (n + 1)*(n + 2)//2, lambda n: pq(n, -1), tw)
    W['f0' + t_] = single(lambda n: n*n, lambda n: iq(n, -1), tw)
    W['f1' + t_] = single(lambda n: n*n + n, lambda n: iq(n, -1), tw)
W['R0'] = single(lambda n: n*n, lambda n: iq(n, 1), -1); W['R1'] = single(lambda n: n*n + n, lambda n: iq(n, 1), -1)
W['G'] = single(lambda n: n*n, lambda n: iq(n, 1), 1); W['H'] = single(lambda n: n*n + n, lambda n: iq(n, 1), 1)
W['th4R0'] = mul(th4, W['R0']); W['th4R1'] = mul(th4, W['R1'])
for nm in [k for k in W if k != '1']:
    W[nm + '(-q)'] = np.array([(x*(-1)**k) % P for k, x in enumerate(W[nm])], dtype=np.int64)
nK = len(W)
for a in range(1, 7):
    for b in range(-a + 2, a + 5):
        if (a + b) % 2: continue
        for s in (1, -1):
            W[f'PT({a},{b},{s:+d})'] = single(lambda n, a=a, b=b: n*(a*n + b)//2, lambda n: [], s)
for A in range(1, 7):
    for c in range(-A + 2, A + 5):
        if (A + c) % 2: continue
        for k in (1, 2, 4):
            for a in range(1, k + 2):
                for s in (1, -1):
                    for tt in (1, -1):
                        W[f'AL({A},{k},{c},{a},{s:+d},{tt:+d})'] = single(lambda n, A=A, c=c: (A*n*n + c*n)//2, lambda n, k=k, a=a, tt=tt: [('div', k*n + a, tt % P)], s)
print(f'basis: {len(W)} series ({nK} known, {len(W) - nK} new) ({time.time() - t0:.0f} s)', flush=True)
def euler(step, start, sgn, power):
    a = z(); a[0] = 1; e = start
    while e <= M:
        for _ in range(abs(power)): a = mul_fac(a, e, -sgn) if power > 0 else div_fac(a, e, -sgn)
        e += step
    return a
qq = euler(1, 1, -1, 1)
E = {'1': W['1'], '(q;q)': qq, '(q;q)^2': euler(1, 1, -1, 2), '(q;q)^3': euler(1, 1, -1, 3), '(q2;q2)': euler(2, 2, -1, 1),
     '(q;q2)': euler(2, 1, -1, 1), '(q;q2)^2': euler(2, 1, -1, 2), '(-q;q)': euler(1, 1, 1, 1), '(-q;q)^2': euler(1, 1, 1, 2),
     'theta4': th4, 'psi(q)': mul(euler(2, 2, -1, 2), euler(1, 1, -1, -1)), 'j(q2;q4)': mul(euler(4, 2, -1, 2), euler(4, 4, -1, 1)),
     '(q;q)(q2;q2)': mul(qq, euler(2, 2, -1, 1)), '(q4;q4)': euler(4, 4, -1, 1), '(q3;q3)': euler(3, 3, -1, 1)}
cols = list(W.values())
piv = {}
def reduce_vec(v):
    v = v % P
    for p_, row in piv.items():
        if v[p_]: v = (v - v[p_]*row) % P
    return v
for row in cols:
    r = reduce_vec(row)
    nz = np.nonzero(r)[0]
    if len(nz):
        p0 = nz[0]; r = (r*pow(int(r[p0]), P - 2, P)) % P
        for kk in list(piv):
            if piv[kk][p0]: piv[kk] = (piv[kk] - piv[kk][p0]*r) % P
        piv[p0] = r
print(f'span of the basis: {len(cols)} columns, rank {len(piv)} on {M + 1} coefficients ({time.time() - t0:.0f} s)', flush=True)
def found(T):
    for en, ev in E.items():
        if not np.any(reduce_vec(mul(ev, T))): return en
    return None
ctrl = {'third-order f': single(lambda n: n*n, lambda n: iq(n, -1) + iq(n, -1)),
        'third-order omega': single(lambda n: 2*n*(n + 1), lambda n: [('div', 2*j + 1, 1) for j in range(n + 1)]*2),
        'second-order A': single(lambda n: n + 1, lambda n: [('mul', 2*j, -1) for j in range(1, n + 1)] + [('div', 2*j + 1, 1) for j in range(n + 1)])}
for nm, T in ctrl.items(): print(f'control {nm}: found with multiplier {found(T)}', flush=True)
res = {}
for i in ids:
    en = found(ser[i])
    if en: res[i] = en
print(f'targets in the span for some multiplier: {len(res)} of {len(ids)} ({time.time() - t0:.0f} s)')
print('  by multiplier:', dict(collections.Counter(res.values())))
for i in sorted(res): print('   ', i, res[i], R[i]['label'])
rest = [i for i in ids if i not in res]
r0 = len(piv)
for i in rest:
    r = reduce_vec(ser[i]); nz = np.nonzero(r)[0]
    if len(nz):
        p0 = nz[0]; r = (r*pow(int(r[p0]), P - 2, P)) % P
        for kk in list(piv):
            if piv[kk][p0]: piv[kk] = (piv[kk] - piv[kk][p0]*r) % P
        piv[p0] = r
print(f'the other {len(rest)} add {len(piv) - r0} independent directions to the wide basis (multiplier 1)')
json.dump(dict(hits={str(k): v for k, v in res.items()}, rest=rest), open('reduce_wide_out.json', 'w'))
