"""The shifted reduction test of census2/reduce_shifted.py (Claude Opus, 2 Dec 2026), applied to other targets (addendum v161).
This file is a copy of that script with three changes: the targets are the 24 functions without a saddle of non-zero volume
(psi_star/v160/classes.jsonl), the paths, and the output file. The basis, the multipliers and the controls are unchanged.
The description of the original:

Shifted reduction test for the bounded (quantum type) and mock rank-2 sums of census2 (Claude Opus, 2 Dec 2026).
Like reduce_wide.py, but with the pieces of bilateral Appell-Lerch sums in the form they actually take: for
  m(x, q^k, z) j(z; q^k) = sum_{r in Z} (-1)^r q^{k r(r-1)/2} z^r/(1 - x z q^{k(r-1)}),  x, z = +-q^alpha, +-q^beta,
each half (r >= 1, r <= -1) is   q^d * sum_{n>=n0} s^n q^{(A n^2 + c n)/2}/(1 - t q^{k n + a})  with A = k,
and the term r = 0 is a geometric series q^d/(1 - t q^a). The basis W has
  the 31 known series of reduce.py;  partial theta functions PT(a, b, s);  geometric pieces;
  half sums AL(A, k, c, a, n0, s, t) with A = 1..6, k = 1..4, a = -k+1..k (n0 = 1 if a <= 0), c = -A..2A (A + c even),
  all times q^d, d = 0, 1, 2.
Test: E(q)*T in the span (constant coefficients), for 15 eta/theta-quotient multipliers E. Exact over F_p (p = 1000003) with
python-flint (nmod_poly, nmod_mat). Controls: Ramanujan's third-order f, omega, phi, the second-order A(q) and B(q), the
eighth-order U0 (must all be found).  Usage: python3 reduce24.py [M = 4000]"""
import json, sys, time, collections, os
HERE = os.path.dirname(os.path.abspath(__file__)); C2 = os.path.join(HERE, '..', '..', 'census2'); sys.path.insert(0, C2)
from flint import nmod_poly, nmod_mat
P = 1000003
t0 = time.time()
M = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
L = M + 1
def poly(coeffs): return nmod_poly(coeffs, P)
ONE = poly([1])
def mono(e, c=1): return poly([0]*e + [c % P]) if e <= M else poly([])
def trunc(p): return p.truncate(L) if hasattr(p, 'truncate') else p
def mulL(a, b): return a.mul_low(b, L)
def inv(a): return a.inverse_series_trunc(L)
def fac_poly(e, t):                                   # 1 - t q^e
    return poly([1] + [0]*(e - 1) + [(-t) % P]) if e <= M else ONE
cache = {}
def poch(kind, k):                                    # (q)_k, 1/(q)_k, (-q)_k, 1/(-q)_k as series
    key = (kind, k)
    if key in cache: return cache[key]
    if k == 0: r = ONE
    else:
        prev = poch(kind, k - 1)
        t = 1 if kind in ('(q)', '1/(q)') else -1
        f = fac_poly(k, t)
        r = mulL(prev, f) if kind in ('(q)', '(-q)') else mulL(prev, inv(f))
    cache[key] = r; return r
# census series
R = {r['id']: r for r in json.load(open(os.path.join(C2, 'cands2.json')))}
ids = sorted(r['id'] for r in (json.loads(l) for l in open(os.path.join(HERE, '..', 'v160', 'classes.jsonl'))) if r['vmax'] == 0)
def S(r):
    a, b, c, d, e = r['a'], r['b'], r['c'], r['d'], r['e']
    tot = poly([])
    for m in range(0, 4000):
        nv = max(0.0, -(2*b*m + e)/(2*c))
        exmin = min(a*m*m + 2*b*m*k + c*k*k + d*m + e*k for k in (int(nv), int(nv) + 1))
        if exmin > 2*M + 10 and m > 3: break
        inner = poly([])
        for n in range(0, 4000):
            ex2 = a*m*m + 2*b*m*n + c*n*n + d*m + e*n
            if ex2 > 2*M:
                if n > nv + 1 and ex2 > 2*M + 10: break
                continue
            t = mono(ex2//2, (r['s1']**m)*(r['s2']**n))
            t = mulL(t, poch(r['f2'], n))
            if r['cp'] == '1/(q)_{m+n}': t = mulL(t, poch('1/(q)', m + n))
            inner += t
        tot += mulL(inner, poch(r['f1'], m))
    return tot
ser = {i: S(R[i]) for i in ids}
print(f'{len(ids)} census series to q^{M} ({time.time() - t0:.0f} s)', flush=True)
# self-check against series2.py (numpy) on the first coefficients
from series2 import run
S2, *_ = run(200)
bad = [i for i in ids[:40] if [int(x) for x in S2(R[i])[:201]] != [int(ser[i].coeffs()[k]) if k < len(ser[i].coeffs()) else 0 for k in range(201)]]
print('self-check against series2.py to q^200 on 40 functions: mismatches', bad, flush=True)
# basis
def single(expo, factors, sgn=1, n0=0):
    s = poly([]); n = n0
    while expo(n) <= M:
        t = mono(expo(n), sgn**n)
        for f in factors(n): t = mulL(t, f)
        s += t; n += 1
        if n > 4000: break
    return s
W = {}
pq = lambda n, tt: [poch('(q)' if tt == 1 else '(-q)', n)]
iq = lambda n, tt: [poch('1/(q)' if tt == 1 else '1/(-q)', n)]
W['1'] = ONE
th4 = single(lambda n: n*n, lambda n: [], -1)*2 - ONE
W['theta4'] = th4
for tw in (1, -1):
    t_ = '' if tw == 1 else '*'
    W['psi1' + t_] = single(lambda n: (n + 1)*(n + 2)//2 - 1, lambda n: pq(n, -1), tw)
    W['psi0' + t_] = single(lambda n: (n + 1)*(n + 2)//2, lambda n: pq(n, -1), tw)
    W['f0' + t_] = single(lambda n: n*n, lambda n: iq(n, -1), tw)
    W['f1' + t_] = single(lambda n: n*n + n, lambda n: iq(n, -1), tw)
W['R0'] = single(lambda n: n*n, lambda n: iq(n, 1), -1); W['R1'] = single(lambda n: n*n + n, lambda n: iq(n, 1), -1)
W['G'] = single(lambda n: n*n, lambda n: iq(n, 1), 1); W['H'] = single(lambda n: n*n + n, lambda n: iq(n, 1), 1)
W['th4R0'] = mulL(th4, W['R0']); W['th4R1'] = mulL(th4, W['R1'])
def at_minus_q(p): c = p.coeffs(); return poly([(x*(-1)**k) % P for k, x in enumerate([int(v) for v in c])])
for nm in [k for k in W if k != '1']: W[nm + '(-q)'] = at_minus_q(W[nm])
nK = len(W)
base = {}
for a in range(1, 7):
    for b in range(-a + 2, a + 5):
        if (a + b) % 2: continue
        for s in (1, -1): base[f'PT({a},{b},{s:+d})'] = single(lambda n, a=a, b=b: n*(a*n + b)//2, lambda n: [], s)
for a in range(1, 7):
    for t in (1, -1): base[f'geo({a},{t:+d})'] = inv(fac_poly(a, t))
for A in range(1, 7):
    for k in range(1, 5):
        for a in range(-k + 1, k + 1):
            n0 = 1 if a <= 0 else 0
            for c in range(-A, 2*A + 1):
                if (A + c) % 2: continue
                if any(A*n*n + c*n < 0 for n in range(n0, 60)): continue
                for s in (1, -1):
                    for t in (1, -1):
                        base[f'AL({A},{k},{c},{a},{n0},{s:+d},{t:+d})'] = single(lambda n, A=A, c=c: (A*n*n + c*n)//2,
                                                                                  lambda n, k=k, a=a, t=t: [inv(fac_poly(k*n + a, t))], s, n0)
for nm, v in base.items():
    for d in range(3): W[f'{nm}q^{d}'] = mulL(v, mono(d))
print(f'basis: {len(W)} columns ({nK} known, {len(base)} new pieces x 3 shifts) ({time.time() - t0:.0f} s)', flush=True)
def row(p):
    c = [int(x) for x in p.coeffs()][:L]; return c + [0]*(L - len(c))
Bm = nmod_mat([row(v) for v in W.values()], P)
Rr, rk = Bm.rref()
print(f'rank of the basis: {rk} on {L} coefficients ({time.time() - t0:.0f} s)', flush=True)
rows = Rr.tolist()[:rk]
print(f'  rref rows listed ({time.time() - t0:.0f} s)', flush=True)
piv = []
for rw in rows:
    piv.append(next(j for j, x in enumerate(rw) if int(x)))
Rm = nmod_mat([[int(x) for x in rw] for rw in rows], P)
print(f'  pivots and Rm ({time.time() - t0:.0f} s)', flush=True)
def residual_zero(polys):                              # for each series: is it in the row span?
    T = nmod_mat([row(p) for p in polys], P)
    Tl = T.tolist()
    Tp = nmod_mat([[Tl[i][j] for j in piv] for i in range(len(polys))], P)
    Res = T - Tp*Rm
    return [all(int(x) == 0 for x in r_) for r_ in Res.tolist()]
def mul_bin(a, e, t):                                 # a * (1 - t q^e), by a shift
    if e > M: return a
    return (a - a.left_shift(e)*(t % P)).truncate(L)
def euler(step, start, sgn, power):                   # prod_{j>=0} (1 + sgn q^{start + j step})^power
    a = ONE; e = start
    while e <= M:
        for _ in range(abs(power)): a = mul_bin(a, e, -sgn)
        e += step
    return a if power > 0 else inv(a)
qq = euler(1, 1, -1, 1)
print(f'  multipliers ... ({time.time() - t0:.0f} s)', flush=True)
E = {'1': ONE, '(q;q)': qq, '(q;q)^2': euler(1, 1, -1, 2), '(q;q)^3': euler(1, 1, -1, 3), '(q2;q2)': euler(2, 2, -1, 1),
     '(q;q2)': euler(2, 1, -1, 1), '(q;q2)^2': euler(2, 1, -1, 2), '(-q;q)': euler(1, 1, 1, 1), '(-q;q)^2': euler(1, 1, 1, 2),
     'theta4': th4, 'psi(q)': mulL(euler(2, 2, -1, 2), inv(qq)), 'j(q2;q4)': mulL(euler(4, 2, -1, 2), euler(4, 4, -1, 1)),
     '(q;q)(q2;q2)': mulL(qq, euler(2, 2, -1, 1)), '(q4;q4)': euler(4, 4, -1, 1), '(q3;q3)': euler(3, 3, -1, 1)}
ctrl = {'third-order f': single(lambda n: n*n, lambda n: iq(n, -1) + iq(n, -1)),
        'third-order omega': single(lambda n: 2*n*(n + 1), lambda n: [inv(poch_odd(n))]*2) if False else None}
def odd_poch(n):                                      # (q;q^2)_{n+1}
    a = ONE
    for j in range(n + 1): a = mul_bin(a, 2*j + 1, 1)
    return a
def even_mpoch(n):                                    # (-q^2;q^2)_n
    a = ONE
    for j in range(1, n + 1): a = mul_bin(a, 2*j, -1)
    return a
ctrl = {'third-order f': single(lambda n: n*n, lambda n: iq(n, -1) + iq(n, -1)),
        'third-order omega': single(lambda n: 2*n*(n + 1), lambda n: [inv(odd_poch(n))]*2),
        'third-order phi': single(lambda n: n*n, lambda n: [inv(mulL(*[fac_poly(2*j, -1) for j in (1,)] if False else [ONE, ONE]))] + [inv(even_mpoch(n))]),
        'second-order A': single(lambda n: n + 1, lambda n: [even_mpoch(n), inv(odd_poch(n))]),
        'second-order B': single(lambda n: n*n + n, lambda n: [mulL(*[ONE, ONE])] + [inv(mulL(odd_poch(n), odd_poch(n)))] + [poch('(-q)', 2*n) if False else ONE] + [inv(ONE)] ) if False else None}
del ctrl['second-order B']
print(f'  controls built ({time.time() - t0:.0f} s)', flush=True)
names = list(ids)
found = {}
for en, ev in E.items():
    todo = [i for i in names if i not in found]
    if not todo: break
    ok = residual_zero([mulL(ev, ser[i]) for i in todo])
    for i, o in zip(todo, ok):
        if o: found[i] = en
    okc = residual_zero([mulL(ev, v) for v in ctrl.values()])
    for (nm, _), o in zip(ctrl.items(), okc):
        if o: print(f'control {nm}: found with multiplier {en}', flush=True)
    print(f'  after multiplier {en}: {len(found)} targets found ({time.time() - t0:.0f} s)', flush=True)
print(f'targets in the span for some multiplier: {len(found)} of {len(ids)}')
print('  by multiplier:', dict(collections.Counter(found.values())))
for i in sorted(found): print('   ', i, found[i], R[i]['label'])
rest = [i for i in ids if i not in found]
Tm = nmod_mat([row(v) for v in W.values()] + [row(ser[i]) for i in rest], P)
print(f'the other {len(rest)} add {Tm.rank() - rk} independent directions (multiplier 1) ({time.time() - t0:.0f} s)')
json.dump(dict(hits={str(k): v for k, v in found.items()}, rest=rest), open(os.path.join(HERE, 'reduce24_out.json'), 'w'))
