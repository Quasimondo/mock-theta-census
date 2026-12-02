"""Nahm-sum reduction test for the bounded (quantum type) and mock rank-2 sums of census2 (Claude Opus, 2 Dec 2026).
Are the 266 directions that reduce_shifted.py leaves combinations of rank-1 sums?
Basis: the rank-1 sums of the single-sum census (../census/cands.json) that are bounded at every root probed there
(../census/quantum_followup.jsonl, search_filter_results.jsonl: |kappa| < 1e-4 and no error), each
q^{(An^2+Bn)/2} s^n prod_{k<=n} factor(k)^power, plus the 31 known series of reduce_shifted.py, all times q^d, d = 0, 1, 2.
Test: E(q)*T in the span (constant coefficients) for the 15 multipliers of reduce_shifted.py. Exact over F_p with python-flint.
Usage: python3 reduce_nahm.py [M = 6000]   (needs python-flint; reuses the code of reduce_shifted.py)"""
import json, sys, time, collections
M = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
src = open('reduce_shifted.py').read()
head = src.split("for a in range(1, 7):\n    for b in range(-a + 2, a + 5):")[0]          # census series, known basis W, helpers
head = head.replace("M = int(sys.argv[1]) if len(sys.argv) > 1 else 4000", f"M = {M}")
exec(head)
tail = src[src.index("def mul_bin(a, e, t):"):src.index("names = list(ids)")]             # multipliers and controls
# rank-1 sums
c1 = {c['id']: c for c in json.load(open('../census/cands.json'))}
probes = collections.defaultdict(list)
for f in ('../census/quantum_followup.jsonl', '../census/search_filter_results.jsonl'):
    for l in open(f):
        r = json.loads(l); probes[r['name']].append(r)
bounded = sorted(int(n[1:]) for n, v in probes.items() if n.startswith('c') and n[1:].isdigit()
                 and all('error' not in r and abs(r['kappa']) < 1e-4 for r in v))
def factor_poly(kind, k):
    pat = {'(1+q^k)': {0: 1, k: 1}, '(1-q^k)': {0: 1, k: -1}, '(1-q^k+q^2k)': {0: 1, k: -1, 2*k: 1}, '(1+q^k+q^2k)': {0: 1, k: 1, 2*k: 1},
           '(1-q^2k)': {0: 1, 2*k: -1}, '(1+q^2k)': {0: 1, 2*k: 1}, '(1+q^(2k-1))': {0: 1, 2*k - 1: 1}, '(1-q^(2k-1))': {0: 1, 2*k - 1: -1}}[kind]
    deg = max(pat); return poly([pat.get(i, 0) % P for i in range(min(deg, M) + 1)])
def rank1(c):
    A, B, s = c['A'], c['B'], c['s']
    tot = poly([]); cur = ONE; n = 0
    while True:
        e2 = A*n*n + B*n
        if e2 > 2*M and n > 2: break
        if e2 >= 0 and e2 <= 2*M: tot += mulL(mono(e2//2, s**n), cur)
        n += 1
        for kind, pw in c['pat']:
            f = factor_poly(kind, n)
            for _ in range(abs(pw)): cur = mulL(cur, f) if pw > 0 else mulL(cur, inv(f))
    return tot
B1 = {}
for i in bounded:
    try: B1[f'c{i}'] = rank1(c1[i])
    except KeyError: pass
def _norm(v):
    v = [x if x < P//2 else x - P for x in v][1:]
    while v and v[0] == 0: v = v[1:]
    return [-x for x in v] if v and v[0] < 0 else v
def _agree(nm):
    st = c1[int(nm[1:])]['coeffs']; v = [int(x) for x in B1[nm].coeffs()][:60]; v += [0]*(60 - len(v))
    vm = [x*(-1)**k % P for k, x in enumerate(v)]           # the catalog's canonical form also identifies q -> -q
    return _norm(v)[:len(st)] == st or _norm(vm)[:len(st)] == st
sample = list(B1)[:300]
print(f'check against the normalised coefficients stored in cands.json: {sum(_agree(nm) for nm in sample)} of {len(sample)} agree', flush=True)
print(f'{len(B1)} bounded rank-1 sums of the single-sum census as basis ({time.time() - t0:.0f} s)', flush=True)
for nm, v in B1.items():
    for d in range(3): W[f'{nm}q^{d}'] = mulL(v, mono(d))
print(f'basis: {len(W)} columns ({time.time() - t0:.0f} s)', flush=True)
def row(p):
    c = [int(x) for x in p.coeffs()][:L]; return c + [0]*(L - len(c))
Bm = nmod_mat([row(v) for v in W.values()], P)
Rr, rk = Bm.rref()
print(f'rank of the basis: {rk} on {L} coefficients ({time.time() - t0:.0f} s)', flush=True)
if rk > L - 600: print('WARNING: the basis nearly fills the space; increase M', flush=True)
rows = Rr.tolist()[:rk]
piv = [next(j for j, x in enumerate(rw) if int(x)) for rw in rows]
Rm = nmod_mat([[int(x) for x in rw] for rw in rows], P)
def residual_zero(polys):
    T = nmod_mat([row(p) for p in polys], P); Tl = T.tolist()
    Tp = nmod_mat([[Tl[i][j] for j in piv] for i in range(len(polys))], P)
    return [all(int(x) == 0 for x in r_) for r_ in (T - Tp*Rm).tolist()]
exec(tail)
found = {}
for en, ev in E.items():
    todo = [i for i in ids if i not in found]
    if not todo: break
    for i, o in zip(todo, residual_zero([mulL(ev, ser[i]) for i in todo])):
        if o: found[i] = en
    print(f'  after multiplier {en}: {len(found)} found ({time.time() - t0:.0f} s)', flush=True)
print(f'targets in the span for some multiplier: {len(found)} of {len(ids)}')
print('  by multiplier:', dict(collections.Counter(found.values())))
for i in sorted(found): print('   ', i, found[i], R[i]['label'])
rest = [i for i in ids if i not in found]
Tm = nmod_mat([row(v) for v in W.values()] + [row(ser[i]) for i in rest], P)
print(f'the other {len(rest)} add {Tm.rank() - rk} independent directions (multiplier 1) ({time.time() - t0:.0f} s)')
json.dump(dict(hits={str(k): v for k, v in found.items()}, rest=rest), open('reduce_nahm_out.json', 'w'))
