"""The volume test for the functions of quantum type of the rank-2 census (addendum v159, Observation M40).

python3 survey.py [WORKERS]          about 3 minutes with 2 workers
  1. all functions of quantum type with factors 1/(-q) or (-q) and no coupling factor (254 of 270):
     log|f(e^{2 pi i/N})| at N = 201, 401, 801 from the closed value, fitted by c N + beta log N + gamma;
     2 pi c against the largest saddle-point volume (saddles.py).  Writes survey.jsonl.
  2. one function of each class (a, b, c, s1, s2, F1, F2), N = 201, 401, 801, 1601: c to about 6 digits.
  3. the control d1151 (the mock candidate) and the oscillating members of one class.
Reads ../../census2/cands2.json and ../../census2/results/report2.json. Needs python-flint, numpy, sympy, mpmath.
"""
import json, math, sys, time, os, collections
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from rootval import value, PARS
from saddles import candidates
R = os.path.join(HERE, '..', '..', 'census2')
rep = json.load(open(os.path.join(R, 'results', 'report2.json'))); by = {x['id']: x for x in json.load(open(os.path.join(R, 'cands2.json')))}
def par_of(i):
    p = by[i]; return (p['a'], p['b'], p['c'], p['d'], p['e'], p['s1'], p['s2'], p['f1'], p['f2'])
def fit(par, Ns):
    L = [float(abs(value(par, N, 1)).log()) for N in Ns]
    A = np.array([[N, math.log(N), 1.0] for N in Ns[-3:]]); c, beta, gam = np.linalg.solve(A, np.array(L[-3:]))
    return L, float(c), float(beta)
def job(i):
    par = par_of(i); L, c, beta = fit(par, [201, 401, 801])
    return dict(id=i, par=par, logabs=L, c=c, beta=beta)
def job4(arg):
    i, par = arg; L, c, beta = fit(par, [201, 401, 801, 1601]); return i, par, c, beta
if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    t0 = time.time(); ok = True
    q = rep['quantum type']
    kinds = collections.Counter((by[x['id']]['f1'], by[x['id']]['f2'], by[x['id']]['cp']) for x in q)
    print('functions of quantum type: %d; by factors: %s' % (len(q), dict(kinds)))
    ids = [x['id'] for x in q if by[x['id']]['cp'] == '' and all(by[x['id']][f] in ('1/(-q)', '(-q)') for f in ('f1', 'f2'))]
    print('1. the %d functions with factors 1/(-q), (-q): fit at N = 201, 401, 801' % len(ids))
    with Pool(W) as pool: rows = pool.map(job, ids)
    with open(os.path.join(HERE, 'survey.jsonl'), 'w') as f:
        for r in rows: f.write(json.dumps(r) + '\n')
    cand = {}; kind = collections.Counter(); cls = collections.defaultdict(list); dev = []; osc = []; nb = 0
    for r in rows:
        par = tuple(r['par']); key = (par[0], par[1], par[2], par[5], par[6], par[7], par[8])
        if key not in cand: cand[key] = candidates(par)
        vmax, tag = max(cand[key]); vol = 2*math.pi*r['c']
        good = abs(vol - vmax) < 3e-3
        kind[('largest volume, ' + '/'.join(tag)) if good else 'not within 3e-3 of the largest volume'] += 1
        if good: dev.append(abs(vol - vmax)); nb += abs(r['beta'] - (1.0 if tag == ['2d'] else 0.5)) < 0.2
        else: osc.append((r['id'], par, vol, r['beta'], vmax))
        cls[key].append(r['id'])
    for k, v in sorted(kind.items()): print('   %-45s %d' % (k, v))
    print('   deviation |2 pi c - Vol| of the matched: median %.1e, largest %.1e; beta within 0.2 of 1 (2d saddle) or 1/2 (1d saddle): %d of %d' % (sorted(dev)[len(dev)//2], max(dev), nb, len(dev)))
    ok &= len(dev) + len(osc) == len(rows) and len(dev) >= 240
    print('   not matched by the three-point fit (all with the same largest volume, within 0.03 of it; see part 3):', [(i, '%.4f' % v, '%.2f' % b, vm) for i, p, v, b, vm in osc])
    ok &= len(set(vm for i, p, v, b, vm in osc)) <= 1 and all(abs(v - vm) < 0.03 for i, p, v, b, vm in osc)
    print('2. the %d classes (a, b, c, s1, s2, F1, F2): one member each, N = 201, 401, 801, 1601' % len(cls))
    oscids = set(i for i, *_ in osc)
    reps = []
    for key, v in cls.items():
        good = [i for i in v if i not in oscids]; reps.append((min(good), par_of(min(good))))
    with Pool(W) as pool: res4 = pool.map(job4, reps)
    print('   class                                   members  example  largest volume  type   2 pi c (fit)   difference   beta')
    for (i, par, c, beta) in sorted(res4, key=lambda t: max(cand[(t[1][0], t[1][1], t[1][2], t[1][5], t[1][6], t[1][7], t[1][8])])):
        key = (par[0], par[1], par[2], par[5], par[6], par[7], par[8]); vmax, tag = max(cand[key])
        ok &= abs(2*math.pi*c - vmax) < 2e-4 and abs(beta - (1.0 if tag == ['2d'] else 0.5)) < 0.05
        print('   %-40s %3d     d%-5d   %.6f       %-5s  %.6f       %+.1e     %.3f' % (str(key), len(cls[key]), i, vmax, '/'.join(tag), 2*math.pi*c, 2*math.pi*c - vmax, beta))
    print('   distinct volumes:', sorted(set(max(cand[k])[0] for k in cls)))
    print('3. controls')
    L, c, beta = fit(PARS['d1151'], [201, 401, 801, 1601])
    print('   d1151 (mock candidate): saddle volumes %s; fit c = %.6f, beta = %.3f (no exponential growth)' % (candidates(PARS['d1151']), c, beta))
    ok &= candidates(PARS['d1151']) == [] and abs(c) < 1e-4
    if osc:
        i, par, v, b, vmax = osc[0]
        seq = [(N, float(abs(value(par, N, 1)).log()) - vmax*N/(2*math.pi) - math.log(N)) for N in range(301, 362, 6)]
        print('   d%d: log|f| - Vol N/(2 pi) - log N at N = 301, 307, ..., 361: %s (bounded, slowly oscillating)' % (i, ' '.join('%.2f' % x for N, x in seq)))
        ok &= max(x for N, x in seq) - min(x for N, x in seq) < 0.5
    print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
