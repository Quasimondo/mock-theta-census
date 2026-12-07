"""The saddle test on every function of sign-twist type of the rank-2 census, in all classes (addendum v160).

python3 classes.py [WORKERS]      about 10 minutes with 2 workers
For each of the 916 functions with factors 1/(-q), (-q) and no coupling factor:
  the list of saddle-point volumes (../v159/saddles.py), and the fit of log|f°(e^{2 pi i/N})| at N = 201, 401, 801
  (../v159/rootval.py) by c N + beta log N + gamma.
Tables by census class (report2.json: mock, modular, quantum type, R type, neither). Writes classes.jsonl.
"""
import json, math, sys, os, time, collections
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'v159'))
from rootval import value
from saddles import candidates
R = os.path.join(HERE, '..', '..', 'census2')
rep = json.load(open(os.path.join(R, 'results', 'report2.json'))); by = {x['id']: x for x in json.load(open(os.path.join(R, 'cands2.json')))}
def par_of(i):
    p = by[i]; return (p['a'], p['b'], p['c'], p['d'], p['e'], p['s1'], p['s2'], p['f1'], p['f2'])
def job(arg):
    i, cls, cells = arg; par = par_of(i); Ns = [201, 401, 801]
    L = [float(abs(value(par, N, 1)).log()) for N in Ns]
    A = np.array([[N, math.log(N), 1.0] for N in Ns]); c, beta, gam = np.linalg.solve(A, np.array(L))
    return dict(id=i, cls=cls, cells=cells, par=par, logabs=L, c=float(c), beta=float(beta))
if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    t0 = time.time()
    todo = [(x['id'], cls, x['cells']) for cls, lst in rep.items() for x in lst
            if by[x['id']]['cp'] == '' and all(by[x['id']][f] in ('1/(-q)', '(-q)') for f in ('f1', 'f2'))]
    print('functions of sign-twist type: %d' % len(todo), dict(collections.Counter(c for _, c, _ in todo)), flush=True)
    with Pool(W) as pool: rows = pool.map(job, todo, chunksize=8)
    cand = {}
    for r in rows:
        p = tuple(r['par']); key = (p[0], p[1], p[2], p[5], p[6], p[7], p[8])
        if key not in cand: cand[key] = candidates(p)
        r['vols'] = [v for v, t in cand[key]]; r['vmax'] = max(r['vols']) if r['vols'] else 0.0
        r['tag'] = '/'.join(max(cand[key])[1]) if cand[key] else ''
        r['vol_fit'] = 2*math.pi*r['c']
    with open(os.path.join(HERE, 'classes.jsonl'), 'w') as f:
        for r in rows: f.write(json.dumps(r) + '\n')
    def verdict(r):
        if r['vmax'] == 0: s = 'no saddle volume'
        else: s = 'saddle volume'
        if abs(r['vol_fit']) < 0.02: g = 'no growth'
        elif r['vmax'] and abs(r['vol_fit'] - r['vmax']) < 0.03: g = 'growth at the largest volume'
        elif any(abs(r['vol_fit'] - v) < 0.01 for v in r['vols']): g = 'growth at a smaller volume'
        else: g = 'other growth'
        return s, g
    tab = collections.Counter((r['cls'], r['par'][7] + ' ' + r['par'][8]) + verdict(r) for r in rows)
    print('class | factors | saddles | growth of f° at e(1/N) | number')
    for k, v in sorted(tab.items()): print('   %-13s | %-15s | %-16s | %-28s | %d' % (k + (v,)))
    print('totals by class and verdict:')
    for k, v in sorted(collections.Counter((r['cls'],) + verdict(r) for r in rows).items()): print('   %-13s | %-16s | %-28s | %d' % (k + (v,)))
    odd = [r for r in rows if verdict(r)[1] in ('other growth', 'growth at a smaller volume')]
    print('cases that are not "no growth" and not "largest volume": %d' % len(odd))
    for r in odd[:40]: print('   d%d %s %s cells %s  2 pi c = %.4f beta = %.2f  volumes %s' % (r['id'], r['cls'], r['par'], r['cells'], r['vol_fit'], r['beta'], r['vols']))
    print('[%.0f s]' % (time.time() - t0))
