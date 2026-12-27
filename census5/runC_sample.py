"""Run C §3.4 control: 20 random classes of medium that are not in small (up to transposition), one member each
(the first form of gen2.candidates order); fit log|f°(e^{2 pi i/N})| = cN + beta log N + gamma at N = 201, 401, 801
(exact odd-order values, psi_star/v159/rootval.py, as psi_star/v160/classes.py) and compare 2 pi c with the largest
saddle volume.  Numerical.  Seed fixed."""
import json, os, sys, math, random, collections
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'census2')); sys.path.insert(0, os.path.join(HERE, '..', 'psi_star', 'v159')); sys.path.insert(0, HERE)
import gen2
from rootval import value
from volfilter import applies
def T(k): a, b, c, s1, s2, f1, f2 = k; return (c, b, a, s2, s1, f2, f1)
def key(c): return (c['a'], c['b'], c['c'], c['s1'], c['s2'], c['f1'], c['f2'])
def job(arg):
    par, vols, vmax = arg; Ns = [201, 401, 801]
    L = [float(abs(value(par, N, 1)).log()) for N in Ns]
    A = np.array([[N, math.log(N), 1.0] for N in Ns]); c, beta, g = np.linalg.solve(A, np.array(L))
    return dict(par=par, vmax=vmax, vols=vols, fit=2*math.pi*c, beta=beta)
if __name__ == '__main__':
    R = os.path.join(HERE, 'results')
    small = {tuple(json.loads(l)['cls']) for l in open(os.path.join(R, 'runC_small_classes.jsonl'))}
    small |= {T(k) for k in small}
    med = {tuple(json.loads(l)['cls']): json.loads(l) for l in open(os.path.join(R, 'runC_medium_classes.jsonl'))}
    new = sorted(k for k in med if k not in small and k <= T(k))
    random.seed(20261227); pick = random.sample(new, 20)
    first = {}
    for c in gen2.candidates('medium'):
        if applies(c) and key(c) in pick and key(c) not in first:
            first[key(c)] = (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2'], c['f1'], c['f2'])
    print('new classes of medium (up to transposition): %d; sample 20' % len(new), flush=True)
    with Pool(8) as pool: rows = pool.map(job, [(first[k], med[k]['volumes'], med[k]['vmax']) for k in pick])
    for r in rows:
        if abs(r['fit']) < 0.02: v = 'no growth'
        elif r['vmax'] and abs(r['fit'] - r['vmax']) < 0.03: v = 'largest volume'
        elif any(abs(r['fit'] - x) < 0.01 for x in r['vols']): v = 'smaller volume'
        else: v = 'other'
        r['verdict'] = v
        print('  %-50s vmax %.6f  2 pi c %.4f  beta %+.2f  -> %s' % (r['par'], r['vmax'], r['fit'], r['beta'], v), flush=True)
    print(collections.Counter(r['verdict'] for r in rows))
    json.dump(rows, open(os.path.join(R, 'runC_sample.json'), 'w'), indent=1)
