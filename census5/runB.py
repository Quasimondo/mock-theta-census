"""Run B controls T1, T2, T3 (docs/census-brief-5.md §2) on census2 size small.
python census5/runB.py [WORKERS]   -> census5/results/runB_small.jsonl, summary on stdout.
One filter call per function (not per class), so that T2 is tested, not assumed."""
import json, os, sys, time, collections
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from volfilter import volfilter, applies, check_against_v159
R = os.path.join(HERE, '..', 'census2')
cands = json.load(open(os.path.join(R, 'cands2.json'))); by = {x['id']: x for x in cands}
rep = json.load(open(os.path.join(R, 'results', 'report2.json')))
cls_of = {x['id']: k for k, lst in rep.items() for x in lst}
KNOWN24 = [259, 287, 316, 346, 376, 404, 61, 81, 101, 124, 147, 170, 262, 290, 319, 349, 379, 407,
           1151, 1176, 1201, 1243, 1268, 1328]
def par(p): return (p['a'], p['b'], p['c'], p['d'], p['e'], p['s1'], p['s2'], p['f1'], p['f2'])
def job(i):
    t = time.time(); r = volfilter(par(by[i])); r['sec'] = time.time() - t
    r['id'] = i; r['par'] = par(by[i]); r['cls'] = cls_of.get(i); return r
if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    todo = [i for i in cls_of if applies(by[i])]
    print('functions of sign-twist type in report2:', len(todo), dict(collections.Counter(cls_of[i] for i in todo)), flush=True)
    t0 = time.time()
    with Pool(W) as pool: rows = pool.map(job, todo, chunksize=4)
    with open(os.path.join(HERE, 'results', 'runB_small.jsonl'), 'w') as f:
        for r in rows: f.write(json.dumps(r) + '\n')
    nov = sorted(r['id'] for r in rows if r['verdict'] == 'no volume')
    print('T1  no volume: %d functions; equal to the 24 known ids: %s' % (len(nov), nov == sorted(KNOWN24)))
    print('    extra:', sorted(set(nov) - set(KNOWN24)), ' missing:', sorted(set(KNOWN24) - set(nov)))
    qv = sorted({v for r in rows if r['cls'] == 'quantum type' for v in r['volumes']})
    qmax = sorted({r['vmax'] for r in rows if r['cls'] == 'quantum type' and r['vmax'] > 0})
    print('    quantum type: %d distinct saddle volumes (all saddles), %d distinct largest volumes' % (len(qv), len(qmax)))
    print('    largest volumes:', qmax)
    # comparison with v160 classes.jsonl
    v160 = {json.loads(l)['id']: json.loads(l) for l in open(os.path.join(HERE, '..', 'psi_star', 'v160', 'classes.jsonl'))}
    diff = [r['id'] for r in rows if r['id'] in v160 and [round(v, 6) for v in v160[r['id']]['vols']] != r['volumes']]
    print('    agreement with psi_star/v160/classes.jsonl: %d of %d equal; differ: %s' % (len([r for r in rows if r['id'] in v160]) - len(diff), len([r for r in rows if r['id'] in v160]), diff[:20]))
    # T2: verdict constant on each class (a,b,c;s1,s2;f1,f2)
    cl = collections.defaultdict(set)
    for r in rows:
        p = r['par']; cl[(p[0], p[1], p[2], p[5], p[6], p[7], p[8])].add(tuple(r['volumes']))
    bad = {k: v for k, v in cl.items() if len(v) > 1}
    print('T2  classes: %d; classes whose volume list depends on (d, e): %d %s' % (len(cl), len(bad), list(bad)[:10]))
    nvcls = sorted(k for k, v in cl.items() if v == {()})
    print('    classes with no volume:', nvcls)
    secs = sorted(r['sec'] for r in rows)
    print('T3  seconds per call: median %.3f, max %.3f, mean %.3f; wall %.0f s with %d workers' % (secs[len(secs)//2], secs[-1], sum(secs)/len(secs), time.time() - t0, W))
    # original candidates() equals volfilter on one member per class
    ok = all(check_against_v159(next(r['par'] for r in rows if (r['par'][0], r['par'][1], r['par'][2], r['par'][5], r['par'][6], r['par'][7], r['par'][8]) == k)) for k in list(cl)[:40])
    print('    volfilter == v159 candidates() on 40 classes:', ok)
