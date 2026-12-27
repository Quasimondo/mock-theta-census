"""Run C (docs/census-brief-5.md §3), volume first.
For each size: all candidate forms of census2/gen2.py candidates(size) of sign-twist type, grouped by class
(a, b, c; s1, s2; f1, f2); one filter call per class (d, e do not enter the saddle equations: T2).
Zero-volume classes: members deduplicated exactly with gen2.coeffs/canon (40 coefficients, as census2).
Writes results/runC_<size>_classes.jsonl and results/runC_<size>_zero.json.  gen2 is imported, never run
as a script, so census2/cands2.json is not touched.
python census5/runC.py small medium large [WORKERS]"""
import json, os, sys, time, collections
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'census2')); sys.path.insert(0, HERE)
import gen2
from volfilter import volfilter, applies
KNOWN = {(1, -1, 2, -1, 1, '1/(-q)', '1/(-q)'): 'A', (1, 1, 2, 1, 1, '1/(-q)', '1/(-q)'): 'B',
         (1, 1, 2, 1, 1, '(-q)', '1/(-q)'): 'C', (2, -1, 2, 1, 1, '1/(-q)', '1/(-q)'): 'd1151'}
SMALL17 = [0.791583, 0.846406, 0.942707, 1.328182, 1.362985, 1.414061, 1.45902, 1.481811, 1.533904, 1.588647,
           1.700343, 1.738087, 1.828721, 1.831931, 1.885415, 1.948712, 1.962738]
def key(c): return (c['a'], c['b'], c['c'], c['s1'], c['s2'], c['f1'], c['f2'])
def job(k):
    a, b, c, s1, s2, f1, f2 = k; t = time.time()
    r = volfilter((a, b, c, 0, 0, s1, s2, f1, f2)); r['cls'] = list(k); r['sec'] = time.time() - t; return r
def canon_job(c): return gen2.canon(gen2.coeffs(c))
if __name__ == '__main__':
    W = int(sys.argv[-1]) if sys.argv[-1].isdigit() else 8
    for size in [s for s in sys.argv[1:] if not s.isdigit()]:
        t0 = time.time()
        C = [c for c in gen2.candidates(size) if applies(c)]
        groups = collections.defaultdict(list)
        for c in C: groups[key(c)].append(c)
        with Pool(W) as pool: rows = pool.map(job, list(groups), chunksize=2)
        for r in rows: r['n_forms'] = len(groups[tuple(r['cls'])])
        with open(os.path.join(HERE, 'results', 'runC_%s_classes.jsonl' % size), 'w') as f:
            for r in rows: f.write(json.dumps(r) + '\n')
        zero = [r for r in rows if r['vmax'] == 0]
        print('== %s: %d sign-twist forms, %d classes, %d without volume [%.0f s]' % (size, len(C), len(rows), len(zero), time.time() - t0), flush=True)
        out = []
        for r in sorted(zero, key=lambda r: r['cls']):
            k = tuple(r['cls']); mem = groups[k]
            with Pool(W) as pool: cans = pool.map(canon_job, mem, chunksize=1)
            fun = collections.defaultdict(list)
            for c, cn in zip(mem, cans):
                if cn is not None: fun[cn].append((c['d'], c['e']))
            print('   %-40s %-6s forms %3d, distinct functions %3d, trivial (constant) %d' % (k, KNOWN.get(k, 'NEW'), len(mem), len(fun), sum(cn is None for cn in cans)), flush=True)
            out.append(dict(cls=list(k), known=KNOWN.get(k), n_forms=len(mem), functions=[dict(de=v, coeffs=list(cn)[:15]) for cn, v in fun.items()]))
        json.dump(out, open(os.path.join(HERE, 'results', 'runC_%s_zero.json' % size), 'w'), indent=1)
        vm = sorted({r['vmax'] for r in rows if r['vmax'] > 0})
        print('   distinct largest volumes: %d; of these in the 17 of small: %d; new: %d' % (len(vm), sum(v in SMALL17 for v in vm), sum(v not in SMALL17 for v in vm)), flush=True)
        print('   missing among known four:', [KNOWN[k] for k in KNOWN if k in groups and k not in {tuple(r['cls']) for r in zero}], flush=True)
