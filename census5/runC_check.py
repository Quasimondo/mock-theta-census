"""Run C follow-up: (1) are the 'NEW' zero-volume classes transposes (m <-> n) of the known four?  Compared by the
exact canonical coefficient sets of their members.  (2) volumes up to transposition: how many classes and distinct
largest volumes per size, against the volumes of all 916 functions of census2 small (runB)."""
import json, os, collections
HERE = os.path.dirname(os.path.abspath(__file__)); RES = os.path.join(HERE, 'results')
def T(k):
    a, b, c, s1, s2, f1, f2 = k; return (c, b, a, s2, s1, f2, f1)
for size in ('small', 'medium', 'large'):
    Z = json.load(open(os.path.join(RES, 'runC_%s_zero.json' % size)))
    sets = {tuple(z['cls']): {tuple(f['coeffs']) for f in z['functions']} for z in Z}
    print('==', size)
    for z in Z:
        k = tuple(z['cls'])
        if z['known']: continue
        t = T(k); kn = next((x['known'] for x in Z if tuple(x['cls']) == t), None)
        print('   %s: transpose %s is class %s; same member functions: %s' % (k, t, kn, sets.get(t) == sets[k]))
    rows = [json.loads(l) for l in open(os.path.join(RES, 'runC_%s_classes.jsonl' % size))]
    up = {}
    for r in rows:
        k = tuple(r['cls']); up[min(k, T(k))] = r['vmax']
    vm = sorted({v for v in up.values() if v > 0})
    print('   classes up to transposition: %d (zero volume %d); distinct largest volumes %d' % (len(up), sum(v == 0 for v in up.values()), len(vm)))
    if size == 'small':
        b = [json.loads(l) for l in open(os.path.join(RES, 'runB_small.jsonl'))]
        v916 = sorted({r['vmax'] for r in b if r['vmax'] > 0})
        print('   the 916 functions of census2 small: %d distinct largest volumes' % len(v916))
    else:
        print('   largest volumes not among the classes of small:', len(set(vm) - set(S)), ' smallest new:', sorted(set(vm) - set(S))[:5])
    if size == 'small': S = vm
