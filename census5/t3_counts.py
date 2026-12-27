"""T3 (docs/census-brief-5.md §2): counts of candidate forms and of classes per size, from census2/gen2.py's
candidates() only (no coefficients, no dedupe, no probes); plus the verdicts of the filter on the 19 modular
functions and the trivial mock members of census2 small."""
import json, os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'census2')); sys.path.insert(0, HERE)
import gen2
from volfilter import volfilter, applies
for size in ('small', 'medium', 'large'):
    C = gen2.candidates(size)
    st = [c for c in C if applies(c)]
    cls = {(c['a'], c['b'], c['c'], c['s1'], c['s2'], c['f1'], c['f2']) for c in st}
    allcls = {(c['a'], c['b'], c['c'], c['s1'], c['s2'], c['f1'], c['f2'], c['cp']) for c in C}
    print('%-6s forms %7d | sign-twist forms %6d | sign-twist classes %4d | all classes (incl. other factors, couplings) %5d'
          % (size, len(C), len(st), len(cls), len(allcls)), flush=True)
R = os.path.join(HERE, '..', 'census2')
by = {x['id']: x for x in json.load(open(os.path.join(R, 'cands2.json')))}
rep = json.load(open(os.path.join(R, 'results', 'report2.json')))
print('\nmodular class (19) and the trivial mock members:')
for i in [x['id'] for x in rep['modular']] + [2341, 2587, 1130] + [x['id'] for x in rep['mock']]:
    p = by[i]; lab = p['label']
    if applies(p):
        r = volfilter((p['a'], p['b'], p['c'], p['d'], p['e'], p['s1'], p['s2'], p['f1'], p['f2']))
        print('  d%-5d %-70s %s %s' % (i, lab, r['verdict'], r['volumes']))
    else:
        print('  d%-5d %-70s not of sign-twist type (f1=%s f2=%s cp=%r): filter does not apply' % (i, lab, p['f1'], p['f2'], p['cp']))
