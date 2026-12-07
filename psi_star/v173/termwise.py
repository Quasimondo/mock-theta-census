"""Addendum v173: the termwise bound for the exponent of a sign-twist double sum at a root of unity, against the census.
python3 termwise.py     about 20 seconds; numpy, scipy; reads ../../census2 (cands2.json, results/report2.json, results/stage*.jsonl), writes nothing

f = sum s1^m s2^n q^{(a m^2 + 2b mn + c n^2 + d m + e n)/2} F1(m) F2(n),  F = 1/(-q)_n (eps = +1) or (-q)_n (eps = -1).
Even order:  H(u,v) = -(a u^2 + 2b uv + c v^2)/2 + eps1 A(u) + eps2 A(v),  A(u) = pi^2/6 - Li2(e^{-u}).
Odd order:   H(u,v) = -(a u^2 + 2b uv + c v^2)/2 - eps1 B(u) - eps2 B(v),  B(u) = Li2(-e^{-u}) + pi^2/12.
kappa_term = max_{u,v >= 0} H/(4 pi^2).  Theorem 167: the exponent kappa of f at a root of that parity is at most kappa_term.
"""
import json, math, os, sys, time, collections
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize
from scipy.special import spence
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-100s %s' % (name, 'ok' if cond else 'FAILED'))
Li2 = lambda z: float(spence(1 - z))
A = lambda u: math.pi**2/6 - Li2(math.exp(-u)); B = lambda u: Li2(-math.exp(-u)) + math.pi**2/12
def kterm(x, parity):
    a, b, c = x['a'], x['b'], x['c']; eps = [1 if f == '1/(-q)' else -1 for f in (x['f1'], x['f2'])]
    G = (lambda u: A(u)) if parity == 'even' else (lambda u: -B(u))
    H = lambda p: -(a*abs(p[0])**2 + 2*b*abs(p[0])*abs(p[1]) + c*abs(p[1])**2)/2 + eps[0]*G(abs(p[0])) + eps[1]*G(abs(p[1]))
    best, arg = -1e9, None
    for u in np.linspace(0, 8, 41):
        for v in np.linspace(0, 8, 41):
            y = H((u, v))
            if y > best: best, arg = y, (u, v)
    r = minimize(lambda p: -H(p), arg, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-15, maxiter=4000))
    if -r.fun > best: best, arg = -r.fun, (abs(r.x[0]), abs(r.x[1]))
    return max(best, 0.0)/(4*math.pi**2), arg
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
rep = json.load(open(os.path.join(C2, 'results', 'report2.json'))); cls = {e['id']: k for k, v in rep.items() for e in v}
sel = {i: x for i, x in cands.items() if x['cp'] == '' and x['f1'] in ('1/(-q)', '(-q)') and x['f2'] in ('1/(-q)', '(-q)')}
check('%d functions with two factors (-q)^{+-1} and no coupling factor' % len(sel), len(sel) == 916)
check('known values: class of d1151, even: 1/24; classes with (-q)_m and a = 1 or c = 1, odd: 1/240; two factors 1/(-q), odd: 0',
      abs(kterm(cands[1151], 'even')[0] - 1/24) < 1e-9 and abs(kterm(cands[262], 'odd')[0] - 1/240) < 1e-9 and kterm(cands[1151], 'odd')[0] < 1e-12)
cache = {}; cells = []
for st in 'ABCD':
    p = os.path.join(C2, 'results', 'stage%s.jsonl' % st)
    if not os.path.exists(p): continue
    for l in open(p):
        r = json.loads(l); i = int(r['name'][1:])
        if i not in sel: continue
        x = sel[i]; par = 'even' if r['m'] % 2 == 0 else 'odd'; key = (x['a'], x['b'], x['c'], x['f1'], x['f2'], par)
        if key not in cache: cache[key] = kterm(x, par)
        cells.append((i, r['h'], r['m'], par, r['kappa'], cache[key][0], cache[key][1]))
TOL = 1e-5
print('Part 1. Theorem 167 against the %d probed cells of these functions' % len(cells))
stat = collections.Counter()
for (i, h, m, par, km, kt, arg) in cells:
    stat[(par, 'above' if km > kt + TOL else ('equal, both 0' if abs(km - kt) < TOL and kt < 1e-6 else ('equal, > 0' if abs(km - kt) < TOL else 'below')))] += 1
for k in sorted(stat): print('      %-6s %-14s %d' % (k[0], k[1], stat[k]))
check('no measured exponent exceeds kappa_term', not any(k[1] == 'above' for k in stat))

print('Part 2. Where the bound is attained with kappa_term > 0')
is_rat = lambda k: abs(float(Fraction(k).limit_denominator(480)) - k) < 1e-8
grp = collections.defaultdict(list)
for (i, h, m, par, km, kt, arg) in cells:
    x = sel[i]
    if kt > 1e-6 and abs(km - kt) < TOL: grp[(par, x['a'], x['b'], x['c'], x['s1'], x['s2'], x['f1'], x['f2'])].append((i, m, kt, arg))
for par in ('even', 'odd'):
    print('   %s order: class (a, b, c; s1, s2; F1, F2), functions, cells, orders probed, kappa_term, maximiser (u, v)' % par)
    for k in sorted(k for k in grp if k[0] == par):
        v = grp[k]; kt = v[0][2]; fr = Fraction(kt).limit_denominator(480)
        print('      (%d, %2d, %d; %s, %s; %-6s, %-6s)  %2d functions, %2d cells, orders %s, kappa = %.6f%s, at (%.3f, %.3f)' % (k[1], k[2], k[3], '+' if k[4] > 0 else '-', '+' if k[5] > 0 else '-', k[6], k[7],
              len({w[0] for w in v}), len(v), sorted({w[1] for w in v}), kt, ' = %s' % fr if is_rat(kt) else ' (not rational with denominator <= 480)', v[0][3][0], v[0][3][1]))
ne = sum(1 for k in grp if k[0] == 'even'); no = sum(1 for k in grp if k[0] == 'odd')
check('%d classes at even order, %d at odd order (q = 1)' % (ne, no), ne == 11 and no == 24)

print('Part 3. q = 1: the sign pattern')
pat = collections.Counter()
for (i, h, m, par, km, kt, arg) in cells:
    if m == 1 and kt > 1e-6:
        x = sel[i]; pat[(x['s1'], x['s2'], x['f1'], x['f2'], 'equal' if abs(km - kt) < TOL else ('bounded' if km < 1e-6 else 'smaller, > 0'))] += 1
for k in sorted(pat, key=str): print('      s = (%+d, %+d), F = (%-6s, %-6s): %-12s %d' % (k + (pat[k],)))
good = all((k[4] == 'equal') == (not any(s < 0 and f == '(-q)' for s, f in ((k[0], k[2]), (k[1], k[3])))) for k in pat)
check('at q = 1 the bound is attained exactly when no sign -1 sits on a variable with the factor (-q)', good)
# positive sums (Theorem 168)
pos = [(i, km, kt) for (i, h, m, par, km, kt, arg) in cells if m == 1 and sel[i]['s1'] > 0 and sel[i]['s2'] > 0]
check('Theorem 168: the %d functions with s1 = s2 = + have kappa = kappa_term at q = 1 (max difference %.1e)' % (len(pos), max(abs(a - b) for _, a, b in pos)), all(abs(a - b) < TOL for _, a, b in pos))

print('Part 4. By class of the census')
fun = collections.defaultdict(list)
for (i, h, m, par, km, kt, arg) in cells: fun[i].append((km, kt))
tab = collections.Counter()
for i, v in fun.items():
    e_irr = any(abs(km - kt) < TOL and kt > 1e-6 and not is_rat(kt) for km, kt in v); e_rat = any(abs(km - kt) < TOL and kt > 1e-6 and is_rat(kt) for km, kt in v)
    grows = any(km > 1e-6 for km, kt in v)
    tab[(cls[i], 'attained, exponent not rational' if e_irr else ('attained, exponent rational' if e_rat else ('grows, below the bound everywhere' if grows else 'bounded at all probed roots')))] += 1
for k in sorted(tab): print('      %-13s %-36s %d' % (k[0], k[1], tab[k]))
check('181 of the 361 functions of the class "neither" attain the bound with an exponent that is not rational', tab[('neither', 'attained, exponent not rational')] == 181 and sum(v for k, v in tab.items() if k[0] == 'neither') == 361)
vals = sorted({round(kt, 7) for (i, h, m, par, km, kt, arg) in cells if kt > 1e-6 and abs(km - kt) < TOL and not is_rat(kt)})
print('   the exponents that are not rational: ' + ', '.join('%.7f' % v for v in vals))
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
