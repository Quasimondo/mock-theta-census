"""Run D follow-up: is the growth at e(1/N) the largest SIGNED volume e1 D(-x) + e2 D(-y) (2d saddles) or D(-x)
(edges)?  Uses the fits of results/runD_<name>.json and recomputes the saddles of runD.py with signs kept."""
import json, os, sys
import sympy as sp, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import runD
from runD import setup, num, X, Y, Z1, Z2, D, PARS
def signed(S, z1, z2):
    zz = {Z1: z1, Z2: z2}; out = []
    Rc = [num(t, z1, z2) for t in S['R'].all_coeffs()]
    while Rc and abs(Rc[0]) < 1e-25: Rc = Rc[1:]
    cy = [sp.lambdify(X, t.subs(zz), 'mpmath') for t in sp.Poly(S['P1'], Y).all_coeffs()]
    f2l = sp.lambdify((X, Y), S['P2'].subs(zz), 'mpmath')
    for xr in mp.polyroots(Rc, maxsteps=500, extraprec=400):
        if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
        for yr in mp.polyroots([mp.mpc(g(xr)) for g in cy], maxsteps=500, extraprec=400):
            if abs(yr) < 1e-12 or abs(1 + yr) < 1e-12: continue
            if abs(f2l(xr, yr)) < 1e-12*(1 + abs(yr))**8: out.append(('2d', float(S['e1']*D(-xr) + S['e2']*D(-yr))))
    for P, tag, e in ((S['E1'], '1d-m', S['e1']), (S['E2'], '1d-n', S['e2'])):
        cf = [num(t, z1, z2) for t in P.all_coeffs()]
        while cf and abs(cf[0]) < 1e-25: cf = cf[1:]
        if len(cf) > 1:
            for xr in mp.polyroots(cf, maxsteps=500, extraprec=200):
                if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
                out.append((tag, float(e*D(-xr))))
    return out
name = sys.argv[1] if len(sys.argv) > 1 else 'd1151'
S = setup(PARS[name]); R = json.load(open(os.path.join(HERE, 'results', 'runD_%s.json' % name)))
bad = 0
for r in R:
    k, M = map(int, r['z'].split('/')); zc = complex(mp.expjpi(mp.mpf(2*k)/M))
    z1, z2 = {'(z,1)': (zc, 1), '(1,z)': (1, zc), '(z,z)': (zc, zc)}[r['slice']]
    sv = signed(S, z1, z2); smax = max([v for _, v in sv] + [0.0]); smin = -min([v for _, v in sv] + [0.0])
    r['smax'], r['smin'] = smax, smin
    ok = abs(r['fit'] - smax) < 0.01 or (smax < 1e-6 and abs(r['fit']) < 0.02)
    bad += not ok
    print('  %-6s %-6s fit %.5f | max signed %.6f (diff %+.5f) | max of -signed %.6f %s' % (r['slice'], r['z'], r['fit'], smax, r['fit'] - smax, smin, '' if ok else '  <-- mismatch'))
print('mismatches (|fit - max signed| >= 0.01): %d of %d' % (bad, len(R)))
json.dump(R, open(os.path.join(HERE, 'results', 'runD_%s.json' % name), 'w'), indent=1)
