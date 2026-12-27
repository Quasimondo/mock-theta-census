"""Run D (docs/census-brief-5.md §4) for one class representative: the twisted sums f(z1, z2) on the slices
(z, 1), (1, z), (z, z), z = e(k/M), M <= 12.  For each z:
  * saddles of  s1 z1 x^a y^b = (1 + x)^e1,  s2 z2 x^b y^c = (1 + y)^e2  (2d) and the edges s1 z1 x^a = (1+x)^e1,
    s2 z2 y^c = (1+y)^e2 (1d), as psi_star/v159/saddles.py with s_i -> s_i z_i (numerical roots of the resultant,
    computed symbolically in Z1, Z2 once); volumes |e1 D(-x) + e2 D(-y)| and |D(-x)|;
  * the growth: fit of log|f°(e^{2 pi i/N})| = cN + beta log N + gamma at three odd N ~ 201, 401, 801 with
    N = 1 mod M (so z^N = z), exact values from rootval_z.value_z.  2 pi c against the largest volume.
Numerical.  python census5/runD.py NAME [WORKERS]   NAME in d1151, d262, d61, d259"""
import json, os, sys, math, time
from fractions import Fraction
from math import gcd
from multiprocessing import Pool
import numpy as np, sympy as sp, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'psi_star', 'v159'))
from saddles import D
from rootval_z import value_z
mp.mp.dps = 30
PARS = {'d1151': (2, -1, 2, 0, 0, 1, 1, '1/(-q)', '1/(-q)'), 'd262': (1, 1, 2, 1, 0, 1, 1, '(-q)', '1/(-q)'),
        'd61': (1, -1, 2, 1, 0, -1, 1, '1/(-q)', '1/(-q)'), 'd259': (1, 1, 2, 1, 0, 1, 1, '1/(-q)', '1/(-q)')}
X, Y, Z1, Z2 = sp.symbols('x y Z1 Z2')
def poly_eq(ea, eb, sig, eps, var):            # as saddles.py, with a symbolic sign
    num = sig; den = sp.Integer(1)
    for base, ex in ((X, ea), (Y, eb)):
        if ex >= 0: num *= base**ex
        else: den *= base**(-ex)
    return sp.expand(num - (1 + var)*den) if eps == 1 else sp.expand(num*(1 + var) - den)
def setup(par):
    a, b, c, d, e, s1, s2, f1, f2 = par
    e1 = 1 if f1 == '1/(-q)' else -1; e2 = 1 if f2 == '1/(-q)' else -1
    P1 = poly_eq(a, b, s1*Z1, e1, X); P2 = poly_eq(b, c, s2*Z2, e2, Y)
    R = sp.Poly(sp.resultant(P1, P2, Y), X)
    E1 = sp.Poly(poly_eq(a, 0, s1*Z1, e1, X), X); E2 = sp.Poly(poly_eq(c, 0, s2*Z2, e2, X), X)
    return dict(e1=e1, e2=e2, P1=P1, P2=P2, R=R, E1=E1, E2=E2)
def num(expr, z1, z2):
    return mp.mpc(complex(sp.N(expr.subs({Z1: z1, Z2: z2}), 40)))
def volumes(S, z1, z2):
    zz = {Z1: z1, Z2: z2}; out = []
    Rc = [num(t, z1, z2) for t in S['R'].all_coeffs()]
    while Rc and abs(Rc[0]) < 1e-25: Rc = Rc[1:]
    P1y = sp.Poly(S['P1'], Y); cy = [sp.lambdify(X, t.subs(zz), 'mpmath') for t in P1y.all_coeffs()]
    f2l = sp.lambdify((X, Y), S['P2'].subs(zz), 'mpmath')
    if len(Rc) > 1:
        for xr in mp.polyroots(Rc, maxsteps=500, extraprec=400):
            if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12 or len(cy) < 2: continue
            try: ys = mp.polyroots([mp.mpc(g(xr)) for g in cy], maxsteps=500, extraprec=400)
            except Exception: continue
            for yr in ys:
                if abs(yr) < 1e-12 or abs(1 + yr) < 1e-12: continue
                if abs(f2l(xr, yr)) < 1e-12*(1 + abs(yr))**8: out.append(('2d', float(abs(S['e1']*D(-xr) + S['e2']*D(-yr)))))
    for P, tag in ((S['E1'], '1d-m'), (S['E2'], '1d-n')):
        cf = [num(t, z1, z2) for t in P.all_coeffs()]
        while cf and abs(cf[0]) < 1e-25: cf = cf[1:]
        if len(cf) > 1:
            for xr in mp.polyroots(cf, maxsteps=500, extraprec=200):
                if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
                out.append((tag, float(abs(D(-xr)))))
    return sorted({round(v, 6) for t, v in out if v > 1e-9})
def Ns(M):
    step = M if M % 2 == 0 else 2*M
    return [((t - 1 + step - 1)//step)*step + 1 for t in (201, 401, 801)]
def job(arg):
    name, slice_, k, M = arg; par = PARS[name]
    z = (k, M); one = (0, 1)
    z1, z2 = {'(z,1)': (z, one), '(1,z)': (one, z), '(z,z)': (z, z)}[slice_]
    NN = Ns(M); L = [float(abs(value_z(par, N, 1, z1, z2)).log()) for N in NN]
    A = np.array([[N, math.log(N), 1.0] for N in NN]); c, beta, g = np.linalg.solve(A, np.array(L))
    return dict(name=name, slice=slice_, z='%d/%d' % (k, M), Ns=NN, logabs=L, fit=2*math.pi*c, beta=beta)
if __name__ == '__main__':
    name = sys.argv[1] if len(sys.argv) > 1 else 'd1151'; W = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    par = PARS[name]; S = setup(par); t0 = time.time()
    fr = sorted({Fraction(k, M) for M in range(1, 13) for k in range(M) if gcd(k, M) == 1})
    jobs = [(name, sl, f.numerator, f.denominator) for sl in ('(z,1)', '(1,z)', '(z,z)') for f in fr]
    with Pool(W, initializer=os.nice, initargs=(19,)) as pool: rows = pool.map(job, jobs, chunksize=2)
    out = []
    for r in rows:
        k, M = map(int, r['z'].split('/')); zc = complex(mp.expjpi(mp.mpf(2*k)/M))
        z1, z2 = {'(z,1)': (zc, 1), '(1,z)': (1, zc), '(z,z)': (zc, zc)}[r['slice']]
        r['vols'] = volumes(S, z1, z2); r['vmax'] = max(r['vols']) if r['vols'] else 0.0
        if abs(r['fit']) < 0.02: v = 'no growth'
        elif r['vmax'] and abs(r['fit'] - r['vmax']) < 0.03: v = 'largest volume'
        elif any(abs(r['fit'] - x) < 0.01 for x in r['vols']): v = 'smaller volume'
        else: v = 'OTHER'
        r['verdict'] = v
        if r['vmax'] == 0 and v != 'no growth': r['verdict'] += ' (no saddle volume!)'
        out.append(r)
    json.dump(out, open(os.path.join(HERE, 'results', 'runD_%s.json' % name), 'w'), indent=1)
    for sl in ('(z,1)', '(1,z)', '(z,z)'):
        print('== %s slice %s   (z | largest volume | 2 pi c | beta | verdict)' % (name, sl))
        for r in out:
            if r['slice'] == sl: print('   %-6s %9.6f %9.4f %+6.2f  %s' % (r['z'], r['vmax'], r['fit'], r['beta'], r['verdict']))
    print('[%.0f s]' % (time.time() - t0))
