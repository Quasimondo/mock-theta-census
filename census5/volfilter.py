"""Run B of docs/census-brief-5.md: the saddle-volume filter for rank-2 sums of sign-twist type.

volfilter(par), par = (a, b, c, d, e, s1, s2, f1, f2) in the format of census2/cands2.json, f_i in {'1/(-q)', '(-q)'},
no coupling factor.  Returns dict(saddles=[(tag, x, y, volume)], volumes=[distinct volumes > 1e-9, rounded 1e-6],
verdict='no volume' | 'largest volume V', vmax).  No series evaluation.

The computation is psi_star/v159/saddles.py `candidates`, copied unchanged except that the saddle points are kept
(that function returns only the volumes).  `check_against_v159` confirms that the volumes agree with the original.
Note: d, e do not enter the saddle equations (see saddles.py docstring), so the verdict is a function of the class.
"""
import os, sys
import sympy as sp, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'psi_star', 'v159'))
import saddles as _v159                      # D, poly_eq, candidates (original)
from saddles import D, poly_eq, X, Y
mp.mp.dps = 30
SIGN_TWIST = ('1/(-q)', '(-q)')

def applies(rec):
    return rec.get('cp', '') == '' and rec['f1'] in SIGN_TWIST and rec['f2'] in SIGN_TWIST

def saddles_with_points(par):
    a, b, c, d, e, s1, s2, f1, f2 = par
    e1 = 1 if f1 == '1/(-q)' else -1; e2 = 1 if f2 == '1/(-q)' else -1
    P1 = poly_eq(a, b, s1, e1, X); P2 = poly_eq(b, c, s2, e2, Y)
    out = []
    R = sp.Poly(sp.resultant(P1, P2, Y), X)
    f2l = sp.lambdify((X, Y), P2, 'mpmath')
    cy = [sp.lambdify(X, t, 'mpmath') for t in sp.Poly(P1, Y).all_coeffs()]
    if R.degree() > 0:
        for xr in mp.polyroots([mp.mpf(int(t)) for t in R.all_coeffs()], maxsteps=500, extraprec=400):
            if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12 or len(cy) < 2: continue
            try: ys = mp.polyroots([g(xr) for g in cy], maxsteps=500, extraprec=400)
            except Exception: continue
            for yr in ys:
                if abs(yr) < 1e-12 or abs(1 + yr) < 1e-12: continue
                if abs(f2l(xr, yr)) < 1e-12*(1 + abs(yr))**8:
                    out.append(('2d', complex(xr), complex(yr), float(abs(e1*D(-xr) + e2*D(-yr)))))
    for ex, sig, eps, tag in ((a, s1, e1, '1d-m'), (c, s2, e2, '1d-n')):
        P = sp.Poly(poly_eq(ex, 0, sig, eps, X), X)
        if P.degree() > 0:
            for xr in mp.polyroots([mp.mpf(int(t)) for t in P.all_coeffs()], maxsteps=500, extraprec=200):
                if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
                out.append((tag, complex(xr), None, float(abs(D(-xr)))))
    return out

def volfilter(par):
    sad = saddles_with_points(tuple(par))
    vols = sorted({round(v, 6) for (_, _, _, v) in sad if v > 1e-9})
    vmax = max(vols) if vols else 0.0
    return dict(saddles=[(t, [x.real, x.imag], None if y is None else [y.real, y.imag], v) for t, x, y, v in sad],
                volumes=vols, vmax=vmax, verdict='no volume' if not vols else 'largest volume %.6f' % vmax)

def check_against_v159(par):
    return [v for v, _ in _v159.candidates(tuple(par))] == volfilter(par)['volumes']

if __name__ == '__main__':
    import json
    print(json.dumps(volfilter((2, -1, 2, 0, 0, 1, 1, '1/(-q)', '1/(-q)'))))
