"""The saddle-point volumes of a rank-2 census sum of sign-twist type (addendum v159).

Potential V = (a Lx^2 + 2b Lx Ly + c Ly^2)/2 + (pi i Lx if s1 = -1) + (pi i Ly if s2 = -1) + e1 Li2(-x) + e2 Li2(-y),
e = +1 for a factor 1/(-q), -1 for a factor (-q).  Saddle equations:
    s1 x^a y^b = (1 + x)^e1,   s2 x^b y^c = (1 + y)^e2          (2d)
    s1 x^a = (1 + x)^e1   or   s2 y^c = (1 + y)^e2               (1d: the other index at the edge 0)
Volumes |e1 D(-x) + e2 D(-y)| and |D(-x)|, D the Bloch-Wigner dilogarithm.  The linear terms d, e do not enter.
Needs sympy, mpmath.
"""
import sympy as sp, mpmath as mp
mp.mp.dps = 30
X, Y = sp.symbols('x y')
def D(z):
    z = mp.mpc(z)
    if abs(z) < 1e-25 or abs(z - 1) < 1e-25: return mp.mpf(0)
    return mp.im(mp.polylog(2, z)) + mp.arg(1 - z)*mp.log(abs(z))
def poly_eq(ea, eb, sig, eps, var):
    num = sp.Integer(sig); den = sp.Integer(1)
    for base, ex in ((X, ea), (Y, eb)):
        if ex >= 0: num *= base**ex
        else: den *= base**(-ex)
    return sp.expand(num - (1 + var)*den) if eps == 1 else sp.expand(num*(1 + var) - den)
def candidates(par):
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
                if abs(f2l(xr, yr)) < 1e-12*(1 + abs(yr))**8: out.append(('2d', abs(e1*D(-xr) + e2*D(-yr))))
    for ex, sig, eps, tag in ((a, s1, e1, '1d-m'), (c, s2, e2, '1d-n')):
        P = sp.Poly(poly_eq(ex, 0, sig, eps, X), X)
        if P.degree() > 0:
            for xr in mp.polyroots([mp.mpf(int(t)) for t in P.all_coeffs()], maxsteps=500, extraprec=200):
                if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
                out.append((tag, abs(D(-xr))))
    res = {}
    for tag, v in out:
        v = float(v)
        if v > 1e-9: res.setdefault(round(v, 6), set()).add(tag)
    return sorted((v, sorted(t)) for v, t in res.items())
