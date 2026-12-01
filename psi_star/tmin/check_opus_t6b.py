"""Independent exact check of the algebra of T6 (Claude Opus, 1 Dec 2026), sympy, own code.
P = X^{k+1} + X^k - e, e = e^{-2 pi i c}; H = k + X/(1+X); claim H X^{-2c} = P'(X) X^{1-2c}/e at the roots.
(k, c) = (1, 1/2) Vol3 (e = -1), (2, 1) Weeks (e = 1), (3, 1) Thurston (e = 1)."""
import sympy as sp
X, w = sp.symbols('X w')
for name, k, c, e in (('Vol3', 1, sp.Rational(1, 2), -1), ('Weeks', 2, 1, 1), ('Thurston', 3, 1, 1)):
    P = X**(k + 1) + X**k - e
    H = k + X/(1 + X)
    t = sp.simplify(H*X**(-2*c))
    claim = sp.diff(P, X)*X**(1 - 2*c)/e
    diff_mod_P = sp.rem(sp.numer(sp.together(t - claim)), P, X)
    mult = 1 if name == 'Vol3' else 2
    tau_expr = sp.rem(sp.expand(claim*X**(2*c - 1)*X**(1 - 2*c)), P, X) if False else claim
    # minimal polynomial of the one-loop term over the roots of P, its norm, and power sums
    roots = sp.Poly(P, X).all_roots()
    vals = [sp.nsimplify(0) + sp.N(claim.subs(X, r), 40) for r in roots]
    norm = sp.N(sp.prod(vals), 30)
    minpoly = sp.Poly(sp.expand(sp.prod([w - v for v in vals])), w)
    coeffs = [sp.nsimplify(sp.re(sp.N(cf, 30)), rational=True, tolerance=1e-20) for cf in minpoly.all_coeffs()]
    psums = [sp.nsimplify(sp.re(sp.N(sum(v**(g - 1) for v in vals), 30)), rational=True, tolerance=1e-15) for g in range(0, 5)]
    print(f'{name}: P = {P}; H X^(-2c) - P\'(X) X^(1-2c)/e = 0 mod P: {diff_mod_P == 0}; one-loop term = {sp.factor(claim)}')
    print(f'   norm over the roots = {sp.nsimplify(sp.re(norm), rational=True, tolerance=1e-15)}; its minimal polynomial (w = term): {coeffs}; '
          f'power sums sum w^(g-1), g = 0..4: {psums}')
print('Weeks: tau = (3X + 2)/2 at the complex root of X^3 + X^2 - 1:', [complex(sp.N((3*r + 2)/2, 12)) for r in sp.Poly(X**3 + X**2 - 1, X).all_roots()])
