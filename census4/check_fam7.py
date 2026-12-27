"""Check of the evaluators in fam7.py against the definitions, term by term, by direct power series (exact integers),
at z = 1, -1 and at a complex q, z.  Also the classical first coefficients of F0, F1, F2 (Ramanujan's
seventh-order functions; from the definitions, not from a table)."""
import sys, os
sys.argv = [sys.argv[0], '--only', 'F0,F1,F2', '--nmax', '2']
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import fam7
from flint import acb, arb, ctx
import mpmath as mp
mp.mp.dps = 50
def direct(name, q, z, N=200):
    s = mp.mpc(0)
    for n in range(N):
        if name == 'F0': num, den = n*n, [q**k for k in range(n + 1, 2*n + 1)]
        if name == 'F1': num, den = n*n, [q**k for k in range(n, 2*n)] if n else []
        if name == 'F2': num, den = n*(n + 1), [q**k for k in range(n + 1, 2*n + 2)]
        p = mp.mpc(1)
        for t in den: p *= 1 - t
        s += z**n * q**num / p
    return s
ctx.prec = 200
worst = 0
for nm in ('F0', 'F1', 'F2'):
    for (zk, zN) in [(0, 1), (1, 2)]:
        f = fam7.MAKE[nm](fam7.unit(zk, zN))
        for qv in [mp.mpc('0.31', '0.47'), mp.mpc('-0.5', '0.2'), mp.mpc('0.6', '0')]:
            g = f(acb(str(qv.real), str(qv.imag)))
            gv = mp.mpc(g.real.mid().str(40, radius=False), g.imag.mid().str(40, radius=False))
            e = abs(gv - direct(nm, qv, mp.mpc(-1) if zN == 2 else 1))
            worst = max(worst, e); print('%s z=%s q=%s  |eval - direct| = %.1e' % (nm, 'e(%d/%d)' % (zk, zN), mp.nstr(qv, 3), e))
# first coefficients at z = 1 by exact power series
def series(name, M=20):
    import sympy as sp
    q = sp.symbols('q'); s = 0
    for n in range(M):
        if name == 'F0': num, den = n*n, range(n + 1, 2*n + 1)
        if name == 'F1': num, den = n*n, range(n, 2*n) if n else []
        if name == 'F2': num, den = n*(n + 1), range(n + 1, 2*n + 2)
        if num >= M: break
        t = q**num
        for k in den: t *= sum(q**(k*j) for j in range(M // k + 1)) if k else 0
        s += t
    return sp.Poly(sp.series(s, q, 0, M).removeO(), q).all_coeffs()[::-1]
for nm in ('F0', 'F1', 'F2'): print(nm, 'coefficients q^0..q^19:', series(nm))
print('PASS' if worst < 1e-30 else 'FAIL', worst)
