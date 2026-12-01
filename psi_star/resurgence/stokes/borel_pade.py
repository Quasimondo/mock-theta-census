"""Poles of the Borel-Pade approximant of a saddle series: python3 borel_pade.py coeffs.json [M]"""
import sys, json
from mpmath import mp, mpf, mpc, pade, polyroots, factorial, nstr
mp.dps = 250
d = json.load(open(sys.argv[1])); M = int(sys.argv[2]) if len(sys.argv) > 2 else 70
a = [mpc(mpf(x[0]), mpf(x[1])) for x in d['a']]
b = [a[k + 1]/factorial(k) for k in range(len(a) - 1)]          # B(xi) = sum_{k>=0} a_{k+1} xi^k/k!
P, Q = pade(b[:2*M + 1], M, M)
roots = polyroots(Q[::-1], maxsteps=400, extraprec=2000)
roots = sorted(roots, key=lambda r: abs(r))
import os
if os.environ.get("REAL"): roots = sorted([r for r in roots if abs(r.imag) < 0.3*abs(r.real)], key=lambda r: abs(r))
print(f'{sys.argv[1]}: [{M}/{M}] poles of the Borel transform (closest 30):')
for r in roots[:30]: print('  ', nstr(r, 10), '  |r| =', nstr(abs(r), 8))
from mpmath import polyval, pi as mpi, mpc as C
def ev(c, x): return polyval(c[::-1], x)
dQ = [k*Q[k] for k in range(1, len(Q))]
print('  2 pi i x residue at the poles above:')
for r in roots[:12]:
    res = ev(P, r)/ev(dQ, r)
    print('   ', nstr(r, 8), '  2 pi i Res =', nstr(2j*mpi*res, 8))
