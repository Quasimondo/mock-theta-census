"""Independent spot check of v50 §2 (Claude Opus, 30 Nov 2026). The saddle series are computed with v45's formal.py
(exact arithmetic over Q(sqrt d), a different code from v48's roots.py, which v50 uses with ball arithmetic and
rational reconstruction). For R0 = sum (-1)^k q^{k^2}/(q;q)_k and R1 = sum (-1)^k q^{k^2+k}/(q;q)_k (A = 2, B = 0, 1;
saddle x = e^{i pi/3}, y = x/(1-x) = e^{2 pi i/3}) and, as a control, Rogers-Ramanujan (s = 1): the series f(h),
then f(h) f(-h) re-expanded in u = q - 1 (q = e^{-h}), and the primes in the denominators of both coordinates."""
import sys, os
from fractions import Fraction as Fr
from sympy import factorint
K = int(sys.argv[1]) if len(sys.argv) > 1 else 16
here = os.path.dirname(os.path.abspath(__file__))
ns = {}; exec(open(os.path.join(here, '..', 'v45', 'formal.py')).read().split('if __name__')[0], ns)
QF, coeffs = ns['QF'], ns['coeffs']
def primes(seq):
    P = set()
    for c in seq:
        for x in (c.a, c.b): P |= set(factorint(x.denominator))
    return sorted(P)
def mul(f, g): return [sum((f[i]*g[k-i] for i in range(k+1)), QF(0)) for k in range(K+1)]
def in_u(g):
    hu = [QF(0)] + [QF(Fr((-1)**j, j)) for j in range(1, K+1)]      # h = -log(1+u)
    out = [QF(0)]*(K+1); P = [QF(1)] + [QF(0)]*K
    for k in range(K+1):
        out = [out[i] + g[k]*P[i] for i in range(K+1)]
        P = mul(P, hu)
    return out
for name, d, A, B, y0 in (('R0', -3, Fr(2), Fr(0), (Fr(-1, 2), Fr(1, 2))), ('R1', -3, Fr(2), Fr(1), (Fr(-1, 2), Fr(1, 2))),
                          ('control: Rogers-Ramanujan', 5, Fr(2), Fr(0), (Fr(1, 2), Fr(1, 2)))):
    QF.d = d
    a = coeffs(A, B, QF(*y0), K)[0]
    f = [QF(1)] + list(a)
    fm = [c*(-1)**k for k, c in enumerate(f)]
    print(f'{name}: a1 = {f[1].a} + {f[1].b}*sqrt({d})')
    print(f'   primes in denominators, coefficients in u to u^{K}:  f: {primes(in_u(f))};  f(h)f(-h): {primes(in_u(mul(f, fm)))}')
    g = in_u(mul(f, fm))
    print('   f(h)f(-h) =', ' + '.join(f'({c.a} + {c.b}*sqrt({d}))u^{k}' for k, c in enumerate(g[:5]) if not (c.a == 0 and c.b == 0)))
