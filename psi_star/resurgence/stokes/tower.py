import sys, json
from mpmath import mp, mpf, mpc, pade, polyroots, factorial, nstr, polyval, pi
mp.dps = 250
d = json.load(open(sys.argv[1])); a = [mpc(mpf(x[0]), mpf(x[1])) for x in d['a']]
b = [a[k + 1]/factorial(k) for k in range(len(a) - 1)]
for M in [int(x) for x in sys.argv[2].split(',')]:
    P, Q = pade(b[:2*M + 1], M, M)
    roots = polyroots(Q[::-1], maxsteps=500, extraprec=3000)
    dQ = [k*Q[k] for k in range(1, len(Q))]
    ev = lambda c, x: polyval(c[::-1], x)
    sel = sorted([r for r in roots if abs(r.imag) < 1.0 and 15 < abs(r.real) < 70], key=lambda r: r.real)
    print(f'[{M}/{M}]:', '; '.join(f'{nstr(r, 6)}: {nstr(2j*pi*ev(P, r)/ev(dQ, r), 5)}' for r in sel))
