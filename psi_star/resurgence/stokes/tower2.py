"""Self-tower Stokes constants by Borel-Pade, with Newton on the Pade denominator near given points (no full root finding).
python3 tower2.py coeffs.json M1,M2,... xi1,xi2,...   (xi as complex literals, e.g. 39.48,-39.48,59.2)"""
import sys, json
from mpmath import mp, mpf, mpc, pade, factorial, nstr, polyval, pi, findroot
mp.dps = 320
d = json.load(open(sys.argv[1])); a = [mpc(mpf(x[0]), mpf(x[1])) for x in d['a']]
b = [a[k + 1]/factorial(k) for k in range(len(a) - 1)]
pts = [mpc(complex(x)) for x in sys.argv[3].split(',')]
for M in [int(x) for x in sys.argv[2].split(',')]:
    P, Q = pade(b[:2*M + 1], M, M)
    ev = lambda c, x: polyval(c[::-1], x)
    dQ = [k*Q[k] for k in range(1, len(Q))]
    out = []
    for x0 in pts:
        try:
            r = findroot(lambda x: ev(Q, x)/ev(dQ, x) if False else ev(Q, x), x0, solver='newton', tol=mpf(10)**-60, maxsteps=200)
            out.append(f'{nstr(r, 8)}: {nstr(2j*pi*ev(P, r)/ev(dQ, r), 8)}')
        except Exception as e:
            out.append(f'{nstr(x0, 5)}: no convergence')
    print(f'[{M}/{M}]  ' + ';   '.join(out), flush=True)
