"""As tower2.py, but with several Newton starts around each target point; keeps the converged root nearest to the target.
python3 tower3.py coeffs.json M1,M2,... xi1,xi2,..."""
import sys, json
from mpmath import mp, mpf, mpc, pade, factorial, nstr, polyval, pi, findroot
mp.dps = 320
d = json.load(open(sys.argv[1])); a = [mpc(mpf(x[0]), mpf(x[1])) for x in d['a']]
b = [a[k + 1]/factorial(k) for k in range(len(a) - 1)]
pts = [mpc(complex(x)) for x in sys.argv[3].split(',')]
offs = [0, 0.15j, -0.15j, 0.3, -0.3, 0.3 + 0.3j, -0.3 - 0.3j, 0.6j, -0.6j, 0.6, -0.6]
for M in [int(x) for x in sys.argv[2].split(',')]:
    P, Q = pade(b[:2*M + 1], M, M)
    ev = lambda c, x: polyval(c[::-1], x)
    dQ = [k*Q[k] for k in range(1, len(Q))]
    out = []
    for x0 in pts:
        best = None
        for o in offs:
            try:
                r = findroot(lambda x: ev(Q, x), x0 + o, solver='newton', tol=mpf(10)**-60, maxsteps=100)
            except Exception:
                continue
            if abs(r - x0) < 2 and (best is None or abs(r - x0) < abs(best - x0)): best = r
        out.append(f'{nstr(best, 8)}: {nstr(2j*pi*ev(P, best)/ev(dQ, best), 8)}' if best is not None else f'{nstr(x0, 5)}: none')
    print(f'[{M}/{M}]  ' + ';   '.join(out), flush=True)
