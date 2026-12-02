"""Self-tower Stokes constants from ALL poles of the [M/M] Borel-Pade approximant (Claude Opus, 2 Dec 2026).
Unlike tower2.py / tower3.py (Newton from given starts), the denominator is factored completely with python-flint's acb_poly.roots,
so poles a little off the axis (8 pi^2 sits at Im 0.01 to 0.8 depending on M) are not missed. Prints every pole within distance 1.5
of +-2 pi^2 k (k = 1..4) with 2 pi i times its residue (the normalisation of tower2.py).
python3 tower_roots.py coeffs.json M1,M2,..."""
import sys, json
from mpmath import mp, mpf, mpc, pade, factorial, nstr, polyval, pi
from flint import acb_poly, acb, ctx
mp.dps = 320; ctx.prec = 1100
d = json.load(open(sys.argv[1])); a = [mpc(mpf(x[0]), mpf(x[1])) for x in d['a']]
b = [a[k + 1]/factorial(k) for k in range(len(a) - 1)]
ev = lambda c, x: polyval(c[::-1], x)
for M in [int(x) for x in sys.argv[2].split(',')]:
    P, Q = pade(b[:2*M + 1], M, M)
    dQ = [k*Q[k] for k in range(1, len(Q))]
    rts = acb_poly([acb(mp.nstr(c.real, 330), mp.nstr(c.imag, 330)) for c in Q]).roots()
    poles = [mpc(r.real.mid().str(320, radius=False), r.imag.mid().str(320, radius=False)) for r in rts]
    out = []
    for k in (1, 2, 3, 4):
        for sgn in (1, -1):
            w = sgn*2*pi**2*k
            near = sorted([x for x in poles if abs(x - w) < 1.5], key=lambda x: abs(x.imag))
            out.append(f'{"+" if sgn > 0 else "-"}{2*k}pi^2: ' + (', '.join(f'{nstr(x, 6)} -> {nstr(2j*pi*ev(P, x)/ev(dQ, x), 5)}' for x in near) or 'no pole'))
    print(f'[{M}/{M}]\n  ' + '\n  '.join(out), flush=True)
