"""Summary of the edge probes against the prediction (Claude Opus, 16 Dec 2026). Run from census3/.
Writes map/edges-v1.json for the polar page and prints the comparison."""
import json, sys, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from predict import kappa1, edge
A0 = edge()
R = {}
for l in open('edges/edge_results.jsonl'):
    r = json.loads(l); R[(r['name'], r['h'], r['m'])] = r
sys.argv = sys.argv[:1]; sys.path.insert(0, '.')
from zfam import ct
rows = []
for (name, h, m), r in sorted(R.items(), key=lambda kv: (kv[0][2], Fraction(kv[0][0][2:-1]))):
    a = Fraction(name[2:-1]); u = float(m * a) % 1; u = min(u, 1 - u)
    k = None if 'error' in r else r['kappa']
    rows.append(dict(m=m, h=h, a=float(a), u=u, cls=ct(r), k=k, pred=kappa1(float(m * a)), j=int(m * a), secs=r['secs']))
for m in sorted({x['m'] for x in rows}):
    print(f"order {m}")
    for x in [x for x in rows if x['m'] == m]:
        ks = 'timeout' if x['k'] is None else f"{x['k']:+.6f}"
        print(f"  j={x['j']} m*a-j = {x['u']:.5f}  {x['cls']}  kappa {ks}  predicted {x['pred']:+.6f}" +
              ('' if x['k'] is None or x['pred'] <= 2e-4 else f"  rel.dev {abs(x['k'] - x['pred']) / x['pred']:.1e}"))
    grow = [x['u'] for x in rows if x['m'] == m and x['cls'] in 'XRE' and x['k'] and x['k'] > 1e-4]
    bnd = [x['u'] for x in rows if x['m'] == m and x['cls'] == 'Q']
    if grow and bnd: print(f"  edge between {max(grow):.5f} (last clean growth) and {min(bnd):.5f} (first bounded); a0 = {A0:.5f}")
curve = [[0.03 + 0.125 * i / 200, kappa1(0.03 + 0.125 * i / 200)] for i in range(201)]
out = dict(probes=[[x['m'], x['h'], x['a'], x['cls'], x['k'], x['j']] for x in rows], curve=curve,
           title='On the growing side every order falls on the q → 1 curve, to about 12 digits',
           note=('54 new probes at orders 1, 3, 5, 7, 9 (one series at j = 2 for order 5). Growing side: the measured κ equals '
                 'the saddle-point value κ₁(m·a) to a relative 2·10⁻¹² or better at all 21 resolved points, so the exponent at '
                 'order m is κ₁ of m·a. Bounded side: every probe from m·a = 0.111 on is bounded (a slightly negative κ there '
                 'is the decaying saddle term, not growth). Within about 0.01 of the edge the probes time out: the growth is '
                 'too weak to separate from the bounded part in 300 s, so the edge itself is bracketed, not hit: between '
                 '0.099 and 0.111 at order 1, the prediction a₀ = 0.10737 inside. Timeouts are not plotted.'))
json.dump(out, open('map/edges-v1.json', 'w'), separators=(',', ':'))
