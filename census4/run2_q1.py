"""Census 4, Run 2 at q = 1: the saddle of the seventh-order families against the probe's kappa.
Terms z^n q^{n^2}/(q^{n+1};q)_n (F0; F1, F2 differ by lower-order terms) at q = e^{-t}, n = u/t:
    t log(term) -> V(u) = -u^2 + u L + Li2(w) - Li2(w^2),  w = e^{-u},  L = log z + 2 pi i k,
using log (x;q)_inf ~ -Li2(x)/t.  Saddle V'(u) = 0:  -2u + L + log(1-w) - 2 log(1-w^2) = 0, so
    (1 - w)(1 + w)^2 = z w^2        (a cubic in w; the same for F0, F1, F2).
Prediction: log|F(e^{-t})| ~ Re V(u*)/t, i.e. kappa = Re V/(4 pi^2) at the dominant admissible saddle; 0 if no
saddle has Re V > 0 (bounded).  Admissible: Re u > 0 (|w| < 1) and the equation with the logarithms (not only the
cubic) holds for some k.  We list every root and branch and compare with fam7_results at (h, m) = (0, 1).
Numerical (saddle values at 30 digits; probe fits)."""
import json, os, sys
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
def saddles(a):
    z = mp.expjpi(2*mp.mpf(a.numerator)/a.denominator); out = []
    for w in mp.polyroots([-1, -1 - z, 1, 1], maxsteps=200, extraprec=100):   # -(w^3) - (1+z) w^2 + w + 1 ... check below
        if abs((1 - w)*(1 + w)**2 - z*w*w) > 1e-20: continue
        u = -mp.log(w)
        for k in range(-3, 4):
            L = mp.log(z) + 2j*mp.pi*k
            if abs(-2*u + L + mp.log(1 - w) - 2*mp.log(1 - w*w)) < 1e-15:
                V = -u*u + u*L + mp.polylog(2, w) - mp.polylog(2, w*w)
                out.append(dict(w=complex(w), k=k, reu=float(mp.re(u)), V=complex(V)))
    return out
if __name__ == '__main__':
    R = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'fam7_results.jsonl'))]
    q1 = {r['name']: r for r in R if r['h'] == 0 and r['m'] == 1 and not r['name'].startswith('F[')}
    fr = sorted({Fraction(n.split('[')[1][:-1]) for n in q1})
    print('a = arg z/2pi | admissible saddles (|w|<1): Re V/4pi^2 | probe kappa at q=1 for F0, F1, F2')
    for a in fr:
        S = [s for s in saddles(a) if s['reu'] > 0]
        pred = max([s['V'].real/(4*float(mp.pi)**2) for s in S] + [0.0])
        tag = '%d/%d' % (a.numerator, a.denominator)
        ks = []
        for nm in ('F0', 'F1', 'F2'):
            r = q1.get('%s[%s]' % (nm, tag))
            ks.append('?' if r is None or 'error' in r else '%.6f' % r['kappa'])
        print('  %-6s pred %.6f  saddles %s | probe %s' % (tag, pred, ['%.5f(k=%d,|w|=%.3f)' % (s['V'].real/(4*float(mp.pi)**2), s['k'], abs(s['w'])) for s in S], ' '.join(ks)))
