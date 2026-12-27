# census4 Run 1: class pattern per (F_i, a) over the 19 roots; bounded candidates; kappa at q=1
import json, collections
from fractions import Fraction
R=[json.loads(l) for l in open('results/fam7_results.jsonl')]
R={(r['name'],r['h'],r['m']):r for r in R if r['name'][:2] in ('F0','F1','F2')}
ROOTS=sorted({(h,m) for (_,h,m) in R},key=lambda k:(k[1],k[0]))
def ct(r):
    if 'error' in r: return '?'
    if r['resid']<1e-25 and r['kappa_err']<1e-20: return 'E'
    if abs(r['kappa'])<1e-4: return 'Q'
    if r['kappa_err']<1e-8 and Fraction(r['kappa_rat']).denominator<=500: return 'R'
    return 'X'
names=sorted({n for (n,_,_) in R},key=lambda n:(n[:2],Fraction(n[3:-1])))
print('roots:',' '.join(f'{h}/{m}' for h,m in ROOTS))
for n in names:
    pat=''.join(ct(R[(n,h,m)]) for h,m in ROOTS)
    k0=R[(n,0,1)]; kap=k0.get('kappa_rat','?') if 'error' not in k0 else '?'
    kf=f"{k0['kappa']:+.6f}" if 'error' not in k0 else '   ?   '
    print(f'{n:10s} {pat}  kappa(q=1)={kf} ({kap})')
