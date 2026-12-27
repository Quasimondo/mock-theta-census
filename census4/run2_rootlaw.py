"""Census 4, Run 2 at the roots: test kappa(h/m, z) = kappa(1, z^m) (and two variants) against all probes of fam7_results.jsonl;
lists the exceptions."""
import json, statistics
from fractions import Fraction
R=[json.loads(l) for l in open('results/fam7_results.jsonl')]
R={(r['name'],r['h'],r['m']):r for r in R if r['name'][:2] in ('F0','F1','F2') and 'error' not in r}
k1={n:R[(n,0,1)]['kappa'] for (n,h,m) in R if h==0}
def test(f,label):
    d=[];miss={}
    for (n,h,m),r in R.items():
        if m==1: continue
        a=Fraction(n[3:-1]); fam=n[:2]
        b=f(a,h,m)%1; key=f"{fam}[{b.numerator}/{b.denominator}]"
        if key not in k1: continue
        d.append(abs(r['kappa']-k1[key]))
        if abs(r['kappa']-k1[key])>1e-4: miss[m]=miss.get(m,0)+1
    print(f'{label:20s} n={len(d)} frac<1e-4: {sum(x<1e-4 for x in d)/len(d):.3f}  misses by m: {dict(sorted(miss.items()))}')
test(lambda a,h,m: a*m,'z^m')
test(lambda a,h,m: a*m+Fraction(m%2,2),'(-1)^m z^m')
test(lambda a,h,m: a*m+Fraction(1,2),'-z^m')
for (n,h,m),r in sorted(R.items()):
    if m==1: continue
    a=Fraction(n[3:-1]); b=(a*m)%1; key=f"{n[:2]}[{b.numerator}/{b.denominator}]"
    if key in k1 and abs(r['kappa']-k1[key])>1e-4: print(n,h,m,'probe',r['kappa_rat'],round(r['kappa'],6),'pred',key,round(k1[key],6), 'resid',r['resid'])
