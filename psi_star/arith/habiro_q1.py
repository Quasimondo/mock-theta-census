# Is Phi (v13, exact coefficients in t, q = e^{-t}) integral when re-expanded in q-1?  (Habiro ring of Z[1/N] test)
import json, sys
from fractions import Fraction as Fr
from sympy import factorint
d=json.load(open(sys.argv[1])); K=int(sys.argv[2]) if len(sys.argv)>2 else 60
for key in ('psi1','psi0'):
    a=[Fr(s) for s in d[key][:K+1]]
    # t = -log q = -log(1+u) = sum_{j>=1} (-1)^j u^j / j
    T=[Fr(0)]+[Fr((-1)**j, j) for j in range(1,K+1)]
    res=[Fr(0)]*(K+1); P=[Fr(1)]+[Fr(0)]*K
    for k in range(K+1):
        for i in range(K+1): res[i]+=a[k]*P[i]
        P=[sum(P[j]*T[i-j] for j in range(i+1)) for i in range(K+1)]
    primes=set()
    for c in res: primes|=set(factorint(c.denominator))
    print(key,'coeffs in (q-1):',[str(c) for c in res[:8]])
    print(key,f'primes in denominators up to (q-1)^{K}:',sorted(primes),
          ' 3-adic valuation of denom at K:', factorint(res[K].denominator))
