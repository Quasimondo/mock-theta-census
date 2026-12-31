# Sanity check of Zhou (1.1): log R(e^-t) - pi^2/(5t) - 0.5*log(t/(2 pi sqrt5)) -> 0 as t -> 0 (should be ~ a_1 t)
from mpmath import mp, mpf, exp, log, pi, sqrt
mp.dps=30
def R(t):
    q=exp(-t); s=mpf(0); p=mpf(1); n=0
    while True:
        term=q**(n*(n+1)/2)/p**2; s+=term
        if term<mpf(10)**-40 and n>10: break
        n+=1; p*=(1-q**n)
    return s
for t in [mpf('0.2'),mpf('0.1'),mpf('0.05'),mpf('0.025')]:
    d=log(R(t))-pi**2/(5*t)-log(t/(2*pi*sqrt(5)))/2
    print(t, mp.nstr(d,10), mp.nstr(d/t,10))
