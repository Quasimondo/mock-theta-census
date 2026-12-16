# Claude Opus, 16 Dec 2026. Block amplitude of psi_1 = F(1) at q -> e^(2 pi i h/m), m odd: the leading
# exponential growth carries the factor A(h/m); A = 0 means the growing term cancels. Output: |A| per root.
from mpmath import mp, mpf, exp, log, findroot, expjpi, fabs
mp.dps = 40
def amp(h, m):
    x = findroot(lambda x: -x + log(1 + exp(-m*x))/m, 0.5)   # saddle: y(1+y^m)^(1/m) = 1
    y = exp(-x); z = expjpi(mpf(2*h)/m)
    A, P = 0, 1
    for r in range(m):
        if r: P *= y*(1 + z**r*y)
        A += z**(r*(r+1)//2) * P
    return x, A
for m in [1,3,5,7,9,11,13,15]:
    for h in range(m):
        if m > 1 and (h == 0 or __import__('math').gcd(h, m) != 1): continue
        x, A = amp(h, m)
        print(f"{h}/{m}: |A| = {mp.nstr(fabs(A), 6)}")
