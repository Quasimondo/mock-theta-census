"""Census 4, Run 2: is Im V at the admissible saddles the Bloch-Wigner combination -D(w) - 2 D(-w) of the shapes
(Li2(w) - Li2(w^2) = -Li2(w) - 2 Li2(-w))?  For every a with denominator <= 12 and every admissible saddle."""
import mpmath as mp
from fractions import Fraction
from math import gcd
from run2_q1 import saddles
mp.mp.dps = 30
def D(x): return mp.im(mp.polylog(2, x)) + mp.arg(1 - x)*mp.log(abs(x))
worst = 0; n = 0
for N in range(1, 13):
    for k in range(N):
        if gcd(k, N) != 1: continue
        for s in saddles(Fraction(k, N)):
            if s['reu'] <= 0: continue
            W = mp.mpc(s['w']); vol = -D(W) - 2*D(-W)
            d = abs(abs(s['V'].imag) - abs(vol)); worst = max(worst, d); n += 1
            if d > 1e-8: print('mismatch', k, N, s['k'], s['V'].imag, vol)
print('admissible saddles', n, ' max | |Im V| - |D(w)+2D(-w)| | =', worst)
