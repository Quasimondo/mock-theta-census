# zero geometry of P_{h,Q}(x) = sum_{m<=d} Q^{m^2} x^m/(Q;Q)_m, Q = e^{2 pi i j/h}
import mpmath as mp, sys
from math import gcd
mp.mp.dps = 40
H = int(sys.argv[1])
def roots(h, j):
    Q = mp.expjpi(mp.mpf(2*j)/h); d = (h-1)//2; a = []; qq = mp.mpc(1)
    for m in range(d+1):
        a.append(Q**(m*m)/qq); qq *= 1 - Q**(m+1)
    return mp.polyroots(a[::-1], maxsteps=400, extraprec=200)
for h in range(5, H+1, 2):
    rows = []
    for j in range(1, (h+1)//2):          # j and h-j are complex conjugates
        if gcd(j, h) != 1: continue
        r = roots(h, j); mods = sorted(abs(x) for x in r)
        nin = sum(1 for m in mods if m < 1)
        dc = min(abs(m - 1) for m in mods)
        # inversion-symmetry gap: min over pairs (incl. self) of |x * conj(y) - 1|
        gap = min(abs(x*mp.conj(y) - 1) for x in r for y in r)
        rows.append((j, nin, float(dc), float(gap)))
    d = (h-1)//2
    best = max(rows, key=lambda t: t[3])
    print("h=%2d d=%2d | inside counts by j: %s | min dist to circle %.1e (j=%d) | best symmetry gap %.3f at j=%d (inside %d)" % (
        h, d, " ".join("%d:%d" % (t[0], t[1]) for t in rows), min(t[2] for t in rows), min(rows, key=lambda t: t[2])[0], best[3], best[0], best[1]), flush=True)
