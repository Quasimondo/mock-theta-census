"""Addendum v35: the function at the fixed point of S,  U(z; r) = FF(z, -r; r^2) = sum_n z^n r^(n(n+1)) (-r; r^2)_n   (r = q^(1/2)).
   Exact coefficients in r for z = 1/r, -1/r, 1, -1, r, -r  (for a table lookup).  Usage: python3 u1_series.py [N]"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 40

def series(sign, shift):
    """coefficients of sum_n sign^n r^(n(n+1) + shift n) (-r; r^2)_n up to r^N"""
    out = [0]*(N + 1); prod = [1] + [0]*N; n = 0
    while n*(n + 1) + shift*n <= N:
        e = n*(n + 1) + shift*n
        for j in range(N + 1 - e): out[e + j] += sign**n*prod[j]
        new = prod[:]                                   # multiply by (1 + r^(2n+1))
        for j in range(N + 1 - (2*n + 1)): new[j + 2*n + 1] += prod[j]
        prod = new; n += 1
    return out

for name, sign, shift in (("z = 1/r:  sum r^(n^2) (-r;r^2)_n", 1, -1), ("z = -1/r: sum (-1)^n r^(n^2) (-r;r^2)_n", -1, -1),
                          ("z = 1:    sum r^(n^2+n) (-r;r^2)_n", 1, 0), ("z = -1:   sum (-1)^n r^(n^2+n) (-r;r^2)_n", -1, 0),
                          ("z = r:    sum r^(n^2+2n) (-r;r^2)_n", 1, 1), ("z = -r:   sum (-1)^n r^(n^2+2n) (-r;r^2)_n", -1, 1)):
    print(name); print("   ", ", ".join(str(c) for c in series(sign, shift)))
