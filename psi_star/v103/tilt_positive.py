"""Addendum v103, a negative result: on the positive side the tilted series
    sum_n (-1)^n q^{n(n+1)/2} (q)_n q^{i n} H_n(k, l; 0; q),   i = -1, ..., k+1,
are compared with the positive cone sums of all k(k+1) components (alpha, beta), up to a sign and a power of q.
Only i = 0 matches (the component (2k+1, 2k-2l+1) of F_1): the other components are not tilts.

python3 tilt_positive.py [k]      (default 2; seconds)
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
ORD = 80; ctx.cap = ORD + 1
ONE = fmpq_series([1]); ZERO = fmpq_series([0])
def mono(e): return ZERO if e > ORD else fmpq_series([0]*e + [1])
_po = {0: ONE}
def poch(n):
    if n not in _po: _po[n] = poch(n-1)*(ONE - mono(n))
    return _po[n]
def gauss(A, B):
    if B < 0 or B > A: return ZERO
    return poch(A)/(poch(B)*poch(A-B))
def H(k, l, n, b=0):
    chi = [1 if l > r else 0 for r in range(1, k)]
    tot = ZERO
    def rec(idx, ns, coef, e, c):
        nonlocal tot
        if idx == k - 1:
            m = ns[-1] if ns else 0
            if k == 1: tot = tot + coef; return
            tot = tot + coef*mono(e)*gauss(n - m + c, n - m) if e <= ORD else tot
            return
        start = ns[-1] if ns else 0
        for x in range(start, n + 1):
            c2 = c + 2*x + chi[idx] - b
            e2 = e + x*x + (1-b)*x
            co = coef
            if ns: co = coef*gauss(x - ns[-1] + c, x - ns[-1])
            if e2 > ORD: break
            rec(idx + 1, ns + [x], co, e2, c2)
    rec(0, [], ONE, 0, 0)
    return tot
def cone_pos(k, al, be):
    p, pp = 2*k+3, 2*k+1
    co = {}
    R = 40
    for v in range(-R, R+1):
        Y = 2*pp*v + be
        for n in range(-R, R+1):
            X = 2*p*n + al
            if pp*abs(X) <= p*abs(Y): continue
            e = Fr(X*X, 8*p) - Fr(Y*Y, 8*pp) - (Fr(al*al, 8*p) - Fr(be*be, 8*pp))
            assert e.denominator == 1
            e = int(e)
            if -5 <= e <= ORD: co[e] = co.get(e, 0) + (1 if (n+v) % 2 == 0 else -1)
    return co
def ser(co, sh=0):
    return [co.get(i + sh, 0) for i in range(0, 40)]
k = int(sys.argv[1]) if len(sys.argv) > 1 else 2
cones = {}
for al in range(1, 2*k+2, 2):
    for be in range(1, 2*k, 2):
        cones[al, be] = cone_pos(k, al, be)
for l in range(1, k+1):
    Hs = [H(k, l, n) for n in range(0, 14)]
    for i in range(-1, k+2):
        tot = ZERO
        for n in range(0, 14):
            e = n*(n+1)//2 + i*n
            if e < 0 or e > ORD: continue
            t = mono(e)*poch(n)*Hs[n]
            tot = tot + t if n % 2 == 0 else tot - t
        c = [int(x.p) for x in tot.coeffs()] + [0]*50
        c = c[:40]
        hit = None
        for (al, be), co in cones.items():
            for sh in range(-5, 6):
                for sg in (1, -1):
                    s = ser(co, sh)
                    if all(c[x] == sg*s[x] for x in range(0, 34)) : hit = (al, be, sh, sg)
        print("k=%d l=%d tilt %d: %s   first coefficients %s" % (k, l, i, "no component" if hit is None else "component (%d,%d), shift %d, sign %d" % hit, c[:12]))
print("the positive cone sums, first coefficients:")
for key, co in sorted(cones.items()): print("  ", key, ser(co)[:12])
