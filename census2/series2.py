"""Exact (mod p) power series of the rank-2 census sums from their parameters (own code, Claude Opus, 1 Dec 2026).
Exponent (a m^2 + 2b mn + c n^2 + d m + e n)/2, sign s1^m s2^n, factors f1(m), f2(n) in {1/(q), (q), 1/(-q), (-q)}, cp = 1/(q)_{m+n} or ''."""
import json, numpy as np
P = 1000003
def run(M):
    one = np.zeros(M + 1, dtype=np.int64); one[0] = 1
    def mul(a, b): return np.convolve(a, b)[:M + 1] % P
    def div1(a, e, s):
        b = a.copy()
        for k in range(e, M + 1): b[k] = (b[k] - s*b[k - e]) % P
        return b
    def times1(a, e, s):
        b = a.copy(); b[e:] = (b[e:] + s*a[:M + 1 - e]) % P; return b
    cache = {}
    def fac(kind, k):
        key = (kind, k)
        if key in cache: return cache[key]
        a = one.copy()
        for j in range(1, k + 1):
            if j > M: break
            if kind == '1/(q)': a = div1(a, j, -1)
            elif kind == '(q)': a = times1(a, j, -1)
            elif kind == '1/(-q)': a = div1(a, j, 1)
            elif kind == '(-q)': a = times1(a, j, 1)
        cache[key] = a; return a
    def S(r):
        a, b, c, d, e = r['a'], r['b'], r['c'], r['d'], r['e']
        s = np.zeros(M + 1, dtype=np.int64)
        for m in range(0, 2000):
            nv = max(0.0, -(2*b*m + e)/(2*c))
            exmin = min(a*m*m + 2*b*m*k + c*k*k + d*m + e*k for k in (int(nv), int(nv) + 1))
            if exmin > 2*M + 10 and m > 3: break
            for n in range(0, 2000):
                ex2 = a*m*m + 2*b*m*n + c*n*n + d*m + e*n
                if ex2 > 2*M:
                    if n > nv + 1 and ex2 > 2*M + 10: break
                    continue
                if ex2 < 0: raise ValueError('negative exponent')
                ex = ex2//2
                t = np.zeros(M + 1, dtype=np.int64); t[ex] = (r['s1']**m)*(r['s2']**n) % P
                t = mul(mul(t, fac(r['f1'], m)), fac(r['f2'], n))
                if r['cp'] == '1/(q)_{m+n}': t = mul(t, fac('1/(q)', m + n))
                s = (s + t) % P
        return s
    return S, mul, div1, times1, one
