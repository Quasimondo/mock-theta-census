#!/usr/bin/env python3
"""Recheck of the deduplication of the census (2 Dec 2026).

  python3 dedupe_check.py > dedupe_check_log.txt        (python-flint; 1 minute)

`search.py` merges two formulas when 25 coefficients agree, starting at the first nonzero coefficient after the constant term
(up to an additive constant, a factor q^v, the overall sign and q -> -q), out of 40 computed. That is a finite test.
This script recomputes every merged group with exact integer coefficients (flint fmpz_series) to q^399 and compares
300 coefficients in the same normal form. It does not prove that two merged formulas are the same function;
it replaces "25 coefficients" by "300 coefficients".
"""
import sys, time
sys.argv = [sys.argv[0]]
import search as S
from flint import fmpz_series, ctx

N = 400; L = 300
ctx.cap = N

def exact_coeffs(c):
    A, B, s = c["A"], c["B"], c["s"]
    q = fmpz_series([0, 1])
    total = fmpz_series([0]); P = fmpz_series([1]); n = 0
    while True:
        e = n*(A*n + B)//2
        if n > 1 and e >= N: break
        if n > 0:
            for f, p in c["pat"]:
                g = fmpz_series([0])
                for k, v in S.FACT[f][0](n).items():
                    if k < N: g = g + v*q**k
                if p < 0: g = 1/g
                for _ in range(abs(p)): P = P*g
        if e < N: total = total + (s**n)*(q**e)*P
        n += 1
    cf = [int(x) for x in total.coeffs()]
    return cf + [0]*(N - len(cf))

def canon(cf, length):
    a = cf[1:]
    nz = [i for i, x in enumerate(a) if x]
    if not nz: return None
    a = a[nz[0]:nz[0] + length]
    if a[0] < 0: a = [-x for x in a]
    b = [x*(-1)**i for i, x in enumerate(a)]
    if b[0] < 0: b = [-x for x in b]
    return tuple(min(a, b))

C = S.candidates()
groups = {}
for i, c in enumerate(C):
    k = S.canon(S.coeffs(c))
    if k is not None: groups.setdefault(k, []).append(i)
multi = [v for v in groups.values() if len(v) > 1]
print("%d formulas, %d groups under the 25-coefficient test of search.py" % (len(C), len(groups)))
print("%d groups contain more than one formula (%d formulas; sizes up to %d)" % (len(multi), sum(len(v) for v in multi), max(len(v) for v in multi)))
t = time.time(); split = []; short = 0; biggest = 0; bad40 = 0
for idx in multi:
    keys = set()
    for i in idx:
        cf = exact_coeffs(C[i])
        if cf[:S.NCOEF] != [int(x) for x in S.coeffs(C[i])]: bad40 += 1
        biggest = max(biggest, max(abs(x) for x in cf))
        k = canon(cf, L)
        if len(k) < L: short += 1
        keys.add(k)
    if len(keys) > 1: split.append(idx)
print("exact coefficients to q^%d, %d coefficients compared from the first nonzero one, %d s" % (N - 1, L, round(time.time() - t)))
print("largest coefficient met: about 10^%d (exact integers; int64 would overflow beyond 10^18)" % (len(str(biggest)) - 1))
print("formulas whose first 40 exact coefficients differ from search.py: %d" % bad40)
print("formulas with fewer than %d coefficients available after the first nonzero one: %d" % (L, short))
print("groups that split: %d" % len(split))
for idx in split: print("   ", [S.label(C[i]) for i in idx])
