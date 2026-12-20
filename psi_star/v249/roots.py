#!/usr/bin/env python3
"""Addendum v249, Theorem 273: exact check in Z[q, 1/q] for 0 <= M <= 14. No packages; a second."""
import sys
# ---------- 5. Theorem 1.5: the two identities in Z[q, 1/q], with their quotients --------------
# integer polynomials as lists; both sides are multiplied by q^E_, E_ = MH (MH + 1), to clear negative powers
MH = 14
E_ = MH * (MH + 1)
def _pm(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for jj, yy in enumerate(b):
                r[i + jj] += x * yy
    return r
def _pa(a, b, sb=1):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += sb * x
    return r
def _strip(a):
    a = a[:]
    while a and a[-1] == 0: a.pop()
    return a
pq = [[1]]
for k in range(1, MH + 1):
    pq.append(_pm(pq[-1], [1] + [0] * (k - 1) + [-1]))          # (q)_k
def _bin(m, i):                                                  # Gaussian binomial as a polynomial
    num = _pm(pq[m], [1]); den = _pm(pq[i], pq[m - i])
    num = _strip(num); out = [0] * (len(num) - len(den) + 1)
    while len(num) >= len(den):                                   # exact division, leading coefficient of den is 1 or -1
        c = num[-1] * den[-1]; sh = len(num) - len(den); out[sh] = c
        for t, x in enumerate(den): num[sh + t] -= c * x
        num = _strip(num)
    assert num == []
    return out
def _HS(m, j, e):                                                 # q^e H_m(q^(-j)); e is large enough
    r = [0]
    for i in range(m + 1):
        r = _pa(r, [0] * (e - j * i) + _bin(m, i))
    return r
S1, S3, ok = [0], [0], True
for M in range(0, MH + 1):
    if M >= 1:
        n = M - 1
        S1 = _pa(S1, _pm(pq[n], _pa([0] * (E_ + n + 1) + _HS(n, 0, 0), [0] * (E_ - n * (n + 1)) + [1], -1)))
        S3 = _pa(S3, _pm(pq[M - 1], _pa([0] * (E_ + M) + _HS(M, 0, 0), [0] * (E_ - M * M) + [1], -1)))
    R1 = [0]
    for j_ in range(M):
        R1 = _pa(R1, _HS(M - 1 - j_, j_, E_ - j_ * (j_ + 1)))
    R3 = [0]
    for j_ in range(M + 1):
        R3 = _pa(R3, _HS(M - j_, j_, E_ - j_ * j_))
    ok = ok and _strip(_pa(S1, _pm(pq[M], R1))) == [] and _strip(_pa(_pa(S3, _pm(pq[M], R3)), [0] * E_ + [1], -1)) == []
print(("PASS  " if ok else "FAIL  ") + "Theorem 273: the two identities with their quotients, 0 <= M <= %d" % MH)
sys.exit(0 if ok else 1)

