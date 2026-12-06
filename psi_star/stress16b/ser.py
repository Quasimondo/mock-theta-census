"""Truncated Laurent series in Q with integer coefficients (own code, round 16a).
A series is (e, c): Q^e * sum_i c[i] Q^i, kept only for exponents < N (the global truncation of the caller).
Products by flint.fmpz_poly."""
import flint

FP = flint.fmpz_poly


def norm(s, N):
    e, c = s
    k = N - e
    if k <= 0:
        return (0, [])
    c = list(c[:k])
    return (e, c)


def add(a, b, N):
    if not a[1]:
        return norm(b, N)
    if not b[1]:
        return norm(a, N)
    e = min(a[0], b[0])
    n = max(a[0] + len(a[1]), b[0] + len(b[1])) - e
    c = [0] * n
    for i, v in enumerate(a[1]):
        c[a[0] - e + i] += v
    for i, v in enumerate(b[1]):
        c[b[0] - e + i] += v
    return norm((e, c), N)


def neg(a):
    return (a[0], [-v for v in a[1]])


def scal(a, k):
    return (a[0], [k * v for v in a[1]])


def shift(a, k, N):
    return norm((a[0] + k, a[1]), N)


def mul(a, b, N):
    if not a[1] or not b[1]:
        return (0, [])
    e = a[0] + b[0]
    k = N - e
    if k <= 0:
        return (0, [])
    pa = FP(a[1][:k]); pb = FP(b[1][:k])
    pr = pa * pb
    c = [int(v) for v in pr.coeffs()[:k]]
    return (e, c)


def zero_upto(a, N):
    """True if all coefficients with exponent < N vanish"""
    e, c = a
    return all(v == 0 for i, v in enumerate(c) if e + i < N)


def inv_poch(j, N):
    """1/(Q;Q)_j to exponent < N (j may be 'inf')"""
    c = [0] * N
    c[0] = 1
    rng = range(1, N) if j == 'inf' else range(1, j + 1)
    for k in rng:
        if k >= N:
            break
        for i in range(k, N):
            c[i] += c[i - k]
    return (0, c)


def poch(j, N, start=1):
    """(Q^start;Q)_j (j may be 'inf') to exponent < N"""
    c = [0] * N
    c[0] = 1
    k = start
    cnt = 0
    while (j == 'inf' and k < N) or (j != 'inf' and cnt < j):
        if k < N:
            for i in range(N - 1, k - 1, -1):
                c[i] -= c[i - k]
        k += 1; cnt += 1
        if j == 'inf' and k >= N:
            break
    return (0, c)


def mono(k, coef=1):
    return (k, [coef])


def first_nonzero(a):
    for i, v in enumerate(a[1]):
        if v:
            return a[0] + i
    return None
