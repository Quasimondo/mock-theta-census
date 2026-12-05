"""The finite sums of v137-v139, from their definitions (own code, round 13d)."""
from functools import lru_cache
from lp import L, gb, ONE, ZERO


def E(a, d):
    return 2 * (a * a - a * d + d * d)


@lru_cache(maxsize=None)
def Pfam(eps, dl, M, ka):
    """P^{(eps,delta)}_{M,kappa} of v137 section 4 (empty for M < 0)."""
    r = ZERO
    if M < 0:
        return r
    for d in range(0, 2 * M + 10):
        for a in range(0, d // 2 + 1):
            b1 = gb(d + eps, 2 * a + eps)
            if b1.iszero():
                continue
            b2 = gb(M + a + eps + dl, 2 * d + eps + dl)
            if b2.iszero():
                continue
            ex = E(a, d) + (eps - dl) * a + (eps + 2 * dl - ka) * d
            r = r + (b1 * b2).shift(ex)
    return r


@lru_cache(maxsize=None)
def Kgen(i, m, top, off, kap):
    """sum_{a,d>=0} Q^{E - kap d} [d+top; 2a] [i+m+off+a; 2d]."""
    r = ZERO
    n0 = i + m + off
    if n0 < 0:
        return r
    for d in range(0, n0 + 3):
        for a in range(0, (d + top) // 2 + 1):
            b1 = gb(d + top, 2 * a)
            b2 = gb(n0 + a, 2 * d)
            if b1.iszero() or b2.iszero():
                continue
            r = r + (b1 * b2).shift(E(a, d) - kap * d)
    return r


def K(i, m):
    return Kgen(i, m, 0, 0, 2 * i)


def Lsum(i, m):
    return Kgen(i, m, 1, 0, 2 * i)


def J(i, m):
    return K(i, m) - Lsum(i, m)


def Ko(i, m):
    return Kgen(i, m, 0, 1, 2 * i + 1)


def Lo(i, m):
    return Kgen(i, m, 1, 1, 2 * i + 1)


def Jo(i, m):
    return Ko(i, m) - Lo(i, m)


@lru_cache(maxsize=None)
def Pl1(M, ka):
    """P_{M,kappa} for l = 1 in the form of v136/v140 (n1, n2 variables)."""
    r = ZERO
    for n2 in range(0, M + 1):
        for n1 in range(0, n2 + 1):
            if n1 + 2 * n2 > M:
                continue
            H = 2 * n1 * n1 + 2 * n1 * n2 + 2 * n2 * n2 - ka * n1 - ka * n2
            r = r + (gb(n1 + n2, n2 - n1) * gb(M + n1, M - n1 - 2 * n2)).shift(H)
    return r
