"""Exact power series in Q (Fractions) for the right side of S3: X U+ + Y U-, to order L. The sums of tails with negative
shifts are computed with tau_n to order L + shift, so the result is exact to order L (not half of it)."""
from fractions import Fraction as F


def mul(a, b, L):
    out = [F(0)] * (L + 1)
    for i, ai in enumerate(a[:L + 1]):
        if ai:
            for j in range(0, L + 1 - i):
                if b[j]:
                    out[i + j] += ai * b[j]
    return out


def inv(a, L):
    out = [F(0)] * (L + 1)
    out[0] = 1 / a[0]
    for n in range(1, L + 1):
        out[n] = -sum(a[k] * out[n - k] for k in range(1, n + 1)) / a[0]
    return out


def poch_inv(m, L):
    """1/(Q;Q)_m"""
    s = [F(0)] * (L + 1)
    s[0] = F(1)
    for j in range(1, m + 1):
        t = [F(0)] * (L + 1)
        for k in range(0, L + 1, j):
            t[k] = F(1)
        s = mul(s, t, L)
    return s


def prod_series(f, L):
    s = [F(0)] * (L + 1)
    s[0] = F(1)
    for n in range(1, L + 1):
        s = mul(s, f(n, L), L)
    return s


def minusQ(L):   # (-Q;Q)_inf
    def fac(n, L):
        t = [F(0)] * (L + 1)
        t[0] = F(1)
        t[n] = F(1)
        return t
    return prod_series(fac, L)


def shift(a, e, L):
    out = [F(0)] * (L + 1)
    for i, ai in enumerate(a):
        if 0 <= i + e <= L:
            out[i + e] += ai
    return out


def rhs(L):
    LL = L + 4
    # frame
    Up0 = [F(0)] * (LL + 1); Up1 = [F(0)] * (LL + 1); Um0 = [F(0)] * (LL + 1); Um1 = [F(0)] * (LL + 1)
    m = 0
    while m * m // 4 <= LL:
        pinv = poch_inv(m, LL)
        if m % 2 == 0:
            s = (-1) ** (m // 2)
            Up0 = [u + s * v for u, v in zip(Up0, shift(pinv, m * (m + 2) // 4, LL))]
            Um1 = [u + s * v for u, v in zip(Um1, shift(pinv, m * m // 4 + 1, LL))]
        else:
            s = (-1) ** ((m - 1) // 2)
            Um0 = [u + s * v for u, v in zip(Um0, shift(pinv, (m + 1) ** 2 // 4, LL))]
            Up1 = [u - s * v for u, v in zip(Up1, shift(pinv, (m * m + 3) // 4, LL))]
        m += 1
    e = minusQ(LL)
    # tails: tau_n to order LL + max shift
    K = 0
    while (K + 1) ** 2 <= LL:
        K += 1
    smax = (K + 1) ** 2 + 2
    M = LL + smax
    terms = []
    mm = 0
    while mm * (mm + 1) // 2 <= M:
        terms.append(shift(poch_inv(mm, M), mm * (mm + 1) // 2, M))
        mm += 1
    def tau(n):
        out = [F(0)] * (M + 1)
        for t in terms[n + 1:]:
            out = [u + v for u, v in zip(out, t)]
        return out
    sser = [F(0)] * (LL + 1)
    kser = [F(0)] * (LL + 1)
    for k in range(K + 2):
        if 2 * k + 1 < len(terms) + 1:
            sser = [u - (-1) ** k * v for u, v in zip(sser, shift(tau(2 * k), -k * (k + 1), LL))]
            kser = [u + (-1) ** k * v for u, v in zip(kser, shift(tau(2 * k + 1), -(k + 1) ** 2, LL))]
    # M = -2 [sum (-1)^n Q^{(n+1)^2}/(1 - Q^{2n+1})]/theta4
    num = [F(0)] * (LL + 1)
    n = 0
    while (n + 1) ** 2 <= LL:
        for j in range(0, LL + 1):
            ex = (n + 1) ** 2 + j * (2 * n + 1)
            if ex > LL:
                break
            num[ex] += (-1) ** n
        n += 1
    th4 = [F(0)] * (LL + 1)
    n = 0
    while n * n <= LL:
        th4[n * n] += (1 if n == 0 else 2) * (-1) ** n
        n += 1
    Mser = [-2 * v for v in mul(num, inv(th4, LL), LL)]
    X = [u + v for u, v in zip(sser, mul(e, Mser, LL))]
    Y = [-u + v / 2 for u, v in zip(kser, e)]
    P1 = [u + v for u, v in zip(mul(X, Up0, LL), mul(Y, Um0, LL))]
    P0 = [u + v for u, v in zip(mul(X, Up1, LL), mul(Y, Um1, LL))]
    return X[:L + 1], Y[:L + 1], P1[:L + 1], P0[:L + 1]


if __name__ == "__main__":
    X, Y, P1, P0 = rhs(20)
    print("X ", [str(v) for v in X])
    print("Y ", [str(v) for v in Y])
    print("2Psi1", [str(2 * v) for v in P1])
    print("2Psi0", [str(2 * v) for v in P0])
