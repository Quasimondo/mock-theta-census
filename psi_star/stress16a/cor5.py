"""Round 16a, block 7: Corollary 5 (a) (v98), the rational values D_j^+(-k), k <= 8, exactly (own code, Fractions).

sum_k D_1^+(-k) (-t)^k/k! = e^{-11t/60} G(-1; e^{-t}),  sum_k D_2^+(-k) (-t)^k/k! = e^{-59t/60} G(-e^{-t}; e^{-t}),
G(z; q) = sum_n z^n q^{n(n+1)/2} (q;q)_n; at q = e^{-t} every factor 1 - e^{-jt} is O(t), so the terms n <= k suffice.
Second method: D_1^+(-k) as the regularised sum "sum_m c_m (m + 11/60)^k" through the expansion of each term
q^{n(n+1)/2}(q;q)_n = sum_m b_{n,m} q^m (a polynomial) at q = e^{-t}: sum_m b_{n,m} (m + 11/60)^k exactly, summed over n <= k.
Against the table of v98 §4 (k <= 5).
"""
from fractions import Fraction as Fr
from math import factorial

K = 9
TABLE1 = [Fr(1), Fr(71, 60), Fr(26641, 3600), Fr(21806711, 216000), Fr(31824197281, 12960000), Fr(72548879885351, 777600000)]
TABLE2 = [Fr(1), Fr(119, 60), Fr(42961, 3600), Fr(35294759, 216000), Fr(51491202721, 12960000), Fr(117386849808599, 777600000)]


def ser_exp(a):
    """e^{a t} to t^{K-1}"""
    return [Fr(a) ** i / factorial(i) for i in range(K)]


def smul(x, y):
    r = [Fr(0)] * K
    for i, a in enumerate(x):
        if a:
            for j in range(K - i):
                r[i + j] += a * y[j]
    return r


def sadd(x, y):
    return [a + b for a, b in zip(x, y)]


def method1(kappa, zshift):
    tot = [Fr(0)] * K
    poch = [Fr(1)] + [Fr(0)] * (K - 1)
    for n in range(0, K + 1):
        if n:
            e = ser_exp(-n)
            poch = smul(poch, [1 - e[0]] + [-c for c in e[1:]])
        term = smul(ser_exp(-(n * (n + 1) // 2) - zshift * n), poch)
        if n % 2:
            term = [-c for c in term]
        tot = sadd(tot, term)
    g = smul(ser_exp(-kappa), tot)
    return [g[k] * factorial(k) * (-1) ** k for k in range(K)]


def method2(kappa, zshift):
    D = []
    for k in range(K):
        s = Fr(0)
        for n in range(0, k + 1):
            # polynomial (-1)^n q^{n(n+1)/2 + zshift n} (q;q)_n
            poly = {0: 1}
            for j in range(1, n + 1):
                new = {}
                for e, c in poly.items():
                    new[e] = new.get(e, 0) + c
                    new[e + j] = new.get(e + j, 0) - c
                poly = new
            sh = n * (n + 1) // 2 + zshift * n
            for e, c in poly.items():
                s += (-1) ** n * c * (e + sh + kappa) ** k
        D.append(s)
    return D


if __name__ == "__main__":
    print("== 16a.7 Corollary 5 (a) (v98): D_j^+(-k) ==")
    for name, kap, zs, tab in (("D_1^+", Fr(11, 60), 0, TABLE1), ("D_2^+", Fr(59, 60), 1, TABLE2)):
        d1 = method1(kap, zs); d2 = method2(kap, zs)
        print(name)
        for k in range(K):
            t = tab[k] if k < len(tab) else None
            print("  k=%d: %s   second method equal: %s   table: %s   60^k D integer: %s" % (
                k, d1[k], d1[k] == d2[k], (t == d1[k]) if t is not None else "-", (d1[k] * 60 ** k).denominator == 1))
