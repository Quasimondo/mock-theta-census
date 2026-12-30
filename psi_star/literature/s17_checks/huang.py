# Huang, Acta Arith. 80 (1997): Theorem 2.2 (p. 51) P_{m-1}(a)+Q_m(a) = 1, and Theorem 4.4 (p. 55)
# R(a) = (P_{m-1}(a) + (-1+sqrt(1+4a^m))/2)/Q_{m-1}(a), |a| < 1/4, x primitive m-th root of unity. Read on images.
from mpmath import mp, mpc, exp, pi, sqrt
mp.dps = 30
def conv(a, x, n):  # P_n, Q_n of a/(1+ ax/(1+ ax^2/(1+ ...))), a_k = a x^{k-1}
    P = [1, 0]; Q = [0, 1]
    for k in range(1, n + 1):
        ak = a * x**(k - 1); P.append(P[-1] + ak * P[-2]); Q.append(Q[-1] + ak * Q[-2])
    return P[1:], Q[1:]   # index j -> P_j, j = 0..n
for m, h in [(3, 1), (5, 2), (7, 3), (9, 2)]:
    x = exp(2j * pi * h / m); a = mpc(0.13, 0.11)
    P, Q = conv(a, x, 3000)
    t22 = abs(P[m - 1] + Q[m] - 1)
    R = P[-1] / Q[-1]
    t44 = abs(R - (P[m - 1] + (-1 + sqrt(1 + 4 * a**m)) / 2) / Q[m - 1])
    print("m=%d h=%d  |P_{m-1}+Q_m-1| = %.1e   |R - Thm 4.4| = %.1e" % (m, h, t22, t44))
