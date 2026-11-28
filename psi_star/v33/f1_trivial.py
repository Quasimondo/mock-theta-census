#!/usr/bin/env python3
"""Addendum v33, Proposition T: the trivial series of F(z; q), exact.
   F(z; e^{-t}) = sum_n z^n prod_{j<=n} (e^{-jt} + e^{-2jt}),  [t^k] of the n-th term = (2z)^n pi_k(n),  pi_k a polynomial of degree 2k.
   c_k(z) = sum_n (2z)^n pi_k(n) = sum_i (Delta^i pi_k)(0) w^i/(1-w)^(i+1),  w = 2z   (a rational function of z with its only pole at z = 1/2).
   For z = -1 these are the coefficients a_k of the perturbative series of psi_1^* in t (v3 section 3.2): 1/3, 1/9, 5/162, 5/486, 29/17496, -1937/262440."""
from fractions import Fraction as Fr
import sys
K = int(sys.argv[1]) if len(sys.argv) > 1 else 6

def smul(u, v):
    w = [Fr(0)]*(K + 1)
    for i, x in enumerate(u):
        if x:
            for j in range(K + 1 - i): w[i + j] += x*v[j]
    return w

def half_factor(j):
    """(e^{-jt} + e^{-2jt})/2 as a series in t"""
    out = []; f = Fr(1)
    for k in range(K + 1):
        if k: f /= k
        out.append(f*((-j)**k + (-2*j)**k)/2)
    return out

N = 2*K + 1
terms = [[Fr(1)] + [Fr(0)]*K]
for n in range(1, N + 1): terms.append(smul(terms[-1], half_factor(n)))

def c(k, z):
    vals = [terms[n][k] for n in range(N + 1)]; w = 2*z; tot = Fr(0)
    for i in range(N + 1):
        tot += vals[0]*w**i/(1 - w)**(i + 1)
        vals = [vals[j + 1] - vals[j] for j in range(len(vals) - 1)]      # forward differences
        if not vals: break
    return tot

v3 = [Fr(1, 3), Fr(1, 9), Fr(5, 162), Fr(5, 486), Fr(29, 17496), Fr(-1937, 262440)]
ck = [c(k, Fr(-1)) for k in range(K + 1)]
print("c_k(-1), k = 0 ..", K, ":", ", ".join(str(x) for x in ck))
print("equal to the series a_k of v3 (first six):", ck[:6] == v3)
print("c_0(z) = 1/(1 - 2z) at z = 1/5, -3/7:", c(0, Fr(1, 5)) == 1/(1 - Fr(2, 5)), c(0, Fr(-3, 7)) == 1/(1 + Fr(6, 7)))
print("c_1(z) = -3z/(1 - 2z)^3 at z = 1/5, -3/7:", c(1, Fr(1, 5)) == -3*Fr(1, 5)/(1 - Fr(2, 5))**3, c(1, Fr(-3, 7)) == -3*Fr(-3, 7)/(1 + Fr(6, 7))**3)
