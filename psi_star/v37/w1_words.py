"""Addendum v37, Lemma W2 (the word of g in SL_2(Z), c > 0), exact integer arithmetic.
   For every g = (A B; C D) with 0 < C <= Cmax, D coprime to C in [-2C, 2C], and three choices of (A, B):
   - the word T^(n_k) S ... S T^(n_0) reproduces g;
   - for every partial product g_j = (a_j b_j; c_j d_j) (the matrix in front of the j-th S) both linear forms a_j x + b_j and c_j x + d_j
     are positive on the whole ray x > -D/C: slope >= 0 and value at -D/C >= 0, not both zero;
   so every S is applied at a modulus xi_j = (a_j x + b_j)/(c_j x + d_j) > 0.
Usage: python3 w1_words.py [Cmax]"""
import sys
from math import gcd
from fractions import Fraction
from cocy2 import word, partials

Cmax = int(sys.argv[1]) if len(sys.argv) > 1 else 120
count = steps = longest = 0; bad = []
for C in range(1, Cmax + 1):
    for D in range(-2*C, 2*C + 1):
        if gcd(C, abs(D)) != 1: continue
        A0 = pow(D, -1, C) if C > 1 else 0               # A D = 1 mod C
        for shift in (-1, 0, 2):
            A = A0 + shift*C; B = (A*D - 1)//C
            g = (A, B, C, D); assert A*D - B*C == 1
            ns = word(g); pj, gg = partials(ns)
            if gg != g: bad.append(("word", g)); continue
            x0 = Fraction(-D, C)
            for (a, b, c, d) in pj:
                for (s, t) in ((a, b), (c, d)):
                    v = s*x0 + t
                    if not (s >= 0 and v >= 0 and (s > 0 or v > 0)): bad.append(("sign", g, (a, b, c, d)))
            count += 1; steps += len(pj); longest = max(longest, len(pj))
print(f"C <= {Cmax}: {count} matrices, {steps} applications of S, longest word {longest} applications; failures: {len(bad)}")
if bad: print(bad[:5])
