"""The primary series S(w) at q = 1 exactly (Q(sqrt5)), from my own saddle expansion (nahm10.py): O(q) = G(1; q) with base
Q = q^2 = e^{-h}, h = 2w, A = 1/2, B = 1/4, saddle x0 = (3 - sqrt5)/2; S(w) = f(2w). Writes q1_exact.pkl."""
import sys
import time
import pickle
from fractions import Fraction as Fr
from nahm10 import *

K = int(sys.argv[1]) if len(sys.argv) > 1 else 120
t = time.time()
F5 = NF([-5, 0, 1])
f = saddle_series(K, F5, F5.el([Fr(3, 2), Fr(-1, 2)]), Fr(1, 2), Fr(1, 4), 1)
S = [(c[0] * 2 ** k, c[1] * 2 ** k) for k, c in enumerate(f)]       # a + b sqrt5
pickle.dump(S, open("q1_exact.pkl", "wb"))
print("exact S to w^%d in %.0f s; S_1 = %s sqrt5, S_2 = %s, S_3 = %s sqrt5, S_4 = %s; parity: even coefficients rational, odd in sqrt5 Q: %s" %
      (K, time.time() - t, S[1][1], S[2][0], S[3][1], S[4][0],
       all((c[1] == 0) if k % 2 == 0 else (c[0] == 0) for k, c in enumerate(S))))
