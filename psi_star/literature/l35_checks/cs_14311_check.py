# Check of Cohen-Stromberg, Modular Forms: A Classical Approach, Theorem 14.3.11 (pp. 567-568), n even, d > 0.
# By Lemma 14.3.12 (pp. 568-569) and Lemma 14.3.13, the constant is C(gamma) = (-i)^{(p-q)(1-sign d)sign(c)/2} w(b,d;0),
# w(b,d;0) = |d|^{-n/2} sum_{X in L/dL} e(b Q(X)/d); for d > 0 the prefactor is 1.
# Compared with eps_L(c,d) = (d,(-1)^q D)_inf eps_d^{-n} (2c/d)^n (D/d) as printed, and with (Delta/d), Delta = (-1)^{n/2} D.
import sys, itertools, math
import numpy as np
from sympy import Matrix, jacobi_symbol, Rational
forms = {'A': ([[-2,0],[0,30]], 1), 'B': ([[2,1],[1,2]], 0), 'C': ([[2,0,0,0],[0,-2,0,0],[0,0,2,1],[0,0,1,4]], 1)}
G, q = forms[sys.argv[1]]; dmax = int(sys.argv[2])
M = Matrix(G); n = M.rows; D = int(M.det()); Delta = (-1)**(n//2)*D
Mi = M.inv()
N = next(N for N in range(1, 10**4) if all((N*x).is_integer for x in Mi) and all((N*Mi[i,i]) % 2 == 0 for i in range(n)))
Gn = np.array(G, dtype=np.int64)
def J(a, d): return 1 if d == 1 else int(jacobi_symbol(a % d, d))
tot = bad = 0
for c in (N, 2*N):
    for d in range(1, dmax+1, 2):
        if math.gcd(c, d) != 1: continue
        a = pow(d, -1, c); b = (a*d - 1)//c
        X = np.array(list(itertools.product(range(d), repeat=n)), dtype=np.int64)
        Qx = np.einsum('ki,ij,kj->k', X, Gn, X)//2           # Q(X) = X^t G X / 2, integral (G even)
        w = np.exp(2j*np.pi*((b*Qx) % d)/d).sum()/d**(n/2)
        eps = (1 if d % 4 == 1 else 1j)**(-n) * J(2*c, d)**n * J(D, d)   # Hilbert symbol = 1 for d > 0
        kr = J(Delta, d); tot += 1
        if abs(w-eps) > 1e-8 or abs(w-kr) > 1e-8: bad += 1; print('MISMATCH', c, d, w, eps, kr)
print(f'form {sys.argv[1]} G={G} signature=({n-q},{q}) D={D} level N={N}: {tot} cases (c in N,2N; odd d <= {dmax}), {bad} mismatches')
