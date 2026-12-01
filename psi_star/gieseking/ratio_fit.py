"""log(3 psi1*(h) h^{1/4} e^{-2 pi i (4-r)/12} / TV_r(G)) as a series in hbar = 2 pi i/r: fit c1, c2, c3 (Claude Opus, 1 Dec 2026).
TV_r by the colour sum (O(r^2)); S_r = 3 psi1*(h) by the finite sum."""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, matrix, lu_solve, nstr
from tv_gieseking import TV_col, S
mp.dps = 60
I = mpc(0, 1)
cls = int(sys.argv[1]) if len(sys.argv) > 1 else 1
rs = [r for r in range(101, 1300, 12*2 if False else 24) if r % 12 == cls][:14] if False else [r for r in range(97, 1250) if r % 2 == 1 and r % 12 == cls][:14]
data = []
for r in rs:
    hb = 2*pi*I/r; h = exp(hb)
    L = log(S(r)*exp(hb/4)*exp(-2*pi*I*(4 - r)/12)/TV_col(r))
    data.append((hb, L))
K = 8
A = matrix(len(data), K); b = matrix(len(data), 1)
for i, (hb, L) in enumerate(data):
    for k in range(K): A[i, k] = hb**(k + 1)
    b[i] = L
# least squares via normal equations
At = A.T; c = lu_solve(At*A, At*b)
print(f'r = {rs[0]}..{rs[-1]} (r = {cls} mod 12), fit log ratio = sum_k c_k hbar^k, K = {K}')
for k in range(4): print(f'  c{k+1} = {nstr(c[k], 15)}')
print('  candidates: -1/4 + i/(4 sqrt3) =', nstr(-mpf(1)/4 + I/(4*sqrt(3)), 15))
