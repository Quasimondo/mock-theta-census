"""Adams-Costin-Dunne-Gukov-Oner, c_eff from resurgence at the Stokes line, arXiv:2508.10112v3.
Check (Opus, 6 Dec 2026): the predicted leading growth (2.6), (4.22), (5.8) with the subleading shift (C.1)
against exact coefficients of -q*omega(q) and of -(2/3)(chi0 - 2), n <= 4000.
chi0 is computed as 2F0(q) - phi0(-q) (Ramanujan's fifth-order relation; first terms compared with (5.6))."""
from math import exp, pi, sqrt, sin
N = 4001
def div(t, k):          # t / (1 - q^k)
    for i in range(k, N): t[i] += t[i-k]
def mulp(t, k, s):      # t * (1 + s q^k)
    for i in range(N-1, k-1, -1): t[i] += s*t[i-k]
om = [0]*N
n = 0
while 2*n*(n+1) < N:
    t = [0]*N; t[2*n*(n+1)] = 1
    for j in range(n+1): div(t, 2*j+1); div(t, 2*j+1)
    om = [a+b for a, b in zip(om, t)]; n += 1
F0 = [0]*N; n = 0
while 2*n*n < N:
    t = [0]*N; t[2*n*n] = 1
    for j in range(n): div(t, 2*j+1)
    F0 = [a+b for a, b in zip(F0, t)]; n += 1
ph = [0]*N; n = 0          # phi0(q) = sum q^{n^2} (-q;q^2)_n
while n*n < N:
    t = [0]*N; t[n*n] = 1
    for j in range(n): mulp(t, 2*j+1, 1)
    ph = [a+b for a, b in zip(ph, t)]; n += 1
chi0 = [2*F0[i] - ph[i]*(-1)**i for i in range(N)]
print("chi0 first terms:", chi0[:8], "(paper (5.6): chi0 - 2 = -1 + q + q^2 + 2q^3 + q^4 + ...)")
print("omega first terms:", om[:7], "(paper (4.39): 1, 2, 3, 4, 6, 8, 10)")
X1 = [-2*c/3 for c in chi0]; X1[0] += 4/3
w = [0] + [-om[i-1] for i in range(1, N)]
for nn in (500, 1000, 2000, 4000):
    pred_w = -exp(pi*sqrt((nn - 1/3)/3))/(4*sqrt(nn - 1/3))
    pred_x = -2/3*sin(pi/5)*sqrt(4/5)*exp(pi*sqrt(16*(nn - 1/120)/120))/sqrt(2*(nn - 1/120))
    print(f"n={nn}: -q*omega: exact/pred = {w[nn]/pred_w:.6f};  -(2/3)(chi0-2): exact/pred = {X1[nn]/pred_x:.6f}")
