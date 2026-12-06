"""Bringmann-Craig-Nazaroglu, Precision asymptotics for partitions featuring false-indefinite theta
functions, arXiv:2409.17818v2.  Checks (Opus, 6 Dec 2026):
 (a) the expansions of u0/eta, u1/eta in (1.7) from sigma (1.1), and (1.5)-(1.6) for p_od^eu;
 (b) Corollary 1.2 for alpha_0(n), alpha_1(n) against exact values, n <= 2000."""
from mpmath import mp, mpf, exp, pi, sqrt
mp.dps = 40
M = 4002                      # coefficients of sigma needed: S(m), m < M
S = [0]*M
n = 0
while n*(n+1)//2 < M:
    t = [0]*M; t[n*(n+1)//2] = 1
    for k in range(1, n+1):   # divide by (1 + q^k)
        for i in range(k, M): t[i] -= t[i-k]
    S = [a+b for a, b in zip(S, t)]; n += 1
N = M//2
part = [1] + [0]*(N-1)       # 1/(q)_inf
for k in range(1, N):
    for i in range(k, N): part[i] += part[i-k]
def conv(a, b): return [sum(a[i]*b[m-i] for i in range(m+1)) for m in range(len(a))]
ev = [S[2*m] for m in range(N)]; od = [S[2*m+1] for m in range(N)]
a0 = [-x for x in conv(ev, part)]       # u0/eta = q^{-1/48} sum a0(n) q^n
a1 = conv(od, part)                     # u1/eta = q^{23/48} sum a1(n) q^n
print("u0/eta:", a0[:12], "\n paper: -1, 0, 1, 1, 4, 4, 9, 11, 19, 23, 37, 44")
print("u1/eta:", a1[:11], "\n paper: 1, 3, 5, 9, 14, 22, 31, 48, 65, 92, 126")
# (1.5): F(q) = 1/(q^2;q^2)_inf * (1 - sigma(-q)/2 + (-q;-q)_inf/2)
P = 60
inv2 = [0]*P; 
for m in range(P//2): inv2[2*m] = part[m]
mq = [1] + [0]*(P-1)                 # (-q;-q)_inf = prod (1 - (-q)^k)
for k in range(1, P):
    for i in range(P-1, k-1, -1): mq[i] -= (-1)**k*mq[i-k]
inner = [(1 if i == 0 else 0) - S[i]*(-1)**i/2 + mq[i]/2 for i in range(P)]
F = [sum(inner[i]*inv2[m-i] for i in range(m+1)) for m in range(P)]
print("(1.5):", [int(x) for x in F[:10]], " paper: 1, 1, 1, 2, 3, 3, 4, 5, 8, 8")
def cor(j, nn):
    D = mpf(-1)/48 if j == 0 else mpf(23)/48
    x = nn + D; E = exp(4*pi*sqrt(x/24))
    if j == 0:
        return E/x**mpf(1.5)*(pi/(6*sqrt(2)) + (71*pi**2 - 432)/(576*sqrt(3))/sqrt(x))
    return E/x*(1/(2*sqrt(3)) + (23*pi**2 - 144)/(288*sqrt(2)*pi)/sqrt(x) + (9745*pi**2 - 19872)/(55296*sqrt(3))/x)
for nn in (250, 500, 1000, 1999):
    print(f"n={nn}: alpha0 exact/Cor1.2 = {mp.nstr(a0[nn]/cor(0, nn), 10)};  alpha1 exact/Cor1.2 = {mp.nstr(a1[nn]/cor(1, nn), 10)}")
