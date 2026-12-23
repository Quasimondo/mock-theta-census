"""Errata item 9 (Mukherjee, arXiv:2603.13915v1, (1.6)) against the formula as printed (page image, 23 Dec 2026).
Printed: a^o_od(n) ~ e^{pi sqrt(n/2)}/(4 sqrt2 n),  a^e_od(n) ~ e^{(pi/2) sqrt n}/(sqrt2 n).
From the paper's own Ingham data (alpha = 4/sqrt(pi), beta = 3/2, C = pi^2/8): a^e_od(n) ~ (pi/4) n^{-3/2} e^{pi sqrt(n/2)}.
Counts from the paper's Theorem 1.1 as printed in its proof: sum a^e_od(n) q^n = (-q;q^2)_inf/(q^2;q^2)_inf * sum_{k>=0} q^{2k^2-k}(1-q^{2k})/(-q;q^2)_k."""
from math import pi, sqrt, exp, log
N = 3000
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
A = [0]*(N+1); A[0] = 1
for k in range(1, N+1, 2):            # (-q;q^2)_inf
    for n in range(N, k-1, -1): A[n] += A[n-k]
for k in range(2, N+1, 2):            # 1/(q^2;q^2)_inf
    for n in range(k, N+1): A[n] += A[n-k]
B = [0]*(N+1); k = 1
while 2*k*k-k <= N:
    t = [0]*(N+1); t[2*k*k-k] = 1      # q^{2k^2-k}
    for n in range(N, 2*k-1, -1): t[n] -= t[n-2*k]   # (1 - q^{2k})
    for m in range(1, 2*k, 2):        # 1/(-q;q^2)_k: divide by (1 + q^m), m = 1, 3, ..., 2k-1
        for n in range(m, N+1): t[n] -= t[n-m]
    B = [x+y for x, y in zip(B, t)]; k += 1
ae = mul(A, B)
# brute force for small n: partitions with distinct odd parts and even mex
def brute(n):
    cnt = 0
    def rec(rem, mx, parts):
        nonlocal cnt
        if rem == 0:
            s = set(parts); m = 1
            while m in s: m += 1
            cnt += (m % 2 == 0); return
        for p in range(min(rem, mx), 0, -1):
            if p % 2 and p in parts: continue
            rec(rem-p, p, parts+[p])
    rec(n, n, []); return cnt
ok = all(brute(n) == ae[n] for n in range(1, 31))
print("check 1: series = brute-force count for n <= 30:", ok, " a^e_od(6) =", ae[6], "(paper: 2)")
for n in (500, 1000, 2000, 3000):
    printed = exp(pi/2*sqrt(n))/(sqrt(2)*n)
    ingham = pi/4*n**-1.5*exp(pi*sqrt(n/2))
    print(f"n={n}: log10(count/printed) = {log(ae[n]/printed, 10):.2f};  count/ingham = {ae[n]/ingham:.4f}")
