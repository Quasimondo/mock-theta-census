"""Three papers on partitions with parts separated by parity / excludants (read 6 Dec 2026, Opus):
 BCN = Bringmann-Craig-Nazaroglu, arXiv:2403.00635; PK = Punia-Kumar, arXiv:2610.18319; GM = Mukherjee, arXiv:2603.13915.
Checks: GM Theorems 1.1, 1.4 against brute-force counts and Theorem 1.3 against exact coefficients;
PK Theorems 1.9, 1.10 (power series), 1.12 at roots of unity, 1.13 against exact coefficients;
BCN (1.3) against exact coefficients."""
from math import exp, pi, sqrt
from mpmath import mp, mpf, mpc, expj, nstr
N = 3001
def zero(): return [0]*N
def mul(a, b, M=N):
    out = [0]*M
    for i, x in enumerate(a[:M]):
        if x:
            for j in range(0, M-i):
                if b[j]: out[i+j] += x*b[j]
    return out
def inv_prod(step, start, sign, M=N):   # 1/prod_{k>=0} (1 + sign q^{start+k*step})
    t = [0]*M; t[0] = 1
    k = start
    while k < M:
        for i in range(k, M): t[i] -= sign*t[i-k]
        k += step
    return t
def prod(step, start, sign, M=N):       # prod (1 + sign q^{start + k step})
    t = [0]*M; t[0] = 1
    k = start
    while k < M:
        for i in range(M-1, k-1, -1): t[i] += sign*t[i-k]
        k += step
    return t
out = []
# ---------- GM Theorem 1.1 and 1.3 ----------
M = N
A1 = mul(prod(2, 1, 1, M), inv_prod(2, 2, -1, M), M)            # (-q;q^2)_inf/(q^2;q^2)_inf
B1 = zero(); n = 0
while 2*n*n+n < M:
    t = zero(); t[2*n*n+n] = 1
    for j in range(n+1):                                        # / (-q;q^2)_{n+1}
        k = 2*j+1
        for i in range(k, M): t[i] -= t[i-k]
    B1 = [a+b for a, b in zip(B1, t)]; n += 1
ao = mul(A1, B1)
B2 = zero(); n = 0
while 2*n*n-n < M:
    for e, s in ((2*n*n-n, 1), (2*n*n+n, -1)):
        if e >= M: continue
        t = zero(); t[e] = s
        for j in range(n):
            k = 2*j+1
            for i in range(k, M): t[i] -= t[i-k]
        B2 = [a+b for a, b in zip(B2, t)]
    n += 1
ae = mul(A1, B2)
def partitions_odd_distinct(n, maxp=None, minp=1):
    # partitions of n with odd parts distinct (even parts unrestricted), as lists
    res = []
    def rec(rem, mx, cur):
        if rem == 0: res.append(cur[:]); return
        for p in range(min(rem, mx), 0, -1):
            if p % 2 == 1 and p in cur: continue
            cur.append(p); rec(rem-p, p, cur); cur.pop()
    rec(n, n, []); return res
def mex(l, start=1, step=1):
    s = set(l); m = start
    while m in s: m += step
    return m
ok = True
for n in range(0, 23):
    P = partitions_odd_distinct(n)
    bo = sum(1 for l in P if mex(l) % 2 == 1); be = len(P) - bo
    mo = sum(mex(l, 1, 2) for l in P); me = sum(mex(l, 2, 2) for l in P)
    ok &= (bo == ao[n] and be == ae[n])
out.append(f"GM Thm 1.1 (a^o_od, a^e_od) against brute force, n <= 22: {ok}")
# Theorem 1.4 (1.9): sigma_od moex = (-q;q^2)/(q^2;q^2) (1 + sigma*(-q)), sigma* = 2 sum (-1)^n q^{n^2}/(q;q^2)_n
ss = zero(); n = 1
while n*n < M:
    t = zero(); t[n*n] = 2*(-1)**n
    for j in range(n):
        k = 2*j+1
        for i in range(k, M): t[i] += t[i-k]
    ss = [a+b for a, b in zip(ss, t)]; n += 1
ssm = [c*(-1)**i for i, c in enumerate(ss)]; ssm[0] += 1
mo_gf = mul(A1, ssm, 30)
ok = all(sum(mex(l, 1, 2) for l in partitions_odd_distinct(n)) == mo_gf[n] for n in range(23))
ok2 = all(sum(mex(l, 2, 2) for l in partitions_odd_distinct(n)) == 2*mul(prod(2, 2, 1, 30), inv_prod(2, 1, -1, 30), 30)[n] for n in range(23))
out.append(f"GM Thm 1.4 (1.9) and (1.10)/(1.5) against brute force, n <= 22: {ok}, {ok2}")
for n in (500, 1000, 2000, 3000):
    E = exp(pi*sqrt(n/2))
    out.append(f"GM Thm 1.3, n={n}: a^o_od/(e/(4 sqrt2 n)) = {ao[n]/(E/(4*sqrt(2)*n)):.5f};  a^e_od/(e/sqrt(2n)) = {ae[n]/(E/sqrt(2*n)):.5f};  a^e_od/((pi/4) n^-3/2 e) = {ae[n]/(pi/4*n**-1.5*E):.5f}")
# ---------- PK ----------
K = zero(); n = 0
while 2*n+3 < M:
    t = zero(); t[2*n+3] = 1
    k = 2*n+3
    for i in range(k, M): t[i] += t[i-k]
    for j in range(1, n+1):
        k = 2*j
        for i in range(k, M): t[i] += t[i-k]
    K = [a+b for a, b in zip(K, t)]; n += 1
sstar = [c//2 for c in ss]                                       # PK's sigma* has no factor 2
inv2 = inv_prod(2, 2, -1, M)
rhs = [0]*M
x = [sstar[i] - (sstar[i-1] if i else 0) for i in range(M)]     # (1-q) sigma*
x = mul(x, inv2)                                                 # /(q^2;q^2)
for i in range(M-1): rhs[i] = x[i+1]                             # / q
rhs = [rhs[i] + inv2[i] for i in range(M)]
out.append(f"PK Thm 1.9 (K(q) via sigma*) to q^{M-2}: {K[:M-1] == rhs[:M-1]}")
P = 200
s1 = zero()[:P]
for n in range(P):
    if 2*n+1 >= P: break
    t = [0]*P; t[2*n+1] = 1
    for i in range(2*n+1, P): t[i] += t[i-(2*n+1)]               # /(1-q^{2n+1})
    t = mul(t, prod(2, 2*n+2, -1, P), P)
    s1 = [a-b for a, b in zip(s1, t)]
out.append(f"PK Thm 1.10 (1.14) to q^{P-1}: {s1 == sstar[:P]}")
mp.dps = 30
def sigma_root(q, Nn):   # Cohen: sigma(q) = 1 + sum (-1)^n q^{n+1} (q;q)_n, terminating at roots of unity
    s = mpc(1); p = mpc(1)
    for n in range(3*Nn):
        s += (-1)**n*q**(n+1)*p; p *= 1 - q**(n+1)
    return s
res = []
for Nn, a in ((5, 1), (7, 3), (9, 2), (11, 4)):
    q = expj(2*mp.pi*a/Nn)
    lhs = sigma_root(1/q, Nn)
    s = mpc(0); p = mpc(1)
    for n in range(1, 3*Nn):
        s += p*q**(3*n); p *= 1 - q**(2*n)
    res.append(nstr(abs(lhs - q/(1-q)*(1-s)), 3))
out.append("PK Thm 1.12 at primitive odd roots (N, a) = (5,1), (7,3), (9,2), (11,4): |diff| = " + ", ".join(res))
for n in (500, 1000, 1500):
    E = exp(pi*sqrt(2*n/3))
    out.append(f"PK Thm 1.13, n={n}: k(2n-1)/(e/(4n sqrt3)) = {K[2*n-1]/(E/(4*n*sqrt(3))):.5f};  k(2n)/(pi e/(12 sqrt2 n^1.5)) = {K[2*n]/(pi*E/(12*sqrt(2)*n**1.5)):.5f}")
# ---------- BCN (1.3): p_od^eu via (1.5) of 2409.17818 ----------
S = zero(); n = 0
while n*(n+1)//2 < M:
    t = zero(); t[n*(n+1)//2] = 1
    for k in range(1, n+1):
        for i in range(k, M): t[i] -= t[i-k]
    S = [a+b for a, b in zip(S, t)]; n += 1
mq = prod(1, 1, 0, M)
mq = [1] + [0]*(M-1)
for k in range(1, M):
    s = -((-1)**k)
    for i in range(M-1, k-1, -1): mq[i] += s*mq[i-k]
inner = [Fraction := None]
inner = [(2 if i == 0 else 0) - S[i]*(-1)**i + mq[i] for i in range(M)]   # 2 * (1 - sigma(-q)/2 + (-q;-q)/2)
F2 = mul(inner, inv2)
for n in (1000, 2000, 3000):
    E = exp(pi*sqrt(n/3))
    out.append(f"BCN (1.3), n={n}: p_od^eu/(e^(pi sqrt(n/3))/(2 sqrt3 n)) = {F2[n]/2/(E/(2*sqrt(3)*n)):.5f}")
print("\n".join(out))
