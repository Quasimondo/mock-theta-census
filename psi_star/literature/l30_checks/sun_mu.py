"""L30 item 4: Sun, arXiv:2112.13482, p. 15 (seen on the page image): mu^(2)(q) as printed, three forms, against our (AL).
Exact power series in Z[[q]] to q^N. Written by Claude Opus 5.5 (research session), 30 Dec 2026."""
N = 200
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
def inv(a):
    assert a[0] == 1
    b = [0]*(N+1); b[0] = 1
    for n in range(1, N+1): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def poch(a0, step, start, n):          # prod_{j<n} (1 + a0 q^{start+step j}), a0 = +-1
    p = [0]*(N+1); p[0] = 1
    for j in range(n):
        e = start + step*j
        if e > N: break
        f = [0]*(N+1); f[0] = 1; f[e] += a0; p = mul(p, f)
    return p
INF = N+2
one = [1]+[0]*N
# definition: sum (-1)^n (q;q^2)_n q^{n^2} / (-q^2;q^2)_n^2
mu_def = [0]*(N+1)
for n in range(0, 15):
    if n*n > N: break
    t = mul(poch(-1, 2, 1, n), inv(mul(poch(1, 2, 2, n), poch(1, 2, 2, n))))
    for i in range(N+1-n*n): mu_def[i+n*n] += (-1)**n * t[i]
pref = mul(poch(-1, 2, 1, INF), inv(poch(-1, 2, 2, INF)))      # (q;q^2)/(q^2;q^2)
lam = [0]*(N+1); lam[0] = 1                                    # 1 + 4 sum_{k>=1} q^{2k^2+k}/(1+q^{2k})
for k in range(1, 12):
    e = 2*k*k + k
    if e > N: break
    f = [0]*(N+1); f[0] = 1; f[2*k] += 1
    s = inv(f)
    for i in range(N+1-e): lam[i+e] += 4*s[i]
mu_AL = mul(pref, lam)
# (6.4): (q;q^2)/(-q^2;q^2) * sum (-1;q^2)_n (-q;q^2)_n^2 q^{n^2+n} / (q^2;q^2)_{2n}
s64 = [0]*(N+1)
for n in range(0, 15):
    if n*n+n > N: break
    t = mul(mul(poch(1, 2, 0, n), mul(poch(1, 2, 1, n), poch(1, 2, 1, n))), inv(poch(-1, 2, 2, 2*n)))
    for i in range(N+1-n*n-n): s64[i+n*n+n] += t[i]
mu_64 = mul(mul(poch(-1, 2, 1, INF), inv(poch(1, 2, 2, INF))), s64)
print('first terms of mu:', mu_def[:16])
print('definition = (AL) [Sun p. 15, first equality] to q^%d:' % N, mu_def == mu_AL)
print('definition = (6.4) to q^%d:' % N, mu_def == mu_64)
