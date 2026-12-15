"""Check of notes 6 and 7 of docs/lean-proof-notes-v201.md by the second instance (Claude Opus, 15 Dec 2026).
Exact integer power series in Q below Q^D; own code from the definitions of v195, v200, v201.
 note 6: G(x) - G(xQ) = xQ G(xQ^2) at x = Q^m; G = g_{k+1} G_k + Q^k g_k G_{k+1}, H = h_{k+2} G_{k+1} + Q^{k+1} h_{k+1} G_{k+2};
         the congruences G = g_{k+1} mod Q^k, H = h_{k+2} mod Q^{k+1} (and exactly that order); A'_{-k} = g_k A'_{-1} + h_k A'_0 - 2 p_k;
         p_k - (k - 1) = sum_{j < k-1} Q^j p_j; Corollary 56.
 note 7: rho_{n+1} = Q^n gt_n; phi(N) = N + R + O(Q^N) and psi(N) = R + O(Q^{N+3}) from the Laurent coefficients of E(z) Lt(sz)."""
D = 60
def mul(a, b):
    r = [0]*D
    for i, x in enumerate(a):
        if x:
            for j in range(D - i): r[i + j] += x*b[j]
    return r
def add(a, b, c=1): return [x + c*y for x, y in zip(a, b)]
def mono(k, c=1): r = [0]*D; (k < D) and r.__setitem__(k, c) if k >= 0 else None; return r
def inv(a):                      # a[0] = 1
    r = [0]*D; r[0] = 1
    for n in range(1, D): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1))
    return r
def poch(k, n):                  # (Q^k; Q)_n
    r = mono(0)
    for i in range(n): r = mul(r, add(mono(0), mono(k + i), -1))
    return r
def pinf(k): return poch(k, D)
def order(a): return next((i for i, x in enumerate(a) if x), D)
ok = True
def rep(name, good):
    global ok; ok &= good; print(f'{name}: {"ok" if good else "FAIL"}')
def Gx(m):                       # G(Q^m) = sum Q^{mn + n^2}/(Q)_n
    r = [0]*D; n = 0
    while m*n + n*n < D: r = add(r, mul(mono(m*n + n*n), inv(poch(1, n)))); n += 1
    return r
Gm = [Gx(m) for m in range(D + 3)]
rep('note 6: G_m = G_{m+1} + Q^{m+1} G_{m+2} for m < 30', all(Gm[m] == add(Gm[m + 1], mul(mono(m + 1), Gm[m + 2])) for m in range(30)))
g = [mono(0, 0), mono(0)]; h = [mono(0), mono(0, 0)]; p = [mono(0, 0), mono(0, 0)]
for k in range(D + 2):
    g.append(add(g[-1], mul(mono(k), g[-2]))); h.append(add(h[-1], mul(mono(k), h[-2]))); p.append(add(add(p[-1], mul(mono(k), p[-2])), mono(0)))
G, H = Gm[0], Gm[1]
rep('note 6: G = g_{k+1} G_k + Q^k g_k G_{k+1}, H = h_{k+2} G_{k+1} + Q^{k+1} h_{k+1} G_{k+2} for k < 30',
    all(G == add(mul(g[k + 1], Gm[k]), mul(mono(k), mul(g[k], Gm[k + 1]))) and H == add(mul(h[k + 2], Gm[k + 1]), mul(mono(k + 1), mul(h[k + 1], Gm[k + 2]))) for k in range(30)))
rep('note 6: order(G - g_{k+1}) = k + ... >= k, order(H - h_{k+2}) >= k + 1 for k < 30 (and the orders are attained: ' +
    ', '.join(f'{order(add(G, g[k + 1], -1))}' for k in range(1, 7)) + ' for k = 1..6)',
    all(order(add(G, g[k + 1], -1)) >= k and order(add(H, h[k + 2], -1)) >= k + 1 for k in range(30)))
def Omega(K):
    if K >= 0: return [sum(1 for a in range(1, K + 1) if a*(K + 1 - a) == n) for n in range(D)]
    r = [0]*D
    for a in range(K + 1, 1):
        e = a*(K + 1 - a)
        if 0 <= e < D: r[e] -= 1
    return r
def Ap(j):
    r = [0]*D; N = 0
    while N < D + 20:                  # term N has order >= N + j (my slip: D + 5 was too short for j < -5)
        r = add(r, mul(pinf(N + 1), Omega(N + j))); N += 1
    return r
A0, Am1 = Ap(0), Ap(-1)
rep('note 6: A\'_{-k} = g_k A\'_{-1} + h_k A\'_0 - 2 p_k for k <= 12', all(Ap(-k) == add(add(mul(g[k], Am1), mul(h[k], A0)), p[k], -2) for k in range(13)))
rep('note 6: p_k - (k - 1) = sum_{j < k-1} Q^j p_j for 1 <= k <= 30',
    all(add(p[k], mono(0, k - 1), -1) == [sum(x) for x in zip(*[mul(mono(j), p[j]) for j in range(k - 1)])] if k >= 2 else add(p[k], mono(0, k - 1), -1) == [0]*D for k in range(1, 31)))
frakD = [0]*D
for n in range(1, D):
    for m in range(1, D):
        if n*m < D: frakD[n*m] += 1
frakp = [0]*D
for k in range(D): frakp = add(frakp, mul(mono(k), p[k]))       # Q^k p_k has order k (my slip: k < 40 was too short)
rep(f'note 6: Corollary 56, H A\'_0 + G A\'_{{-1}} = 2 D + 2 p - 1 below Q^{D}', add(mul(H, A0), mul(G, Am1)) == add(add(mul(mono(0, 2), frakD), mul(mono(0, 2), frakp)), mono(0), -1))
# note 7, in Q^{1/2}: work with s, Q = s^2
Ds = 2*D
def smul(a, b):
    r = [0]*Ds
    for i, x in enumerate(a):
        if x:
            for j in range(Ds - i): r[i + j] += x*b[j]
    return r
def gt(n):
    r = [0]*Ds
    for b in range(n):
        e = b*(2*n - 1 - b)                      # Q^{b(2n-1-b)/2} = s^{b(2n-1-b)}
        if e < Ds: r[e] += 1
    return r
rep('note 7: gt_{n+1} = 1 + Q^n gt_n for n < 40', all(gt(n + 1) == [x + (1 if i == 0 else 0) for i, x in enumerate([0]*(2*n) + gt(n)[:Ds - 2*n])] for n in range(40)))
# E(z) = 1/((sz; Q)(s/z; Q)) Laurent coefficient E_i (i >= 0) = s^i S(i)/(Q)_inf^2 by Lemma P214 (i); compute S(i) and f_N directly
def S(i):
    r = [0]*Ds; j = 0
    while 2*(j*(j + 1)//2 + i*j) < Ds:
        r[2*(j*(j + 1)//2 + i*j)] += (-1)**j; j += 1
    return r
R = [0]*Ds
for n in range(1, Ds):
    for i, x in enumerate(gt(n)):
        if x and i + 2*n < Ds: R[i + 2*n] += x                      # R = sum gt_n Q^n
def phi(N):                     # sum_{n=1}^N gt_n S(N - n) + sum_{d>=1} gt_{N+d} Q^d S(d)
    r = [0]*Ds
    for n in range(1, N + 1): r = [x + y for x, y in zip(r, smul(gt(n), S(N - n)))]
    for d in range(1, Ds//2 + 1): r = [x + y for x, y in zip(r, smul(smul(gt(N + d), [1 if i == 2*d else 0 for i in range(Ds)]), S(d)))]
    return r
def psi(N):
    r = [0]*Ds
    for n in range(1, Ds//2 + 1): r = [x + y for x, y in zip(r, smul(smul(gt(n), [1 if i == 2*n else 0 for i in range(Ds)]), S(N + n)))]
    return r
res = []
for N in range(1, 12):
    a = phi(N); a[0] -= N; e1 = next((i for i, x in enumerate([x - y for x, y in zip(a, R)]) if x), Ds)
    e2 = next((i for i, x in enumerate([x - y for x, y in zip(psi(N), R)]) if x), Ds)
    res.append((N, e1//2 if e1 % 2 == 0 else e1/2, e2//2 if e2 % 2 == 0 else e2/2))
rep('note 7: order of phi(N) - N - R >= N and of psi(N) - R >= N + 3 for N <= 11; (N, ord phi, ord psi) = ' + ', '.join(str(t) for t in res),
    all(a >= N and b >= N + 3 for N, a, b in res))
print('ALL OK' if ok else 'SOME FAILED')
