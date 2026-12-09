"""Independent check of addendum v195 (Claude Opus, 9 Dec 2026). Own code from the text; nothing from m12.py. Exact integer power
series in Q, truncated below Q^L (lists of python ints).
Lemma P202 (i)-(iii); Lemma P203; Lemma P204 (order of A_{-k} + 2k - 2D); Theorem 205 (a), (b) (M12 of v101); Lemma P205;
Lemma P206 with (i), (ii); Corollary 55 (a), (b), (c) and the order of c^_mu + mu - D(Q^2) in the proof of (b); Lemma P207 (i)-(iv)
(with Ghat(-Q^k) from Theorem 94 (b) of v92 as I wrote it in check_further_v102.py, here as exact series, and A'_0 = M, and against
-2 P1, -2 P3 from the cone sums); Corollary 56 with G, H from the Rogers-Ramanujan sums and from Schur's polynomial limits."""
from fractions import Fraction
L = 260
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
Z = lambda: [0]*L
def add(a, b, c=1): return [x + c*y for x, y in zip(a, b)]
def mul(a, b):
    out = Z()
    for i, x in enumerate(a):
        if x:
            for j in range(L - i):
                if b[j]: out[i + j] += x*b[j]
    return out
def mono(e, c=1):
    s = Z()
    if 0 <= e < L: s[e] = c
    return s
def sh(a, e):                                   # multiply by Q^e (e may be negative if a has order >= -e)
    if e >= 0: return [0]*e + a[:L - e]
    assert all(x == 0 for x in a[:-e]), 'negative shift of a series of low order'
    return a[-e:] + [0]*(-e)
def inv(a):
    assert a[0] in (1, -1)
    out = Z(); out[0] = a[0]
    for n in range(1, L): out[n] = -a[0]*sum(a[k]*out[n - k] for k in range(1, n + 1) if a[k])
    return out
def prod_tail(start, step=1, sign=-1, base=1):  # prod_{i>=0} (1 + sign Q^{start + i step})
    p = mono(0)
    e = start
    while e < L:
        p = add(p, sh(p, e), sign); e += step
    return p
def poch(a_exp, n, sign=-1, step=1):            # prod_{i<n} (1 + sign Q^{a_exp + i step})
    p = mono(0)
    for i in range(n): p = add(p, sh(p, a_exp + i*step), sign) if a_exp + i*step < L else p
    return p
order = lambda a: next((i for i, x in enumerate(a) if x), L)
def osum(f, K):                                  # oriented sum_{m=1}^{K}
    if K >= 0: return [f(m) for m in range(1, K + 1)], 1
    return [f(m) for m in range(K + 1, 1)], -1
def Om(M):                                       # Omega(M) as a dict exponent -> coef (polynomial)
    terms, s = osum(lambda m: m*(2*M + 1 - m)//2, 2*M)
    d = {}
    for e in terms: d[e] = d.get(e, 0) + s
    return {e: v for e, v in d.items() if v}
def Omp(M):                                      # Omega'(M)
    terms, s = osum(lambda a: a*(M + 1 - a), M)
    d = {}
    for e in terms: d[e] = d.get(e, 0) + s
    return {e: v for e, v in d.items() if v}
def dget(d):
    s = Z()
    for e, v in d.items():
        assert e >= 0
        if e < L: s[e] += v
    return s
def dadd(a, b, c=1):
    r = dict(a)
    for e, v in b.items(): r[e] = r.get(e, 0) + c*v
    return {e: v for e, v in r.items() if v}
dsh = lambda a, e: {k + e: v for k, v in a.items()}
# Lemma P202
ok1 = all(Om(M + 1) == dsh(dadd(Om(M), {0: 2}), M + 1) for M in range(-12, 12))
ok2 = all(dget(Om(M)) == [2*x for x in dget({(M + 1 - d)*(2*d - 1): 1 for d in range(1, M + 1)})] for M in range(1, 12)) and Om(0) == {} and all(min(Om(M)) == M for M in range(1, 12))
# S_N exponents distinct? use a proper sum
def SN(N):
    d = {}
    for dd in range(1, N + 1): d[(N + 1 - dd)*(2*dd - 1)] = d.get((N + 1 - dd)*(2*dd - 1), 0) + 1
    return d
ok2 = all(Om(M) == {e: 2*v for e, v in SN(M).items()} for M in range(1, 14)) and Om(0) == {} and all(min(Om(M)) == M for M in range(1, 14))
ok3 = all(Om(-r) == dadd({0: -2}, Om(r - 1), -1) for r in range(1, 14))
report('Lemma P202 (i) for -12 <= M < 12; (ii) Omega(M) = 2 S_M, order M, M <= 13; (iii) r <= 13', ok1 and ok2 and ok3)
tails = {}
def tail(N):                                     # (Q^{N+1})_inf
    if N not in tails: tails[N] = prod_tail(N + 1)
    return tails[N]
def A(j):
    s = Z()
    for N in range(0, L + abs(j) + 2):
        o = Om(N + j)
        if not o: continue
        if min(o) >= L: break
        s = add(s, mul(tail(N), dget(o)))
    return s
Aj = {j: A(j) for j in range(-14, 6)}
# j >= -1: Q^{-j-1} A_{j+1} with A_{j+1} of order j+1 >= 0
def p203(j):
    t = sh(Aj[j + 1], -j - 1)
    return add(add(Aj[j], Aj[j + 1], -1), t, -1)[:L - 20] == mono(0, -2)[:L - 20]
report('Lemma P203: A_j = (1 + Q^{-j-1}) A_{j+1} - 2, -14 <= j <= 4', all(p203(j) for j in range(-14, 5)))
Dser = Z()
for n in range(1, L):
    for m in range(n, L, n): Dser[m] += 1
oks = [order(add(add(Aj[-k], mono(0, 2*k)), Dser, -2)) >= k for k in range(1, 15)]
report(f'Lemma P204: A_(-k) + 2k - 2D has order >= k, k = 1..14 (orders {[order(add(add(Aj[-k], mono(0, 2*k)), Dser, -2)) for k in range(1, 15)]})', all(oks))
# Theorem 205
mQinf = prod_tail(1, sign=+1)                    # (-Q)_inf
tailsum = Z()
for i in range(1, L): tailsum = add(tailsum, add(prod_tail(i, sign=+1), prod_tail(i), -1))
lhs_a = mul(inv(mQinf), tailsum)
report('Theorem 205 (a): A_0 = (1/(-Q)_inf) sum_i [(-Q^i)_inf - (Q^i)_inf]   (A_0 = 2 x the double sum)', Aj[0] == lhs_a)
# the double sum directly: (Q)_inf sum_{c,d>=1} Q^{c(2d-1)}/(Q)_{c+d-1}
Qinf = prod_tail(1)
ds = Z()
for c in range(1, L):
    if c > L: break
    for d in range(1, L):
        e = c*(2*d - 1)
        if e >= L: break
        ds = add(ds, sh(inv(poch(1, c + d - 1)), e))
ds = mul(Qinf, ds)
sig_star = Z()                                    # sigma*(Q) = -2 sum Q^{n+1}(Q^2;Q^2)_n
for n in range(0, L):
    if n + 1 >= L: break
    sig_star = add(sig_star, sh(poch(2, n, step=2), n + 1), -2)
report('Theorem 205: A_0 = 2 x the double sum', Aj[0] == [2*x for x in ds])
report(f'Theorem 205 (b) = M12: the double sum = -sigma*(Q)/2, below Q^{L}', [2*x for x in ds] == [-x for x in sig_star])
# Lemma P205, P206
Y = Z()
for n in range(1, L): Y = add(Y, sh(mul(poch(1, n - 1, sign=+1), inv(add(mono(0), mono(n), -1))), n))
report('Lemma P205: 2Y = sum_i [(-Q^i)_inf - (Q^i)_inf]', [2*x for x in Y] == tailsum)
CQ = [-x//2 for x in sig_star]
report('Lemma P206: Y = (-Q)_inf C(Q)', Y == mul(mQinf, CQ))
def Cz(j):                                        # C(Q^j) = sum_{n>=1} (Q^2;Q^2)_{n-1} Q^{jn}
    s = Z()
    for n in range(1, L):
        if j*n >= L: break
        s = add(s, sh(poch(2, n - 1, step=2), j*n))
    return s
def ul(l): return sh(inv(poch(1, l, step=2)), l*l) if l*l < L else Z()      # times (-1)^l
def wj(j): return sh(inv(poch(2, j, step=2)), j*(j + 1)) if j*(j + 1) < L else Z()
oki = True
for i in range(0, 6):
    tl = Z()
    for l in range(i + 1, 20): tl = add(tl, ul(l), (-1)**l)
    rhs = sh(mul(poch(1, i, step=2), tl), -i*i); rhs = [(-1)**(i + 1)*x for x in rhs]
    oki &= Cz(2*i + 1)[:L - 40] == rhs[:L - 40]
    tw = Z()
    for j in range(i + 1, 20): tw = add(tw, wj(j), (-1)**j)
    rhs2 = sh(mul(poch(2, i, step=2), tw), -i*(i + 1)); rhs2 = [(-1)**(i + 1)*x for x in rhs2]
    oki &= Cz(2*i + 2)[:L - 40] == rhs2[:L - 40]
report('Lemma P206 (i), (ii) for i <= 5', oki)
ew = Z()
for j in range(0, 20): ew = add(ew, wj(j), (-1)**j)
report('Lemma P206: sum_j w_j (with signs) = (Q^2;Q^2)_inf (Euler); C(Q) = -sum_l (-1)^l Q^{l^2}/(Q;Q^2)_l',
       ew == prod_tail(2, step=2) and CQ == [-x for x in __import__('functools').reduce(lambda a, b: add(a, b), [[(-1)**l*y for y in ul(l)] for l in range(1, 20)], Z())])
# Corollary 55
lhs55 = Z(); imQ = inv(mQinf)
for n in range(0, L): lhs55 = add(lhs55, add(inv(poch(1, n, sign=+1)), imQ, -1))
report('Corollary 55 (a): sum_n [1/(-Q)_n - 1/(-Q)_inf] = -sigma* - D/(-Q)_inf', lhs55 == add([-x for x in sig_star], mul(Dser, imQ), -1))
D2 = Z()
for n in range(1, L):
    for m in range(2*n, L, 2*n): D2[m] += 1
oddinf = prod_tail(1, step=2)
r55b = mul(oddinf, D2)
for i in range(0, L): r55b = add(r55b, add(poch(1, i, step=2), oddinf, -1))
report('Corollary 55 (b): -sigma*/2 = (Q;Q^2)_inf D(Q^2) + sum_i [(Q;Q^2)_i - (Q;Q^2)_inf]', CQ == r55b)
report('Corollary 55 (c): Y = -(-Q)_inf sigma*/2', Y == mul(mQinf, CQ))
# the order of c^_mu + mu - D(Q^2) (proof of (b)): c^_mu = (Q^2;Q^2)_inf sum_d Q^{1-2mu+2d}/((Q^2;Q^2)_d (1 - Q^{1-2mu+2d}))
Q2inf = prod_tail(2, step=2)
def chat(mu):
    s = Z()
    for d in range(0, L):
        e = 1 - 2*mu + 2*d
        if e > 0:
            if e >= L: break
            s = add(s, sh(mul(inv(poch(2, d, step=2)), inv(add(mono(0), mono(e), -1))), e))
        else:                                       # x/(1-x) with x = Q^e, e < 0:  = -1/(1 - Q^{-e})
            s = add(s, mul(inv(poch(2, d, step=2)), inv(add(mono(0), mono(-e), -1))), -1)
    return mul(Q2inf, s)
ords = [order(add(add(chat(mu), mono(0, mu)), D2, -1)) for mu in range(1, 9)]
report(f'Corollary 55 (b), proof: c^_mu + mu - D(Q^2) has order >= 2mu + 1, mu = 1..8 (orders {ords})', all(o >= 2*mu + 1 for mu, o in zip(range(1, 9), ords)))
# Lemma P207
okp = all(Omp(M + 1) == dsh(dadd(Omp(M - 1), {0: 2}), M + 1) for M in range(-12, 12)) and Omp(-1) == {0: -1} and all(Omp(-r) == dadd({0: -2}, Omp(r - 2), -1) for r in range(2, 14))
report('Lemma P207 (i)', okp)
def Ap(j):
    s = Z()
    for N in range(0, L + abs(j) + 2):
        o = Omp(N + j)
        if not o: continue
        if min(o) >= L: break
        s = add(s, mul(tail(N), dget(o)))
    return s
Apj = {j: Ap(j) for j in range(-13, 6)}
def p207(j):                                     # A'_{j+1} = Q^{j+1}(A'_{j-1} - A'_j + 2)
    rhs = add(add(Apj[j - 1], Apj[j], -1), mono(0, 2))
    if j + 1 >= 0: return Apj[j + 1][:L - 20] == sh(rhs, j + 1)[:L - 20]
    return sh(Apj[j + 1], -(j + 1))[:L - 20] == rhs[:L - 20]
report('Lemma P207 (ii), -12 <= j <= 4', all(p207(j) for j in range(-12, 5)))
ords = [order(add(add(Apj[-k], mono(0, 2*k - 1)), Dser, -2)) for k in range(1, 13)]
report(f'Lemma P207 (iii): A\'_(-k) + 2k - 1 - 2D has order >= k - 1, k = 1..12 (orders {ords})', all(o >= k - 1 for k, o in zip(range(1, 13), ords)))
# (iv): Ghat(-Q^k) = 1/2 Q^-k (Q)_inf [sum_{a,B>=1} Q^{aB}/(Q)_{a+B-k-1} - sum_{a,B<=0} ...] (Lemma P80 of v102)
def Ghat2(k):                                    # 2 Q^k Ghat(-Q^k)
    s = Z()
    for a in range(1, L):
        for B in range(1, L):
            if a*B >= L: break
            n = a + B - k - 1
            if n < 0: continue
            s = add(s, sh(inv(poch(1, n)), a*B))
    for a in range(-12, 1):
        for B in range(-12, 1):
            n = a + B - k - 1
            if n < 0 or a*B >= L: continue
            s = add(s, sh(inv(poch(1, n)), a*B), -1)
    return mul(Qinf, s)
report('Lemma P207 (iv): Q^k Ghat(-Q^k) = A\'_k/2, -4 <= k <= 4 (Lemma P80 form)', all(Ghat2(k) == Apj[k] for k in range(-4, 5)))
Mfr = Z()
for a in range(1, L):
    for b in range(1, L):
        if a*b >= L: break
        Mfr = add(Mfr, sh(tail(a + b - 1), a*b))
report('Lemma P207 (iv): A\'_0 = M', Apj[0] == Mfr)
def cone2(alpha, beta):                           # 2 x cone sum, weights 2 inside, 1 on the boundary
    s = Z(); R = 80
    for n in range(-R, R + 1):
        X = abs(10*n + alpha)
        for nu in range(-R, R + 1):
            Yv = abs(6*nu + beta)
            if X > Yv: continue
            e = -(n*(alpha + 5*n) - nu*(beta + 3*nu))//2
            if 0 <= e < L: s[e] += (2 if X < Yv else 1)*(-1)**((n + nu) % 2)
    return s
report('Theorem 103 (not used): A\'_0 = -2 P1 and A\'_(-1) = -2 P3 (cone sums)', Apj[0] == [-x for x in cone2(3, 1)] and Apj[-1] == [-x for x in cone2(1, 1)])
# Corollary 56
G = Z(); H = Z()
for n in range(0, 20):
    if n*n < L: G = add(G, sh(inv(poch(1, n)), n*n))
    if n*n + n < L: H = add(H, sh(inv(poch(1, n)), n*n + n))
g = [Z(), mono(0)]; h = [mono(0), Z()]; p = [Z(), Z()]
for kk in range(0, L + 2):
    g.append(add(g[-1], sh(g[-2], kk))); h.append(add(h[-1], sh(h[-2], kk))); p.append(add(add(p[-1], sh(p[-2], kk)), mono(0)))
pfr = Z()
for kk in range(0, L): pfr = add(pfr, sh(p[kk], kk))
lhs = add(mul(H, Apj[0]), mul(G, Apj[-1]))
rhs = add(add(Dser, pfr), mono(0, -1)); rhs = add(rhs, add(Dser, pfr))
report('Corollary 56: H A\'_0 + G A\'_(-1) = 2D + 2p - 1', lhs == rhs)
report('Corollary 56: g_K -> G, h_K -> H (Schur limits), and p starts Q^2 + 2Q^3 + 3Q^4 + 4Q^5 + 6Q^6',
       g[L][:L - 5] == G[:L - 5] and h[L][:L - 5] == H[:L - 5] and pfr[:7] == [0, 0, 1, 2, 3, 4, 6])
P1x2, P3x2 = cone2(3, 1), cone2(1, 1)
report('Corollary 56 with Theorem 103: H P1 + G P3 = 1/2 - D - p', [x for x in add(mul(H, P1x2), mul(G, P3x2))] == add(add(mono(0), Dser, -2), pfr, -2))
print('ALL OK' if ok_all else 'SOME FAILED')
