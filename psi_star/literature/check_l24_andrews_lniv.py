"""L24 question 1: Andrews, Ramanujan's 'Lost' Notebook IV (Adv. Math. 53 (1984)), the formulas as printed (read from
page images, 28 Dec 2026), checked as exact integer power series to q^N, and the partition functions by enumeration.
Run: python psi_star/literature/check_l24_andrews_lniv.py"""
N = 60
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
def inv(a):
    assert a[0] in (1, -1); b = [0]*(N+1); b[0] = a[0]
    for n in range(1, N+1): b[n] = -a[0]*sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def mono(e, c=1):
    v = [0]*(N+1)
    if 0 <= e <= N: v[e] = c
    return v
def binom(e, s):  # 1 + s q^e
    v = mono(0)
    if e <= N: v[e] += s
    return v
def prod(fs):
    r = mono(0)
    for f in fs: r = mul(r, f)
    return r
def add(*xs): return [sum(t) for t in zip(*xs)]
def sc(c, a): return [c*x for x in a]
def series(terms): return add(*terms) if terms else [0]*(N+1)
R = range(0, 40)
# building blocks
qq2 = lambda m, s: prod([binom(2*k, s) for k in range(1, m+1)])            # (∓q^2; q^2)_m with s = -1 / +1
O = series([mul(mono(m*(m+1)//2), inv(qq2(m, -1))) for m in R if m*(m+1)//2 <= N])   # (1.1) = (1.6) series
th4 = prod([mul(binom(n, -1), inv(binom(n, 1))) for n in range(1, N+1)])  # prod (1-q^n)/(1+q^n)
res = {}
# (1.1) by enumeration
def oe(n):
    cnt = 0
    def rec(rem, last, want_odd):
        nonlocal cnt
        if rem == 0: cnt += 1; return
        start = last + 1
        for p in range(start, rem+1):
            if (p % 2 == 1) == want_odd: rec(rem - p, p, not want_odd)
    rec(n, 0, True); return cnt
OE = [oe(n) for n in range(N+1)]
res['(1.1) generating function = enumeration of odd-even partitions'] = OE == O
# (1.8)_R
lhs8 = mul(prod([binom(n, -(-1)**n) for n in range(1, N+1)]), O)
rhs8 = add(series([mul(mono(2*n*n+n), inv(qq2(n, 1))) for n in R if 2*n*n+n <= N]),
           sc(2, series([mul(mono(n*n), qq2(n-1, 1)) for n in range(1, 40) if n*n <= N])))
res['(1.8)_R as printed'] = lhs8 == rhs8
# (1.9)_R as printed (denominators (-q^2;q^2)_m on the left) and corrected ((q^2;q^2)_m), errata item 1
odd = lambda n: prod([binom(2*k-1, 1) for k in range(1, n+1)])             # (-q;q^2)_n
rhs9 = add(series([mul(mono(2*n*n-n), inv(odd(n))) for n in range(1, 40) if 2*n*n-n <= N]),
           series([mul(mono(n*n+n), odd(n)) for n in R if n*n+n <= N]))
q4 = prod([binom(4*n, -1) for n in range(1, N+1)])
V1 = series([mul(mono(m*(m+1)//2), inv(qq2(m, 1))) for m in R if m*(m+1)//2 <= N])   # v1(q)
res['(1.9)_R as printed (-q^2;q^2)_m'] = mul(q4, V1) == rhs9
res['(1.9)_R with (q^2;q^2)_m (errata item 1)'] = mul(q4, O) == rhs9
# (1.10)_R, (1.11)_R
negq = lambda n: prod([binom(k, 1) for k in range(1, n+1)])               # (-q;q)_n
S = series([sc((-1)**n, mul(mono(n*(n+1)//2), inv(mul(negq(n), negq(n))))) for n in R if n*(n+1)//2 <= N])
A = series([sc((-1)**(n*(n+1)//2), mul(mono(n*(n+1)//2), inv(qq2(n, 1)))) for n in R if n*(n+1)//2 <= N])   # sum (-q)^{n(n+1)/2}/(-q^2;q^2)_n
Bs = series([sc((-1)**(n-1), mul(mono(2*n*n), inv(odd(2*n)))) for n in range(1, 40) if 2*n*n <= N])          # sum (-1)^{n-1} q^{2n^2}/(-q;q^2)_{2n}  = P
T = mul(th4, O)
res['(1.10)_R as printed'] = add(T, S) == sc(2, A)
res['(1.11)_R as printed'] = add(T, sc(-1, S)) == sc(-4, Bs)
res['(4.1)_R as printed'] = S == add(A, sc(2, Bs))
res['theta4*O = v1(-q) - 2P  [((1.10)+(1.11))/2]'] = T == add(A, sc(-2, Bs))
res['v1(-q) equals the A series'] = A == [V1[n]*(-1)**n for n in range(N+1)]
# (4.4): OE+ - OE- by half-rank; (4.5): Definition 3 by enumeration
def parts_alt(n):
    out = []
    def rec(rem, last, want_odd, ps):
        if rem == 0: out.append(list(ps)); return
        for p in range(last+1, rem+1):
            if (p % 2 == 1) == want_odd: rec(rem-p, p, not want_odd, ps+[p])
    rec(n, 0, True, []); return out
d44 = []
for n in range(N+1):
    s = 0
    for ps in parts_alt(n):
        hr = (max(ps) - len(ps))//2 if ps else 0
        assert not ps or (max(ps) - len(ps)) % 2 == 0
        s += 1 if hr % 2 == 0 else -1
    d44.append(s)
res['(4.4) (OE+ - OE-) by half-rank = v1(q)'] = d44 == V1
def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield []; return
    for p in range(min(n, maxp), 0, -1):
        for r in partitions(n-p, p): yield [p] + r
M = 30
def Pdiff(n):
    s = 0
    for ps in partitions(n):
        if any(p % 4 == 0 for p in ps) or not any(p % 2 == 0 for p in ps): continue
        L = max(ps)
        if any(ps.count(k) != 1 for k in range(2, L+1, 4)): continue
        s += 1 if len(ps) % 2 == 0 else -1
    return s
PD = [Pdiff(n) for n in range(M+1)]
res['(4.5) (P+ - P-) by enumeration = sum (-1)^n q^{2n^2}/(-q;q^2)_{2n}'] = PD == sc(-1, Bs)[:M+1]
# Theorem 4 as printed: sum_j (-1)^j... coefficients of theta4*O = (OE+ - OE-)(n)(-1)^n - 2(P+ - P-)(n)
t4_printed = [d44[n]*(-1)**n - 2*PD[n] for n in range(M+1)]
t4_plus = [d44[n]*(-1)**n + 2*PD[n] for n in range(M+1)]
res['Theorem 4 as printed (... - 2(P+(n) - P-(n)))'] = T[:M+1] == t4_printed
res['Theorem 4 with + 2(P+(n) - P-(n))'] = T[:M+1] == t4_plus
# page 72 table, (4.6) Theorem 1 via (4.2) gs+ - gs- = S
res['Theorem 1 (4.6): S(n) + (-1)^n(OE- - OE+)(n) + 2(P+ - P-)(n) = 0'] = all(S[n] - (-1)**n*d44[n] + 2*PD[n] == 0 for n in range(M+1))
print('N =', N, '(enumerations of Definition 3 to', M, ')')
for k, v in res.items(): print('%-75s %s' % (k, 'holds' if v else 'FAILS'))
print('first c(n):', T[:8], ' first (P+ - P-)(n):', PD[:8], ' first (OE+ - OE-)(n):', d44[:8])

# --- diagnosis: Definition 3 literally against the series of (4.5); the series form of Theorems 1 and 4
P45 = sc(-1, Bs)                       # sum (-1)^n q^{2n^2}/(-q;q^2)_{2n}, the series printed in (4.5)
first = [n for n in range(M+1) if PD[n] != P45[n]]
print('Definition 3 (literal) vs series (4.5): first differences at n =', first[:5], [(PD[n], P45[n]) for n in first[:5]])
def extra(n):  # partitions that Definition 3 admits but whose odd parts exceed (largest part = 2 mod 4) + 1
    out = []
    for ps in partitions(n):
        if any(p % 4 == 0 for p in ps) or not any(p % 2 == 0 for p in ps): continue
        L = max(ps)
        if any(ps.count(k) != 1 for k in range(2, L+1, 4)): continue
        if any(p % 2 == 0 and p % 4 == 0 for p in ps): continue
        e2 = max(p for p in ps if p % 4 == 2) if any(p % 4 == 2 for p in ps) else None
        if e2 is None or max(p for p in ps) > e2 + 1: out.append(ps)
    return out
if first: print('   e.g. admitted by the wording but not by the series at n = %d:' % first[0], extra(first[0])[:6])
res2 = {}
res2['Theorem 1 (4.6) with (P+ - P-) := series (4.5)'] = all(S[n] - (-1)**n*d44[n] + 2*P45[n] == 0 for n in range(N+1))
res2['Theorem 4 as printed, (P+ - P-) := series (4.5)'] = T == [d44[n]*(-1)**n - 2*P45[n] for n in range(N+1)]
res2['Theorem 4 with +2(P+ - P-), (P+ - P-) := series (4.5)'] = T == [d44[n]*(-1)**n + 2*P45[n] for n in range(N+1)]
res2['page 72 table: 2P+(n), 2P-(n), n <= 6, from the series'] = ([2*max(P45[n], 0) for n in range(7)], [2*max(-P45[n], 0) for n in range(7)])
for k, v in res2.items(): print('%-75s %s' % (k, v if not isinstance(v, bool) else ('holds' if v else 'FAILS')))
