"""Opus, 17 Dec 2026: checks made while reading arXiv:2607.01210v2 (KKSW) myself.
A. identity (36) as printed, exactly as power series to q^N. It FAILS (q^0: 1 vs 1 + 2*1);
   a search over simple variants (start n >= 1; (q^{n+a};q)_m, (-+q^{n+b};q)_m, a, b in 0..2;
   other quadratic exponents; signs; coefficient of D free) found no form that holds
   (/tmp scripts, not kept; recorded in docs/library.md).
B. the end of their major arc: exponent of |e^{W/z+nz}| at z = sqrt(|W|/n)-arc ends, W = iV/2.
A'. the corrected form, found by a search for linear relations (Opus, 17 Dec 2026):
   (-q;q)_inf v3 = v5 w - 2 D', D' = sum_n q^{n(n+1)/2}/(q;q)_n sum_{m>=1} (-1)^m q^{m(m+1)/2+nm}/(q^{2n+2};q^2)_m;
   w = sum (-1)^n q^{n(n+1)/2}/(-q;q)_n is Entry 9.4.2 of Andrews-Berndt I (a = 1 in Entry 9.4.1).
A''. the same from the source: Agarwal (3.1), specialised as KKSW say but with alpha = q/tau
   (their 'alpha = tau q' gives 0 on the left); exact. KKSW (36) dropped the '- 1' of Agarwal's
   bracket [2Phi1(...) - 1] (v5 w for v5 (w - 1)) and wrote (-q^n;q)_m for (-q^n;q)_{m+1}.
C. size of the three terms of the corrected (36) at q = e^{-eps}: does it see v5 near q = 1?
"""
from mpmath import mp, mpf, sqrt, pi, clsin, exp, nsum, inf
N = 400
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i):
                c[i+j] += x*b[j]
    return c
def inv(a):  # a[0] = 1
    b = [0]*(N+1); b[0] = 1
    for n in range(1, N+1):
        b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def mono(e, s=1):
    a = [0]*(N+1)
    if e <= N: a[e] = s
    return a
def add(a, b, s=1): return [x+s*y for x, y in zip(a, b)]
one = mono(0)
def poch(f, n):  # prod_{k<n} f(k) with f giving series
    r = one
    for k in range(n): r = mul(r, f(k))
    return r
# (-q;q)_inf
mq = one
for k in range(1, N+1): mq = mul(mq, add(one, mono(k)))
# v3 = sum (-1)^n q^{n(n+1)/2}/(-q;q)_n^2
v3 = [0]*(N+1); P = one
n = 0
while n*(n+1)//2 <= N:
    if n: P = mul(P, add(one, mono(n)))
    v3 = add(v3, mul(mono(n*(n+1)//2, (-1)**n), inv(mul(P, P))))
    n += 1
# v5 = sum (-1)^n q^{n(n+1)/2}/(q^2;q^2)_n
v5 = [0]*(N+1); P = one; n = 0
while n*(n+1)//2 <= N:
    if n: P = mul(P, add(one, mono(2*n), -1))
    v5 = add(v5, mul(mono(n*(n+1)//2, (-1)**n), inv(P)))
    n += 1
w = one[:]
k = 1
while (3*k*k-k)//2 <= N:
    w = add(w, mono((3*k*k-k)//2), -1); w = add(w, mono((3*k*k+k)//2), 1); k += 1
# double sum D = sum_n q^{n(n+1)/2}/(q;q)_n sum_m (-1)^m q^{m(m+1)/2+nm}/((q^{n+1};q)_m (-q^n;q)_m)
D = [0]*(N+1); n = 0
while n*(n+1)//2 <= N:
    qn = inv(poch(lambda k: add(one, mono(k+1), -1), n))
    inner = [0]*(N+1); m = 0
    while n*(n+1)//2 + m*(m+1)//2 + n*m <= N:
        den = mul(poch(lambda k: add(one, mono(n+1+k), -1), m), poch(lambda k: add(one, mono(n+k), 1), m))
        if den[0] == 2:  # n = 0: (-1;q)_m has factor 2 at k=0
            # (-q^0;q)_m = 2 (-q;q)_{m-1}
            den2 = mul(poch(lambda k: add(one, mono(1+k), -1), m), poch(lambda k: add(one, mono(1+k), 1), m-1))
            t = mul(mono(m*(m+1)//2, (-1)**m), inv(den2))
            inner = add(inner, [x // 1 for x in t]) if False else add(inner, [mp.mpf(x)/2 for x in t])
        else:
            inner = add(inner, mul(mono(m*(m+1)//2 + n*m, (-1)**m), inv(den)))
        m += 1
    D = add(D, mul(mul(mono(n*(n+1)//2), qn), inner))
    n += 1
# corrected double sum: (q^{n+1};q)_m (-q^{n+1};q)_m = (q^{2n+2};q^2)_m, inner sum from m >= 1
Ds = [0]*(N+1); n = 0
while n*(n+1)//2 + 1 + n <= N:
    qn = inv(poch(lambda k: add(one, mono(k+1), -1), n))
    inner = [0]*(N+1); m = 1
    while n*(n+1)//2 + m*(m+1)//2 + n*m <= N:
        den = poch(lambda k: add(one, mono(2*n+2+2*k), -1), m)
        inner = add(inner, mul(mono(m*(m+1)//2 + n*m, (-1)**m), inv(den)))
        m += 1
    Ds = add(Ds, mul(mul(mono(n*(n+1)//2), qn), inner))
    n += 1
# Agarwal (Adv. Math. 53 (1984)) (3.1) with alpha = q/tau, beta = delta = -q, gamma -> 0, t = tau, tau -> 0:
# first term 0 (alpha t = q), second (w - 1) v5 / (-q;q)_inf, third 2 T / (-q;q)_inf,
# T = sum_p q^{p(p+1)/2}/(q;q)_p sum_m (-1)^m q^{m(m+1)/2+mp}/((q^{p+1};q)_m (-q^p;q)_{m+1}).
# (-q^p;q)_{m+1} = (1 + q^p)(-q^{p+1};q)_m; at p = 0 the factor is 2, so 2T has integer coefficients.
T2 = [0]*(N+1); p_ = 0
while p_*(p_+1)//2 <= N:
    qp = inv(poch(lambda k: add(one, mono(k+1), -1), p_)); inner = [0]*(N+1); m = 0
    c = 1 if p_ == 0 else 2   # 2/(1 + q^p) written as c/(...)
    while p_*(p_+1)//2 + m*(m+1)//2 + m*p_ <= N:
        den = mul(poch(lambda k: add(one, mono(p_+1+k), -1), m), poch(lambda k: add(one, mono(p_+1+k), 1), m))
        if p_: den = mul(den, add(one, mono(p_), 1))
        inner = add(inner, mul(mono(m*(m+1)//2 + m*p_, c*(-1)**m), inv(den)))
        m += 1
    T2 = add(T2, mul(mul(mono(p_*(p_+1)//2), qp), inner))
    p_ += 1
lhs = mul(mq, v3)
rhs = add(mul(v5, w), [2*x for x in D])
bad = [i for i in range(N+1) if lhs[i] != rhs[i]]
print("A. (36) as printed: (-q;q)_inf v3 = v5 w + 2D to q^%d holds:" % N, not bad, "; first failing powers", bad[:5])
print("   lhs", [int(x) for x in lhs[:8]], " rhs", [int(x) for x in rhs[:8]])
okc = lhs == add(mul(v5, w), [-2*x for x in Ds])
print("A'. corrected (36): (-q;q)_inf v3 = v5 w - 2 sum_n q^{n(n+1)/2}/(q;q)_n sum_{m>=1} (-1)^m q^{m(m+1)/2+nm}/(q^{2n+2};q^2)_m, exactly to q^%d:" % N, okc)
print("A''. Agarwal (3.1) specialised: (-q;q)_inf v3 = (w - 1) v5 + 2T, exactly to q^%d:" % N, lhs == add(mul(add(w, one, -1), v5), T2))
print("   w begins", w[:16]); print("   v5 begins", v5[:16])
mp.dps = 30
V = 2*clsin(2, pi/3)
print("B. end of major arc: Re(W/z+nz)/sqrt(Vn) =", sqrt(2)/3 + mpf(1)/2, "(main term 1, additive error 1/2)")
for eps in [mpf('0.2'), mpf('0.1')]:  # q^400 truncation is negligible only here
    q = exp(-eps)
    ev = lambda a: sum(mpf(x)*q**i for i, x in enumerate(a))
    print("C. eps=%s: (-q;q)v3=%.6e  -2D'=%.6e  v5*w=%.6e  v5=%.3e  (-q;q)_inf=%.3e" % (eps, ev(lhs), -2*ev(Ds), ev(mul(v5, w)), ev(v5), ev(mq)))
