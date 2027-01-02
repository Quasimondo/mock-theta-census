# L36 item 4: Wang arXiv:2007.03664v2, Section 9 (pp. 37-38) as read on the page images: definitions, (9.1), (9.2), (9.7), (9.8)
# exactly (as power series to q^M), Theorems 9.1 and 9.2 (mod 2) to q^M.
M = 400
def mul(a, b):
    c = [0]*(M+1)
    for i, x in enumerate(a):
        if x:
            for j in range(M+1-i): c[i+j] += x*b[j]
    return c
def inv(a):  # a[0] = 1
    b = [0]*(M+1); b[0] = 1
    for n in range(1, M+1): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def prod_inf(step, start=1, sign=-1):  # prod_{k>=0} (1 + sign q^{start+step k})
    p = [0]*(M+1); p[0] = 1
    e = start
    while e <= M:
        p = [p[i] + (sign*p[i-e] if i >= e else 0) for i in range(M+1)]; e += step
    return p
def series_sum(terms):
    s = [0]*(M+1)
    for e, coef in terms:
        if 0 <= e <= M: s[e] += coef
    return s
def poch_series(n, first, step, sign):  # 1/prod_{i<n}(1 + sign q^{first+step i}), as series
    p = [0]*(M+1); p[0] = 1
    for i in range(n):
        e = first + step*i
        if e > M: break
        p = [p[k] + (sign*p[k-e] if k >= e else 0) for k in range(M+1)]
    return inv(p)
def hyp(numexp, n_range, first, step, sign, length, coefsign):
    s = [0]*(M+1)
    for n in n_range:
        e = numexp(n)
        if e > M: break
        t = poch_series(length(n), first, step, sign)
        c = coefsign(n)
        for k in range(M+1-e): s[e+k] += c*t[k]
    return s
phi = hyp(lambda n: n*(n+1)//2, range(0, 60), 1, 2, -1, lambda n: n+1, lambda n: 1)
psi = hyp(lambda n: n*(n+1)//2, range(1, 60), 1, 2, -1, lambda n: n, lambda n: 1)
X   = hyp(lambda n: n*n, range(0, 30), 1, 1, +1, lambda n: 2*n, lambda n: (-1)**n)
chi = hyp(lambda n: n*n, range(1, 30), 1, 1, +1, lambda n: 2*n-1, lambda n: (-1)**(n-1))
qq = prod_inf(1); q2 = prod_inf(2, 2)
pref19 = mul(q2, inv(mul(qq, qq)))      # (q^2;q^2)/(q;q)^2
pref97 = mul(qq, inv(mul(q2, q2)))      # (q;q)/(q^2;q^2)^2
def hecke(a1, b1, c1, a2, b2, c2, s2, lin, sq):  # sum_n sum_{|j|<=n} q^{a1} (1-q^{b1}) + s2*2 sum_n sum_{0<=j<=n} q^{a2}(1-q^{b2})
    t = []
    for n in range(0, 40):
        for jj in range(-n, n+1):
            e = a1(n) - sq*jj*jj; t += [(e, 1), (e + b1(n), -1)]
        for jj in range(0, n+1):
            e = a2(n) - sq*jj*jj - lin*jj; t += [(e, 2*s2), (e + b2(n), -2*s2)]
    return series_sum(t)
r91 = mul(pref19, hecke(lambda n: 5*n*n+2*n, lambda n: 6*n+3, 0, lambda n: 5*n*n+7*n+2, lambda n: 6*n+6, 0, -1, 1, 1))
r92 = mul(pref19, hecke(lambda n: 5*n*n+4*n+1, lambda n: 2*n+1, 0, lambda n: 5*n*n+9*n+4, lambda n: 2*n+2, 0, -1, 1, 1))
r97 = mul(pref97, hecke(lambda n: 10*n*n+2*n, lambda n: 16*n+8, 0, lambda n: 10*n*n+12*n+3, lambda n: 16*n+16, 0, +1, 2, 2))
r98 = mul(pref97, hecke(lambda n: 10*n*n+6*n+1, lambda n: 8*n+4, 0, lambda n: 10*n*n+16*n+6, lambda n: 8*n+8, 0, +1, 2, 2))
print('(9.1) exact to q^%d:' % M, r91 == phi); print('(9.2):', r92 == psi); print('(9.7):', r97 == X); print('(9.8):', r98 == chi)
sq = lambda x: x >= 0 and int(round(x**0.5))**2 == x
print('Thm 9.1 phi odd <=> n = 5k^2+2k:', all((phi[n] % 2 == 1) == any(5*k*k+2*k == n for k in range(-30, 31)) for n in range(M+1)))
print('Thm 9.1 psi odd <=> n = 5k^2+4k+1:', all((psi[n] % 2 == 1) == any(5*k*k+4*k+1 == n for k in range(-30, 31)) for n in range(M+1)))
print('  equivalently 5n+1, resp. 5n-1, a square:', all((phi[n] % 2 == 1) == sq(5*n+1) for n in range(M+1)), all((psi[n] % 2 == 1) == (n > 0 and sq(5*n-1)) for n in range(M+1)))
q20 = lambda a: prod_inf(20, a)
t95 = mul(mul(mul(q20(8), q20(12)), q20(20)), inv(mul(mul(qq, qq), qq)))
t96 = [0] + mul(mul(mul(q20(4), q20(16)), q20(20)), inv(mul(mul(qq, qq), qq)))[:M]
print('(9.5) mod 2:', all((X[n] - t95[n]) % 2 == 0 for n in range(M+1))); print('(9.6) mod 2:', all((chi[n] - t96[n]) % 2 == 0 for n in range(M+1)))
