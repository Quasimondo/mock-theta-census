"""L9 question 5: (S1)-(S6) of docs/addendum-v24.md section 4 against Slater's list as printed in Sills,
An Invitation to the Rogers-Ramanujan Identities (2018), Appendix A, read from the page images (book pp. 174, 186):
 (A.45) S.20, (A.44) S.16, (A.158) S.79, (A.161) S.94, (A.159) S.99, (A.162) S.96; chi(q) = (-q;q^2)_inf (book p. 169).
Power series to q^N, exact integers. The right sides are taken in Sills' form chi(.)G(.) or G(.)/chi(.)."""
N = 200
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
def inv(a):
    b = [0]*(N+1); b[0] = 1
    for n in range(1, N+1): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def poch(c, s, step, m):  # prod_{j<m} (1 - c q^{s+step j}), c = +-1
    r = [1]+[0]*N
    for j in range(m):
        e = s+step*j
        if e > N: break
        f = [1]+[0]*N; f[e] -= c; r = mul(r, f)
    return r
def subst(a, k, sign=1):  # a(sign*q^k)
    r = [0]*(N+1)
    for i, x in enumerate(a):
        if i*k <= N: r[i*k] += x*(sign**i)
    return r
def series(term):  # sum over n of term(n) = (exponent, denominator series)
    r = [0]*(N+1)
    for n in range(N+1):
        e, den = term(n)
        if e > N: break
        t = inv(den); 
        for i in range(N+1-e): r[e+i] += t[i]
    return r
INF = N+1
G = series(lambda n: (n*n, poch(1, 1, 1, n)))
H = series(lambda n: (n*n+n, poch(1, 1, 1, n)))
def chi_of(k, sign):  # chi(sign*q^k) = (-sign q^k; q^{2k})_inf
    return poch(-sign, k, 2*k, INF)
cases = {
 "S.20 (A.45)": (series(lambda n: (n*n, poch(1, 4, 4, n))), mul(chi_of(2, -1), G)),
 "S.16 (A.44)": (series(lambda n: (n*n+2*n, poch(1, 4, 4, n))), mul(chi_of(2, -1), H)),
 "S.79 (A.158)": (series(lambda n: (n*n, poch(1, 1, 1, 2*n))), mul(subst(G, 4), inv(chi_of(1, -1)))),
 "S.94 (A.161)": (series(lambda n: (n*n+n, poch(1, 1, 1, 2*n+1))), mul(subst(H, 1, -1), inv(chi_of(1, -1)))),
 "S.99 (A.159)": (series(lambda n: (n*n+n, poch(1, 1, 1, 2*n))), mul(subst(G, 1, -1), inv(chi_of(1, -1)))),
 "S.96 (A.162)": (series(lambda n: (n*n+2*n, poch(1, 1, 1, 2*n+1))), mul(subst(H, 4), inv(chi_of(1, -1)))),
}
ok = True
for k, (l, r) in cases.items():
    good = l == r; ok &= good
    print(f"{k}: {'equal' if good else 'DIFFER'} to q^{N}")
print("PASS" if ok else "FAIL")
