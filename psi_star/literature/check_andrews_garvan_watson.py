"""L9 question 6: Andrews-Garvan, Adv. Math. 73 (1989), p. 244-245, (2.1)-(2.10) and Watson's identities (2.12)R-(2.21)R
with (2.22)-(2.25), read from the page images; tested literally as printed (power series to q^N, exact integers).
Also the forms used in docs/addendum-v30.md section 1: (A0), (A1), (R1), (R2)."""
N = 150
Z = lambda: [0]*(N+1)
def mul(a, b):
    c = Z()
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
def inv(a):
    assert a[0] == 1
    b = Z(); b[0] = 1
    for n in range(1, N+1): b[n] = -sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def poch(c, s, step, m):  # prod_{j<m} (1 - c q^{s+step j})
    r = Z(); r[0] = 1
    for j in range(m):
        e = s+step*j
        if e > N: break
        f = Z(); f[0] = 1; f[e] -= c; r = mul(r, f)
    return r
def ssum(term, nmin=0):
    r = Z()
    for n in range(nmin, N+1):
        e, num, den = term(n)
        if e > N: break
        t = mul(num, inv(den))
        for i in range(N+1-e): r[e+i] += t[i]
    return r
one = Z(); one[0] = 1
def sub(a, k, sign=1):  # a(sign q^k)
    r = Z()
    for i, x in enumerate(a):
        if i*k <= N: r[i*k] += x*sign**i
    return r
def shift(a, k):  # q^k a, k may be negative if a vanishes below
    r = Z()
    for i, x in enumerate(a):
        if x and 0 <= i+k <= N: r[i+k] += x
        elif x and i+k < 0: raise ValueError("negative power")
    return r
add = lambda *xs: [sum(t) for t in zip(*xs)]
sc = lambda c, a: [c*x for x in a]
f0 = ssum(lambda n: (n*n, one, poch(-1, 1, 1, n)))                      # (2.1)
phi0 = ssum(lambda n: (n*n, poch(-1, 1, 2, n), one))                   # (2.2)
psi0 = ssum(lambda n: (n*(n+1)//2, poch(-1, 1, 1, n-1), one), 1)       # (2.3)
F0 = ssum(lambda n: (2*n*n, one, poch(1, 1, 2, n)))                    # (2.4)
chi0 = ssum(lambda n: (n, one, poch(1, n+1, 1, n)))                    # (2.5), first form
chi0b = add(one, ssum(lambda n: (2*n+1, one, poch(1, n+1, 1, n+1))))   # (2.5), second form
f1 = ssum(lambda n: (n*n+n, one, poch(-1, 1, 1, n)))                   # (2.6)
phi1 = ssum(lambda n: (n*n, poch(-1, 1, 2, n-1), one), 1)              # (2.7)
psi1 = ssum(lambda n: (n*(n+1)//2, poch(-1, 1, 1, n), one))            # (2.8)
F1 = ssum(lambda n: (2*n*(n+1), one, poch(1, 1, 2, n+1)))              # (2.9)
chi1 = ssum(lambda n: (n, one, poch(1, n+1, 1, n+1)))                  # (2.10)
th4 = mul(poch(1, 1, 1, N+1), inv(poch(-1, 1, 1, N+1)))                # (2.22), product form
th4s = Z()
for n in range(-13, 14):
    if n*n <= N: th4s[n*n] += (-1)**n
psi = mul(poch(1, 2, 2, N+1), inv(poch(1, 1, 2, N+1)))                 # (2.23), read with (q^2;q^2)_inf/(q;q^2)_inf
psis = Z()
for n in range(0, 20):
    if n*(n+1)//2 <= N: psis[n*(n+1)//2] += 1
G = ssum(lambda n: (n*n, one, poch(1, 1, 1, n)))                       # (2.24)
H = ssum(lambda n: (n*n+n, one, poch(1, 1, 1, n)))                     # (2.25)
Gp = inv(mul(poch(1, 1, 5, N+1), poch(1, 4, 5, N+1))); Hp = inv(mul(poch(1, 2, 5, N+1), poch(1, 3, 5, N+1)))
m = lambda a: sub(a, 1, -1)   # a(-q)
checks = {
 "(2.5) two forms": (chi0, chi0b),
 "(2.22) sum = product": (th4s, th4), "(2.23) sum = product (with _inf)": (psis, psi),
 "(2.24), (2.25) sum = product": (G+H, Gp+Hp),
 "(2.12)R": (add(m(phi0), chi0), sc(2, F0)),
 "(2.13)R": (add(m(f0), sc(2, sub(F0, 2)), sc(-2, one)), mul(th4, G)),
 "(2.14)R": (add(sub(phi0, 2, -1), m(psi0)), mul(th4, G)),
 "(2.15)R": (add(sc(2, sub(phi0, 2, -1)), sc(-1, f0)), mul(th4, G)),
 "(2.16)R": (add(psi0, sc(-1, sub(F0, 2)), one), shift(mul(sub(psi, 2), sub(H, 4)), 1)),
 "(2.17)R": (add(chi1, sc(-1, shift(m(phi1), -1))), sc(2, F1)),
 "(2.18)R": (add(m(f1), sc(-2, shift(sub(F1, 2), 1))), mul(th4, H)),
 "(2.19)R": (add(shift(sub(phi1, 2, -1), -1), m(psi1)), mul(th4, H)),
 "(2.20)R": (add(sc(2, shift(sub(phi1, 2, -1), -1)), f1), mul(th4, H)),
 "(2.21)R": (add(psi1, sc(-1, shift(sub(F1, 2), 1))), mul(sub(psi, 2), sub(G, 4))),
 # forms of addendum-v30 section 1 (q -> -q in (2.13)-(2.14), (2.18)-(2.19))
 "v30 (A0)": (add(f0, sc(2, sub(F0, 2)), sc(-2, one)), add(sub(phi0, 2, -1), psi0)),
 "v30 (A1)": (add(f1, sc(2, shift(sub(F1, 2), 1))), add(psi1, sc(-1, shift(sub(phi1, 2, -1), -1)))),
 "v24 (R1)": (chi0, add(sc(2, F0), sc(-1, m(phi0)))),
 "v24 (R2)": (shift(chi1, 1), add(shift(sc(2, F1), 1), m(phi1))),
}
ok = True
M = N-5  # the q^{-1} shifts lose the top coefficient
for k, (l, r) in checks.items():
    good = l[:M] == r[:M]; ok &= good
    print(f"{k}: {'holds' if good else 'FAILS'} to q^{M-1}")
print("PASS" if ok else "FAIL")
