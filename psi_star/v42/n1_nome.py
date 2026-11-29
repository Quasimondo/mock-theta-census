"""Addendum v42, later remarks (after reading Dixit-Kumar, arXiv:2411.06412, in full): the sign twist in the nome q = -r.
   Exact integer power series in q.  G(x) = sum x^m q^(m(m+1)/2)/(q^2;q^2)_m at x = 1, -1, q, -q.
   With r = -q, the series of v39-v41 are
     B1(r) = G(1),  A1(r) = G(-1),  A3(r) = G(q),  A2(r) = G(-q)          (the sign patterns of period 4 disappear)
     u(r) = sum (-1)^n q^(n(n+1)) (q;q^2)_n,   v(r) = sum (-1)^n q^(n(n+3)) (q;q^2)_n
     mu_+(r) = sum_n q^(n(n+1)/2) T_n,   mu_-(r) = sum_n (-1)^n q^(n(n+1)/2) T_n,   T_n = sum_(m <= n) q^m/(q^2;q^2)_m
   (1) these six statements, by substituting r = -q in the series of v41
   (2) mu_+ and sigma = mu_+/(q^2;q^2)_inf have positive coefficients (to the order computed)
   (3) the identity quoted in Dixit-Kumar, section 4.2, from Andrews (Ramanujan's "Lost" Notebook IV, eq. (1.8)):
         G(1) (-q;-q)_inf = sum q^(2n^2+n)/(-q^2;q^2)_n + 2 sum_(n >= 1) q^(n^2) (-q^2;q^2)_(n-1)
       and its reading:  the right side is the bilateral series  sum over all integers n of q^(2n^2+n)/(-q^2;q^2)_n
   (4) Dixit-Kumar, Corollary 1.8
   (5) the coefficients of G(1) (odd-even partitions) and Jang's asymptotic formula
Usage: python3 n1_nome.py [order]"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200

def mul(a, b):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                y = b[j]
                if y: c[i + j] += x*y
    return c
def inv(a):
    b = [0]*(N + 1); b[0] = 1
    for n in range(1, N + 1): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))
    return b
def mono(e, c=1):
    a = [0]*(N + 1)
    if 0 <= e <= N: a[e] = c
    return a
def add(a, b, s=1): return [x + s*y for x, y in zip(a, b)]
def neg(a): return [x if i % 2 == 0 else -x for i, x in enumerate(a)]          # a(q) -> a(-q)
one = mono(0)
IDEN = [one]                                 # 1/(q^2;q^2)_m
while len(IDEN) <= 60: IDEN.append(mul(IDEN[-1], inv(add(one, mono(2*len(IDEN)), -1))))
def prod(f):                                 # prod_{k >= 1} f(k), f(k) a series
    a = one; k = 1
    while k <= N: a = mul(a, f(k)); k += 1
    return a

def G(sign, lin):                            # sum sign^m q^(m(m+1)/2 + lin m)/(q^2;q^2)_m
    s = [0]*(N + 1); m = 0
    while m*(m + 1)//2 + lin*m <= N: s = add(s, mul(mono(m*(m + 1)//2 + lin*m), IDEN[m]), sign**m); m += 1
    return s
def old(eps, shift):                         # the series of v39-v41 in r: sum eps_m r^(m(m+shift)/2)/(r^2;r^2)_m
    s = [0]*(N + 1); m = 0
    while m*(m + shift)//2 <= N: s = add(s, mul(mono(m*(m + shift)//2), IDEN[m]), eps[m % 4]); m += 1
    return s
def uv(shift, sgn):                          # sum (-1)^n q^(n^2 + shift n) (sgn q; q^2)_n ... sgn = +1: (-q;q^2)_n (v39, in r); sgn = -1: (q;q^2)_n
    s = [0]*(N + 1); po = one; n = 0
    while n*n + shift*n <= N: s = add(s, mul(mono(n*n + shift*n), po), (-1)**n); po = mul(po, add(one, mono(2*n + 1), sgn)); n += 1
    return s
def single(eps, x):                          # sum_n eps_n q^(n(n+1)/2) sum_(m <= n) x^m q^m/(q^2;q^2)_m
    s = [0]*(N + 1); T = [0]*(N + 1); n = 0
    while n*(n + 1)//2 <= N: T = add(T, mul(mono(n), IDEN[n]), x**n); s = add(s, mul(mono(n*(n + 1)//2), T), eps[n % len(eps)]); n += 1
    return s

PP = (1, 1, -1, -1); PM = (1, -1, -1, 1)
print(f"exact integer power series up to q^{N}")
ok = (neg(old(PM, 1)) == G(1, 0), neg(old(PP, 1)) == G(-1, 0), neg(old(PP, 3)) == G(1, 1), neg(old(PM, 3)) == G(-1, 1))
print("(1) B1(-q) = G(1), A1(-q) = G(-1), A3(-q) = G(q), A2(-q) = G(-q):", ok)
print("    u(-q) = sum (-1)^n q^(n(n+1)) (q;q^2)_n, v(-q) likewise:", neg(uv(1, 1)) == uv(1, -1), neg(uv(3, 1)) == uv(3, -1))
mup = single((1,), 1); mum = single((1, -1), 1)
print("    mu_+(-q) = sum q^(n(n+1)/2) T_n:", neg(single(PM, -1)) == mup, ";  mu_-(-q) = sum (-1)^n q^(n(n+1)/2) T_n:", neg(single(PP, -1)) == mum)
print("    mu_+ = G(q) u + q G(1) v:", mup == add(mul(G(1, 1), uv(1, -1)), mul(mono(1), mul(G(1, 0), uv(3, -1)))),
      ";  mu_- = G(-q) u - q G(-1) v:", mum == add(mul(G(-1, 1), uv(1, -1)), mul(mono(1), mul(G(-1, 0), uv(3, -1))), -1))
eta2 = prod(lambda k: add(one, mono(2*k), -1)); sigma = mul(mup, inv(eta2))
print("(2) coefficients of mu_+ all positive:", all(x > 0 for x in mup), ";  of sigma:", all(x > 0 for x in sigma))
print("    mu_+:", mup[:40]); print("    mu_-:", mum[:40])
lhs = mul(G(1, 0), prod(lambda k: add(one, mono(k), -(-1)**k)))               # (-q;-q)_inf = prod (1 - (-q)^k)
a1 = [0]*(N + 1); po = one; n = 0
while 2*n*n + n <= N: a1 = add(a1, mul(mono(2*n*n + n), inv(po))); n += 1; po = mul(po, add(one, mono(2*n)))
a2 = [0]*(N + 1); po = one; n = 1
while n*n <= N: a2 = add(a2, mul(mono(n*n), po), 2); po = mul(po, add(one, mono(2*n))); n += 1
print("(3) G(1) (-q;-q)_inf = sum q^(2n^2+n)/(-q^2;q^2)_n + 2 sum_(n>=1) q^(n^2) (-q^2;q^2)_(n-1):", lhs == add(a1, a2))
b1 = [0]*(N + 1); b2 = [0]*(N + 1); po = one; m = 0
while 2*m*m + m <= N:
    b1 = add(b1, mul(mono(2*m*m + m), inv(po))); b2 = add(b2, mul(mono(2*m*m + 3*m + 1), inv(po))); m += 1; po = mul(po, add(one, mono(2*m)))
Gm = [0]*(N + 1); m = 0                                                         # sum q^(n(n-1)/2)/(q^2;q^2)_n
while m*(m - 1)//2 <= N: Gm = add(Gm, mul(mono(m*(m - 1)//2), IDEN[m])); m += 1
rhs = [0]*(N + 1); R = [0]*(N + 1); n = 1
while n*(n - 1)//2 <= N: R = add(R, IDEN[n - 1], (-1)**(n - 1)); rhs = add(rhs, mul(mono(n*(n - 1)//2), R), -2*(-1)**n); n += 1
print("(4) Dixit-Kumar, Corollary 1.8:", add(mul(b1, Gm), mul(b2, G(1, 0)), -1) == rhs)
print("(5) G(1) = sum q^(m(m+1)/2)/(q^2;q^2)_m, the generating function of odd-even partitions (Andrews; Jang, arXiv:1703.01837):", G(1, 0)[:30])
import math
g = G(1, 0)
print("    OE(n) against Jang's asymptotic formula e^(pi sqrt(n/5))/(2 sqrt(5) n^(3/4)), ratio at n = 50, 100, 150, 200:",
      [round(g[n]/(math.exp(math.pi*math.sqrt(n/5))/(2*math.sqrt(5)*n**0.75)), 4) for n in (50, 100, 150, 200) if n <= N])
