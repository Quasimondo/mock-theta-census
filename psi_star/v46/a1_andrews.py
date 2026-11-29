"""Addendum v46: Ramanujan's four identities for O(q) = sum q^(m(m+1)/2)/(q^2;q^2)_m from
   G. E. Andrews, Ramanujan's "Lost" Notebook IV, Adv. Math. 53 (1984) 55-74, as exact integer power series.
   v1(q) = sum q^(m(m+1)/2)/(-q^2;q^2)_m,  theta4 = (q;q)_inf/(-q;q)_inf = sum (-1)^n q^(n^2),
   S(q) = sum (-1)^n q^(n(n+1)/2)/(-q;q)_n^2,  P(q) = sum_(n>=1) (-1)^(n-1) q^(2n^2)/(-q;q^2)_(2n).
   (1.8)   (-q;-q)_inf O(q) = sum q^(2n^2+n)/(-q^2;q^2)_n + 2 sum_(n>=1) q^(n^2) (-q^2;q^2)_(n-1)
   (1.9)   (q^4;q^4)_inf O(q) = sum_(n>=1) q^(2n^2-n)/(-q;q^2)_n + sum_(n>=0) q^(n^2+n) (-q;q^2)_n
           (the left side with the denominators (q^2;q^2)_m, as in the last line of Andrews' proof; see the addendum)
   (1.10)  theta4 O + S = 2 v1(-q)
   (1.11)  theta4 O - S = -4 P
   hence   theta4(q) O(q) = v1(-q) - 2 P(q)
   and the growth of the coefficients of v1, P and theta4 O:  log|.|/sqrt(n).
Usage: python3 a1_andrews.py [order]"""
import sys, math
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000

def mul(a, b):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                y = b[j]
                if y: c[i + j] += x*y
    return c
def add(a, b, s=1): return [x + s*y for x, y in zip(a, b)]
def shift(a, k): return ([0]*k + a)[:N + 1]
def divide(a, k, sign):                      # a/(1 + sign q^k)
    a = a[:]
    for i in range(k, N + 1): a[i] -= sign*a[i - k]
    return a
def times(a, k, sign): return add(a, shift(a, k), sign)      # a (1 + sign q^k)
def neg(a): return [x if i % 2 == 0 else -x for i, x in enumerate(a)]   # a(-q)
one = [1] + [0]*N
def nahm(sign):                              # sum q^(m(m+1)/2)/(-sign q^2; q^2)_m
    tot = [0]*(N + 1); cur = one[:]; m = 0
    while m*(m + 1)//2 <= N:
        tot = add(tot, shift(cur, m*(m + 1)//2)); m += 1; cur = divide(cur, 2*m, sign)
    return tot
O = nahm(-1); v1 = nahm(+1)
theta4 = [0]*(N + 1); n = 0
while n*n <= N: theta4[n*n] += (1 if n == 0 else 2)*(-1)**n; n += 1
P = [0]*(N + 1); cur = one[:]; n = 1
while 2*n*n <= N:
    cur = divide(divide(cur, 4*n - 3, +1), 4*n - 1, +1); P = add(P, shift(cur, 2*n*n), (-1)**(n - 1)); n += 1
S = [0]*(N + 1); cur = one[:]; n = 0
while n*(n + 1)//2 <= N:
    S = add(S, shift(cur, n*(n + 1)//2), (-1)**n); n += 1; cur = divide(divide(cur, n, +1), n, +1)
prod = lambda step, sgn: __import__("functools").reduce(lambda a, k: times(a, k, sgn(k)), range(step, N + 1, step), one[:])
eta_m = prod(1, lambda k: -(-1)**k)          # (-q;-q)_inf = prod (1 - (-q)^k)
e4 = prod(4, lambda k: -1)
r8 = [0]*(N + 1); cur = one[:]; n = 0        # sum q^(2n^2+n)/(-q^2;q^2)_n
while 2*n*n + n <= N: r8 = add(r8, shift(cur, 2*n*n + n)); n += 1; cur = divide(cur, 2*n, +1)
cur = one[:]; n = 1                          # 2 sum_(n>=1) q^(n^2) (-q^2;q^2)_(n-1)
while n*n <= N: r8 = add(r8, shift(cur, n*n), 2); cur = times(cur, 2*n, +1); n += 1
r9 = [0]*(N + 1); cur = one[:]; n = 1
while 2*n*n - n <= N: cur = divide(cur, 2*n - 1, +1); r9 = add(r9, shift(cur, 2*n*n - n)); n += 1
cur = one[:]; n = 0
while n*n + n <= N: r9 = add(r9, shift(cur, n*n + n)); cur = times(cur, 2*n + 1, +1); n += 1
tO = mul(theta4, O)
print(f"exact integer power series up to q^{N}")
print("(1.8):", mul(eta_m, O) == r8, ";  (1.9) with (q^2;q^2)_m on the left:", mul(e4, O) == r9, ";  (1.9) with (-q^2;q^2)_m on the left:", mul(e4, v1) == r9)
print("(1.10):", add(tO, S) == [2*x for x in neg(v1)], ";  (1.11):", add(tO, S, -1) == [-4*x for x in P], ";  theta4 O = v1(-q) - 2 P:", tO == add(neg(v1), P, -2))
print("V1(n), n = 0..24:", v1[:25])
print("growth, log|a(n)|/sqrt(n) at n = N/4, N/2, N (max over n-1, n):   sqrt(Cl2) = 1.0075, sqrt(Cl2)/2 = 0.5037, pi/sqrt(5) = 1.4050")
lg = lambda a, n: round(max(math.log(abs(a[m]) or 1)/math.sqrt(m) for m in (n - 1, n)), 4)
for nm, a in (("OE", O), ("v1", v1), ("P", P), ("theta4 O", tO)):
    print(f"   {nm:9s}", [lg(a, n) for n in (N//4, N//2, N)])
