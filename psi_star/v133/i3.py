"""Checks for docs/addendum-v133.md (Theorem 128: the Bailey pair I(3) for all n).  Exact arithmetic.

 1. the six-term identity (E_n): (Q^n + Q^-n - 1/r) alpha_n = 2 alpha'_n - (1/r) alpha''_n, n = 1..2000 (sparse Laurent polynomials in r);
 2. the shift relation (1-Q^(2n-1))(1-Q^(2n)) B_(n-1)(g) = sum_j g_j (1 - Q^n (Q^j + Q^-j) + Q^(2n)) [2n; n-j] on a random sequence, n = 1..10;
 3. the statement itself, B_n(alpha) = (-r;Q)_n, n = 0..30, with alpha in the one-line form.
Run time: a few seconds.  python3 i3.py > run_log.txt
"""
import random
from collections import Counter
from flint import fmpz_poly
s = lambda m: 1 if (m // 2) % 2 == 0 else -1
ok = True
def rep(name, val):
    global ok; ok = ok and bool(val); print("%-100s %s" % (name, "true" if val else "FALSE"))
# 1. sparse
def P(*terms):
    c = Counter()
    for co, e in terms: c[e] += co
    return {e: v for e, v in c.items() if v}
def mul(p, terms): return P(*[(v * co, e + d) for e, v in p.items() for co, d in terms])
def add(*ps): return P(*[(v, e) for p in ps for e, v in p.items()])
a0 = lambda n: P((s(n), n*(3*n - 1)//2), (-s(n - 1), n*(3*n + 1)//2))
a1 = lambda n: P((s(n), 3*n*(n + 1)//2), (-s(n - 1), 3*n*(n - 1)//2))
def u(m):
    a, b, c = (3*m*m + 7*m + 4)//2, (3*m*m + 9*m + 8)//2, (3*m*m + 11*m + 10)//2
    return P((s(m), a), (-s(m), c), (-s(m + 1), b))
a2 = lambda n: add(u(n - 2), mul(u(n - 1), [(-1, 0)]))
rep("(E_n) for n = 1..2000", all(mul(a0(n), [(1, 2*n), (1, -2*n), (-1, -1)]) == add(mul(a1(n), [(2, 0)]), mul(a2(n), [(-1, -1)])) for n in range(1, 2001)))
# 2., 3. dense
r = fmpz_poly([0, 1])
def qp(a, n):
    p = fmpz_poly([1])
    for i in range(n): p = p * (1 - a * r**(2 * i))
    return p
Qp = lambda n: qp(r * r, n)
def binom(n, j):
    q, rem = divmod(Qp(2 * n), Qp(n - j) * Qp(n + j)); assert rem == 0; return q
random.seed(2)
g = [fmpz_poly([random.randint(-3, 3) for _ in range(5)]) for _ in range(11)]
def shift_ok(n):                                   # both sides multiplied by Q^n so that Q^-j stays a polynomial
    L = r**(2*n) * (1 - r**(4*n - 2)) * (1 - r**(4*n)) * sum((g[j] * binom(n - 1, j) for j in range(n)), fmpz_poly([0]))
    R = sum((g[j] * r**(2*(n - j)) * (r**(2*j) - r**(2*n) * (r**(4*j) + 1) + r**(4*n + 2*j)) * binom(n, j) for j in range(n + 1)), fmpz_poly([0]))
    return L == R
rep("the shift relation on a random sequence, n = 1..10", all(shift_ok(n) for n in range(1, 11)))
def alpha(n): return fmpz_poly([1]) if n == 0 else s(n) * r**(n*(3*n - 1)//2) - s(n - 1) * r**(n*(3*n + 1)//2)
rep("B_n(alpha) = (-r;Q)_n, n = 0..30", all(sum((alpha(j) * binom(n, j) for j in range(n + 1)), fmpz_poly([0])) == qp(-r, n) for n in range(31)))
print("\nALL CHECKS PASS" if ok else "\nSOME CHECK FAILED")
