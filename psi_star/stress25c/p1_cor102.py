# 25c: v238 Corollary 102, exactly modulo primes p = 1 mod 3m (all primitive roots q, all x with x^{3k} = 1 resp.
# x^m = 1, random x for (3.1)); and the misprint of Jang-Loebrich Conjecture 2.8 (q in place of q^j), which must fail
# for k >= 2. Own code (field arithmetic in F_p).
import random
from p1_g3 import primes_1_mod, prim_roots_of_unity, four_functions
random.seed(25)

def inv(a, p): return pow(a % p, p - 2, p)
def poch(a, q, n, p):
    r = 1
    for i in range(n): r = r * (1 - a * pow(q, i, p)) % p
    return r

def lhs31(k, q, x, p, misprint=False):
    s = 0
    for j in range(1, k + 1):
        qj = q if misprint else pow(q, j, p)
        s += (-1)**j * pow(x, 3 * j - 2, p) * inv(pow(q, (3 * j + 1) * j // 2, p), p) * (qj * (1 + pow(x, 3 * k, p) * pow(q, k, p)) + x * (1 + pow(x, 3 * k, p) * pow(q, 2 * k, p)))
    return s % p * inv(1 - pow(x, 3 * k, p) + pow(x, 6 * k, p), p) % p

def tail(m, q, x, p):
    xi = inv(x, p)
    return (-xi + xi * xi * sum(poch(q * xi, q, j - 1, p) * poch(x, q, j, p) * pow(q, j, p) for j in range(1, m + 1))) % p

bad31 = bad32 = bad33 = 0; mis_fail = {}; n31 = n32 = n33 = 0
for k in range(1, 9):
    m = 3 * k
    for p in primes_1_mod(m, 2):
        for q in prim_roots_of_unity(m, p):
            for _ in range(10):
                x = random.randrange(2, p - 1)
                try:
                    G = four_functions(m, q, x, p)[0]
                    if lhs31(k, q, x, p) != G: bad31 += 1
                    n31 += 1
                except ZeroDivisionError: pass
            roots = [pow(r, e, p) for r in prim_roots_of_unity(m, p)[:1] for e in range(m)]   # all x with x^{3k} = 1
            for x in roots:
                t = tail(m, q, x, p)
                if lhs31(k, q, x, p) != t: bad32 += 1
                if lhs31(k, q, x, p, misprint=True) != t: mis_fail[k] = mis_fail.get(k, 0) + 1
                n32 += 1
for m in range(1, 25):
    for p in primes_1_mod(m, 2):
        for q in prim_roots_of_unity(m, p):
            for x in [pow(prim_roots_of_unity(m, p)[0], e, p) for e in range(m)]:
                left = inv(2, p) * sum((-1)**j * pow(x, 3 * j - 2, p) * inv(pow(q, (3 * j + 1) * j // 2, p), p) * (pow(q, j, p) + x) for j in range(1, m + 1)) % p
                if left != tail(m, q, x, p): bad33 += 1
                n33 += 1
print("Corollary 102 (a), (3.1) = G_{3k} at random x, k <= 8: %d cases, %d failures" % (n31, bad31))
print("Corollary 102 (b), (3.2) at every x with x^{3k} = 1, k <= 8: %d cases, %d failures; the misprinted form (q for q^j) fails in %s cases by k (k = 1 must give none)"
      % (n32, bad32, dict(sorted(mis_fail.items()))))
print("(3.3) at every x with x^m = 1, m <= 24: %d cases, %d failures" % (n33, bad33))
