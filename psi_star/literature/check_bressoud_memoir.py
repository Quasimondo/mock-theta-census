"""Bressoud, Mem. AMS 227 (1980), (3.2), (3.3), (3.5), read from the page images (pp. 15-16).
Power series check to q^N."""
import itertools
N = 26
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j] += x*b[j]
    return c
def inv_poch(step, start, m):  # 1/(q^start; q^step)_m as series
    s = [1]+[0]*N
    for t in range(m):
        e = start+step*t
        g = [1 if i % e == 0 else 0 for i in range(N+1)] if e > 0 else None
        s = mul(s, g)
    return s
def prod_excl(mod, excl):
    s = [1]+[0]*N
    for n in range(1, N+1):
        if n % mod in excl: continue
        s = mul(s, [1 if i % n == 0 else 0 for i in range(N+1)])
    return s
def lhs(k, r, sign, qq2):
    tot = [0]*(N+1)
    for ms in itertools.product(range(N+1), repeat=k-1):
        M = [sum(ms[i:]) for i in range(k-1)]
        e = sum(x*x for x in M) + sign*sum(M[r-1:] if sign > 0 else M[:r-1])
        if e > N or e < 0: continue
        t = [0]*(N+1); t[e] = 1
        for i, m in enumerate(ms):
            last = (i == k-2) and qq2
            t = mul(t, inv_poch(2 if last else 1, 2 if last else 1, m))
        for i in range(N+1): tot[i] += t[i]
    return tot
def rhs(mod, classes):
    d = [0]*(N+1)
    for m in classes:
        m %= mod
        d = [x+y for x, y in zip(d, prod_excl(mod, {0, m, (-m) % mod}))]
    return d
# Results (23 Dec 2026, N = 26, 2 <= k <= 4, 1 <= r <= k):
#  (3.2) as printed: all pass.
#  (3.3) as printed, n != 0, +-(k-r+i) (mod 2k+1), i = 0..r-1: fails in every case;
#        with +-(k-r+1+i) it passes in every case (k = 2, r = 1 by hand:
#        sum q^{n^2}/(q)_n = 1/(q,q^4;q^5), excluded classes +-2, not +-1).
#  (3.5) as printed: passes for even r, fails for odd r; no shift of the class fixes the odd r.
ok = True
for k in range(2, 5):
    for r in range(1, k+1):
        a = lhs(k, r, +1, False) == rhs(2*k+1, [r])
        c = lhs(k, r, -1, False)
        c_pr = c == rhs(2*k+1, [k-r+i for i in range(r)])
        c_fx = c == rhs(2*k+1, [k-r+1+i for i in range(r)])
        e = lhs(k, r, -1, True) == rhs(2*k, [k-r+1+2*i for i in range(r)])
        print(f"k={k} r={r}  (3.2) {a}  (3.3) printed {c_pr} corrected {c_fx}  (3.5) printed {e}")
        ok &= a and (not c_pr) and c_fx and (e == (r % 2 == 0))
print("AS RECORDED" if ok else "DIFFERS FROM THE RECORD")
