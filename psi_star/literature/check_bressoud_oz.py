"""Bressoud, 'In the land of OZ' (IMA Vol. 18, 1989, pp. 45-55), read from the page images.
Checks: (OZ); Theorem 1; Lemma 3 as printed and as corrected by Berkovich-Paule II
(arXiv:math/0104053, Remark after (2.22)): n_i -> i*n - max(0, i-(a-1)).
c_{a,k}(n_1..n_k; j) = sum_{m1>=...>=mk>=0, M_k=j} q^{m1^2+..+mk^2 + m_a+..+m_k} prod_i [n_i - M_{i-1} - M_{i+1}; m_i - m_{i+1}],
M_0 = 0, M_i = m_1+..+m_i, m_{k+1} = 0, M_{k+1} = M_k = j (p. 45, (1.2))."""
import sys, itertools
from sympy import symbols, expand, Poly, prod, cancel
q = symbols('q')
def gauss(n, j):
    if j < 0 or n < 0 or j > n: return 0
    return cancel(prod([(1-q**(n-j+i))/(1-q**i) for i in range(1, j+1)]))
def comps(j, k):  # m1>=...>=mk>=0 with sum j
    def rec(rem, kk, mx):
        if kk == 0:
            if rem == 0: yield ()
            return
        for m in range(min(rem, mx), -1, -1):
            for t in rec(rem-m, kk-1, m): yield (m,)+t
    return rec(j, k, j)
def c(a, k, ns, j):
    tot = 0
    for ms in comps(j, k):
        m = list(ms)+[0]
        M = [0]+[sum(ms[:i]) for i in range(1, k+1)]+[j]
        e = sum(x*x for x in ms)+sum(ms[a-1:k])
        t = q**e
        for i in range(1, k+1):
            g = gauss(ns[i-1]-M[i-1]-M[i+1], m[i-1]-m[i])
            if g == 0: t = 0; break
            t *= g
        tot += t
    return expand(tot)
def parts_gf(j, maxpart, a, k):  # partitions with exactly j parts, parts in 1..maxpart, f1<=a-1, f_i+f_{i+1}<=k
    tot = 0
    for p in itertools.combinations_with_replacement(range(1, maxpart+1), j):
        f = [p.count(i) for i in range(0, maxpart+2)]
        if f[1] > a-1: continue
        if any(f[i]+f[i+1] > k for i in range(1, maxpart+1)): continue
        tot += q**sum(p)
    return expand(tot)
part = sys.argv[1] if len(sys.argv) > 1 else 'all'
ok = True
if part in ('oz', 'all'):
    cnt = 0
    for j in range(1, 5):
        for n in range(0, 6):
            lhs = expand(gauss(n+j, j))
            rhs = expand(q**(-j)*c(j+1, j, [i*(n+2) for i in range(1, j+1)], j))
            ok &= expand(lhs-rhs) == 0; cnt += 1
    print('(OZ) = Theorem 1, j<=4, n<=5:', ok, cnt, 'cases')
if part in ('lemma3', 'all'):
    pr = co = tot = 0
    for k in range(1, 4):
        for a in range(1, k+2):
            for j in range(1, 5):
                for n in range(1, 6):
                    br = parts_gf(j, n-1, a, k)
                    p1 = expand(c(a, k, [i*n for i in range(1, k+1)], j)) == br
                    p2 = expand(c(a, k, [i*n-max(0, i-(a-1)) for i in range(1, k+1)], j)) == br
                    pr += p1; co += p2; tot += 1
                    if a == k+1: ok &= p1
                    ok &= p2
    print(f'Lemma 3: printed holds in {pr}/{tot}, BP-corrected in {co}/{tot} (k<=3, j<=4, n<=5)')
print('PASS' if ok else 'FAIL')
