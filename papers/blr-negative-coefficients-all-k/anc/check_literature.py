"""Two statements from the literature that the paper quotes, checked as read (23 Dec 2026).

1. Theorem 5 of S. O. Warnaar, The Andrews-Gordon identities and q-multinomial coefficients
   (arXiv:q-alg/9601012; Comm. Math. Phys. 184 (1997) 203-232), read from the page image of page 4 of the preprint:
   the generating function G_{k,i,i';L} of the partitions n = sum_{j=1}^{L-1} j f_j with f_1 <= i-1,
   f_{L-1} <= i'-1, f_j + f_{j+1} <= k equals the fermionic sum (1.11) with the (m, n)-system (1.12).
2. (1.3) of Bringmann-Lovejoy-Rolen (arXiv:1603.01783v3):
   H_n(k, l; b; 1/q) = q^{(k-1) b n - (k-1) n (n+1)} G_{k-1, l, k; 2n-b+1}(q).
The helper functions (series, Gaussian polynomials, H_n) are taken from verify_paper.py in this folder.
Usage: python3 check_literature.py
"""
import sys, os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_paper.py")).read()
pre = src[:src.index("fails = 0")].replace("KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3", "KMAX = 3").replace("N = int(sys.argv[2]) if len(sys.argv) > 2 else 60", "N = 10**9")
exec(pre)
BIG = 10**9
def G_brute(k, i, ip, L):
    """partitions n = sum_{j=1}^{L-1} j f_j, f_1 <= i-1, f_{L-1} <= ip-1, f_j + f_{j+1} <= k"""
    if L < 2: return None
    state = {}
    for f in range(0, min(k, i - 1) + 1):
        state[f] = {f * 1: 1}
    for j in range(2, L):
        new = {}
        for f in range(0, k + 1):
            acc = {}
            for g, pol in state.items():
                if f + g <= k:
                    acc = add(acc, mul(pol, mono(j * f), top=BIG))
            if acc: new[f] = acc
        state = new
    tot = {}
    for f, pol in state.items():
        if f <= ip - 1: tot = add(tot, pol)
    return tot
def G_fermi(k, i, ip, L):
    tot = {}
    import itertools
    bound = (L * k) // 2 + 2
    for n in itertools.product(range(0, bound + 1), repeat=k):
        Ns = [sum(n[j:]) for j in range(k)]
        if Ns[0] > bound: continue
        t = mono(sum(x * x for x in Ns) + sum(Ns[i - 1:]))
        okk = True
        for j in range(1, k + 1):
            mj = j * (L - 2) + min(j, i - 1) + min(j, ip - 1) - 2 * sum(min(j, l) * n[l - 1] for l in range(1, k + 1))
            if mj < 0: okk = False; break
            t = mul(t, qbin(n[j - 1] + mj, n[j - 1]), top=BIG)
        if okk: tot = add(tot, t)
    return tot
ok, cnt = True, 0
for k in (1, 2, 3):
    for i in range(1, k + 2):
        for ip in range(1, k + 2):
            for L in range(2, 8):
                if k * L < 2 * k - i - ip + 2: continue
                ok &= (G_brute(k, i, ip, L) == G_fermi(k, i, ip, L)); cnt += 1
print(("PASS  " if ok else "FAIL  ") + "Warnaar, Theorem 5, k <= 3, L <= 7  (%d cases)" % cnt); bad = not ok
ok, cnt = True, 0
for k in (2, 3, 4):
    for l in range(1, k + 1):
        for b in (0, 1):
            for n in range(1, 5):
                L = 2 * n - b + 1
                if L < 2: continue
                Hinv = {-e: v for e, v in H(k, l, b, n).items()}
                rhs = {e + (k - 1) * b * n - (k - 1) * n * (n + 1): v for e, v in G_brute(k - 1, l, k, L).items()}
                ok &= (Hinv == rhs); cnt += 1
print(("PASS  " if ok else "FAIL  ") + "Bringmann-Lovejoy-Rolen (1.3): H_n at 1/q, k = 2, 3, 4, n <= 4  (%d cases)" % cnt)
sys.exit(1 if (bad or not ok) else 0)
