"""Checks for Section 5 of the paper (the collapse). Exact; Laurent polynomials in Q^{1/4} as dicts
(4 * exponent) -> integer.

1. Lemma 5.1: the recurrence, X_L(0, s) = 0 and X_0(r, s) = delta for the finitized characters.
2. Lemma 5.2: Y_L(r, rho) (paths with a tail) = Q^{(r-rho)(r-rho+1)/4} X_L(r, rho), by enumeration of the paths.
3. Lemma 5.5 (the tuples are paths): Phi_{k-1}(mu, N) for b = 0, 1 against the sums over the paths in [1, k].
4. Proposition 5.6 (the collapse): N^{(b)}_l(s, kappa) from the tuples against the bilinear forms.
Usage: python3 verify_collapse.py [kmax]
"""
import sys, itertools
from functools import lru_cache
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4

def add(a, b, s=1):
    c = dict(a)
    for e, v in b.items():
        w = c.get(e, 0) + s * v
        if w: c[e] = w
        else: c.pop(e, None)
    return c
def mul(a, b):
    c = {}
    for e, v in a.items():
        for f, w in b.items(): c[e + f] = c.get(e + f, 0) + v * w
    return {e: v for e, v in c.items() if v}
def sh(a, d4): return {e + d4: v for e, v in a.items()}      # multiply by Q^{d4/4}
def inv(a): return {-e: v for e, v in a.items()}
@lru_cache(None)
def _qb(A, B):
    if B < 0 or B > A: return ()
    if B == 0 or B == A: return ((0, 1),)
    d = dict(_qb(A - 1, B - 1))
    for e, v in _qb(A - 1, B): d[e + 4 * B] = d.get(e + 4 * B, 0) + v
    return tuple(sorted(d.items()))
def qb(A, B): return dict(_qb(A, B))
def X(k, L, r, s):
    out = {}
    if (L - r + s) % 2: return out
    for j in range(-L - 2, L + 3):
        out = add(out, sh(qb(L, (L - r + s) // 2 - (k + 1) * j), 4 * j * (k * (k + 1) * j + (k + 1) * r - k * s)))
        out = add(out, sh(qb(L, (L - r - s) // 2 - (k + 1) * j), 4 * (k * j + r) * ((k + 1) * j + s)), -1)
    return out
fails = 0
def report(name, ok, n):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + "  (" + str(n) + ")")
    if not ok: fails += 1

# 1 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in range(1, KMAX + 2):
    for L in range(0, 9):
        for r in range(-2, k + 3):
            for s in range(1, k + 1):
                if (L - r + s) % 2: continue
                if L >= 1:
                    rhs = add(X(k, L - 1, k - r, k + 1 - s), sh(X(k, L - 1, r - 1, s), 2 * (L - r + s)))
                    ok &= (X(k, L, r, s) == rhs); cnt += 1
                if r == 0: ok &= (X(k, L, 0, s) == {}); cnt += 1
                if L == 0 and 0 <= r <= k: ok &= (X(k, 0, r, s) == ({0: 1} if r == s else {})); cnt += 1
report("1. Lemma 5.1: recurrence and initial values of X_L(r, s), k <= %d, L <= 8" % (KMAX + 1), ok, cnt)

# paths ------------------------------------------------------------------------------------------------
def paths(w, a, b, L):
    """words (tuples of +1/-1) of length L whose walk from a stays in [1, w] and ends at b"""
    def rec(h, acc):
        if len(acc) == L:
            if h == b: yield tuple(acc)
            return
        if h - 1 >= 1 and abs(h - 1 - b) <= L - len(acc) - 1: yield from rec(h - 1, acc + [-1])
        if h + 1 <= w and abs(h + 1 - b) <= L - len(acc) - 1: yield from rec(h + 1, acc + [1])
    return rec(a, [])
def turning(g):
    """turning vertices in [0, C-1]: v = 0 if g_1 = U; v >= 1 if g_v != g_{v+1}"""
    t = []
    if g and g[0] == 1: t.append(0)
    for v in range(1, len(g)):
        if g[v - 1] != g[v]: t.append(v)
    return t
def nruns(g): return sum(1 for i, x in enumerate(g) if x == 1 and (i == 0 or g[i - 1] == -1))
# 2 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for L in range(0, 9):
        for r in range(1, k + 1):
            for rho in range(1, k + 1):
                if (L - r + rho) % 2: continue
                Y = {}
                for g in paths(k, rho, r, L):
                    gg = g + (1,)
                    S = sum(u for u in range(1, L + 1) if gg[u - 1] == gg[u])
                    Y = add(Y, {2 * S: 1})
                ok &= (Y == sh(X(k, L, r, rho), (r - rho) * (r - rho + 1))); cnt += 1
report("2. Lemma 5.2: paths with a tail against X_L(r, rho), k <= %d, L <= 8" % KMAX, ok, cnt)

# tuples -----------------------------------------------------------------------------------------------
def tuples(k, mmax):
    def rec(i, lo):
        if i == k: yield []; return
        for v in range(lo, mmax + 1):
            for rest in rec(i + 1, v): yield [v] + rest
    return rec(1, 0)
def Phi(k, l, b, N):
    """dict mu -> sum over the tuples with n_{k-1} = mu, c_{k-1} = N of Q^{sum(n_i^2 - n_i + chi_i n_i)} P_n"""
    chi = [1 if r < l else 0 for r in range(1, k)]
    out = {}
    for ns in tuples(k, N // 2 + k + 1):
        cs = []; run = 0
        for r in range(k - 1):
            run += 2 * ns[r] + chi[r] - b; cs.append(run)
        if any(c < 0 for c in cs) or cs[-1] != N: continue
        t = {4 * sum(x * x - x + ch * x for x, ch in zip(ns, chi)): 1}
        for i in range(k - 2):
            t = mul(t, qb(ns[i + 1] - ns[i] + cs[i], cs[i]))
        out[ns[-1]] = add(out.get(ns[-1], {}), t)
    return {m: p for m, p in out.items() if p}
# 3 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        for b in (0, 1):
            for N in range(0, 9 if k < 4 else 8):
                P = {}
                end = 1 if b == 0 else k
                for g in paths(k, l, end, N):
                    W = sum(turning(g)); n = nruns(g)
                    P[n] = add(P.get(n, {}), {2 * W: 1})
                pre = -(N - l + 1) if b == 0 else (N - k + l)
                P = {n: sh(p, pre) for n, p in P.items()}
                ok &= (Phi(k, l, b, N) == P); cnt += 1
report("3. Lemma 5.5: the tuples are paths in the strip [1, k], k <= %d, N <= 8" % KMAX, ok, cnt)
# 4 --------------------------------------------------------------------------------------------------
ok, cnt, nz = True, 0, 0
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        for b in (0, 1):
            for s in range(0, 7 if k < 4 else 5):
                for ka in range(0, 7 if k < 4 else 5):
                    lhs = {}
                    for mu, p in Phi(k, l, b, s + ka).items():
                        lhs = add(lhs, sh(p, 4 * (s * (s + 1) // 2 - mu * s)))
                    rhs = {}
                    for rho in range(1, k + 1):
                        if b == 0:
                            if (rho - ka - 1) % 2: continue
                            e4 = s * s + ka * ka - 2 * ka + (l - 1) * (l + 3 - 2 * rho)
                            rhs = add(rhs, sh(mul(X(k, s, l, rho), inv(X(k, ka, 1, rho))), e4))
                        else:
                            if (rho - ka - k) % 2: continue
                            e4 = s * s + ka * ka + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k
                            rhs = add(rhs, sh(mul(X(k, s, l, rho), inv(X(k, ka, 1, k + 1 - rho))), e4))
                    ok &= (lhs == rhs); cnt += 1; nz += bool(lhs)
report("4. Proposition 5.6: the collapse, both families, k <= %d (%d non-zero)" % (KMAX, nz), ok, cnt)
print("failures:", fails)
sys.exit(1 if fails else 0)
