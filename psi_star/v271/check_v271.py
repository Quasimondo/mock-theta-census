"""Checks for docs/addendum-v271.md (exact; Laurent polynomials in Q as dictionaries exponent -> integer).

1. Lemma P366: term by term, the multiple sum of H_n(k, l; b; 1/Q) is Q^{(k-1)bn-(k-1)n(n+1)} times the fermionic sum
   (1.11) of Warnaar for (k-1, l, k; 2n-b+1), with N_t = n - n_t, and c_{k-1} = (k-1)(2n-b) + l - 1 - 2(N_1+...+N_{k-1}).
2. Lemma P367: Warnaar's Theorem 5 refined by the number of parts P = N_1 + ... + N_k, against a direct count.
3. Corollary 138: the generating function of the partitions with parts <= 2n, exactly P parts, f_1 <= l-1,
   f_{2n} <= k-1, f_j + f_{j+1} <= k-1, against the bilinear form in the finitized characters of M(k, k+1).
4. Control: the other parity of rho in Corollary 138 fails.
5. Theorem 6 of Warnaar as read from the page image (q-multinomials), against a direct count.
Usage: python3 check_v271.py
"""
import sys, itertools
from fractions import Fraction as Fr
from functools import lru_cache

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
        for f, w in b.items():
            c[e + f] = c.get(e + f, 0) + v * w
    return {e: v for e, v in c.items() if v}
def mono(e, v=1): return {e: v}
def shift(p, d): return {e + d: v for e, v in p.items()}
def inv(p): return {-e: v for e, v in p.items()}
ONE = {0: 1}
@lru_cache(None)
def _qbin(A, B):
    if B < 0 or B > A: return ()
    if B == 0 or B == A: return ((0, 1),)
    d = dict(_qbin(A - 1, B - 1))
    for e, v in _qbin(A - 1, B): d[e + B] = d.get(e + B, 0) + v
    return tuple(sorted(d.items()))
def qbin(A, B): return dict(_qbin(A, B))
def poch(n):
    r = ONE
    for i in range(1, n + 1): r = mul(r, {0: 1, i: -1})
    return r

def tuples(k, n):
    """n_1 <= ... <= n_{k-1} <= n"""
    def rec(i, lo):
        if i == k: yield []; return
        for v in range(lo, n + 1):
            for rest in rec(i + 1, v): yield [v] + rest
    return rec(1, 0)
def H_term(k, l, b, n, ns):
    """the term of H_n(k, l; b; q) of the tuple ns, and c_{k-1}"""
    chi = [1 if r < l else 0 for r in range(1, k)]
    full = ns + [n]; t = ONE; cs = 0
    for i in range(1, k):
        cs += 2 * full[i - 1] + chi[i - 1]
        ci = cs - b * i
        t = mul(t, mono(full[i - 1] ** 2 + (1 - b) * full[i - 1]))
        t = mul(t, qbin(full[i] - full[i - 1] + ci, full[i] - full[i - 1]))
    return t, cs - b * (k - 1)
def W_term(k, i, ip, L, nW):
    """the term of (1.11) of Warnaar for the content nW (length k), and N_1 + ... + N_k"""
    Ns = [sum(nW[j:]) for j in range(k)]
    t = mono(sum(x * x for x in Ns) + sum(Ns[i - 1:]))
    for j in range(1, k + 1):
        mj = j * (L - 2) + min(j, i - 1) + min(j, ip - 1) - 2 * sum(min(j, t2) * nW[t2 - 1] for t2 in range(1, k + 1))
        if mj < 0: return {}, sum(Ns)
        t = mul(t, qbin(nW[j - 1] + mj, nW[j - 1]))
    return t, sum(Ns)
def G_count(k, i, ip, L):
    """direct count: dict P -> generating function of the partitions sum_{j<L} j f_j with f_1 <= i-1, f_{L-1} <= ip-1,
    f_j + f_{j+1} <= k and P parts (L >= 2; for L = 1 the empty partition)"""
    if L == 1: return {0: dict(ONE)}
    state = {}
    for f in range(0, min(k, i - 1) + 1): state[(f, f)] = {f: 1}
    for j in range(2, L):
        new = {}
        for (g, P), pol in state.items():
            for f in range(0, k - g + 1):
                key = (f, P + f); new[key] = add(new.get(key, {}), shift(pol, j * f))
        state = new
    out = {}
    for (f, P), pol in state.items():
        if f <= ip - 1: out[P] = add(out.get(P, {}), pol)
    return {P: p for P, p in out.items() if p}
def X(k, L, r, s):
    """X^{(k)}_L(r, s) of v143"""
    out = {}
    if (L - r + s) % 2: return out
    for j in range(-L - 2, L + 3):
        out = add(out, shift(qbin(L, (L - r + s) // 2 - (k + 1) * j), j * (k * (k + 1) * j + (k + 1) * r - k * s)))
        out = add(out, shift(qbin(L, (L - r - s) // 2 - (k + 1) * j), (k * j + r) * ((k + 1) * j + s)), -1)
    return out
fails = 0
def report(name, ok, n):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + "  (" + str(n) + " cases)")
    if not ok: fails += 1

# 1 ------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in (2, 3, 4):
    for l in range(1, k + 1):
        for b in (0, 1):
            for n in range(1 if b else 0, 4):
                L = 2 * n - b + 1
                for ns in tuples(k, n):
                    th, c = H_term(k, l, b, n, ns)
                    full = ns + [n]
                    nW = [full[j] - full[j - 1] for j in range(1, k)]
                    tw, P = W_term(k - 1, l, k, L, nW)
                    ok &= (inv(th) == shift(tw, (k - 1) * b * n - (k - 1) * n * (n + 1)))
                    ok &= (c == (k - 1) * (2 * n - b) + (l - 1) - 2 * P)
                    cnt += 1
report("1. Lemma P366: the dictionary N_t = n - n_t, term by term, k = 2, 3, 4, n <= 3", ok, cnt)
# 2 ------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in (1, 2, 3):
    for i in range(1, k + 2):
        for ip in range(1, k + 2):
            for L in range(2, 8):
                if k * L < 2 * k - i - ip + 2: continue
                ref = {}
                bound = (L * k) // 2 + 2
                for nW in itertools.product(range(0, bound + 1), repeat=k):
                    if sum(nW) > bound: continue
                    t, P = W_term(k, i, ip, L, list(nW))
                    if t: ref[P] = add(ref.get(P, {}), t)
                ok &= ({P: p for P, p in ref.items() if p} == G_count(k, i, ip, L)); cnt += 1
report("2. Lemma P367: Theorem 5 of Warnaar by the number of parts, k <= 3, L <= 7", ok, cnt)
# 3, 4 ---------------------------------------------------------------------------------------------
def bilinear(k, l, n, c, parity=1):
    rhs = {}
    for s in range(0, c + 1):
        ka = c - s
        inner = {}
        for rho in range(1, k + 1):
            if (rho - ka - parity) % 2: continue
            E1 = Fr(s * s + ka * ka - 2 * ka + (l - 1) * (l + 3 - 2 * rho), 4)
            inner = add(inner, shift(mul(X(k, s, l, rho), inv(X(k, ka, 1, rho))), E1))
        rhs = add(rhs, shift(mul(inner, qbin(c, s)), -ka * n + (k - 1) * n * (n + 1)), (-1) ** s)
    return rhs
ok, okc, cnt, nz = True, False, 0, 0
for k in (2, 3, 4):
    for l in range(1, k + 1):
        for n in range(0, 4 if k < 4 else 3):
            G = G_count(k - 1, l, k, 2 * n + 1)
            for P in range(0, (k - 1) * n + 2):
                c = 2 * (k - 1) * n + (l - 1) - 2 * P
                if c < 0:
                    ok &= (P not in G); cnt += 1; continue
                lhs = mul(poch(c), G.get(P, {}))
                rhs = bilinear(k, l, n, c)
                ok &= (lhs == {int(e): v for e, v in rhs.items()} if all(Fr(e).denominator == 1 for e in rhs) else False)
                okc |= (lhs != bilinear(k, l, n, c, parity=0))
                cnt += 1; nz += bool(lhs)
report("3. Corollary 138: partitions with P parts against the bilinear form, k = 2, 3, 4 (%d non-zero)" % nz, ok, cnt)
report("4. control: with rho = kappa mod 2 the identity fails somewhere", okc, 1)
# 5 ------------------------------------------------------------------------------------------------
def multinom(k, p, L, a):
    out = {}
    if a < 0 or a > k * L: return out
    def rec(idx, prev, js):
        if idx == k:
            if sum(js) == a: yield js
            return
        for j in range(0, prev + 1):
            if sum(js) + j <= a: yield from rec(idx + 1, j, js + [j])
    for js in rec(0, L, []):
        e = sum((L - js[t - 1]) * js[t] for t in range(1, k)) - sum(js[t] for t in range(k - p, k))
        t = mono(e); prev = L
        for j in js:
            t = mul(t, qbin(prev, j)); prev = j
        out = add(out, t)
    return out
ok, cnt = True, 0
for k in (1, 2, 3):
    for i in range(1, k + 2):
        for ip in range(1, k + 2):
            for L in range(2, 7):
                if k * L < 2 * k - i - ip + 2: continue
                r = k - ip + 1; s = i if i % 2 == 1 else 2 * k + 3 - i
                out = {}
                for j in range(-L - 3, L + 4):
                    if (r - k * (L + 1)) % 2 == 0:
                        a1 = (k * L + k - s - r + 1) // 2 + (2 * k + 3) * j; a2 = (k * L + k + s - r + 1) // 2 + (2 * k + 3) * j
                    else:
                        a1 = (k * L - k + s - r - 2) // 2 - (2 * k + 3) * j; a2 = (k * L - k - s - r - 2) // 2 - (2 * k + 3) * j
                    out = add(out, shift(multinom(k, r, L, a1), j * ((2 * j + 1) * (2 * k + 3) - 2 * s)))
                    out = add(out, shift(multinom(k, r, L, a2), (2 * j + 1) * ((2 * k + 3) * j + s)), -1)
                tot = {}
                for P, p in G_count(k, i, ip, L).items(): tot = add(tot, p)
                ok &= (out == tot); cnt += 1
report("5. Theorem 6 of Warnaar as read from the page image, k <= 3, L <= 6", ok, cnt)
print("failures:", fails)
sys.exit(1 if fails else 0)
