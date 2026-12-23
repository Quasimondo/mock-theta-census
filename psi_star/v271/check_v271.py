"""Checks for docs/addendum-v271.md (exact; Laurent polynomials in Q as dictionaries exponent -> integer).

1. Lemma P366: term by term, the multiple sum of H_n(k, l; b; 1/Q) is Q^{(k-1)bn-(k-1)n(n+1)} times the fermionic sum
   (1.11) of Warnaar for (k-1, l, k; 2n-b+1), with N_t = n - n_t, and c_{k-1} = (k-1)(2n-b) + l - 1 - 2(N_1+...+N_{k-1}).
2. Lemma P367: Warnaar's Theorem 5 refined by the number of parts P = N_1 + ... + N_k, against a direct count.
3. Corollary 138: the generating function of the partitions with parts <= 2n, exactly P parts, f_1 <= l-1,
   f_{2n} <= k-1, f_j + f_{j+1} <= k-1, against the bilinear form in the finitized characters of M(k, k+1).
4. Control: the other parity of rho in Corollary 138 fails.
5. Theorem 6 of Warnaar as read from the page image (q-multinomials), against a direct count.
6, 7. (3.9) and (3.19) of Berkovich and Paule (arXiv:math/0102073) as read from the page images.
8. Lemma P368: T_l[s, kappa] of v143 is the part m_nu = 0 of their sum F_{nu,k-l}(s+kappa, kappa; 1/Q), nu = k-1.
9. (4.6) of their second paper (arXiv:math/0104053) as read from the page image.
10. Observation M112: Bressoud paths by horizontal steps and peaks against the summands by m_nu and N_1.
11, 12. Observation M113: strip paths against X_L; the numerators of T by cutting a shifted strip path at 0.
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
# 6, 7, 8 (added 23 Dec, afternoon): Berkovich and Paule, arXiv:math/0102073 -----------------------
def gbin(n, m):
    """[n+m; n] of (1.7) of Berkovich-Paule: (q^{n+1})_m/(q)_m if m >= 0, else 0; here only n >= -1 is used"""
    if m < 0: return {}
    if n >= 0: return qbin(n + m, n)
    # n < 0: (q^{n+1})_m/(q)_m ; zero iff some factor 1 - q^0 occurs, i.e. n + m >= 0
    if n + m >= 0: return {}
    if m == 0: return dict(ONE)
    return None      # not needed
def BPterms(nu, s, b, L, nmin_last=-1):
    """yield (n tuple, N list, m list, product of binomials) for the summands of (3.3)"""
    rng = range(0, L + 2)
    for n in itertools.product(*([rng] * (nu - 1) + [range(nmin_last, L + 2)])):
        Ns = [sum(n[j:]) for j in range(nu)]
        ms = [L - 2 * sum(Ns[:i]) - (i - s if i > s else 0) - (i - b if i > b else 0) for i in range(1, nu + 1)]
        t = ONE; ok = True
        for ni, mi in zip(n, ms):
            g = gbin(ni, mi)
            if g is None: raise ValueError("convention")
            if not g: ok = False; break
            t = mul(t, g)
        if ok: yield n, Ns, ms, t
def Ft(nu, s, b, L):
    out = {}
    for n, Ns, ms, t in BPterms(nu, s, b, L):
        out = add(out, shift(t, sum(x * x for x in Ns) + sum(Ns[s:])))
    return out
def F(nu, s, b, L, M, invert=False):
    out = {}
    for n, Ns, ms, t in BPterms(nu, s, b, L):
        e = sum(x * x for x in Ns) + sum(Ns[s:]) - M * Ns[0]
        if invert:   # q -> 1/q : [n+m;n] -> q^{-nm}[n+m;n]
            e = -e - sum(ni * mi for ni, mi in zip(n, ms))
            out = add(out, shift(t, e))
        else:
            out = add(out, shift(t, e))
    return out
def B(nu, s, b, L):
    out = {}
    if (L - s - b) % 2: return None
    for j in range(-L - 2, L + 3):
        out = add(out, shift(qbin(L, (L + s - b) // 2 - j * (2 * nu + 3)), 2 * (2 * nu + 3) * j * j + j * (2 * nu + 3 - 2 * s)))
        out = add(out, shift(qbin(L, (L - s - b) // 2 - j * (2 * nu + 3)), (2 * j + 1) * ((2 * nu + 3) * j + s)), -1)
    return out

ok, cnt = True, 0
for nu in (1, 2, 3):
    for s in range(0, nu + 1):
        for b in range(0, nu + 1):
            for L in range(0, 8 if nu < 3 else 6):
                rhs = B(nu, s + 1, b + 1, L) if (L - s - b) % 2 == 0 else B(nu, 2 * nu + 3 - (s + 1), b + 1, L)
                ok &= (Ft(nu, s, b, L) == rhs); cnt += 1
report("6. Berkovich-Paule (3.9) as read from the page image (n_i >= 0 for i < nu, n_nu >= -1), nu <= 3", ok, cnt)
ok, cnt = True, 0
for nu in (1, 2, 3):
    for s in range(0, nu + 1):
        for b in range(0, nu + 1):
            for L in range(0, 7 if nu < 3 else 5):
                for M in range(0, L + 1):
                    rhs = {}
                    for sp in range(0, nu + 1):
                        rhs = add(rhs, mul(inv(Ft(nu, sp, s, M)), Ft(nu, sp, b, L - M)))
                    ok &= (F(nu, s, b, L, M) == rhs); cnt += 1
report("7. Berkovich-Paule (3.19) as read: F_{s,b}(L, M) bilinear in the polynomials at 1/q and at q, nu <= 3", ok, cnt)
def Tnum(k, l, s, ka):
    """(-1)^s (Q)_s (Q)_kappa T_l[s, kappa] from the tuples (v143)"""
    c = s + ka; out = {}
    chi = [1 if r < l else 0 for r in range(1, k)]
    def rec(i, lo, acc):
        if i == k:
            yield list(acc); return
        for v in range(lo, c // 2 + 1):
            yield from rec(i + 1, v, acc + [v])
    for ns in rec(1, 0, []):
        cs = []; run = 0
        for r in range(k - 1):
            run += 2 * ns[r] + chi[r]; cs.append(run)
        if cs[-1] != c: continue
        m = ns[-1]
        e0 = -sum(x * x + x for x in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
        t = mono(e0 + s * (s - 1) // 2 + (1 - m) * s)
        for i in range(k - 2):
            t = mul(t, qbin(ns[i + 1] - ns[i] + cs[i], cs[i]))
        out = add(out, t)
    return out
def slice_BP(k, l, s, ka):
    nu = k - 1; c = s + ka; out = {}
    for n, Ns, ms, t in BPterms(nu, nu, k - l, c, nmin_last=0):
        if ms[-1] != 0: continue
        e = -sum(x * x for x in Ns) + ka * Ns[0] - sum(ni * mi for ni, mi in zip(n, ms))
        out = add(out, shift(t, e))
    return out
ok, cnt, nz = True, 0, 0
for k in (2, 3, 4):
    for l in range(1, k + 1):
        for s in range(0, 7 if k < 4 else 5):
            for ka in range(0, 7 if k < 4 else 5):
                c = s + ka
                a = Tnum(k, l, s, ka)
                if (c - l + 1) % 2:
                    ok &= (a == {}); cnt += 1; continue
                b = shift(slice_BP(k, l, s, ka), s * (s + 1) // 2 - (c - l + 1) // 2)
                ok &= (a == b); cnt += 1; nz += bool(a)
report("8. Lemma P368: the terms T_l[s, kappa] are the part m_nu = 0 of F_{nu,k-l}(s+kappa, kappa; 1/Q), k = 2, 3, 4 (%d non-zero)" % nz, ok, cnt)
# 9 (added 23 Dec, later): Berkovich and Paule, arXiv:math/0104053 ---------------------------------
def Gpath(nu, M, L, s, b):
    """Gordon paths f_M = s, ..., f_L = b, f_j + f_{j+1} <= nu, weight sum_{M<j<L} j f_j"""
    if L == M: return dict(ONE) if s == b else {}
    state = {s: dict(ONE)}
    for j in range(M + 1, L):
        new = {}
        for g, pol in state.items():
            for f in range(0, nu - g + 1):
                new[f] = add(new.get(f, {}), shift(pol, j * f))
        state = new
    out = {}
    for g, pol in state.items():
        if g + b <= nu: out = add(out, pol)
    return out
def lhs46(nu, s, b, L, M):
    out = {}
    bound = nu * L
    for n in itertools.product(range(0, L + 1), repeat=nu):
        Ns = [sum(n[j:]) for j in range(nu)]
        t = mono(sum(x * x for x in Ns) + sum(Ns[s:]) - M * sum(Ns)); good = True
        for i in range(1, nu + 1):
            m = i * L - 2 * sum(Ns[:i]) - max(0, i - s) - max(0, i - b)
            if m < 0: good = False; break
            t = mul(t, qbin(n[i - 1] + m, n[i - 1]))
        if good: out = add(out, t)
    return out
ok, cnt = True, 0
for nu in (1, 2, 3):
    for s in range(0, nu + 1):
        for b in range(0, nu + 1):
            for L in range(2, 7 if nu < 3 else 6):
                for M in range(0, L + 1):
                    rhs = {}
                    for sp in range(0, nu + 1):
                        rhs = add(rhs, mul(inv(Gpath(nu, 0, M, sp, nu - s)), Gpath(nu, 0, L - M, sp, nu - b)))
                    ok &= (lhs46(nu, s, b, L, M) == rhs); cnt += 1
report("9. Berkovich-Paule, second paper, (4.6) as read: the sums of Warnaar with -M(N_1+...+N_nu), nu <= 3", ok, cnt)
# 10, 11, 12 (added 23 Dec, evening): Bressoud paths; the collapse by shifting and cutting -----------
def bressoud(nu, M, L, y0, y1):
    """Bressoud paths from (M, y0) to (L, y1): NE, SE (from height > 0), horizontal (on the axis); heights <= nu;
    weight = sum of the x-coordinates of the peaks. Returns dict (number of horizontal steps, number of peaks) -> polynomial."""
    state = {(y0, 'S', 0, 0): dict(ONE)}
    for x in range(M, L):
        new = {}
        for (y, prev, h, pk), pol in state.items():
            if y + 1 <= nu:
                key = (y + 1, 'N', h, pk); new[key] = add(new.get(key, {}), pol)
            if y > 0:
                if prev == 'N':
                    key = (y - 1, 'D', h, pk + 1); new[key] = add(new.get(key, {}), shift(pol, x))
                else:
                    key = (y - 1, 'D', h, pk); new[key] = add(new.get(key, {}), pol)
            if y == 0:
                key = (0, 'H', h + 1, pk); new[key] = add(new.get(key, {}), pol)
        state = new
    out = {}
    for (y, prev, h, pk), pol in state.items():
        if y == y1: out[(h, pk)] = add(out.get((h, pk), {}), pol)
    return {k: v for k, v in out.items() if v}
def sum_side(nu, s, b, L):
    out = {}
    for n, Ns, ms, t in BPterms(nu, s, b, L):
        key = (ms[-1], Ns[0], n[-1] < 0)
        out[key] = add(out.get(key, {}), shift(t, sum(x * x for x in Ns) + sum(Ns[s:])))
    return {k: v for k, v in out.items() if v}
from collections import Counter
okh, okf, cnt, cntf = True, True, 0, 0
for nu in (1, 2, 3):
    for s in range(0, nu + 1):
        for b in range(0, nu + 1):
            for L in range(0, 8 if nu < 3 else 7):
                P = bressoud(nu, 0, L, nu - s, nu - b)
                S2 = {}
                for (mv, N1, neg), pol in sum_side(nu, s, b, L).items():
                    S2[(mv, N1)] = add(S2.get((mv, N1), {}), pol)
                S2 = {k: v for k, v in S2.items() if v}
                def forget(Dc):
                    o = {}
                    for k, v in Dc.items(): o[k[0]] = add(o.get(k[0], {}), v)
                    return {k: v for k, v in o.items() if v}
                okh &= (forget(P) == forget(S2)); cnt += 1
                if s == nu or b == nu:
                    okf &= (P == S2); cntf += 1
report("10a. Observation M112: the summands with m_nu = h are the Bressoud paths with h horizontal steps, nu <= 3", okh, cnt)
report("10b. Observation M112: and N_1 is the number of peaks if one end is on the axis", okf, cntf)
def Dstrip(nu, L, a, b):
    out = {}
    for (h, pk), pol in bressoud(nu, 0, L, a, b).items():
        if h == 0: out = add(out, pol)
    return out
ok, cnt = True, 0
for k in (2, 3, 4):
    nu = k - 1
    for L in range(0, 8):
        for h in range(0, nu + 1):
            for a in range(0, nu + 1):
                d = inv(Dstrip(nu, L, h, a)); x = X(k, L, a + 1, h + 1)
                if not d and not x: cnt += 1; continue
                if not d or not x: ok = False; cnt += 1; continue
                e = Fr(L * L - (a - h) ** 2, 4)
                ok &= (e.denominator == 1 and d == shift(x, -int(e))); cnt += 1
report("11. Observation M113 (a): D_{0,L}(h, a; 1/Q) = Q^{-(L^2-(a-h)^2)/4} X_L(a+1, h+1), k = 2, 3, 4, L <= 7", ok, cnt)
ok, cnt, nz = True, 0, 0
for k in (2, 3, 4):
    nu = k - 1
    for l in range(1, k + 1):
        for s in range(0, 7 if k < 4 else 5):
            for ka in range(0, 7 if k < 4 else 5):
                c = s + ka
                a = Tnum(k, l, s, ka)
                if (c - l + 1) % 2:
                    ok &= (a == {}); cnt += 1; continue
                rhs = {}
                for h in range(0, nu + 1):
                    rhs = add(rhs, mul(Dstrip(nu, ka, h, 0), inv(Dstrip(nu, s, h, l - 1))))
                ok &= (a == shift(rhs, s * (s + 1) // 2 - (c - l + 1) // 2)); cnt += 1; nz += bool(a)
report("12. Observation M113 (b): numerator of T_l[s, kappa] = Q^{...} sum_h D_{0,kappa}(h, 0; Q) D_{0,s}(h, l-1; 1/Q) (%d non-zero)" % nz, ok, cnt)
print("failures:", fails)
sys.exit(1 if fails else 0)
