"""Proofreading check of main.tex, Section 5 (the collapse), Claude Opus 5.5, 23 Dec 2026.

Own code from the text of Section 5 (commit c10578e); nothing imported from anc/. Polynomials in
Q^{1/4} are dicts {4*exponent: int}.

 1  Lemma 5.? (X recurrence): for all r in [-3, k+2], 1 <= s <= k, L <= 9; X_L(0,s) = 0; X_0(r,s) = delta.
 2  Lemma (paths with a tail): Y_L(r,rho) by enumeration = Q^{(r-rho)(r-rho+1)/4} X_L(r,rho), k <= 5, L <= 9.
 3  The forms (F), (B), (B') by enumeration.
 4  Lemma (cuttings): for every word h of length 1..7 and R <= 9 with R - 1 = E(h) mod 2, the cuttings
    enumerated directly (alternating blocks D, U, D, ...), sum of cuts, and the generating function.
 5  Lemma (contraction) (i)-(iii) by enumeration, w <= 4, both sigma, both parities of R.
 6  Lemma (the tuples are paths): Phi^{(b)}(mu, N) from the tuples against the path sums, k <= 5, N <= 11.
 7  Proposition (collapse), both formulas, k <= 5, all l, s, kappa <= 7, from the tuples (N^{(b)}(s,kappa)
    = sum over tuples with c = s+kappa of Q^{E(n,s)} P_n); and a control with one term of the exponent dropped.
 8  Remark (a): c_{k-1} = (k-1)(2n-b) + l - 1 - 2 sum_{t<k}(n - n_t).
"""
from itertools import product
from functools import lru_cache
import sys

fails = 0
def report(name, ok, extra=""):
    global fails
    print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
    fails += (not ok)

def add(*args):
    r = {}
    for a in args:
        for e, c in a.items():
            r[e] = r.get(e, 0) + c
    return {e: c for e, c in r.items() if c}
def mul(a, b):
    r = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c}
def sh(a, k4): return {e + k4: c for e, c in a.items()}      # shift by k4/4
def neg(a): return {e: -c for e, c in a.items()}
def flip(a): return {-e: c for e, c in a.items()}
ONE = {0: 1}

@lru_cache(None)
def gbt(A, B):
    if B < 0 or B > A or A < 0:
        return ()
    if B == 0 or B == A:
        return ((0, 1),)
    r = add(dict(gbt(A - 1, B - 1)), sh(dict(gbt(A - 1, B)), 4 * B))
    return tuple(sorted(r.items()))
def gb(A, B): return dict(gbt(A, B))

def X(k, L, r, s):
    if (L - r + s) % 2:
        return None
    res = {}
    for j in range(-L - 4, L + 5):
        a = (L - r + s) // 2 - (k + 1) * j
        res = add(res, sh(gb(L, a), 4 * j * (k * (k + 1) * j + (k + 1) * r - k * s)))
        a2 = (L - r - s) // 2 - (k + 1) * j
        res = add(res, neg(sh(gb(L, a2), 4 * (k * j + r) * ((k + 1) * j + s))))
    return res

def words(L):
    return product((1, -1), repeat=L)
def heights(g, a):
    h = [a]
    for x in g:
        h.append(h[-1] + x)
    return h
def paths(k, L, a, b):
    """paths in [1,k] of L steps from a to b (U = +1, D = -1)"""
    for g in words(L):
        h = heights(g, a)
        if all(1 <= y <= k for y in h) and h[-1] == b:
            yield g
def eps(g):
    """epsilon_v for v = 0..C-1 (turning = 1)"""
    C = len(g)
    e = []
    for v in range(C):
        if v == 0:
            e.append(1 if g[0] == 1 else 0)
        else:
            e.append(1 if g[v - 1] != g[v] else 0)
    return e
def Wg(g): return sum(v * x for v, x in enumerate(eps(g)))
def Eg(g): return sum(eps(g))
def nup(g):
    n = 0; prev = None
    for x in g:
        if x == 1 and prev != 1:
            n += 1
        prev = x
    return n
def canon(g):
    """canonical form D^{rho1} U^{rho2} ...: list of rho"""
    rho = [0]; cur = -1
    for x in g:
        if x == cur:
            rho[-1] += 1
        else:
            rho.append(1); cur = x
    return rho

def main():
    # 1
    ok = True
    for k in range(2, 6):
        for s in range(1, k + 1):
            for r in range(-3, k + 3):
                for L in range(1, 10):
                    if (L - r + s) % 2:
                        continue
                    lhs = X(k, L, r, s)
                    rhs = add(X(k, L - 1, k - r, k + 1 - s), sh(X(k, L - 1, r - 1, s), 2 * (L - r + s)))
                    ok &= lhs == rhs
            for L in range(0, 10):
                if (L + s) % 2 == 0:
                    ok &= X(k, L, 0, s) == {}
            for r in range(0, k + 1):
                if (r - s) % 2 == 0:
                    ok &= X(k, 0, r, s) == ({0: 1} if r == s else {})
    report("1 the recurrence of X_L(r,s) (all r in [-3,k+2]), X_L(0,s) = 0, X_0(r,s) = delta, k <= 5, L <= 9", ok)

    # 2, 3
    ok2 = okF = okB = okBp = True
    for k in range(2, 6):
        for L in range(0, 10):
            for r in range(1, k + 1):
                for rho in range(1, k + 1):
                    if (L - r + rho) % 2:
                        continue
                    Y = {}
                    for g in paths(k, L, rho, r):
                        gg = list(g) + [1]
                        S = sum(u for u in range(1, L + 1) if gg[u - 1] == gg[u])
                        Y = add(Y, {2 * S: 1})
                    ok2 &= Y == sh(X(k, L, r, rho), (r - rho) * (r - rho + 1))
                    # (F): paths from l = r to rho, Q^{1/2 sum (L - v)} over straight v in [0, L-1]
                    F = {}
                    for g in paths(k, L, r, rho):
                        e = eps(g)
                        F = add(F, {2 * sum(L - v for v in range(L) if e[v] == 0): 1})
                    okF &= F == Y
            for rho in range(1, k + 1):
                if (L - rho + 1) % 2 == 0:
                    Bs = {}
                    for g in paths(k, L, rho, 1):
                        e = eps(g)
                        Bs = add(Bs, {-2 * sum(u for u in range(1, L) if e[u] == 0): 1})
                    okB &= Bs == sh(flip(X(k, L, 1, rho)), -(rho - 1) * (rho - 2))
                if (L - rho + k) % 2 == 0:
                    Bp = {}
                    for g in paths(k, L, rho, k):
                        e = eps(g)
                        Bp = add(Bp, {-2 * sum(u for u in range(1, L) if e[u] == 0): 1})
                    okBp &= Bp == sh(flip(X(k, L, 1, k + 1 - rho)), -(rho - k) * (rho - k + 1))
    report("2 Lemma (paths with a tail), k <= 5, L <= 9", ok2)
    report("3 form (F)", okF)
    report("3 form (B)", okB)
    report("3 form (B')", okBp)

    # 4 cuttings
    ok4 = True
    for C in range(1, 8):
        for h in words(C):
            E = Eg(h); W = Wg(h)
            for R in range(1, 10):
                # enumerate cuttings directly: r in Z_{>=0}^R with D^{r1}U^{r2}... = h
                gf = {}
                cnt = 0
                def rec(pos, j, cuts):
                    nonlocal gf, cnt
                    if j == R:
                        if pos == C:
                            t = sum(cuts)
                            gf = add(gf, {2 * t: 1})
                            cnt += 1
                        return
                    letter = -1 if j % 2 == 0 else 1
                    # block j (0-based) of length L >= 0 of this letter
                    L = 0
                    while True:
                        if j < R - 1:
                            rec(pos + L, j + 1, cuts + [pos + L])
                        else:
                            if pos + L == C:
                                rec(pos + L, j + 1, cuts)
                        if pos + L < C and h[pos + L] == letter:
                            L += 1
                        else:
                            break
                rec(0, 0, [])
                if (R - 1 - E) % 2:
                    continue          # outside the hypothesis of the lemma (cuttings exist there too)
                d = (R - 1 - E) // 2
                exp = sh(gb(C + d, C), 2 * W) if d >= 0 else {}
                ok4 &= gf == exp
    report("4 Lemma (cuttings): direct enumeration, words of length 1..7, R <= 9", ok4)

    # 5 contraction
    ok5 = True
    n5 = 0
    for w in range(1, 5):
        for sigma in (0, 1):
            for a in range(1, w + 1):
                if sigma == 1 and a != w:
                    continue
                for R in range(1, 8):
                    beta, betap = (1, 1) if R % 2 == 1 else (w + 1, w)
                    for Lg in range(0, 12):
                        G = [g for g in paths(w + 1, Lg, a + sigma, beta) if len(canon(g)) == R]
                        images = set()
                        for g in G:
                            rho = canon(g)
                            r = [rho[0] - sigma] + [x - 1 for x in rho[1:]]
                            if min(r) < 0:
                                ok5 = False; continue
                            h = []
                            for j, x in enumerate(r):
                                h += [-1 if j % 2 == 0 else 1] * x
                            hh = heights(h, a)
                            ok5 &= all(1 <= y <= w for y in hh) and hh[-1] == betap and len(h) == Lg - sigma - (R - 1)
                            t = [sum(r[:j]) for j in range(1, R)]
                            ok5 &= Wg(g) == sum(t) + (R - 1) * sigma + (R - 1) * (R - 2) // 2
                            images.add((tuple(h), tuple(r)))
                            n5 += 1
                        ok5 &= len(images) == len(G)
                        # surjectivity: all pairs (h, cutting) with |h| = Lg - sigma - (R-1)
                        Lh = Lg - sigma - (R - 1)
                        if Lh >= 0:
                            pairs = set()
                            for h in paths(w, Lh, a, betap):
                                # all cuttings of h into R blocks
                                def rec(pos, j, r):
                                    if j == R:
                                        if pos == Lh:
                                            pairs.add((tuple(h), tuple(r)))
                                        return
                                    letter = -1 if j % 2 == 0 else 1
                                    L = 0
                                    while True:
                                        if j < R - 1 or pos + L == Lh:
                                            rec(pos + L, j + 1, r + [L])
                                        if pos + L < Lh and h[pos + L] == letter:
                                            L += 1
                                        else:
                                            break
                                rec(0, 0, [])
                            ok5 &= pairs == images
    report(f"5 Lemma (contraction) (i)-(iii), bijection checked both ways, w <= 4 ({n5} paths)", ok5)

    # 6, 7
    def tuples_data(k, l, b, cmax):
        chi = lambda r: 1 if r < l else 0
        for tup in product(range(cmax // 2 + 2), repeat=k - 1):
            if any(tup[i] > tup[i + 1] for i in range(k - 2)):
                continue
            cs = [0]
            for i in range(1, k):
                cs.append(cs[-1] + 2 * tup[i - 1] + chi(i) - b)
            if min(cs) < 0 or cs[-1] > cmax:
                continue
            P = dict(ONE)
            for i in range(1, k - 1):
                P = mul(P, gb(tup[i] - tup[i - 1] + cs[i], cs[i]))
            e0 = sum(x * x - x + chi(i + 1) * x for i, x in enumerate(tup))
            yield tup, cs[-1], P, e0
    ok6 = True
    for k in range(2, 6):
        for l in range(1, k + 1):
            for b in (0, 1):
                Phi = {}
                for tup, c, P, e0 in tuples_data(k, l, b, 11):
                    key = (tup[-1], c)
                    Phi[key] = add(Phi.get(key, {}), sh(P, 4 * e0))
                for N in range(0, 12):
                    end = 1 if b == 0 else k
                    byn = {}
                    for g in paths(k, N, l, end):
                        byn[nup(g)] = add(byn.get(nup(g), {}), {2 * Wg(g): 1})
                    for mu in range(0, N // 2 + 2):
                        pref = -(N - l + 1) if b == 0 else (N - k + l)
                        ok6 &= Phi.get((mu, N), {}) == sh(byn.get(mu, {}), pref)
    report("6 Lemma (the tuples are paths), both b, k <= 5, N <= 11", ok6)
    ok7 = True; ctrl = 0; nz = 0
    for k in range(2, 6):
        for l in range(1, k + 1):
            for b in (0, 1):
                data = list(tuples_data(k, l, b, 14))
                for s in range(0, 8):
                    for kap in range(0, 8):
                        if k == 5 and s + kap > 11:
                            continue
                        c = s + kap
                        Nsk = {}
                        for tup, cc, P, e0 in data:
                            if cc != c:
                                continue
                            mu = tup[-1]
                            E = e0 + s * (s - 1) // 2 + (1 - mu) * s
                            Nsk = add(Nsk, sh(P, 4 * E))
                        rhs = {}; wrong = {}
                        for rho in range(1, k + 1):
                            if b == 0:
                                if (rho - kap - 1) % 2 == 0:
                                    E4 = s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho)
                                    rhs = add(rhs, sh(mul(X(k, s, l, rho) or {}, flip(X(k, kap, 1, rho) or {})), E4))
                            else:
                                if (rho - kap - k) % 2 == 0:
                                    E4 = s * s + kap * kap + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k
                                    rhs = add(rhs, sh(mul(X(k, s, l, rho) or {}, flip(X(k, kap, 1, k + 1 - rho) or {})), E4))
                        ok7 &= Nsk == rhs
                        if Nsk:
                            nz += 1
                            # control: E_1 without the term (l-1)(l+3-2rho) (b = 0) resp. without 2(k-1)rho (b = 1)
                            alt = {}
                            for rho in range(1, k + 1):
                                if b == 0 and (rho - kap - 1) % 2 == 0:
                                    E4 = s * s + kap * kap - 2 * kap
                                    alt = add(alt, sh(mul(X(k, s, l, rho) or {}, flip(X(k, kap, 1, rho) or {})), E4))
                                if b == 1 and (rho - kap - k) % 2 == 0:
                                    E4 = s * s + kap * kap + l * l + 2 * l - 2 * l * rho - k * k
                                    alt = add(alt, sh(mul(X(k, s, l, rho) or {}, flip(X(k, kap, 1, k + 1 - rho) or {})), E4))
                            ctrl += alt != Nsk
    report(f"7 Proposition (collapse), both formulas, k <= 5, s, kappa <= 7 ({nz} non-zero)", ok7)
    report(f"7 control: with a term of the exponent dropped the identity fails (except where that term is 0)", ctrl >= nz // 2, f"{ctrl} of {nz} fail")

    # 8
    ok8 = True
    for k in range(2, 6):
        for l in range(1, k + 1):
            chi = lambda r: 1 if r < l else 0
            for b in (0, 1):
                for n in range(0, 5):
                    for tup in product(range(n + 1), repeat=k - 1):
                        if any(tup[i] > tup[i + 1] for i in range(k - 2)):
                            continue
                        c = sum(2 * tup[r - 1] + chi(r) for r in range(1, k)) - b * (k - 1)
                        ok8 &= c == (k - 1) * (2 * n - b) + l - 1 - 2 * sum(n - x for x in tup)
    report("8 Remark (a): the formula for c", ok8)
    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    return fails

if __name__ == "__main__":
    sys.exit(main())
