#!/usr/bin/env python3
"""Addendum v146: Observation M29 proved for every k (Theorem 143).

The tuple sums of the rules for F_1(k, l) and F_3(k, l) are generating functions of paths in the strip 1..k,
counted by the number of runs of up-steps, with the positions of the turning vertices as weight.
All checks are exact (Laurent polynomials in Q^(1/4)).

1. Lemma P120: the paths with a tail and the finitized characters X^{(k)}_L(r, rho).
2. Lemma P121: weak factorizations of a word and the Gaussian binomial coefficient.
3. Lemma P122: the contraction of a path in the strip 1..w+1 to a path in the strip 1..w is a bijection, with the weights.
4. Theorem 143 (a): the tuple sums Phi(m, N), Phi3(m, N) against the paths.
5. Theorem 143 (b): Observation M29 (a), (b) from the paths, split at the vertex s.
"""
from functools import lru_cache
from itertools import product
from math import comb
import sys, time

T0 = time.time()
OK = True
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20


class L:
    """Laurent polynomial in Q^(1/4): keys are 4 * exponent."""
    __slots__ = ("d",)

    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v}

    def __add__(self, o):
        r = dict(self.d)
        for k, v in o.d.items():
            r[k] = r.get(k, 0) + v
        return L(r)

    def __sub__(self, o):
        r = dict(self.d)
        for k, v in o.d.items():
            r[k] = r.get(k, 0) - v
        return L(r)

    def __mul__(self, o):
        r = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                r[k1 + k2] = r.get(k1 + k2, 0) + v1 * v2
        return L(r)

    def sh4(self, n):
        """multiply by Q^(n/4)"""
        return L({k + n: v for k, v in self.d.items()})

    def sh(self, n):
        return self.sh4(4 * n)

    def inv(self):
        return L({-k: v for k, v in self.d.items()})

    def __eq__(self, o):
        return self.d == o.d


ZERO, ONE = L(), L({0: 1})


@lru_cache(maxsize=None)
def gb(n, k):
    if k < 0 or n < 0 or k > n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    return gb(n - 1, k - 1) + gb(n - 1, k).sh(k)


def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-110s %s" % (name, "ok" if cond else "FAIL"))


@lru_cache(maxsize=None)
def Xk(k, Lv, r, s):
    """X^{(k)}_L(r, s): finitized character of M(k, k+1), from its definition (v143)"""
    assert (Lv - r + s) % 2 == 0
    p, pp = k, k + 1
    tt = ZERO
    for j in range(-(Lv + abs(r) + abs(s)) // pp - 2, (Lv + abs(r) + abs(s)) // pp + 3):
        b1 = gb(Lv, (Lv - r + s) // 2 - pp * j)
        if b1.d:
            tt = tt + b1.sh(j * (p * pp * j + pp * r - p * s))
        b2 = gb(Lv, (Lv - r - s) // 2 - pp * j)
        if b2.d:
            tt = tt - b2.sh((p * j + r) * (pp * j + s))
    return tt


# ------------------------------------------------------------------ words and paths
def words(w, a, length, end):
    """all words in D (-1), U (+1) of the given length whose walk from a stays in 1..w and ends at `end`"""
    out = []
    def rec(h, word):
        if len(word) == length:
            if h == end:
                out.append(tuple(word))
            return
        if abs(h - end) > length - len(word):
            return
        for st in (-1, 1):
            if 1 <= h + st <= w:
                word.append(st)
                rec(h + st, word)
                word.pop()
    if 1 <= a <= w:
        rec(a, [])
    return out


def eps(word):
    """eps_v for v = 0 .. C-1: vertex 0 is a turn iff the first step is U; vertex v a turn iff steps v, v+1 differ"""
    return [1 if (word[0] == 1 if v == 0 else word[v - 1] != word[v]) else 0 for v in range(len(word))]


def nU(word):
    return sum(1 for v in range(len(word)) if word[v] == 1 and (v == 0 or word[v - 1] == -1))


def Wt(word):
    return sum(v * e for v, e in enumerate(eps(word)))


def runs(word):
    """canonical form D^rho_1 U^rho_2 ...: rho_1 >= 0, the others >= 1"""
    rho, cur, cnt = [], -1, 0
    for st in word:
        if st == cur:
            cnt += 1
        else:
            rho.append(cnt)
            cur, cnt = st, 1
    rho.append(cnt)
    return rho


# ------------------------------------------------------------------ 1. Lemma P120
ok, cases = True, 0
for k in range(2, KMAX + 2):
    for rho in range(1, k + 1):
        # Y_L(r, rho) by the transfer of the last step: state (height, last step), weight u/2 for a straight vertex u
        for r in range(1, k + 1):
            for Lv in range(0, 13):
                if (Lv - r + rho) % 2:
                    continue
                tot = ZERO
                for wd in words(k, rho, Lv, r):
                    full = wd + (1,)                                   # the tail: h_{L+1} = r + 1
                    e2 = sum(u for u in range(1, Lv + 1) if full[u - 1] == full[u])   # sum of u over the straight vertices u = 1..L
                    tot = tot + L({2 * e2: 1})                          # Q^(e2/2)
                ok = ok and tot == Xk(k, Lv, r, rho).sh4((r - rho) * (r - rho + 1))
                cases += 1
check("1. Lemma P120: sum over the paths rho -> r with tail r+1 of Q^(sum of u over straight u, /2) = Q^((r-rho)(r-rho+1)/4) X_L(r,rho): %d cases, k <= %d, L <= 12" % (cases, KMAX + 1), ok)

# ------------------------------------------------------------------ 2. Lemma P121
ok, cases = True, 0
for C in range(0, 6):
    for h in product((-1, 1), repeat=C):
        E = sum(eps(h))
        for R in range(1, 8):
            reps = []
            def rec(pos, blk, r):
                if blk == R:
                    if pos == C:
                        reps.append(tuple(r))
                    return
                st = -1 if blk % 2 == 0 else 1
                q = pos
                r.append(0)
                rec(q, blk + 1, r)
                while q < C and h[q] == st:
                    q += 1
                    r[-1] += 1
                    rec(q, blk + 1, r)
                r.pop()
            rec(0, 0, [])
            gf = {}
            for r in reps:
                t = 0; s = 0
                for j in range(R - 1):
                    t += r[j]; s += t
                gf[s] = gf.get(s, 0) + 1
            par = (R - 1 - E) % 2
            if R - 1 - E - par < 0:
                want = {}
            else:
                Dn = (R - 1 - E - par) // 2
                g = gb(C + Dn, Dn)
                want = {Wt(h) + C * par + 2 * (kk // 4): v for kk, v in g.d.items()}
            ok = ok and gf == want
            cases += 1
check("2. Lemma P121: the weak factorizations of a word into R blocks, by the sum of the cuts, are a Gaussian binomial: %d cases" % cases, ok)

# ------------------------------------------------------------------ 3. Lemma P122
ok, cases, npaths = True, 0, 0
for w in range(1, 6):
    for sigma in (0, 1):
        for a in (range(1, w + 1) if sigma == 0 else (w,)):
            for endtop in (0, 1):
                seen = {}
                count = {}
                for Cp in range(0, 12):
                    for g in words(w + 1, a + sigma, Cp, (w + 1) if endtop else 1):
                        rho = runs(g) if Cp else ([0] if not endtop else [])
                        R = len(rho)
                        if Cp and (R % 2 == 1) == bool(endtop):
                            ok = False
                        if R == 0:
                            continue                                    # the empty path from the top to the top
                        if rho[0] < sigma:
                            ok = False
                        r = [rho[0] - sigma] + [x - 1 for x in rho[1:]]
                        h = tuple(st for j, x in enumerate(r) for st in ((-1,) * x if j % 2 == 0 else (1,) * x))
                        C = len(h)
                        # h is a path in 1..w from a to 1 (or to the top w)
                        ht, good = a, 1 <= a <= w
                        for st in h:
                            ht += st
                            good = good and 1 <= ht <= w
                        good = good and ht == (w if endtop else 1)
                        # the multiplicities of the cuts
                        m = [0] * (C + 1)
                        t = 0
                        for j in range(R - 1):
                            t += r[j]
                            m[t] += 1
                        e = eps(h) + [0]
                        d = [(m[v] - e[v]) for v in range(C + 1)]
                        if C >= 1:
                            good = good and all(x >= 0 and x % 2 == 0 for x in d)
                            d = [x // 2 for x in d]
                            good = good and sum(d) == nU(g) - nU(h)
                            good = good and Wt(g) == Wt(h) + 2 * sum(v * x for v, x in enumerate(d)) + (R - 1) * sigma + (R - 1) * (R - 2) // 2
                        else:
                            good = good and Wt(g) == (R - 1) * sigma + (R - 1) * (R - 2) // 2
                        good = good and Cp == C + sigma + R - 1
                        key = (h, tuple(m))
                        good = good and key not in seen
                        seen[key] = 1
                        count[(Cp, nU(g))] = count.get((Cp, nU(g)), 0) + 1
                        ok = ok and good
                        npaths += 1
                # surjectivity: the number of g with (C', n') against the sum over h of the binomial coefficients
                for (Cp, n2), val in count.items():
                    R = 2 * n2 + (0 if endtop else 1)
                    C = Cp - sigma - (R - 1)
                    want = 0
                    if C >= 0:
                        for h in words(w, a, C, w if endtop else 1):
                            if n2 - nU(h) >= 0:
                                want += comb(n2 - nU(h) + C, C)
                    ok = ok and want == val
                    cases += 1
check("3. Lemma P122: contraction of the paths in 1..w+1 (w <= 5, length <= 11): into, injective, onto, weights: %d paths, %d counts" % (npaths, cases), ok)

# ------------------------------------------------------------------ 4. Theorem 143 (a): the tuple sums
def tuples(k, total):
    def rec(i, lo, rem):
        if i == k - 1:
            if rem >= lo:
                yield (rem,)
            return
        for v in range(lo, rem // (k - i) + 1):
            for rest in rec(i + 1, v, rem - v):
                yield (v,) + rest
    return rec(1, 0, total)


def Phi(k, l, N, b):
    """dict m -> sum over the tuples with n_{k-1} = m, c_{k-1} = N of Q^(e_0) prod_{i<=k-2} [n_{i+1}-n_i+c_i; c_i] (b = 0: F_1, b = 1: F_3; e_0 as in v101)"""
    chi = [1 if l > i else 0 for i in range(1, k)]
    tw = N - sum(chi) + b * (k - 1)
    out = {}
    if tw % 2 or tw < 0:
        return out
    for ns in tuples(k, tw // 2):
        m = ns[-1]
        cs, acc = [], 0
        for i in range(k - 1):
            acc += 2 * ns[i] + chi[i] - b
            cs.append(acc)
        if any(x < 0 for x in cs):
            continue
        e0 = -sum(n * n + (1 - b) * n for n in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * N
        bb = ONE
        for i in range(k - 2):
            bb = bb * gb(ns[i + 1] - ns[i] + cs[i], cs[i])
            if not bb.d:
                break
        if bb.d:
            out[m] = out.get(m, ZERO) + bb.sh(e0)
    return {m: v for m, v in out.items() if v.d}


def pathsum(k, l, N, b):
    """dict m -> sum over the paths of N steps in 1..k from l to 1 (b = 0) or to k (b = 1) with m runs of up-steps of Q^(W/2)"""
    out = {}
    for g in words(k, l, N, k if b else 1):
        m = nU(g)
        out[m] = out.get(m, ZERO) + L({2 * Wt(g): 1})
    return out


ok, cases = True, 0
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        for N in range(0, NMAX + 1):
            for b in (0, 1):
                A = Phi(k, l, N, b)
                B = pathsum(k, l, N, b)
                shift = -(N - l + 1) if b == 0 else (N - k + l)
                B = {m: v.sh4(shift) for m, v in B.items()}
                ok = ok and A == B
                cases += 1
check("4. Theorem 143 (a): Phi(m,N) = Q^(-(N-l+1)/4) sum Q^(W/2), Phi3(m,N) = Q^((N-k+l)/4) sum Q^(W/2): %d cases, k <= %d, N <= %d" % (cases, KMAX, NMAX), ok)

# ------------------------------------------------------------------ 5. M29 (a), (b) from the definitions of the rule
ok, cases = True, 0
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        for N in range(0, NMAX + 1):
            A1, A3 = Phi(k, l, N, 0), Phi(k, l, N, 1)
            for s in range(0, N + 1):
                # F_1: kappa = N - s
                kap = N - s
                lhs = ZERO
                for m, v in A1.items():
                    lhs = lhs + v.sh(s * (s + 1) // 2 - m * s)
                rhs = ZERO
                for rho in range(1, k + 1):
                    if (kap - rho - 1) % 2 == 0 and (s - l + rho) % 2 == 0:
                        rhs = rhs + (Xk(k, s, l, rho) * Xk(k, kap, 1, rho).inv()).sh4(s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho))
                ok = ok and lhs == rhs
                # F_3: kappa = N - s + 1
                kap = N - s + 1
                lhs = ZERO
                for m, v in A3.items():
                    lhs = lhs + v.sh(s * (s + 1) // 2 - m * s - kap)
                rhs = ZERO
                for rho in range(1, k + 1):
                    if (kap - 1 - 1 + (k + 1 - rho)) % 2 == 0 and (s - l + rho) % 2 == 0:
                        rhs = rhs + (Xk(k, s, l, rho) * Xk(k, kap - 1, 1, k + 1 - rho).inv()).sh4(
                            s * s + kap * kap - 6 * kap + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k + 1)
                ok = ok and lhs == rhs
                cases += 2
check("5. Observation M29 (a), (b) from the rule of v101: %d cases, k <= %d, s + kappa <= %d" % (cases, KMAX, NMAX + 1), ok)

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
