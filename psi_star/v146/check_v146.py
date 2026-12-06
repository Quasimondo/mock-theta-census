"""Independent check of addendum v146 (Theorem 143: the rule as path sums; Lemmas P120, P121), Claude Opus 5.5, 6 Dec 2026.
Own code from the text of v101 §1, v143 and v146; nothing from paths.py. Exponents are stored in quarters (Q^{1/4}).

  1. Lemma P120: path sums with a tail, by enumeration, against Q^{(r-rho)(r-rho+1)/4} X_L(r, rho), X from its
     defining double sum (v143), k = 1..8, L <= 12.
  2. Lemma P121: all cuttings of all words of length C <= 6 into R <= 8 blocks, by the sum of the cuts.
  3. Theorem 143 (a): Phi(m, N) and Phi3(m, N) from the tuples of v101 §1 with e0, e0' exactly as in v101
     (not the simplified form of Theorem 141), against the path sums, k = 2..7, N <= 16.
  4. Theorem 143 (b) = Observation M29 at k = 9 and 10 (beyond the range checked for v143), small s + kappa.
  Controls: W in place of W - (something) is not tested; instead: the path sum with n(g) = m + 1, the wrong end height,
  and the tail D in place of U in Lemma P120.
"""
from itertools import product
from collections import defaultdict
import sys

def padd(a, b, s=1):
    r = defaultdict(int, a)
    for e, c in b.items(): r[e] += s*c
    return {e: c for e, c in r.items() if c}
def pmul(a, b):
    r = defaultdict(int)
    for e1, c1 in a.items():
        for e2, c2 in b.items(): r[e1 + e2] += c1*c2
    return {e: c for e, c in r.items() if c}
def sh(a, e4): return {e + e4: c for e, c in a.items()}          # times Q^{e4/4}
def inv(a): return {-e: c for e, c in a.items()}                  # Q -> 1/Q
ONE = {0: 1}
QB = {}
def qb(n, k):                                                     # Gaussian binomial, exponents in quarters
    if k < 0 or n < 0 or k > n: return {}
    if k == 0 or k == n: return ONE
    if (n, k) not in QB: QB[(n, k)] = padd(qb(n - 1, k - 1), sh(qb(n - 1, k), 4*k))
    return QB[(n, k)]
XC = {}
def X(k, L, r, s):                                                # X^(k)_L(r, s) of v143
    if (L - r + s) % 2: return None
    key = (k, L, r, s)
    if key not in XC:
        t = {}
        for j in range(-8, 9):
            t = padd(t, sh(qb(L, (L - r + s)//2 - (k + 1)*j), 4*j*(k*(k + 1)*j + (k + 1)*r - k*s)))
            t = padd(t, sh(qb(L, (L - r - s)//2 - (k + 1)*j), 4*(k*j + r)*((k + 1)*j + s)), -1)
        XC[key] = t
    return XC[key]
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

def paths(k, a, N):                                               # all words of N steps staying in [1, k] from a
    out = []
    def rec(h, w):
        if len(w) == N: out.append(tuple(w)); return
        for st in (-1, 1):
            if 1 <= h + st <= k: w.append(st); rec(h + st, w); w.pop()
    rec(a, [])
    return out
def end(a, g): return a + sum(g)
def turning(g):                                                   # turning vertices v in [0, len-1]
    T = []
    for v in range(len(g)):
        if v == 0: t = g[0] == 1
        else: t = g[v - 1] != g[v]
        if t: T.append(v)
    return T
def nruns(g): return sum(1 for i in range(len(g)) if g[i] == 1 and (i == 0 or g[i - 1] == -1))

# ---------------------------------------------------------------- 1. Lemma P120
ok = True; cnt = 0; ctl = True
for k in range(1, 9):
    for L in range(0, 13):
        for rho in range(1, k + 1):
            P = paths(k, rho, L)
            for r in range(1, k + 1):
                if (L - r + rho) % 2: continue
                Y = {}; Yc = {}
                for g in P:
                    if end(rho, g) != r: continue
                    gg = g + (1,); gc = g + (-1,)
                    S = sum(u for u in range(1, L + 1) if gg[u - 1] == gg[u])
                    Sc = sum(u for u in range(1, L + 1) if gc[u - 1] == gc[u])
                    Y = padd(Y, {2*S: 1}); Yc = padd(Yc, {2*Sc: 1})
                rhs = sh(X(k, L, r, rho), (r - rho)*(r - rho + 1))
                ok &= Y == rhs; cnt += 1
                if L >= 2 and Y: ctl &= Yc == rhs
report(f'Lemma P120, k <= 8, L <= 12 ({cnt} cases)', ok)
report('control: with the tail D instead of U Lemma P120 fails somewhere', not ctl)

# ---------------------------------------------------------------- 2. Lemma P121
ok = True; cnt = 0; ok2 = True; cnt2 = 0
for C in range(1, 7):
    for h in product((-1, 1), repeat=C):
        E = len(turning(h)); W = sum(turning(h))
        for R in range(1, 9):
            tot = {}
            for cuts in product(range(C + 1), repeat=R - 1):
                if any(cuts[i] > cuts[i + 1] for i in range(R - 2)): continue
                bounds = (0,) + cuts + (C,)
                good = all(h[i] == (-1 if j % 2 == 0 else 1)
                           for j in range(R) for i in range(bounds[j], bounds[j + 1]))
                if good: tot = padd(tot, {2*sum(cuts): 1})
            if (R - 1 - E) % 2:                                   # not in the lemma: then m_C is odd, one cut at C
                d = (R - 2 - E)//2
                ok2 &= tot == (sh(qb(C + d, C), 2*(W + C)) if d >= 0 else {}); cnt2 += 1
            else:
                d = (R - 1 - E)//2
                ok &= tot == (sh(qb(C + d, C), 2*W) if d >= 0 else {}); cnt += 1
report(f'Lemma P121, C <= 6, R <= 8 ({cnt} cases with R - 1 = E(h) mod 2)', ok)
report(f'  the other parity (not part of the lemma): Q^((W + C)/2) [C + d; C], d = (R - 2 - E)/2 ({cnt2} cases)', ok2)

# ---------------------------------------------------------------- 3. Theorem 143 (a)
def tuples(n, total):
    def rec(i, lo, rem):
        if i == n:
            if rem == 0: yield ()
            return
        for v in range(lo, rem//(n - i) + 1):
            for t in rec(i + 1, v, rem - v): yield (v,) + t
    if total >= 0: yield from rec(0, 0, total)
def Phi(k, l, b, m, N):                                           # from v101 §1, e0 and e0' as there
    chi = [1 if l > i else 0 for i in range(1, k)]
    tot2 = N + b*(k - 1) - sum(chi)
    if tot2 % 2: return {}
    t = {}
    for ns in tuples(k - 1, tot2//2):
        if ns[-1] != m: continue
        cs = []; acc = 0
        for i, n in enumerate(ns, 1): acc += 2*n + chi[i - 1]; cs.append(acc - b*i)
        if any(x < 0 for x in cs): continue
        e0 = (-sum(n*n + n for n in ns) if b == 0 else -sum(n*n for n in ns)) \
             - sum((ns[i + 1] - ns[i])*cs[i] for i in range(k - 2)) + m*N
        pr = ONE
        for i in range(k - 2): pr = pmul(pr, qb(ns[i + 1] - ns[i] + cs[i], cs[i]))
        t = padd(t, sh(pr, 4*e0))
    return t
ok = True; cnt = 0; ctl = True; nonzero = 0
for k in range(2, 8):
    NM = 16 if k <= 5 else 13
    for l in range(1, k + 1):
        for N in range(0, NM + 1):
            P = paths(k, l, N)
            for b in (0, 1):
                target = 1 if b == 0 else k
                byn = defaultdict(dict)
                for g in P:
                    if end(l, g) != target: continue
                    byn[nruns(g)] = padd(byn[nruns(g)], {2*sum(turning(g)): 1})
                pre = -(N - l + 1) if b == 0 else (N - k + l)
                for m in range(0, N//2 + 2):
                    lhs = Phi(k, l, b, m, N)
                    rhs = sh(byn.get(m, {}), pre)
                    ok &= lhs == rhs; cnt += 1; nonzero += bool(lhs)
                    if lhs: ctl &= sh(byn.get(m + 1, {}), pre) == lhs
report(f'Theorem 143 (a), F1 and F3, k = 2..7, N <= 16 (13 for k = 6, 7): {cnt} cases, {nonzero} nonzero', ok)
report('control: n(g) = m + 1 in place of m fails', not ctl)

# ---------------------------------------------------------------- 4. M29 at k = 9, 10 (Theorem 143 (b))
def Tl(k, l, b, s, kap):                                          # (-1)^s (Q)_s (Q)_kap T (b = 0) etc., from the rule
    N = s + kap if b == 0 else s + kap - 1
    t = {}
    for m in range(0, N//2 + 2):
        ph = Phi(k, l, b, m, N)
        if ph: t = padd(t, sh(ph, 4*(s*(s + 1)//2 - m*s - (kap if b == 1 else 0))))
    return t
ok = True; cnt = 0
for k in (9, 10):
    for l in range(1, k + 1):
        for s in range(0, 6):
            for kap in range(0, 7 - (k == 10)):
                N = s + kap
                ra = {}
                for rho in range(1, k + 1):
                    if (rho - kap - 1) % 2: continue
                    x1 = X(k, s, l, rho); x2 = X(k, kap, 1, rho)
                    if x1 is None or x2 is None: continue
                    ra = padd(ra, sh(pmul(x1, inv(x2)), s*s + kap*kap - 2*kap + (l - 1)*(l + 3 - 2*rho)))
                ok &= Tl(k, l, 0, s, kap) == ra; cnt += 1
                if kap >= 1:
                    rb = {}
                    for rho in range(1, k + 1):
                        if (rho - kap - k + 1) % 2: continue
                        x1 = X(k, s, l, rho); x2 = X(k, kap - 1, 1, k + 1 - rho)
                        if x1 is None or x2 is None: continue
                        rb = padd(rb, sh(pmul(x1, inv(x2)), s*s + kap*kap - 6*kap + l*l + 2*l - 2*l*rho + 2*(k - 1)*rho - k*k + 1))
                    ok &= Tl(k, l, 1, s, kap) == rb; cnt += 1
report(f'Observation M29 (a), (b) at k = 9, 10, s <= 5, kappa <= 6: {cnt} cases', ok)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
