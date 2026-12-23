"""Reading request L1 (Foda-Welsh, Melzer's identities revisited, arXiv:math/9811156v1),
checked against the definitions as read from the PAGE IMAGES of pp. 5-8 (23 Dec 2026).

Definitions as printed (p. 5-6): paths h_0..h_L in [1, p'-1], steps +-1, h_0 = a, h_L = b,
extra point h_{L+1} = c = b +- 1.
  (1) wt^III(h) = sum_{i=1}^L i c^III(h_{i-1},h_i,h_{i+1}),  c^III = 1/2 at straight vertices, 0 at turning ones
  (6) wt^II(h)  = sum_{i=1}^L i c^II(...),                     c^II  = 1/2 at turning vertices, 0 at straight ones
  (2) X_L(a,b,c;q) = sum q^{wt^III},  (7) x_L(a,b,c;q) = sum q^{wt^II}
  (3) X_L(a,b,c) = q^{-(a-b)(a-c)/4} chi^{p'-1,p'}_{a,b,c}(L)
  (4) chi = sum_l q^{l((p'-1)(l p'-a)+p' r)} [L; (L+a-b)/2 - p' l]
          - sum_l q^{(l p'-l+r)(l p'+a)} [L; (L+a-b)/2 - p' l - a],   r = (b+c-1)/2
  (8) Lemma 2.1: x_L(a,b,c;q) = q^{L(L+1)/4} X_L(a,b,c;1/q)
  (9),(10): wt(h) = sum c(...), c = x at a peak (h-1,h,h-1), y at a valley (h+1,h,h+1),
          x = (i-(h-a))/2, y = (i+(h-a))/2;  chi^{1,p'}_{a,b,c}(L) = sum q^{wt}
  (11) Lemma 2.3: chi^{1,p'}_{a,b,b+-1}(L) = q^{-(L +- (a-b))/4} x_L(a,b,b+-1)
  Lemma 2.4: chi^{1,p'}_{a,b,c}(L;q) = q^{(L^2-(a-b)^2)/4} chi^{p'-1,p'}_{a,b,c}(L;1/q)

Then the two lines asked for in L1 (summation by parts), path identities only:
  (A) v146 words g in [1,k] from l to 1 (vertex 0 judged as after a down-step, last vertex not judged),
      W(g) = sum of turning positions, n(g) = number of up-runs; Bressoud weight w of the reversed path
      (heights shifted by -1: from 0 to l-1 in [0, k-1]) = sum of x over peaks.  Claim:
      w = N n(g) - W(g)/2 - (N + 1 - l)/4.
  (B) M113 (a) of v271 from Lemma P120 of v146: D_{0,L}(h,a;q) = q^{(L^2 + r - rho)/4} Y_L(r,rho;1/q),
      r = a+1, rho = h+1, Y_L of Lemma P120 (straight vertices in [1,L], tail U).
  (C) M113 (b) of v271 from Theorem 143 (a) of v146 (its path side), with the cut:
      Q^{s(s+1)/2} sum_m Q^{-sm} Q^{-(N-l+1)/4} sum_{n(g)=m} Q^{W(g)/2}
        = Q^{s(s+1)/2-(c-l+1)/2} sum_h D_{0,kappa}(h,0;Q) D_{0,s}(h,l-1;1/Q).
"""
from fractions import Fraction as Fr
from itertools import product
import sys

def padd(A, B, s=1):
    C = dict(A)
    for e, v in B.items():
        C[e] = C.get(e, 0) + s * v
        if C[e] == 0: del C[e]
    return C
def pshift(A, e0): return {e + e0: v for e, v in A.items()}
def pinv(A): return {-e: v for e, v in A.items()}
def pmul(A, B):
    C = {}
    for e, v in A.items():
        for f, w in B.items():
            C[e + f] = C.get(e + f, 0) + v * w
    return {e: v for e, v in C.items() if v}

def qbin(A, B):
    if B < 0 or B > A: return {}
    # coefficients of the Gaussian binomial via DP
    poly = [1]
    for i in range(1, B + 1):
        # multiply by (1 - q^{A-B+i}) / (1 - q^i)
        num = [0] * (len(poly) + A - B + i)
        for j, c in enumerate(poly):
            num[j] += c; num[j + A - B + i] -= c
        # divide by (1 - q^i)
        out = [0] * (len(num) - i)
        for j in range(len(out)):
            out[j] = num[j] + (out[j - i] if j >= i else 0)
        poly = out
    return {Fr(j): c for j, c in enumerate(poly) if c}

def paths(lo, hi, a, b, L):
    if L == 0:
        if a == b: yield (a,)
        return
    for st in product((1, -1), repeat=L):
        h = [a]
        ok = True
        for s in st:
            h.append(h[-1] + s)
            if not lo <= h[-1] <= hi: ok = False; break
        if ok and h[-1] == b: yield tuple(h)

def turning(h, i):  # vertex i with neighbours h[i-1], h[i+1]
    return h[i - 1] == h[i + 1]

def fw_weights(h, c):
    hh = list(h) + [c]; L = len(h) - 1
    w3 = sum(Fr(i, 2) for i in range(1, L + 1) if not turning(hh, i))
    w2 = sum(Fr(i, 2) for i in range(1, L + 1) if turning(hh, i))
    a = h[0]; w = Fr(0)
    for i in range(1, L + 1):
        if hh[i - 1] == hh[i + 1] == hh[i] - 1:   w += Fr(i - (hh[i] - a), 2)   # peak: x
        elif hh[i - 1] == hh[i + 1] == hh[i] + 1: w += Fr(i + (hh[i] - a), 2)   # valley: y
    return w3, w2, w

def chi_printed(pp, a, b, c, L, sign_r=1):
    r = Fr(b + c - 1, 2); assert r.denominator == 1; r = int(r)
    out = {}
    for l in range(-L - 2, L + 3):
        out = padd(out, pshift(qbin(L, (L + a - b) // 2 - pp * l), Fr(l * ((pp - 1) * (l * pp - a) + pp * r))))
        out = padd(out, pshift(qbin(L, (L + a - b) // 2 - pp * l - a), Fr((l * pp - l + r) * (l * pp + a))), -1)
    return out

def mono(e): return {Fr(e): 1}

def part(which):
    ok = True; n = {}
    def rep(name, r):
        nonlocal ok
        n.setdefault(name, [0, 0]); n[name][0] += 1; n[name][1] += (not r); ok &= r
    if which == 'fw':
        for pp in range(3, 8):
            for L in range(0, 11 if pp <= 5 else 9):
                for a in range(1, pp):
                    for b in range(1, pp):
                        if (L + a - b) % 2: continue
                        P = list(paths(1, pp - 1, a, b, L))
                        for c in (b - 1, b + 1):
                            if not 1 <= c <= pp - 1: continue
                            X = {}; x = {}; c1 = {}
                            for h in P:
                                w3, w2, w = fw_weights(h, c)
                                X = padd(X, mono(w3)); x = padd(x, mono(w2)); c1 = padd(c1, mono(w))
                            rep('(8) Lemma 2.1', x == pshift(pinv(X), Fr(L * (L + 1), 4)))
                            ch = chi_printed(pp, a, b, c, L)
                            rep('(3) as printed, sign -', X == pshift(ch, Fr(-(a - b) * (a - c), 4)))
                            rep('(3) with sign +', X == pshift(ch, Fr((a - b) * (a - c), 4)))
                            pm = 1 if c == b + 1 else -1
                            rep('(11) Lemma 2.3', c1 == pshift(x, Fr(-(L + pm * (a - b)), 4)))
                            rep('Lemma 2.4', c1 == pshift(pinv(ch), Fr(L * L - (a - b) ** 2, 4)))
    elif which == 'ours':
        for k in range(2, 7):
            for N in range(0, 13 if k <= 4 else 11):
                for l in range(1, k + 1):
                    # (A): words g in [1,k] from l to 1
                    for g in paths(1, k, l, 1, N):
                        st = [g[i + 1] - g[i] for i in range(N)]
                        ext = [-1] + st
                        turn = [v for v in range(N) if ext[v] != ext[v + 1]]
                        W = sum(turn); ng = sum(1 for v in range(N) if ext[v + 1] == 1 and ext[v] == -1)
                        rev = [x - 1 for x in reversed(g)]          # Bressoud path from 0 to l-1 in [0,k-1]
                        w = sum(i for i in range(1, N) if rev[i - 1] < rev[i] > rev[i + 1])
                        rep('(A) w = N n(g) - W/2 - (N+1-l)/4', Fr(w) == N * ng - Fr(W, 2) - Fr(N + 1 - l, 4))
                # (B): D_{0,L}(h,a;q) against Y_L(r,rho;1/q), r = a+1, rho = h+1
                for h0 in range(0, k):
                    for a0 in range(0, k):
                        L = N
                        if (L + a0 - h0) % 2: continue
                        D = {}; Y = {}
                        for p in paths(0, k - 1, h0, a0, L):
                            D = padd(D, mono(sum(i for i in range(1, L) if p[i - 1] < p[i] > p[i + 1])))
                            hh = [x + 1 for x in p] + [a0 + 2]   # tail U
                            Y = padd(Y, mono(Fr(sum(u for u in range(1, L + 1) if hh[u - 1] != hh[u + 1]), 2)))
                        rep('(B) D(h,a;q) = q^{(L^2+r-rho)/4} Y(1/q)', D == pshift(pinv(Y), Fr(L * L + a0 - h0, 4)))
        # (C): M113 (b) from the path side of Theorem 143 (a)
        cache = {}
        def Dsum(h0, a0, L, k):
            key = (h0, a0, L, k)
            if key not in cache:
                D = {}
                for p in paths(0, k - 1, h0, a0, L):
                    D = padd(D, mono(sum(i for i in range(1, L) if p[i - 1] < p[i] > p[i + 1])))
                cache[key] = D
            return cache[key]
        for k in range(2, 6):
            for l in range(1, k + 1):
                for s in range(0, 7):
                    for kap in range(0, 7):
                        N = s + kap
                        if N > (11 if k <= 3 else 9): continue
                        lhs = {}
                        for g in paths(1, k, l, 1, N):
                            st = [g[i + 1] - g[i] for i in range(N)]; ext = [-1] + st
                            W = sum(v for v in range(N) if ext[v] != ext[v + 1])
                            ng = sum(1 for v in range(N) if ext[v + 1] == 1 and ext[v] == -1)
                            lhs = padd(lhs, mono(Fr(s * (s + 1), 2) - s * ng - Fr(N - l + 1, 4) + Fr(W, 2)))
                        rhs = {}
                        for h0 in range(0, k):
                            rhs = padd(rhs, pmul(Dsum(h0, 0, kap, k), pinv(Dsum(h0, l - 1, s, k))))
                        rhs = pshift(rhs, Fr(s * (s + 1), 2) - Fr(N - l + 1, 2))
                        rep('(C) M113 (b) from Theorem 143 (a) + (A) + cut', lhs == rhs and (lhs != {} or True))
    for name, (t, f) in n.items():
        print(f"{'PASS' if f == 0 else ('FAIL' if f == t else 'MIXED')}  {name}: {t} cases, {f} fail")
    return ok

if __name__ == '__main__':
    parts = sys.argv[1:] or ['fw', 'ours']
    res = [part(p) for p in parts]
