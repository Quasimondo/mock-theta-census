"""Reading request L6 (docs/literature-requests.md): Bringmann-Lovejoy-Rolen, arXiv:1603.01783v3,
Proposition 3.2 (3.8) and the F_2, F_4 lines of the proof of Theorem 1.1, as read from the page images (pp. 15-17)
by the research session on 23 Dec 2026. Exact integer arithmetic, truncated at q^90. Run with argument k1, k2, k3 or rest (in parallel: about a minute).
 1. (3.8) for F_4 (read from the image) = the definition (1.4) of F_4 (read from the image, p. 2), k <= 3.
 2. (3.8) for F_1 = the definition (1.4) of F_1 (control on the reading of (3.8)), k <= 3.
 3. k = 1: 2 F_2(1,1;q) from (3.8) = sigma(q^2) (BLR (1.5)), F_4(1,1;q) from (3.8) = -sigma*(-q) (BLR (1.6)).
 4. Our cone sums (all-k paper, (2.Np) with p = 2k+2, p' = 2k+1): N+_(2k,beta) = 2 F_2 from (3.8), N+_(0,beta) = -F_4 from (3.8).
 5. The exponents of BLR's F_2 data: F_2(q^2) summand exponent = (1/2)((M+1)(n+a1)^2 - (M-1)(nu+a2)^2) + const
    with M = 4k+3, a = (k/(2(k+1)), (2k-2l+1)/(2(2k+1))), and the same with a1 = 0 for F_4."""
import sys
from fractions import Fraction as Fr
from functools import lru_cache
N = 90
def mul(a, b):
    c = [0]*(N+1)
    for i, x in enumerate(a):
        if x:
            for j in range(N+1-i):
                if b[j]: c[i+j] += x*b[j]
    return c
def mono(e, c=1):
    a = [0]*(N+1)
    if 0 <= e <= N: a[e] = c
    return a
@lru_cache(None)
def poch(step, start, n, sign=-1):   # prod_{i<n} (1 + sign q^{start+step i}), as a tuple
    r = mono(0)
    for i in range(n):
        e = start+step*i
        if e > N: continue
        if e == 0: r = [x*(1+sign) for x in r]; continue
        r = [r[j] + (sign*r[j-e] if j >= e else 0) for j in range(N+1)]
    return tuple(r)
@lru_cache(None)
def qbin(A, B):
    if B < 0 or B > A: return tuple([0]*(N+1))
    B = min(B, A-B)
    r = list(poch(1, A-B+1, B))
    for i in range(1, B+1):                      # divide by (1 - q^i)
        for j in range(i, N+1): r[j] += r[j-i]
    return tuple(r)
@lru_cache(None)
def H(n, k, l, b):
    tot = [0]*(N+1)
    def rec(ns):
        if len(ns) == k-1:
            seq = ns + [n]
            e = sum(x*x + (1-b)*x for x in ns)
            if e > N: return
            term = mono(e)
            for j in range(1, k):
                nj, nj1 = seq[j-1], seq[j]
                ci = sum(2*seq[r-1] + (1 if r < l else 0) for r in range(1, j+1)) - b*j
                term = mul(term, qbin(nj1-nj+ci, nj1-nj))
            for i in range(N+1): tot[i] += term[i]
            return
        lo = ns[-1] if ns else 0
        for m in range(lo, n+1):
            if m*m > N: break
            rec(ns+[m])
    rec([])
    return tuple(tot)
def addto(s, t):
    for i in range(N+1): s[i] += t[i]
def F1_def(k, l):
    s = [0]*(N+1); n = 0
    while n*(n+1)//2 <= N:
        addto(s, mul(mul(list(poch(1, 1, n)), mono(n*(n+1)//2, (-1)**n)), H(n, k, l, 0))); n += 1
    return s
def F4_def(k, l):
    s = [0]*(N+1)
    for n in range(1, N+1):   # (-1;q)_n (q)_{n-1} (-q)^n H_n(k,l;1;q)
        addto(s, mul(mul(mul(list(poch(1, 0, n, +1)), list(poch(1, 1, n-1))), mono(n, (-1)**n)), H(n, k, l, 1)))
    return s
def ex(k, l, nu): return Fr(1, 2)*((2*k+1)*nu*nu + (2*k-(2*l-1))*nu)
def F1_38(k, l):
    s = [0]*(N+1)
    for n in range(0, 40):
        for nu in range(-n, n+1):
            e0 = (k+1)*n*n + k*n + n*(n+1)//2 - ex(k, l, nu); assert e0.denominator == 1
            addto(s, mono(int(e0), (-1)**(n+nu))); addto(s, mono(int(e0)+2*n+1, -(-1)**(n+nu)))
    return s
def F2x2_38(k, l):   # 2 F_2 from (3.8)
    s = [0]*(N+1)
    for n in range(0, 40):
        for nu in range(-n, n+1):
            e0 = (k+1)*n*n + k*n - ex(k, l, nu); assert e0.denominator == 1
            addto(s, mono(int(e0), (-1)**(n+nu))); addto(s, mono(int(e0)+2*n+1, -(-1)**(n+nu)))
    return s
def F4_38(k, l):
    s = [0]*(N+1)
    for n in range(1, 40):
        for nu in range(-n, n):
            e0 = (k+1)*n*n - ex(k, l, nu); assert e0.denominator == 1
            addto(s, mono(int(e0), -2*(-1)**(n+nu)))
    return s
def Nplus(k, alpha, beta):  # all-k paper (eq:Np), second family: p = 2k+2, p' = 2k+1
    p, pp = 2*k+2, 2*k+1; s = [0]*(N+1)
    c = Fr(alpha*alpha, 8*p) - Fr(beta*beta, 8*pp)
    for n in range(-40, 41):
        for nu in range(-40, 41):
            X, Y = 2*p*n+alpha, 2*pp*nu+beta
            if pp*abs(X) > p*abs(Y):
                e = Fr(X*X, 8*p) - Fr(Y*Y, 8*pp) - c; assert e.denominator == 1
                addto(s, mono(int(e), (-1)**(n+nu)))
    return s
ok = True
def check(name, a, b):
    global ok
    r = list(a) == list(b); ok &= r
    print(f"{'PASS' if r else 'FAIL'}  {name}", flush=True)
part = sys.argv[1] if len(sys.argv) > 1 else "all"
if part.startswith("k"):
    k = int(part[1:])
    for l in range(1, k+1):
        beta = 2*k-2*l+1
        check(f"1. k={k} l={l}: F4 (3.8) = F4 (1.4)", F4_38(k, l), F4_def(k, l))
        check(f"2. k={k} l={l}: F1 (3.8) = F1 (1.4)", F1_38(k, l), F1_def(k, l))
        check(f"4. k={k} l={l}: N+_(2k,{beta}) = 2F2 (3.8)", Nplus(k, 2*k, beta), F2x2_38(k, l))
        check(f"4. k={k} l={l}: N+_(0,{beta}) = -F4 (3.8)", Nplus(k, 0, beta), [-v for v in F4_38(k, l)])
if part in ("rest", "all"):
    sig = mono(0)                         # sigma(q) = 1 + sum (-1)^n q^{n+1} (q)_n  (BLR (1.8))
    for n in range(0, N): addto(sig, mul(mono(n+1, (-1)**n), list(poch(1, 1, n))))
    sig2 = [sig[e//2] if e % 2 == 0 else 0 for e in range(N+1)]
    check("3. k=1: 2F2(1,1) (3.8) = sigma(q^2)", F2x2_38(1, 1), sig2)
    sst = [0]*(N+1)                       # sigma*(q) = -2 sum q^{n+1} (q^2;q^2)_n  (BLR (1.11))
    for n in range(0, N): addto(sst, mul(mono(n+1, -2), list(poch(2, 2, n))))
    check("3. k=1: F4(1,1) (3.8) = -sigma*(-q)", F4_38(1, 1), [-v*(-1)**e for e, v in enumerate(sst)])
    for k in (1, 2, 3, 5):
        for l in range(1, k+1):
            M = 4*k+3; a2 = Fr(2*k-2*l+1, 2*(2*k+1))
            for a1, lin in ((Fr(k, 2*(k+1)), 1), (Fr(0), 0)):
                diffs = {2*((k+1)*n*n + lin*k*n - ex(k, l, nu)) - Fr(1, 2)*((M+1)*(n+a1)**2 - (M-1)*(nu+a2)**2)
                         for n in range(-3, 4) for nu in range(-3, 4)}
                alpha = 2*k if lin else 0
                twoc = 2*(Fr(alpha*alpha, 8*(2*k+2)) - Fr((2*k-2*l+1)**2, 8*(2*k+1)))
                r = diffs == {-twoc}; ok &= r     # S = q^{2c} * (series at q^2): exponent(S) = 2E + 2c
                print(f"{'PASS' if r else 'FAIL'}  5. k={k} l={l} {'F2' if lin else 'F4'}: Q_M(r+a) = (summand exponent at q^2) + 2c, 2c of the all-k paper")
print("ALL PASS" if ok else "SOME FAIL")
