"""
addendum v208: the Bailey pairs of the seventh order mock theta functions with one parameter of Bailey's lemma at infinity:
three q-hypergeometric series for the ideals of Q(sqrt 5); and the series that the pair of F_2 gives in base Q^2 (no third
series of Q(sqrt 3)).

  U_n = sum_{j=1}^n (-1)^(n-j) x^C(n-j,2) [n+j-1; 2j-1] (x)_(j-1)                                   (v207)
  G_0 = sum_{n>=1} (-1)^n x^(n(n+1)/2) (x)_(n-1) (x)_n/(x)_(2n),   G_1 = sum_{n>=1} (-1)^n x^(n(n+1)/2) (x)_(n-1)^2/(x)_(2n-1),
  G_2 = sum_{n>=0} (-1)^n x^(n(n+1)/2) (x)_n^2/(x)_(2n+1)
  r(M) = sum_{d | M} chi_5(d), the number of ideals of norm M in the integers of Q(sqrt 5)

 1  Lemma P234: the pairs of F_1 (relative to 1) and F_2 (relative to x) as polynomial identities, n <= 30:
      sum_{r=1}^n (1 - x^(2r)) U_r [2n; n-r] = (1 - x^(2n)) (x)_(n-1),      sum_{r=0}^n (U_(r+1) - x^(2r) U_r) [2n+1; n-r] = (x)_n
 2  Lemma P235: sum_{n>=r} (x)_(n-1) (-1)^n x^(n(n+1)/2)/((x)_(n-r) (x)_(n+r)) = (-1)^r x^(r(r+1)/2)/(1 - x^r), 1 <= r <= 12;
      sum_{n>=1} (-1)^n x^(n(n+1)/2)/((x)_n (1 - x^n)) = -sum_i x^i/(1 - x^i);
      sum_{n>=r} (x)_n (-1)^n x^(n(n+1)/2) (1 - x)/((x)_(n-r) (x)_(n+r+1)) = (1 - x) (-1)^r x^(r(r+1)/2), r <= 12
 3  Theorem 218: G_2 = sum_{n>=1} (-1)^(n-1) x^(n(n-1)/2) (1 + x^(3n)) U_n,  G_1 = sum_{n>=1} (-1)^n x^(n(n+1)/2) (1 + x^n) U_n,
      G_0 = -sum_{n>=1} x^(n^2) + sum_{n>=1} (-1)^n x^(n(n+7)/2+1) U_n
 4  Theorem 218, the sums over the integers of Q(sqrt 5): gamma = (c + b sqrt 5)/2
 5  Corollary 71: G_2 = sum_m r(5m+1) x^m,  G_1 = -sum_m r(5m-1) x^m,  G_0 = -sum_m r(m) x^m = -sum_d chi_5(d) x^d/(1 - x^d);
      G_0(x) = G_0(x^5) + x^(-1) G_1(x^5) - x G_2(x^5)
 6  section 4: T_3(Q) = sum_n Q^n (Q^2;Q^2)_n/((-Q)_(2n+1) (1 - Q^(2n+1))) = sum_n Q^n (U_(n+1)(Q^2) - Q^(4n) U_n(Q^2))/(1 - Q^(2n+1));
      the number of its coefficients that are not zero

usage: python3 sqrt5.py [L]      (default 400)
"""
import sys, time
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time(); ALL = []
def report(name, ok):
    ALL.append(bool(ok)); print("%-4s %s" % ("ok" if ok else "FAIL", name)); sys.stdout.flush()
L = int(sys.argv[1]) if len(sys.argv) > 1 else 400
sg = lambda n: 1 - 2 * (n % 2)
C2 = lambda m: m * (m - 1) // 2
def xp(e):
    assert e >= 0
    return Z([0] * e + [1])
@lru_cache(maxsize=None)
def po(n): return Z([1]) if n <= 0 else po(n - 1) * (1 - xp(n))
@lru_cache(maxsize=None)
def gb(N, M):
    if M < 0 or N < 0 or M > N: return Z([0])
    if M == 0 or M == N: return Z([1])
    return gb(N - 1, M - 1) + xp(M) * gb(N - 1, M)
@lru_cache(maxsize=None)
def U(n): return sum((sg(n - j) * xp(C2(n - j)) * gb(n + j - 1, 2 * j - 1) * po(j - 1) for j in range(1, n + 1)), Z([0]))
# ---------------------------------------------------------------- 1
NMAX = 30
ok1 = all(sum(((1 - xp(2 * r)) * U(r) * gb(2 * n, n - r) for r in range(1, n + 1)), Z([0])) == (1 - xp(2 * n)) * po(n - 1) for n in range(1, NMAX + 1))
ok2 = all(sum(((U(r + 1) - xp(2 * r) * U(r)) * gb(2 * n + 1, n - r) for r in range(0, n + 1)), Z([0])) == po(n) for n in range(0, NMAX + 1))
report("1  Lemma P234: the pairs of F_1 and of F_2 as polynomial identities, n <= %d" % NMAX, ok1 and ok2)
# ---------------------------------------------------------------- series below x^L
def tr(p):
    c = p.coeffs()
    return Z(c[:L]) if len(c) > L else p
def mono(e, c=1):
    assert e >= 0
    return Z([0]) if e >= L else Z([0] * e + [c])
def inv(p):
    c = [int(v) for v in p.coeffs()] + [0] * L
    assert c[0] == 1
    out = [0] * L; out[0] = 1
    nz = [i for i in range(1, L) if c[i]]
    for n in range(1, L):
        t = 0
        for i in nz:
            if i > n: break
            t += c[i] * out[n - i]
        out[n] = -t
    return Z(out)
NP = int((2 * L) ** 0.5) + 3
P = [Z([1])]
for i in range(1, 2 * NP + 4): P.append(tr(P[-1] * (1 - mono(i))))
IP = {}
def ip(n):
    if n not in IP: IP[n] = inv(P[n])
    return IP[n]
def geom(e):
    out = [0] * L; k = 0
    while k * e < L: out[k * e] = 1; k += 1
    return Z(out)
# ---------------------------------------------------------------- 2
ok = True
for r in range(1, 13):
    tot = Z([0]); n = r
    while n * (n + 1) // 2 < L:
        tot = tot + sg(n) * tr(tr(tr(P[n - 1] * ip(n - r)) * ip(n + r)) * mono(n * (n + 1) // 2)); n += 1
    ok = ok and tot == sg(r) * tr(mono(r * (r + 1) // 2) * geom(r))
tot = Z([0]); n = 1
while n * (n + 1) // 2 < L:
    tot = tot + sg(n) * tr(tr(ip(n) * geom(n)) * mono(n * (n + 1) // 2)); n += 1
D = Z([0])
for i in range(1, L): D = D + tr(mono(i) * geom(i))
ok = ok and tot == -D
for r in range(0, 13):
    tot = Z([0]); n = r
    while n * (n + 1) // 2 < L:
        tot = tot + sg(n) * tr(tr(tr(tr(P[n] * ip(n - r)) * ip(n + r + 1)) * (1 - mono(1))) * mono(n * (n + 1) // 2)); n += 1
    ok = ok and tot == sg(r) * tr((1 - mono(1)) * mono(r * (r + 1) // 2))
report("2  Lemma P235: the three sums over n (r <= 12), below x^%d" % L, ok)
# ---------------------------------------------------------------- 3
def Gser(kind):
    tot = Z([0]); n = 0 if kind == 2 else 1
    while n * (n + 1) // 2 < L:
        if kind == 2: t = tr(tr(P[n] * P[n]) * ip(2 * n + 1))
        if kind == 1: t = tr(tr(P[n - 1] * P[n - 1]) * ip(2 * n - 1))
        if kind == 0: t = tr(tr(P[n - 1] * P[n]) * ip(2 * n))
        tot = tot + sg(n) * tr(t * mono(n * (n + 1) // 2)); n += 1
    return tot
G = [Gser(0), Gser(1), Gser(2)]
def Uc(n):                                               # closed form of U_n (Lemma P231 (D) of v207), truncated
    if n % 2 == 0:
        k = n // 2; return Z([0]) if k == 0 else -2 * sum((mono(3 * k * k - 2 * k - j * j - j) for j in range(0, k)), Z([0]))
    k = (n - 1) // 2; return sum((mono(3 * k * k + k - j * j) for j in range(-k, k + 1)), Z([0]))
h2 = Z([0]); h1 = Z([0]); h0 = Z([0]); n = 1
while n * (n - 1) // 2 < L:
    u = Uc(n)
    h2 = h2 - sg(n) * tr(tr(u * (1 + mono(3 * n))) * mono(n * (n - 1) // 2))
    h1 = h1 + sg(n) * tr(tr(u * (1 + mono(n))) * mono(n * (n + 1) // 2))
    h0 = h0 + sg(n) * tr(u * mono(n * (n + 7) // 2 + 1))
    if n * n < L: h0 = h0 - mono(n * n)
    n += 1
report("3  Theorem 218: the three series against the sums with U_n, below x^%d" % L, G[2] == h2 and G[1] == h1 and G[0] == h0)
# ---------------------------------------------------------------- 4: sums over gamma = (c + b sqrt5)/2
def dom(res, sign):
    """sum of x^((sign*N + shift)/5) over gamma = (c + b sqrt 5)/2 in the integers of Q(sqrt 5) in the fundamental domain"""
    out = [0] * L
    if res == 0:                                          # norm -m: gamma = (b + a sqrt 5)/2, a >= 1, -a <= b < a, b = a mod 2
        a = 1
        while (5 * a * a - a * a) // 4 < L:
            for b in range(-a, a, 2):
                e = (5 * a * a - b * b) // 4
                if e < L: out[e] += 1
            a += 1
        return Z(out)
    c = 1                                                 # norm N > 0, N = res mod 5: c > 0, 5|b| < c, b = c mod 2
    while (c * c - 5 * ((c - 1) // 5) ** 2) // 4 < 5 * L + 5:
        for b in range(-((c - 1) // 5), (c - 1) // 5 + 1):
            if (c - b) % 2: continue
            N = (c * c - 5 * b * b) // 4
            if N % 5 == res:
                e = (N - 1) // 5 if res == 1 else (N + 1) // 5
                if e < L: out[e] += 1
        c += 1
    return Z(out)
report("4  Theorem 218, the sums over the fundamental domains: G_0 = -sum x^(-N), G_1 = -sum x^((N+1)/5), G_2 = sum x^((N-1)/5)",
       G[0] == -dom(0, -1) and G[1] == -dom(4, 1) and G[2] == dom(1, 1))
# ---------------------------------------------------------------- 5
chi = lambda d: (0, 1, -1, -1, 1)[d % 5]
rr = [0] * (5 * L + 6)
for d in range(1, 5 * L + 6):
    if chi(d):
        for m in range(d, 5 * L + 6, d): rr[m] += chi(d)
lam = Z([0])
for d in range(1, L):
    if chi(d): lam = lam + chi(d) * tr(mono(d) * geom(d))
okc = (G[2] == Z([rr[5 * m + 1] for m in range(L)]) and G[1] == Z([0] + [-rr[5 * m - 1] for m in range(1, L)])
       and G[0] == Z([0] + [-rr[m] for m in range(1, L)]) and G[0] == -lam)
report("5  Corollary 71: the coefficients are r(5m+1), -r(5m-1), -r(m), below x^%d; G_0 = -sum_d chi_5(d) x^d/(1 - x^d)" % L, okc)
def sub5(p, shift):                                      # p(x^5) x^shift, shift in {-1, 0, 1}
    out = [0] * L
    for m, v in enumerate(p.coeffs()):
        e = 5 * m + shift
        if v and 0 <= e < L: out[e] = int(v)
    return Z(out)
report("   the 5-dissection G_0(x) = G_0(x^5) + x^(-1) G_1(x^5) - x G_2(x^5), below x^%d" % L, G[0] == sub5(G[0], 0) + sub5(G[1], -1) - sub5(G[2], 1))
print("     G_0 =", [int(c) for c in (G[0].coeffs() + [0] * 22)[:22]])
print("     G_1 =", [int(c) for c in (G[1].coeffs() + [0] * 22)[:22]])
print("     G_2 =", [int(c) for c in (G[2].coeffs() + [0] * 22)[:22]])
# ---------------------------------------------------------------- 6: T_3 in the variable Q (series below Q^L)
t3 = Z([0]); nu = Z([1]); de = Z([1])
for n in range(0, L):
    if n >= 1:
        if 2 * n < L: nu = tr(nu * (1 - mono(2 * n)))
        if 2 * n < L: de = tr(de * (1 + mono(2 * n)))
    d2 = tr(de * (1 + mono(2 * n + 1))) if 2 * n + 1 < L else de
    de = d2
    t3 = t3 + tr(tr(tr(nu * inv(de)) * mono(n)) * geom(2 * n + 1))
def Uq(n):                                               # U_n(Q^2)
    c = Uc(n).coeffs(); out = [0] * L
    for e, v in enumerate(c):
        if v and 2 * e < L: out[2 * e] = int(v)
    return Z(out)
rhs = Z([0]); n = 0
while n < L:
    rhs = rhs + tr(tr((Uq(n + 1) - tr(mono(4 * n) * Uq(n))) * mono(n)) * geom(2 * n + 1))
    n += 1
    if n * n > L + 2 * n: break                           # ord U_(n+1)(Q^2) + n is about n^2 + n
nz = sum(1 for c in (t3.coeffs() + [0] * L)[:L] if c != 0)
report("6  T_3(Q) = sum_n Q^n (U_(n+1)(Q^2) - Q^(4n) U_n(Q^2))/(1 - Q^(2n+1)), below Q^%d" % L, t3 == rhs)
print("     T_3 =", [int(c) for c in (t3.coeffs() + [0] * 26)[:26]])
print("     coefficients of T_3 that are not zero below Q^%d: %d of %d;  of G_2 below x^%d: %d" % (L, nz, L, L, sum(1 for c in (G[2].coeffs() + [0] * L)[:L] if c != 0)))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
