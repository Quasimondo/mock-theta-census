"""
addendum v207: proof of Observation M83 of v206 (the companion of Lovejoy's series of Q(sqrt 3) is the negative cone sum).

x is the base of the Bailey pair; in the application x = Q^2.
  U_n = sum_{j=1}^n (-1)^(n-j) x^C(n-j,2) [n+j-1; 2j-1] (x)_(j-1),      W_n = sum_{j=0}^n (-1)^(n-j) x^C(n-j,2) [n+j; 2j] (x)_j,
  V_n = (1 - x^(2n)) sum_{j=0}^n (-1)^(n-j) x^C(n-j,2) (x)_(n+j-1) (x)_j/((x)_(n-j) (x)_(2j))     (the Bailey inversion of beta_j = (x)_j/(x)_(2j))

 1  Lemma P231 (A): W_n + x^n U_n + x^(2n-2) U_(n-1) = 0;  (B): x^n W_n + x^(2n) U_n + U_(n+1) = 2 (-1)^n x^(n(n+1)/2);  n <= 30
 2  Lemma P231: U_(2n) = -2 x^(3n^2-2n) sum_{j=0}^{n-1} x^(-j^2-j),  U_(2n+1) = x^(3n^2+n) sum_{|j|<=n} x^(-j^2);  V_n = W_n - x^(2n-1) W_(n-1)
 3  Lemma P232: alpha_n = 2 (-1)^n x^(n(n+1)/2) - (1 - x^n) x^(2n-2) U_(n-1) = V_n, and the pair itself:
      sum_{r=0}^n alpha_r/((x)_(n-r) (x)_(n+r)) = (x)_n/(x)_(2n),  n <= 30 (as the polynomial identity sum_r alpha_r [2n; n-r] = (x)_n)
 4  Lemma P233 (i): sum_{n>=1} (Q;Q^2)_n Q^n/((Q^2;Q^2)_n (1 - Q^(2n))) = Lambda = sum_{m>=1} (-1)^(m+1) Q^m/(1 - Q^m)
 5  Lemma P233 (ii): Lambda + 2 sum_{n>=1} (-1)^n Q^(n^2+2n)/(1 - Q^(2n)) = sum_{m>=1} (-1)^(m+1) Q^(m^2)
 6  the transform: N_3(Q) = Lambda + sum_{n>=1} Q^n alpha_n(Q^2)/(1 - Q^(2n))
 7  Theorem 217: N_3(Q) = sum_{m>=1} (-1)^(m+1) Q^(m^2) - sum_{a>=1} sum_{|b|<=a-2, b = a mod 2} (-1)^a Q^((3a^2-b^2)/2)
      = (1/2) [ sum_{|j|>3|n|} + (1/2) sum_{|j|=3|n|, n != 0} ] (-1)^(n+j+1) Q^(j^2-3n^2)

usage: python3 sqrt3.py [LQ]      (default 200; under a second)
"""
import sys, time
from flint import fmpz_poly as Z
T0 = time.time(); ALL = []
def report(name, ok):
    ALL.append(bool(ok)); print("%-4s %s" % ("ok" if ok else "FAIL", name)); sys.stdout.flush()
LQ = int(sys.argv[1]) if len(sys.argv) > 1 else 200
sg = lambda n: 1 - 2 * (n % 2)
# ---------------------------------------------------------------- polynomials in x (python-flint, exact)
from functools import lru_cache
X = Z([0, 1])
def xp(e):
    assert e >= 0
    return Z([0] * e + [1])
@lru_cache(maxsize=None)
def po(n):
    return Z([1]) if n <= 0 else po(n - 1) * (1 - xp(n))
@lru_cache(maxsize=None)
def gb(N, M):
    if M < 0 or N < 0 or M > N: return Z([0])
    if M == 0 or M == N: return Z([1])
    return gb(N - 1, M - 1) + xp(M) * gb(N - 1, M)
C2 = lambda m: m * (m - 1) // 2
NMAX = 30
def U(n): return sum((sg(n - j) * xp(C2(n - j)) * gb(n + j - 1, 2 * j - 1) * po(j - 1) for j in range(1, n + 1)), Z([0]))
def W(n): return sum((sg(n - j) * xp(C2(n - j)) * gb(n + j, 2 * j) * po(j) for j in range(0, n + 1)), Z([0]))
def V(n):
    """the Bailey inversion (1 - x^(2n)) sum_j (-1)^(n-j) x^C(n-j,2) (x)_(n+j-1) (x)_j/((x)_(n-j) (x)_(2j)), n >= 1.
       Each term is (1 - x^(2n)) [n+j; 2j] (x)_j/(1 - x^(n+j)); the division is exact and is carried out."""
    tot = Z([0])
    for j in range(0, n + 1):
        num = (1 - xp(2 * n)) * gb(n + j, 2 * j) * po(j)
        quo, rem = divmod(num, 1 - xp(n + j))
        assert rem == 0
        tot = tot + sg(n - j) * xp(C2(n - j)) * quo
    return tot
Us = [U(n) for n in range(0, NMAX + 2)]; Ws = [W(n) for n in range(0, NMAX + 1)]
okA = all(Ws[n] + xp(n) * Us[n] + xp(2 * n - 2) * Us[n - 1] == 0 for n in range(1, NMAX + 1))
okB = all(xp(n) * Ws[n] + xp(2 * n) * Us[n] + Us[n + 1] == 2 * sg(n) * xp(n * (n + 1) // 2) for n in range(0, NMAX + 1))
report("1  Lemma P231 (A) and (B), n <= %d" % NMAX, okA and okB)
def Uclosed(m):
    if m % 2 == 0:
        n = m // 2; return -2 * sum((xp(3 * n * n - 2 * n - j * j - j) for j in range(0, n)), Z([0]))
    n = (m - 1) // 2; return sum((xp(3 * n * n + n - j * j) for j in range(-n, n + 1)), Z([0]))
okU = all(Us[m] == Uclosed(m) for m in range(0, NMAX + 2))
Vs = [None] + [V(n) for n in range(1, NMAX + 1)]
okV = all(Vs[n] == Ws[n] - xp(2 * n - 1) * Ws[n - 1] for n in range(1, NMAX + 1))
report("2  the closed forms of U_n (n <= %d) and V_n = W_n - x^(2n-1) W_(n-1) (n <= %d)" % (NMAX + 1, NMAX), okU and okV)
def alpha(n):
    if n == 0: return Z([1])
    return 2 * sg(n) * xp(n * (n + 1) // 2) - (1 - xp(n)) * xp(2 * n - 2) * Uclosed(n - 1)
al = [alpha(n) for n in range(0, NMAX + 1)]
okI = all(al[n] == Vs[n] for n in range(1, NMAX + 1))
# the pair, multiplied by (x)_(2n):  sum_r alpha_r [2n; n-r] = (x)_n
okP = all(sum((al[r] * gb(2 * n, n - r) for r in range(0, n + 1)), Z([0])) == po(n) for n in range(0, NMAX + 1))
report("3  Lemma P232: alpha_n = V_n (the inversion), and sum_r alpha_r [2n; n-r] = (x)_n, i.e. the Bailey pair, n <= %d" % NMAX, okI and okP)
print("     alpha_1..4 =", [str(a) for a in al[1:5]])
# ---------------------------------------------------------------- series in Q (flint)
def tr(p):
    c = p.coeffs()
    return Z(c[:LQ]) if len(c) > LQ else p
def mono(e, c=1):
    assert e >= 0
    return Z([0]) if e >= LQ else Z([0] * e + [c])
def inv(p):
    c = [int(v) for v in p.coeffs()] + [0] * LQ
    assert c[0] == 1
    out = [0] * LQ; out[0] = 1
    nz = [i for i in range(1, LQ) if c[i]]
    for n in range(1, LQ):
        t = 0
        for i in nz:
            if i > n: break
            t += c[i] * out[n - i]
        out[n] = -t
    return Z(out)
def geom(e, s=1):                                        # 1/(1 - s Q^e)
    out = [0] * LQ; k = 0
    while k * e < LQ:
        out[k * e] = s**k; k += 1
    return Z(out)
Lam = Z([0])
for m in range(1, LQ): Lam = Lam + tr(mono(m, -sg(m)) * geom(m))
lhs = Z([0]); nu = Z([1]); de = Z([1])
for n in range(1, LQ):
    if 2 * n - 1 < LQ: nu = tr(nu * (1 - mono(2 * n - 1)))
    if 2 * n < LQ: de = tr(de * (1 - mono(2 * n)))
    lhs = lhs + tr(tr(tr(nu * inv(de)) * mono(n)) * geom(2 * n))
report("4  Lemma P233 (i): sum_{n>=1} (Q;Q^2)_n Q^n/((Q^2;Q^2)_n (1 - Q^(2n))) = Lambda, below Q^%d" % LQ, lhs == Lam)
th = [0] * LQ; m = 1
while m * m < LQ: th[m * m] = -sg(m); m += 1
lam2 = Lam; n = 1
while n * n + 2 * n < LQ:
    lam2 = lam2 + 2 * tr(mono(n * n + 2 * n, sg(n)) * geom(2 * n)); n += 1
report("5  Lemma P233 (ii): Lambda + 2 sum (-1)^n Q^(n^2+2n)/(1 - Q^(2n)) = sum_{m>=1} (-1)^(m+1) Q^(m^2), below Q^%d" % LQ, lam2 == Z(th))
def N3():
    tot = Z([0]); nu = Z([1]); de = Z([1])
    for n in range(1, LQ):
        if 2 * n - 1 < LQ: de = tr(de * (1 + mono(2 * n - 1)))
        if 2 * n < LQ: de = tr(de * (1 + mono(2 * n)))
        tot = tot + tr(tr(nu * inv(de)) * mono(n))
        if 2 * n < LQ: nu = tr(nu * (1 - mono(2 * n)))
    return tot
n3 = N3()
def alphaQ(n):
    """alpha_n(Q^2) as {exponent of Q: coefficient}, from the closed form"""
    out = {}
    def add(e, c):
        out[e] = out.get(e, 0) + c
    add(n * (n + 1), 2 * sg(n))
    m = n - 1                                            # -(1 - x^n) x^(2n-2) U_(n-1), x = Q^2
    if m >= 1:
        if m % 2 == 0:
            k = m // 2; terms = [(2 * (3 * k * k - 2 * k - j * j - j), -2) for j in range(0, k)]
        else:
            k = (m - 1) // 2; terms = [(2 * (3 * k * k + k - j * j), 1) for j in range(-k, k + 1)]
        for e, c in terms:
            add(e + 4 * n - 4, -c); add(e + 4 * n - 4 + 2 * n, c)
    return out
rhs = Lam; n = 1
while True:
    a = alphaQ(n)
    if min(a) + n >= LQ: break
    p = [0] * LQ
    for e, c in a.items():
        if e + n < LQ: p[e + n] += c
    rhs = rhs + tr(Z(p) * geom(2 * n)); n += 1
report("6  N_3(Q) = Lambda + sum_{n>=1} Q^n alpha_n(Q^2)/(1 - Q^(2n)), below Q^%d (%d values of n)" % (LQ, n - 1), n3 == rhs)
h = list(th)
a = 1
while 3 * a * a // 2 - (a - 2) ** 2 // 2 - 2 < LQ + 10 * a:
    for b in range(-(a - 2), a - 1):
        if (a - b) % 2: continue
        e = (3 * a * a - b * b) // 2
        if e < LQ: h[e] -= sg(a)
    a += 1
    if a * a >= LQ: break
neg2 = [0] * LQ; Rg = int(LQ ** 0.5) + 6
for n in range(-Rg, Rg + 1):
    for j in range(-4 * Rg, 4 * Rg + 1):
        e = j * j - 3 * n * n
        if e <= 0 or e >= LQ: continue
        if abs(j) > 3 * abs(n): neg2[e] += 2 * sg(n + j + 1)
        elif abs(j) == 3 * abs(n): neg2[e] += sg(n + j + 1)
report("7  Theorem 217: N_3 = sum (-1)^(m+1) Q^(m^2) - sum_{a, b} (-1)^a Q^((3a^2-b^2)/2) = (1/2) N-, below Q^%d" % LQ, n3 == Z(h) and 4 * n3 == Z(neg2))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
