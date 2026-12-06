#!/usr/bin/env python3
"""Addendum v148, section 6: two computations kept as records of what did not work, and one relation that was derived on the way.

A. (failed) The polynomial c^_r + pi~^_r (dual sequences of the remainder and of pi~, v147 section 1) as
       2 Q^(ceil(r/2)-1) sum_j (-1)^j Q^(jr-(5j^2+7j)/2) (1 - Q^(2j+1)) sum_{j < |n| <= N(j)} (-1)^n Q^(n(3n-1)/2)
   with linear bounds N(j) = floor((r - 5j + const)/3), one constant for each of n > 0, n < 0 in each of the two parts
   (four constants in [-6, 6]): the smallest number of wrong monomials over 12 <= r <= RMAX is printed.  It is far from 0.
B. (derived, checked) lambda_N := sum_{n>=1} gamma_n s^n tau(n+N)  satisfies
       lambda_N + Q^(-N-7/2) lambda_{N+5} = s tau(N+1) + 2 sum_{n>=2} s^n tau(n+N),
   from gamma_n = Q^(n-2) gamma_{n-2} + 2 and tau(M+3) = -Q^(M+5/2) tau(M).  It has step 5 in N and was not connected with (gamma) of Lemma P125.
Exact arithmetic (python-flint).  Arguments: [RMAX]  (default 30).
"""
from flint import fmpz_poly as Z
import itertools, sys, time
T0 = time.time()
RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
x = Z([0, 1])
K = RMAX + 2
QP = [Z([1])]
for j in range(1, K + 3):
    QP.append(QP[-1] * (1 - x ** j))
def gb(A, B):
    return QP[A] // (QP[B] * QP[A - B]) if 0 <= B <= A else Z([0])
pt, c = {0: Z([0]), 1: x}, {0: Z([0]), 1: Z([0])}
for k in range(0, K):
    h = sum((gb(k, m) * x ** m for m in range(k + 1)), Z([0]))
    pt[k + 2] = x ** (k + 2) * pt[k] + x * pt[k + 1] + x ** (k + 2) * h
    c[k + 2] = x ** (k + 2) * c[k] + x * c[k + 1] - x ** (k + 2)
def dual(seq):
    out = {}
    for kap in range(0, K + 1):
        t = seq[kap] // (x ** (kap // 2))
        for r in range(kap % 2, kap, 2):
            t = t - out[r] * gb(kap, (kap - r) // 2)
        out[kap] = t
    return out
dp, dc = dual(pt), dual(c)
def base(r, j):
    return j * r - (5 * j * j + 7 * j) // 2
def pe(n):
    return n * (3 * n - 1) // 2
rs = list(range(12, RMAX + 1))
T = {r: {e: int(v) for e, v in enumerate((dc[r] + dp[r]).coeffs()) if v} for r in rs}
# the contribution of one (part, sign of n, constant) is independent of the other three constants: tabulate, then combine
rng = range(-6, 7)
def piece(r, part, sign, cst):
    d = {}
    lo = (r + 1) // 2 - 1
    for j in range(0, r):
        sh, sg = ((0, 1), (2 * j + 1, -1))[part]
        Nb = (r - 5 * j + cst) // 3
        ns = range(j + 1, Nb + 1) if sign > 0 else range(-Nb, -j)
        for n in ns:
            E = lo + base(r, j) + sh + pe(n)
            d[E] = d.get(E, 0) + 2 * (-1) ** j * sg * (-1) ** n
    return d
P = {(r, part, sign, cst): piece(r, part, sign, cst) for r in rs for part in (0, 1) for sign in (1, -1) for cst in rng}
best = None
for cs in itertools.product(rng, repeat=4):
    tot = 0
    for r in rs:
        m = {}
        for (part, sign), cst in zip(((0, 1), (0, -1), (1, 1), (1, -1)), cs):
            for e, v in P[(r, part, sign, cst)].items():
                m[e] = m.get(e, 0) + v
        t = T[r]
        tot += sum(1 for e in set(m) | set(t) if m.get(e, 0) != t.get(e, 0))
        if best is not None and tot >= best[0]:
            break
    if best is None or tot < best[0]:
        best = (tot, cs)
nterms = sum(len(T[r]) for r in rs)
print("A. linear bounds, constants in [-6, 6]^4, 12 <= r <= %d: the target polynomials have %d monomials in all;" % (RMAX, nterms))
print("   the best choice of constants %s leaves %d monomials wrong.  FAILED AS EXPECTED: no linear region." % (best[1], best[0]))

# B
M = 400
def tau(Nn):
    if Nn % 3 == 2:
        return None
    return (-1 if (Nn // 3) % 2 else 1, Nn * (Nn + 2) // 3)        # (sign, exponent of s)
def gam(n):
    """gamma_n as a dict exponent of s -> coefficient"""
    d = {}
    for j in range(n):
        e = 2 * j * (n - 1 - j)
        d[e] = d.get(e, 0) + 1
    return d
def lam(Nn, off=0):
    """sum_n gamma_n s^n tau(n+N) s^off, exponents of s below M"""
    d = {}
    n = 1
    while n < 2 * M:
        t = tau(n + Nn)
        if t is not None:
            for e, v in gam(n).items():
                E = e + n + t[1] + off
                if E < M:
                    d[E] = d.get(E, 0) + v * t[0]
        n += 1
        if n > 60 and (n + Nn) * (n + Nn + 2) // 3 + n + off > M:
            break
    return d
ok = True
for Nn in range(-12, 13):
    lhs = lam(Nn)
    for e, v in lam(Nn + 5, -(2 * Nn + 7)).items():
        lhs[e] = lhs.get(e, 0) + v
    rhs = {}
    t = tau(Nn + 1)
    if t is not None:
        rhs[1 + t[1]] = rhs.get(1 + t[1], 0) + t[0]
    for n in range(2, 2 * M):
        t = tau(n + Nn)
        if t is not None and n + t[1] < M:
            rhs[n + t[1]] = rhs.get(n + t[1], 0) + 2 * t[0]
    keys = [e for e in set(lhs) | set(rhs) if e < M - 60]
    ok = ok and all(lhs.get(e, 0) == rhs.get(e, 0) for e in keys)
print("B. lambda_N + Q^(-N-7/2) lambda_{N+5} = s tau(N+1) + 2 sum_{n>=2} s^n tau(n+N), |N| <= 12, below s^%d: %s" % (M - 60, "ok" if ok else "FAIL"))
print("time %.1f s" % (time.time() - T0))
