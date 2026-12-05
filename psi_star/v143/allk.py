#!/usr/bin/env python3
"""Addendum v143: every k. The terms of the rules for F_1(k, l) and F_3(k, l)
as bilinear forms in the finitized characters of M(k, k+1) (Observation M29).

1. Lemma P116: X^{(k)}_L(r, s) for every k: symmetries, walls, (R1), X_0; k = 2 in closed form.
2. Observation M29 (a): the terms of the rule for F_1(k, l), 2 <= k <= 7, exact.
3. Observation M29 (b): the terms of the rule for F_3(k, l), 2 <= k <= 7, exact.
4. Theorem 140: k = 4, the weights K(i,0), J(i,0), U_i, V_i - (1+Q)U_i as finitized
   characters at 1/Q; the monomials eta in closed form.
5. Lemma P117: the sum over L for every k, power series.
6. The matrix of the collapse: the determinant for k <= 5, power series.
"""
from functools import lru_cache
import sys, time

T0 = time.time()
OK = True


class L:
    """Laurent polynomial in Q."""
    __slots__ = ("d",)

    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v}

    def __add__(self, o):
        r = dict(self.d)
        for k, v in o.d.items():
            r[k] = r.get(k, 0) + v
        return L(r)

    def __neg__(self):
        return L({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if isinstance(o, int):
            return L({k: v * o for k, v in self.d.items()})
        r = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                r[k1 + k2] = r.get(k1 + k2, 0) + v1 * v2
        return L(r)

    def sh(self, n):
        return L({k + n: v for k, v in self.d.items()})

    def inv(self):
        return L({-k: v for k, v in self.d.items()})

    def __eq__(self, o):
        return self.d == o.d

    def __repr__(self):
        if not self.d:
            return "0"
        return " + ".join("%d*Q^%d" % (v, k) for k, v in sorted(self.d.items()))


ZERO, ONE = L(), L({0: 1})


def qp(n):
    return L({n: 1})


def poly(*c):
    """poly(c0, c1, ...) = c0 + c1 Q + ..."""
    return L({k: v for k, v in enumerate(c)})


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
    print("%-78s %s" % (name, "ok" if cond else "FAIL"))


@lru_cache(maxsize=None)
def P(eps, delta, M, kappa):
    """P^{(eps,delta)}_{M,kappa} of v137, sum over a >= 0, d >= 2a."""
    tot = ZERO
    if M < 0:
        return tot
    for a in range(0, M // 3 + 2):
        for d in range(2 * a, (M + a) // 2 + 2):
            g = gb(d + eps, 2 * a + eps) * gb(M + a + eps + delta, 2 * d + eps + delta)
            if g.d:
                e = 2 * (a * a - a * d + d * d) + (eps - delta) * a + (eps + 2 * delta - kappa) * d
                tot = tot + g.sh(e)
    return tot


@lru_cache(maxsize=None)
def Ke(par, top, i, m):
    """par = 0: K, L of v137 (kappa = 2i, M = i+m); par = 1: K°, L° of v138 (kappa = 2i+1, M = i+m+1)."""
    tot = ZERO
    n = i + m + par
    if n < 0:
        return tot
    for a in range(0, n // 3 + 3):
        for d in range(0, (n + a) // 2 + 2):
            g = gb(d + top, 2 * a) * gb(n + a, 2 * d)
            if g.d:
                tot = tot + g.sh(2 * (a * a - a * d + d * d) - (2 * i + par) * d)
    return tot


def K(i, m): return Ke(0, 0, i, m)
def J(i, m): return Ke(0, 0, i, m) - Ke(0, 1, i, m)
def Ko(i, m): return Ke(1, 0, i, m)
def Jo(i, m): return Ke(1, 0, i, m) - Ke(1, 1, i, m)


IMAX = 8
U = [Ko(i, 0) for i in range(IMAX + 6)]
V = [Ko(i, 1) for i in range(IMAX + 6)]

# the coefficient sequences of Theorems 131 (b), 132 (b), 133 (b), 134 (b)
MM = 14
def nxt(u1, u0, x, s0, sx):
    return (u1 + u1.sh(1)) - (u0.sh(1) - u0.sh(s0)) - x.sh(sx)
a_, b_, c_, e_ = [ONE, ONE], [ZERO, -ONE], [ZERO, -qp(2)], [ONE, poly(1, 1)]
A, B, co, eo = [ONE, ZERO], [ZERO, ONE], [poly(1, 1, -1), poly(1, 1, 0, 0, -1)], [-ONE, -poly(1, 0, 1)]
for m in range(0, MM - 1):
    a_.append(nxt(a_[m + 1], a_[m], c_[m], 2 * m + 2, 2 * m + 2))
    b_.append(nxt(b_[m + 1], b_[m], e_[m], 2 * m + 2, 2 * m + 2))
    c_.append(nxt(c_[m + 1], c_[m], a_[m + 1], 2 * m + 3, 2 * m + 4))
    e_.append(nxt(e_[m + 1], e_[m], b_[m + 1], 2 * m + 3, 2 * m + 4))
    A.append(nxt(A[m + 1], A[m], co[m], 2 * m + 3, 2 * m + 2))
    B.append(nxt(B[m + 1], B[m], eo[m], 2 * m + 3, 2 * m + 2))
    co.append(nxt(co[m + 1], co[m], A[m + 1], 2 * m + 4, 2 * m + 6))
    eo.append(nxt(eo[m + 1], eo[m], B[m + 1], 2 * m + 4, 2 * m + 6))
g = [(c_[m] - c_[m + 1]).sh(-m - 2) for m in range(MM - 1)]
h = [(e_[m] - e_[m + 1]).sh(-m - 2) for m in range(MM - 1)]
go = [ONE] + [(co[m - 1] - co[m]).sh(-m - 2) for m in range(1, MM - 1)]
ho = [ZERO] + [(eo[m - 1] - eo[m]).sh(-m - 2) for m in range(1, MM - 1)]
def Ge(n): return (g[n + 2] - g[n + 1]).sh(-n - 3) - a_[n + 2].sh(-1)
def He(n): return (h[n + 2] - h[n + 1]).sh(-n - 3) - b_[n + 2].sh(-1)
def GO(n): return (go[n + 2] - go[n + 1]).sh(-n - 2) - A[n + 1]
def HO(n): return (ho[n + 2] - ho[n + 1]).sh(-n - 2) - B[n + 1]


def table(l, s):
    """(parity of kappa, exponent, alpha, beta) of Theorem 136 (b)."""
    if l == 1:
        m = s // 2
        return (0, m * m, a_[m], b_[m]) if s % 2 == 0 else (1, m * m + m, A[m], B[m])
    if l == 2:
        m = s // 2
        return (0, m * m + m + 1, g[m], h[m]) if s % 2 == 1 else (1, m * m, go[m], ho[m])
    if l == 3:
        if s % 2 == 0:
            n = s // 2 - 1
            return (0, n * n + 2 * n + 3, Ge(n), He(n))
        n = (s - 1) // 2
        return (1, n * n + n + 1, GO(n), HO(n))
    if s % 2 == 1:
        n = (s - 3) // 2
        return (0, n * n + 4 * n + 6, Ge(n), He(n))
    n = s // 2 - 1
    return (1, n * n + 3 * n + 3, GO(n), HO(n))




# ---------------------------------------------------------------- definitions
@lru_cache(maxsize=None)
def Xk(k, Lv, r, s):
    """X^{(k)}_L(r, s): finitized character of M(k, k+1); L = r - s mod 2"""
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


def tuples(k, total):
    """0 <= n_1 <= ... <= n_{k-1} with sum total"""
    def rec(i, lo, rem):
        if i == k - 1:
            if rem >= lo:
                yield (rem,)
            return
        for v in range(lo, rem // (k - i) + 1):
            for rest in rec(i + 1, v, rem - v):
                yield (v,) + rest
    return rec(1, 0, total)


@lru_cache(maxsize=None)
def t1(k, l, s, kappa):
    """(-1)^s (Q)_s (Q)_kappa T_l[s, kappa]: the terms with j = s, c - j = kappa of the rule for F_1(k, l) (v101)"""
    chi = [1 if l > i else 0 for i in range(1, k)]
    c = s + kappa
    if (c - sum(chi)) % 2 or c - sum(chi) < 0:
        return ZERO
    tot = ZERO
    for ns in tuples(k, (c - sum(chi)) // 2):
        m = ns[-1]
        cs, acc = [], 0
        for i in range(k - 1):
            acc += 2 * ns[i] + chi[i]
            cs.append(acc)
        e0 = -sum(n * n + n for n in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
        b = ONE
        for i in range(k - 2):
            b = b * gb(ns[i + 1] - ns[i] + cs[i], cs[i])
            if not b.d:
                break
        if b.d:
            tot = tot + b.sh(e0 + s * (s - 1) // 2 + (1 - m) * s)
    return tot


@lru_cache(maxsize=None)
def t3(k, l, s, kappa):
    """(-1)^(s+1) (Q)_s (Q)_(kappa-1) T3_l[s, kappa]: the terms with j = s, c - j + 1 = kappa of the rule for F_3(k, l) (v101)"""
    chi = [1 if l > i else 0 for i in range(1, k)]
    c = s + kappa - 1
    tw = c - sum(chi) + (k - 1)
    if kappa < 1 or tw % 2 or tw < 0:
        return ZERO
    tot = ZERO
    for ns in tuples(k, tw // 2):
        m = ns[-1]
        cs, acc = [], 0
        for i in range(k - 1):
            acc += 2 * ns[i] + chi[i]
            cs.append(acc - (i + 1))
        if any(x < 0 for x in cs):
            continue
        e0 = -sum(n * n for n in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
        b = ONE
        for i in range(k - 2):
            b = b * gb(ns[i + 1] - ns[i] + cs[i], cs[i])
            if not b.d:
                break
        if b.d:
            tot = tot + b.sh(e0 + s * (s - 1) // 2 + (1 - m) * s + s - c - 1)
    return tot


def bil1(k, l, s, kappa):
    tot = ZERO
    for rho in range(1, k + 1):
        if (rho - kappa - 1) % 2 or (s - l + rho) % 2:
            continue
        e4 = s * s + kappa * kappa - 2 * kappa + (l - 1) * (l + 3 - 2 * rho)
        assert e4 % 4 == 0
        tot = tot + (Xk(k, s, l, rho) * Xk(k, kappa, 1, rho).inv()).sh(e4 // 4)
    return tot


def bil3(k, l, s, kappa):
    tot = ZERO
    if kappa < 1:
        return tot
    for rho in range(1, k + 1):
        if (rho - kappa - k + 1) % 2 or (s - l + rho) % 2:
            continue
        e4 = s * s + kappa * kappa - 6 * kappa + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k + 1
        assert e4 % 4 == 0
        tot = tot + (Xk(k, s, l, rho) * Xk(k, kappa - 1, 1, k + 1 - rho).inv()).sh(e4 // 4)
    return tot


# ---------------------------------------------------------------- 1. Lemma P116
for k in (2, 3, 4, 5, 6, 7):
    ok, cnt = True, 0
    for Lv in range(0, 11):
        for r in range(-k - 2, 2 * k + 2):
            for s in range(-k - 3, 2 * k + 4):
                if (Lv - r + s) % 2:
                    continue
                x = Xk(k, Lv, r, s)
                ok = ok and x == Xk(k, Lv, -r, -s) and Xk(k, Lv, r, -s) == -x.sh(-r * s)
                if r == 0 or s == 0 or s == k + 1:
                    ok = ok and not x.d
                if Lv >= 1:
                    ok = ok and x == Xk(k, Lv - 1, k - r, k + 1 - s) + Xk(k, Lv - 1, r - 1, s).sh((Lv - r + s) // 2)
                elif 1 <= r <= k and 1 <= s <= k:
                    ok = ok and x == (ONE if r == s else ZERO)
                cnt += 1
    check("1. k = %d: symmetries, walls, (R1), X_0 = delta: %d (L, r, s), L <= 10" % (k, cnt), ok)
ok = all(Xk(2, Lv, 1, s) == ONE and Xk(2, Lv, 2, 3 - s) == qp((Lv - 2 + 3 - s) // 2) for Lv in range(0, 30) for s in (1, 2) if (Lv - 1 + s) % 2 == 0)
check("1. k = 2: X_L(1, s) = 1 and X_L(2, s) = Q^((L-2+s)/2), L < 30", ok)
ok = all(Xk(4, Lv, r, s) == X4 for Lv in range(0, 12) for r in range(1, 5) for s in range(1, 5) if (Lv - r + s) % 2 == 0
         for X4 in [sum(((gb(Lv, (Lv - r + s) // 2 - 5 * j).sh(j * (20 * j + 5 * r - 4 * s)) - gb(Lv, (Lv - r - s) // 2 - 5 * j).sh((4 * j + r) * (5 * j + s))) for j in range(-4, 5)), ZERO)])
check("1. k = 4: X^{(4)} is the X of v142", ok)

# ---------------------------------------------------------------- 2., 3. Observation M29
RANGES = ((2, 30, 30), (3, 24, 24), (4, 20, 20), (5, 18, 16), (6, 16, 14), (7, 14, 12))
for k, SMx, KMx in RANGES:
    ok, cnt, nz = True, 0, 0
    for l in range(1, k + 1):
        for kappa in range(0, KMx + 1):
            for s in range(0, SMx + 1):
                a = t1(k, l, s, kappa)
                ok = ok and a == bil1(k, l, s, kappa)
                cnt += 1
                nz += 1 if a.d else 0
    check("2. F_1, k = %d: the terms = the bilinear form, l = 1..%d, s <= %d, kappa <= %d (%d cases, %d not zero)" % (k, k, SMx, KMx, cnt, nz), ok)
for k, SMx, KMx in RANGES:
    ok, cnt, nz = True, 0, 0
    for l in range(1, k + 1):
        for kappa in range(1, KMx + 1):
            for s in range(0, SMx + 1):
                a = t3(k, l, s, kappa)
                ok = ok and a == bil3(k, l, s, kappa)
                cnt += 1
                nz += 1 if a.d else 0
    check("3. F_3, k = %d: the terms = the bilinear form, l = 1..%d, s <= %d, 1 <= kappa <= %d (%d cases, %d not zero)" % (k, k, SMx, KMx, cnt, nz), ok)
print("    time so far %.1f s" % (time.time() - T0))

# ---------------------------------------------------------------- 4. Theorem 140 (k = 4)
ok = all(K(i, 0) == Xk(4, 2 * i, 1, 1).inv() and J(i, 0) == -Xk(4, 2 * i, 1, 3).inv()
         and U[i] == Xk(4, 2 * i + 1, 1, 2).inv() and V[i] - U[i] * poly(1, 1) == Xk(4, 2 * i + 1, 1, 4).inv() for i in range(0, 9))
check("4a. K(i,0) = X_2i(1,1)(1/Q), J(i,0) = -X_2i(1,3)(1/Q), U_i = X_{2i+1}(1,2)(1/Q), V_i - (1+Q)U_i = X_{2i+1}(1,4)(1/Q), i <= 8", ok)
ETA = {1: [(1, 0), (-1, 1), (-1, 0), (-1, 2)], 2: [(-1, 1), (1, 0), (1, 0), (1, 0)],
       3: [(1, 3), (-1, 0), (-1, 1), (-1, -1)], 4: [(-1, 6), (1, 1), (1, 3), (1, -1)]}
ok = True
for l in (1, 2, 3, 4):
    want = [((-1) ** (l - 1), l * (l - 1) // 2), ((-1) ** l, (l - 2) * (l - 3) // 2),
            ((-1) ** l, (l - 1) * (l - 2) // 2), ((-1) ** l, (l - 2) * (l - 5) // 2)]
    ok = ok and ETA[l] == want
check("4b. eta_{l,j} = (-1)^(l-1) Q^(l(l-1)/2), (-1)^l Q^((l-2)(l-3)/2), (-1)^l Q^((l-1)(l-2)/2), (-1)^l Q^((l-2)(l-5)/2)", ok)

# ---------------------------------------------------------------- series
import flint
N, SH = 160, 60
NT = N + SH
flint.ctx.cap = NT
S = flint.fmpz_series
def ser(p, extra=0):
    out = [0] * NT
    for kk, v in p.d.items():
        e = kk + extra + SH
        assert e >= 0
        if e < NT:
            out[e] += v
    return S(out)
LMAX = 2 * int((N + 60) ** 0.5) + 6
invq = [S([1])]
for j in range(1, LMAX + 2):
    invq.append(invq[-1] * S([1 if kk % j == 0 else 0 for kk in range(NT)]))
qinf = S([1])
for j in range(1, NT):
    qinf = qinf * S([1] + [0] * (j - 1) + [-1])
def same(x, y, n):
    return all(int(x[i]) == int(y[i]) for i in range(n))
def num(k, rho, sig):
    """N^{(k)}(rho, sigma) of M(k+1, 2k+1)"""
    p, pp = k + 1, 2 * k + 1
    d = {}
    for n in range(-16, 17):
        for ex, v in ((n * (p * pp * n + pp * rho - p * sig), 1), ((p * n + rho) * (pp * n + sig), -1)):
            d[ex] = d.get(ex, 0) + v
    return L(d)

# ---------------------------------------------------------------- 5. Lemma P117
for k in (2, 3, 5, 6):
    ok, cnt = True, 0
    for r in range(0, k + 2):
        for s in range(-1, k + 2):
            tot = S([0])
            for Lv in range((r - s) % 2, LMAX, 2):
                x = Xk(k, Lv, r, s)
                e4 = Lv * Lv - (r - s) ** 2
                if x.d and e4 // 4 + min(x.d) + SH < NT:
                    tot += ser(x, e4 // 4) * invq[Lv]
            ok = ok and same(tot * qinf, ser(num(k, s, 2 * r)), N)
            cnt += 1
    check("5. k = %d: sum_L Q^((L^2-(r-s)^2)/4) X_L(r,s)/(Q)_L = N(s,2r)/(Q)_inf: %d pairs, below Q^%d" % (k, cnt, N - SH), ok)

# ---------------------------------------------------------------- 6. the matrix
def det(Mt, zero):
    n = len(Mt)
    if n == 1:
        return Mt[0][0]
    tot = zero
    for j in range(n):
        tot = tot + (-1 if j % 2 else 1) * Mt[0][j] * det([r[:j] + r[j + 1:] for r in Mt[1:]], zero)
    return tot
# C_{l,rho} = (-1)^(l-rho) Q^(((l-rho)^2 + l - 1)/2) N(rho, 2l); twice the exponent is used to stay with integers
ok = True
for k in (2, 3, 4, 5):
    # exponent ((l-rho)^2 + l - 1)/2 = (l^2 + l - 1)/2 - l rho + rho^2/2: a row factor, a column factor and Q^(-l rho)
    Ms = [[(-1 if (l - rho) % 2 else 1) * ser(num(k, rho, 2 * l), -l * rho + SH // 2 - SH) for rho in range(1, k + 1)] for l in range(1, k + 1)]
    Dk = det(Ms, S([0]))
    cs = [int(Dk[i]) for i in range(NT)]
    first = next(i for i, v in enumerate(cs) if v)
    tk = S([1])
    for _ in range(k):
        tk = tk * qinf
    e = first - k * (SH // 2)
    ok = ok and cs[first] == 1 and e == -k * (k + 1) * (2 * k + 1) // 6 and all(cs[first + i] == int(tk[i]) for i in range(100))
check("6. det ((-1)^(l-rho) Q^(-l rho) N(rho, 2l)) = Q^(-k(k+1)(2k+1)/6) (Q)_inf^k, k = 2..5, below Q^100", ok)

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
