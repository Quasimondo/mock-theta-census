#!/usr/bin/env python3
"""Addendum v145: five open questions answered.

1. Theorem 141, Lemma P119: the exponent of a term of the rule for every k; ord u_{-kappa} >= kappa;
   the degree of X_L(r, s).
2. Theorem 142 (k = 3): the finitized characters of M(3,4) as finite products; Z_l, zeta_l of v125
   as characters of M(4,7); the collapse of Theorem 125 in the form of Corollary 20, F_1 and F_3.
3. k = 2: Rogers' four series as characters of M(3,5).
4. Observation M31: the homogeneous parts (a_kappa, b_kappa in place of u_{-kappa}): k = 2 characters
   of M(5,7); k = 3, 4, 5 small coefficients only after multiplication by (Q)_inf^2.

python3 answers.py [order]      (default 150)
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



from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx

OUT = int(sys.argv[1]) if len(sys.argv) > 1 else 150
SH = 40                                   # the series are carried times Q^SH
ORD = OUT + SH + 8
ctx.cap = ORD + 1
QONE, QZERO = fmpq_series([1]), fmpq_series([0])


def mono(e):
    assert e >= 0, e
    return QZERO if e > ORD else fmpq_series([0] * e + [1])


def from_dict(d, sh=SH):
    """Q^sh times sum d[e] Q^e"""
    c = [Fr(0)] * (ORD + 1)
    for e, v in d.items():
        assert e + sh >= 0, (e, sh)
        if e + sh <= ORD:
            c[e + sh] += v
    return fmpq_series([fmpq(x.numerator, x.denominator) for x in c])


def ser(p, extra=0, sh=0):
    return from_dict({e + extra: Fr(v) for e, v in p.d.items()}, sh)


_ipo = {0: QONE}
def ipoch(n):
    if n not in _ipo:
        _ipo[n] = ipoch(n - 1) / (QONE - mono(n))
    return _ipo[n]


def co(s):
    c = s.coeffs()
    return [Fr(int(x.p), int(x.q)) for x in c][:ORD + 1] + [Fr(0)] * (ORD + 1 - len(c))


def val(sr):
    for i, v in enumerate(sr.coeffs()):
        if v != 0:
            return i
    return None


def firstdiff(x, y):
    cx, cy = co(x), co(y)
    for i in range(OUT + SH + 1):
        if cx[i] != cy[i]:
            return i - SH
    return None


def cone_neg(k, al, be, sh=SH):
    """N^-(Q) of the component (al, be) of v105, times Q^sh"""
    p, pp = 2 * k + 3, 2 * k + 1
    Qa = Fr(al * al, 8 * p) - Fr(be * be, 8 * pp)
    d = {}
    R = int((ORD * 4 * p * pp) ** 0.5 / (2 * pp)) + 6
    for v in range(-R, R + 1):
        Y = 2 * pp * v + be
        for n in range(-R, R + 1):
            X = 2 * p * n + al
            if abs(X) > abs(Y):
                continue
            e = Fr(Y * Y, 8 * pp) - Fr(X * X, 8 * p) + Qa
            assert e.denominator == 1
            if e <= ORD:
                d[int(e)] = d.get(int(e), 0) + (Fr(1) if abs(X) < abs(Y) else Fr(1, 2)) * (1 if (n + v) % 2 == 0 else -1)
    return from_dict(d, sh)


# the lattice values u_j of k = 1 (v101, v105): u_0 = -P_1, u_{-1} = -Q P_3, three-term relation
KAPMAX = 4 * int(ORD ** 0.5) + 60
P1, P3 = cone_neg(1, 3, 1, 0), cone_neg(1, 1, 1, 0)
U = {0: -P1, -1: -mono(1) * P3}
j = 0
while j - 2 >= -(KAPMAX + 12):
    U[j - 2] = mono(2 - j) * (U[j] - QONE) + mono(1) * U[j - 1]
    j -= 1
U[1] = QONE - U[0] - P3
for j in range(2, 24):
    U[j] = QONE - mono(j - 1) * U[j - 1] + mono(j - 2) * U[j - 2]
qinf_inv = QONE
for n in range(1, ORD + 1):
    qinf_inv = qinf_inv / (QONE - mono(n))


def num(k, rho, sig):
    """N^{(k)}(rho, sigma) of M(k+1, 2k+1)"""
    p, pp = k + 1, 2 * k + 1
    d = {}
    for n in range(-16, 17):
        for ex, v in ((n * (p * pp * n + pp * rho - p * sig), 1), ((p * n + rho) * (pp * n + sig), -1)):
            d[ex] = d.get(ex, 0) + v
    return L(d)



import random
qinf = QONE / qinf_inv

# ---------------------------------------------------------------- 1. Theorem 141, Lemma P119
random.seed(7)
ok, cnt = True, 0
for k in (2, 3, 4, 5, 6, 7):
    for _ in range(400):
        l = random.randint(1, k)
        chi = [1 if l > i else 0 for i in range(1, k)]
        ns = sorted(random.randint(0, 9) for _ in range(k - 1))
        m = ns[-1]
        for b in (0, 1):
            cs, acc = [], 0
            for i in range(k - 1):
                acc += 2 * ns[i] + chi[i] - b
                cs.append(acc)
            c = cs[-1]
            if c < 0:
                continue
            e0 = -sum(n * n + (1 - b) * n for n in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
            want0 = sum(ns[i] * ns[i] - ns[i] + chi[i] * ns[i] for i in range(k - 2)) + m * m + m * (chi[k - 2] - 1)
            ok = ok and e0 == want0
            j = random.randint(0, c)
            E2 = 2 * (e0 + j * (j - 1) // 2 + (1 - m) * j)
            want = 2 * sum(ns[i] * ns[i] - ns[i] + chi[i] * ns[i] for i in range(k - 2)) + (m * m - 2 * m) + (j - m) ** 2 + j + 2 * chi[k - 2] * m
            ok = ok and E2 == want and E2 >= 0
            cnt += 1
check("1a. e_0 = e_0' = sum_{i<=k-2} (n_i^2 - n_i + chi_i n_i) + m^2 + m(chi_{k-1} - 1) and the exponent E >= 0: %d random terms, k = 2..7" % cnt, ok)
ok = all(val(U[-kap]) is None or val(U[-kap]) >= kap for kap in range(0, 80)) and all(val(U[jj]) is None or val(U[jj]) >= 0 for jj in range(1, 20))
check("1b. ord u_{-kappa} >= kappa for 0 <= kappa < 80 (below Q^%d); u_j a power series for 1 <= j < 20" % OUT, ok)
ok, cnt = True, 0
for k in (2, 3, 4, 5, 6, 7):
    for Lv in range(0, 25):
        for r in range(1, k + 2):
            for s in range(1, k + 1):
                if (Lv - r + s) % 2:
                    continue
                x = Xk(k, Lv, r, s)
                if x.d:
                    ok = ok and 4 * max(x.d) <= Lv * Lv - (r - s) ** 2
                    if r <= k:
                        ok = ok and min(x.d) >= 0
                cnt += 1
check("1c. deg X_L(r,s) <= (L^2 - (r-s)^2)/4 (1 <= r <= k+1, 1 <= s <= k) and X_L(r,s) in Z[Q] for r <= k: %d cases, k = 2..7, L < 25" % cnt, ok)

# ---------------------------------------------------------------- 2. Theorem 142: k = 3
def Et(t): return sum((gb(t, mm).sh(mm * mm // 2) for mm in range(0, t + 1, 2)), ZERO)          # even part of (-r;Q)_t
def Ot(t): return sum((gb(t, mm).sh((mm * mm - 1) // 2) for mm in range(1, t + 1, 2)), ZERO)    # coefficient of r
def mQ(i):
    p = ONE
    for jj in range(1, i + 1):
        p = p * (ONE + qp(jj))
    return p
ok = all(Xk(3, 2 * i, 1, 1) == Et(i) and Xk(3, 2 * i, 1, 3) == Ot(i) and Xk(3, 2 * i + 1, 1, 2) == mQ(i) and Xk(3, 2 * i, 2, 2) == mQ(i)
         and Xk(3, 2 * i + 1, 2, 3) == Et(i + 1) and Xk(3, 2 * i + 1, 2, 1) == Ot(i + 1)
         and Xk(3, 2 * i, 3, 3) == Et(i).sh(i) and Xk(3, 2 * i, 3, 1) == Ot(i).sh(i - 1) and Xk(3, 2 * i + 1, 3, 2) == mQ(i).sh(i) for i in range(0, 16))
check("2a. k = 3: X_2i(1,1) + r X_2i(1,3) = (-r;Q)_i, X_{2i+1}(1,2) = X_2i(2,2) = (-Q;Q)_i, and the rows 2, 3; i < 16", ok)
TM = 2 * int(ORD ** 0.5) + 8
def ssum(f):
    tot = QZERO
    for t in range(0, TM):
        term = f(t)
        if term is not None:
            tot = tot + term
    return tot
N3 = lambda rho, sig, extra=0: ser(num(3, rho, sig), extra, SH)
Z1e = ssum(lambda t: ser(Et(t), t * t, SH) * ipoch(2 * t))
Z1o = ssum(lambda t: ser(Ot(t), t * t, SH) * ipoch(2 * t))
Z2e = ssum(lambda t: ser(Ot(t), t * t - t + 1, SH) * ipoch(2 * t - 1) if t >= 1 else None)
Z2o = ssum(lambda t: ser(Et(t), t * t - t, SH) * ipoch(2 * t - 1) if t >= 1 else None)
Z3e = ssum(lambda t: ser(Ot(t), t * t + t + 1, SH) * ipoch(2 * t))
Z3o = ssum(lambda t: ser(Et(t), t * t + t, SH) * ipoch(2 * t))
z1 = ssum(lambda a: ser(mQ(a), a * a + a, SH) * ipoch(2 * a + 1))
z2 = ssum(lambda a: ser(mQ(a), a * a, SH) * ipoch(2 * a))
z3 = ssum(lambda a: ser(mQ(a), a * a + 2 * a + 1, SH) * ipoch(2 * a + 1))
pairs = [(Z1e, N3(1, 2)), (Z1o, N3(3, 2, 1)), (Z2e, N3(1, 4, 1)), (Z2o, N3(3, 4)), (Z3e, N3(1, 6, 3)), (Z3o, N3(3, 6)),
         (z1, N3(2, 2)), (z2, N3(2, 4)), (z3, N3(2, 6, 1))]
check("2b. (Q)_inf Z_1 = N(1,2) + rQ N(3,2), (Q)_inf Z_2 = r N(3,4) + Q N(1,4), (Q)_inf Z_3 = r N(3,6) + Q^3 N(1,6), (Q)_inf zeta = N(2,2), N(2,4), Q N(2,6) (M(4,7)), below Q^%d" % OUT,
      all(firstdiff(x * qinf, y) is None for x, y in pairs))

def Mrow(k, r, rho, tilt=None):
    """Q^(SH) N_{r,rho} with floor exponents (the factor Q^(1/2) for odd rho + r dropped)"""
    tot, dead = QZERO, 0
    for kappa in range(0, KAPMAX):
        if (kappa - rho - r) % 2:
            continue
        x = Xk(k, kappa, r, rho).inv()
        if not x.d:
            continue
        e4 = kappa * kappa - 2 * kappa - (rho - r) ** 2
        term = None
        if e4 // 4 + min(x.d) <= ORD + 8:
            term = ser(x, e4 // 4, SH) * ipoch(kappa) * U[-kappa]
            if val(term) is None:
                term = None
        if term is None:
            dead += 1
            if dead > 6:
                break
            continue
        dead = 0
        tot = tot + term
    return tot
# Theorem 125: R_{3,l} = sum_kappa h_kappa u_{-kappa}; h_{2i} (Q)_{2i} = (-1)^chi <Z_l(r) r^(i^2-2i) (-r;Q)_i>, h_{2i+1} (Q)_{2i+1} = -(-1)^chi zeta_l Q^(i(i-1)/2) (-Q;Q)_i
Ze, Zo, zz = [Z1e, Z2e, Z3e], [Z1o, Z2o, Z3o], [z1, z2, z3]       # each carries Q^SH
ok = True
for l in (1, 2, 3):
    chi = l - 1
    R = QZERO
    for i in range(0, KAPMAX // 2):
        # <(Ze + r Zo) r^(i^2-2i) (E_i + r O_i)>: i even: r^(i^2-2i) = Q^((i^2-2i)/2): Ze E + Q Zo O; i odd: r^(i^2-2i) = Q^((i^2-2i-1)/2) r: Q (Ze O + Zo E)
        if i % 2 == 0:
            e = (i * i - 2 * i) // 2
            w = Ze[l - 1] * ser(Et(i), e + 2, 0) + Zo[l - 1] * ser(Ot(i), e + 3, 0)
        else:
            e = (i * i - 2 * i - 1) // 2
            w = Ze[l - 1] * ser(Ot(i), e + 3, 0) + Zo[l - 1] * ser(Et(i), e + 3, 0)
        R = R + w * ipoch(2 * i) * U[-2 * i]                       # carries Q^(SH + 2)
        R = R - zz[l - 1] * ser(mQ(i), i * (i - 1) // 2 + 2, 0) * ipoch(2 * i + 1) * U[-2 * i - 1]
    R = R * (-1 if chi % 2 else 1)
    # Corollary 20: sum_rho C_{l,rho} M_rho, C_{l,rho} = (-1)^(l-rho) Q^(((l-rho)^2+l-1)/2) N(rho,2l)/(Q)_inf; rho even: Q^(1/2) from C and Q^(-1/2) from M_rho floor: together an integer
    C20 = QZERO
    for rho in (1, 2, 3):
        e2 = (l - rho) ** 2 + l - 1                                 # twice the exponent of C
        fl = (e2 + (1 if rho % 2 == 0 else 0)) // 2 - (1 if rho % 2 == 0 else 0)
        # exponent of M_rho: (kappa^2-2kappa-(rho-1)^2)/4 = floor + (1/2 if rho even else 0); total = e2/2 + floor + 1/2 [rho even]
        tot_extra = (e2 + (1 if rho % 2 == 0 else 0)) // 2
        C20 = C20 + (-1 if (l - rho) % 2 else 1) * ser(num(3, rho, 2 * l), tot_extra + 2, 0) * Mrow(3, 1, rho)
    C20 = C20 * qinf_inv
    ok = ok and all(co(R)[i] == co(C20)[i] for i in range(OUT + SH))
check("2c. k = 3, F_1: the collapse of Theorem 125 (Z_l, zeta_l, the products) = sum_rho C_{l,rho} M_rho, l = 1, 2, 3, below Q^%d" % (OUT - 2), ok)

# F_3: R3_{3,l} = sum_{kappa>=1} h'_kappa u_{-kappa}; h'_{2i+1} (Q)_{2i} = (-1)^(chi+1) <Z_l(r) r^(i^2-4i-3) (-r;Q)_i>, h'_{2i} (Q)_{2i-1} = (-1)^chi zeta_l Q^((i^2-5i)/2) (-Q;Q)_{i-1}
ok = True
SH3 = 8
for l in (1, 2, 3):
    chi = l - 1
    R = QZERO
    for i in range(0, KAPMAX // 2):
        if i % 2 == 0:
            e = (i * i - 4 * i - 4) // 2 + 1
            w = Ze[l - 1] * ser(Ot(i), e + SH3, 0) + Zo[l - 1] * ser(Et(i), e + SH3, 0)
        else:
            e = (i * i - 4 * i - 3) // 2
            w = Ze[l - 1] * ser(Et(i), e + SH3, 0) + Zo[l - 1] * ser(Ot(i), e + 1 + SH3, 0)
        R = R - w * ipoch(2 * i) * U[-2 * i - 1]                    # sign (-1)^(chi+1) applied below
        if i >= 1:
            R = R + zz[l - 1] * ser(mQ(i - 1), (i * i - 5 * i) // 2 + SH3, 0) * ipoch(2 * i - 1) * U[-2 * i]
    R = R * (-1 if chi % 2 else 1)                                  # carries Q^(SH + SH3)
    # Corollary 20 with Lemma P118: R3 = -Q^(-3/2) sum_rho C_{l,rho} N_{4,rho}
    C20 = QZERO
    for rho in (1, 2, 3):
        e2 = (l - rho) ** 2 + l - 1
        tot_extra = (e2 - 2) // 2 if rho % 2 else (e2 - 3) // 2
        assert (e2 - 2) % 2 == 0 if rho % 2 else (e2 - 3) % 2 == 0
        C20 = C20 - (-1 if (l - rho) % 2 else 1) * ser(num(3, rho, 2 * l), tot_extra + SH3, 0) * Mrow(3, 4, rho)
    C20 = C20 * qinf_inv
    ok = ok and all(co(R)[i] == co(C20)[i] for i in range(OUT + SH))
check("2d. k = 3, F_3: the collapse of Theorem 125 = -Q^(1/2) sum_rho C_{l,rho} M3_rho (through N_{4,rho}), l = 1, 2, 3, below Q^%d" % (OUT - SH3), ok)

# ---------------------------------------------------------------- 3. k = 2: Rogers' series
z00 = ssum(lambda jj: mono(jj * jj + SH) * ipoch(2 * jj))
z01 = ssum(lambda jj: mono(jj * jj + jj + SH) * ipoch(2 * jj + 1))
z10 = ssum(lambda jj: mono(jj * jj + jj + SH) * ipoch(2 * jj))
z11 = ssum(lambda jj: mono(jj * jj + 2 * jj + SH) * ipoch(2 * jj + 1))
N2 = lambda rho, sig: ser(num(2, rho, sig), 0, SH)
check("3. k = 2: (Q)_inf (z00, z01, z10, z11) = N(1,2), N(2,2), N(2,4), N(1,4) of M(3,5), below Q^%d" % OUT,
      all(firstdiff(x * qinf, y) is None for x, y in ((z00, N2(1, 2)), (z01, N2(2, 2)), (z10, N2(2, 4)), (z11, N2(1, 4)))))

# ---------------------------------------------------------------- 4. Observation M31: the homogeneous parts
Aa, Bb = [QONE, QZERO], [QZERO, QONE]
for kap in range(0, KAPMAX + 4):
    Aa.append(mono(kap + 2) * Aa[kap] + mono(1) * Aa[kap + 1])
    Bb.append(mono(kap + 2) * Bb[kap] + mono(1) * Bb[kap + 1])
def hom(k, r, rho, Xs):
    tot = QZERO
    for kappa in range(0, KAPMAX):
        if (kappa - rho - r) % 2:
            continue
        x = Xk(k, kappa, r, rho).inv()
        if not x.d:
            continue
        e4 = kappa * kappa - 2 * kappa - (rho - r) ** 2
        if e4 // 4 + min(x.d) > ORD + 8:
            continue
        tot = tot + ser(x, e4 // 4, SH) * ipoch(kappa) * Xs[kappa]
    return tot
def numpp(p, pp, r, s):
    d = {}
    for n in range(-14, 15):
        for ex, v in ((n * (p * pp * n + pp * r - p * s), 1), ((p * n + r) * (pp * n + s), -1)):
            d[ex] = d.get(ex, 0) + v
    return d
table57 = {}
for rr in range(1, 5):
    for ss in range(1, 7):
        d = numpp(5, 7, rr, ss)
        table57[tuple(sorted((e, v) for e, v in d.items() if e < 100 and v))] = (rr, ss)
hits = 0
for r in (1, 2, 3):
    for rho in (1, 2):
        for Xs in (Aa, Bb):
            c = co(hom(2, r, rho, Xs) * qinf)
            sp = {i: c[i] for i in range(OUT + SH) if c[i] != 0}
            e0 = min(sp)
            sg = 1 if sp[e0] > 0 else -1
            key = tuple(sorted((e - e0, int(v * sg)) for e, v in sp.items() if e - e0 < 100))
            hits += 1 if key in table57 else 0
check("4a. k = 2: the twelve sums N_{r,rho}[a], N_{r,rho}[b] times (Q)_inf are +-Q^e times numerators of characters of M(5,7): %d of 12" % hits, hits == 12)
def stats(sr):
    c = co(sr)
    nz = [abs(v) for v in c[:min(OUT, 110) + SH] if v != 0]
    return len(nz), (max(nz) if nz else 0)
ok = True
for k in (3, 4, 5):
    worst1, worst2 = None, 0
    for r in range(1, k + 2):
        for rho in range(1, k + 1):
            for Xs in (Aa, Bb):
                h = hom(k, r, rho, Xs) * qinf
                n1, m1 = stats(h)
                n2, m2 = stats(h * qinf)
                worst1 = m1 if worst1 is None else min(worst1, m1)
                worst2 = max(worst2, m2)
    print("    k = %d: all %d sums N_{r,rho}[a], [b]: times (Q)_inf the largest coefficient below Q^110 is at least %d; times (Q)_inf^2 it is at most %d" % (k, 2 * k * (k + 1), worst1, worst2))
    ok = ok and worst1 > 500 and worst2 <= 4
check("4b. k = 3, 4, 5: no sum is sparse after one factor (Q)_inf; all have coefficients of absolute value <= 4 after (Q)_inf^2", ok)
# the totals sum_rho C_{l,rho} N_{r,rho}[x] (the coefficients of u_0, u_{-1} in the collapsed rules), up to the common factor Q^(1/2) for even r
def total(k, l, r, Xs):
    tot = QZERO
    for rho in range(1, k + 1):
        e2 = (l - rho) ** 2 + l - 1
        tot = tot + (-1 if (l - rho) % 2 else 1) * ser(num(k, rho, 2 * l), (e2 + (rho + r) % 2) // 2, 0) * hom(k, r, rho, Xs)
    return tot                                                      # (Q)_inf times the total, times Q^SH
ok = True
for k in (2, 3, 4):
    w1, w2, w3, cnt = None, 0, 0, 0
    for l in range(1, k + 1):
        for r in range(1, k + 2):
            for Xs in (Aa, Bb):
                t = total(k, l, r, Xs)
                m1, m2 = stats(t)[1], stats(t * qinf)[1]
                w1 = m1 if w1 is None else (max(w1, m1) if k == 2 else min(w1, m1))
                w2 = max(w2, m2)
                cnt += 1
    if k == 2:
        print("    k = 2: all %d totals: times (Q)_inf the largest coefficient below Q^110 is at most %d" % (cnt, w1))
        ok = ok and w1 <= 2
    else:
        print("    k = %d: all %d totals: times (Q)_inf the largest coefficient below Q^110 is at least %d; times (Q)_inf^2 it is at most %d" % (k, cnt, w1, w2))
        ok = ok and w1 > 500 and w2 <= 8
check("4c. the totals sum_rho C_{l,rho} N_{r,rho}[a], [b]: k = 2 coefficients 0, +-1 after one factor (Q)_inf (Theorems 116, 117); k = 3, 4 only after (Q)_inf^2", ok)

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
