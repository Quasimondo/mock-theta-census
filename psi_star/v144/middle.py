#!/usr/bin/env python3
"""Addendum v144: the middle components. The collapsed form of the rule, for every
component (alpha, beta) of the vector and both series A_alpha, B_alpha, against the
negative cone sums (Observation M30), and the rule itself for k = 5.

1. The weights psi_m, phi_alpha in closed form (Lemma P104 of v128) against the list of v105.
2. The collapsed rule (Corollary 21) for all components, 2 <= k <= KMAX, both families,
   against -+N^- plus the Laurent polynomial of Observation M15, as power series.
3. k = 5 directly from the tuples of the rule (no collapse): F_1 and F_3 against the cone sums.
4. Observation M30: the sums with the row r of the finitized characters at 1/Q against the
   negative cone sums of all components, without Laurent polynomials.

python3 middle.py [order] [list of k] [direct: 0 or 1]      (default 150 2,3,4,5,6,7,8 1)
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
KS = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else [2, 3, 4, 5, 6, 7, 8]
DIRECT = (sys.argv[3] == '1') if len(sys.argv) > 3 else True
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


def psi(m):
    """psi_m(x) = sum_{r<m} q^(-r(m-1-r)) [m+r; 2r+1] x^(-r) (qx)_r as {exponent of x: Laurent polynomial in q}"""
    out = {}
    for r in range(0, m):
        cf = gb(m + r, 2 * r + 1).sh(-r * (m - 1 - r))
        for tt in range(0, r + 1):
            term = (cf * gb(r, tt)).sh(tt * (tt + 1) // 2) * (-1 if tt % 2 else 1)
            out[tt - r] = out.get(tt - r, ZERO) + term
    return {i: v for i, v in out.items() if v.d}


def phi(al):
    """phi_alpha(x), alpha = 2j+3: x + sum_{r<=j} q^(-(r+1)(j-r)) [j+r+2; 2r+2] x^(-r) (x)_{r+1}"""
    jj = (al - 3) // 2
    out = {1: ONE}
    for r in range(0, jj + 1):
        cf = gb(jj + r + 2, 2 * r + 2).sh(-(r + 1) * (jj - r))
        for tt in range(0, r + 2):
            term = (cf * gb(r + 1, tt)).sh(tt * (tt - 1) // 2) * (-1 if tt % 2 else 1)
            out[tt - r] = out.get(tt - r, ZERO) + term
    return {i: v for i, v in out.items() if v.d}


# ---------------------------------------------------------------- 1. the weights
def lp(*pairs):
    return L({e: c for e, c in pairs})
want_psi = {1: {0: ONE}, 2: {0: ONE, -1: ONE}, 3: {-2: ONE, -1: lp((0, 1), (-1, 1))},
            4: {-3: ONE, -2: lp((0, 1), (-1, 1), (-2, 1)), -1: lp((-2, 1)), 0: lp((-1, -1))}}
want_phi = {1: {1: ONE}, 3: {0: ONE}, 5: {-1: ONE, 0: lp((-1, 1)), 1: lp((-1, -1))},
            7: {-2: ONE, -1: lp((-1, 1), (-2, 1)), 0: lp((-1, -1)), 1: lp((-2, -1))},
            9: {-3: ONE, -2: lp((-1, 1), (-2, 1), (-3, 1)), -1: lp((-4, 1), (-1, -1)), 0: lp((-2, -1), (-3, -1), (-4, -1))}}
check("1. psi_1..psi_4 and phi_1..phi_9 in closed form (Lemma P104) = the list of v105 section 1",
      all(psi(m) == want_psi[m] for m in want_psi) and all(phi(a) == want_phi[a] for a in want_phi))

# ---------------------------------------------------------------- 2. the collapsed rule
def tilt_u(w, idx, family1):
    """Q^12 sum_i w_i(1/Q) u_{idx - i}; for family 1 with the factor Q^(1 - i)"""
    tot = QZERO
    for i, cf in w.items():
        c = cf.inv()
        if family1:
            c = c.sh(1 - i)
        tot = tot + ser(c, 0, 12) * U[idx - i]
    return tot


def collapsed(k, l, fam, w):
    """Q^SH times the collapsed rule: fam = 2: B[w] (the rule of F_1 with the weight w); fam = 1: A[w] (the rule of F_3)"""
    tot = QZERO
    for rho in range(1, k + 1):
        inner, dead = QZERO, 0
        for kappa in range(0 if fam == 2 else 1, KAPMAX):
            if fam == 2:
                if (kappa - rho - 1) % 2:
                    continue
                x = Xk(k, kappa, 1, rho).inv()
                e4 = kappa * kappa - 2 * kappa + (l - 1) * (l + 3 - 2 * rho) + (l - rho) ** 2
                ip, idx = ipoch(kappa), -kappa
            else:
                if (kappa - rho - k + 1) % 2:
                    continue
                x = Xk(k, kappa - 1, 1, k + 1 - rho).inv()
                e4 = kappa * kappa - 6 * kappa + l * l + 2 * l - 2 * l * rho + 2 * (k - 1) * rho - k * k + 1 + (l - rho) ** 2
                ip, idx = ipoch(kappa - 1), -kappa + 1
            assert e4 % 4 == 0
            if not x.d:
                continue
            term = None
            if e4 // 4 + min(x.d) <= ORD + 8:
                term = ser(x, e4 // 4, SH - 12 - 16) * ip * tilt_u(w, idx, fam == 1)
                if val(term) is None:
                    term = None
            if term is None:
                dead += 1
                if dead > 6:
                    break
                continue
            dead = 0
            inner = inner + term
        tot = tot + (-1 if (l - rho) % 2 else 1) * ser(num(k, rho, 2 * l), 0, 16) * inner
    tot = tot * qinf_inv
    return tot if fam == 2 else -tot


def laurent(fam, al, be):
    """the Laurent polynomial of Observation M15 at Q: family 1: -sum_{i=1}^{d-1} Q^(i(d-i)); family 2: +sum_{i=0}^{e} Q^(i(e-i))"""
    d = (al - be) // 2
    out = {}
    if fam == 1:
        for i in range(1, d):
            out[i * (d - i)] = out.get(i * (d - i), Fr(0)) - 1
    else:
        for i in range(0, -d + 1):
            out[i * (-d - i)] = out.get(i * (-d - i), Fr(0)) + 1
    return from_dict(out) if out else QZERO


for k in KS:
    p = 2 * k + 3
    nbad, ncmp, worst = 0, 0, None
    for l in range(1, k + 1):
        be = 2 * k - 2 * l + 1
        for al in range(1, 2 * k + 2, 2):
            cn = cone_neg(k, al, be)
            dA = firstdiff(collapsed(k, l, 1, phi(al)), cn + laurent(1, al, be))
            dB = firstdiff(collapsed(k, l, 2, psi((p - al) // 2)), -cn + laurent(2, al, be))
            ncmp += 2
            for dd in (dA, dB):
                if dd is not None:
                    nbad += 1
                    worst = dd if worst is None else min(worst, dd)
    check("2. k = %d: collapsed rule(A_al) = +N^- - pol, rule(B_al) = -N^- + pol: %d components, %d identities, below Q^%d%s"
          % (k, ncmp // 2, ncmp, OUT, "" if nbad == 0 else " (%d differ, first at Q^%d)" % (nbad, worst)), nbad == 0)
    print("    time so far %.0f s" % (time.time() - T0))
    sys.stdout.flush()

# ---------------------------------------------------------------- 4. Observation M30: one formula for all components
def rowsum(k, l, r):
    """Q^SH sum_rho C_{l,rho} sum_{kappa = rho + r mod 2} Q^((kappa^2 - 2 kappa - (rho - r)^2)/4) Xt_kappa(r, rho) u_{-kappa}/(Q)_kappa,
       without the factor Q^(1/2) that occurs for even r"""
    tot = QZERO
    for rho in range(1, k + 1):
        inner, dead = QZERO, 0
        for kappa in range(0, KAPMAX):
            if (kappa - rho - r) % 2:
                continue
            x = Xk(k, kappa, r, rho).inv()
            if not x.d:
                continue
            e4 = kappa * kappa - 2 * kappa - (rho - r) ** 2 + 2 * (l - rho) ** 2 + 2 * (l - 1)
            assert e4 % 4 == (2 if r % 2 == 0 else 0)
            term = None
            if e4 // 4 + min(x.d) <= ORD + 8:
                term = ser(x, e4 // 4, SH - 16) * ipoch(kappa) * U[-kappa]
                if val(term) is None:
                    term = None
            if term is None:
                dead += 1
                if dead > 6:
                    break
                continue
            dead = 0
            inner = inner + term
        tot = tot + (-1 if (l - rho) % 2 else 1) * ser(num(k, rho, 2 * l), 0, 16) * inner
    return tot * qinf_inv


for k in KS:
    nbad, ncmp = 0, 0
    for r in range(1, k + 2):
        al = 2 * k + 3 - 2 * r
        for l in range(1, k + 1):
            be = 2 * k - 2 * l + 1
            dd = firstdiff(rowsum(k, l, r), -cone_neg(k, al, be) * mono((r - 1) // 2))
            ncmp += 1
            nbad += 0 if dd is None else 1
    check("4. k = %d: sum_rho C_{l,rho} N_{r,rho} = -Q^((r-1)/2) N^-(alpha, beta), alpha = 2k+3-2r, beta = 2k+1-2l: %d components, below Q^%d"
          % (k, ncmp, OUT), nbad == 0)
    print("    time so far %.0f s" % (time.time() - T0))
    sys.stdout.flush()

# ---------------------------------------------------------------- 3. k = 5 from the tuples
if DIRECT:
    k, SMx, KMx = 5, 26, 30
    lo1, lo3 = None, None
    for l in range(1, k + 1):
        be = 2 * k - 2 * l + 1
        d1 = QZERO
        for kappa in range(0, KMx + 1):
            for s in range(0, SMx + 1):
                a = t1(k, l, s, kappa)
                if a.d:
                    d1 = d1 + (-1 if s % 2 else 1) * ser(a, 0, SH) * ipoch(s) * ipoch(kappa) * U[-kappa]
        d3 = QZERO
        for kappa in range(1, KMx + 1):
            for s in range(0, SMx + 1):
                a = t3(k, l, s, kappa)
                if a.d:
                    d3 = d3 - (-1 if s % 2 else 1) * ser(a, 0, SH) * ipoch(s) * ipoch(kappa - 1) * U[-kappa]
        f1 = firstdiff(d1, -cone_neg(k, 2 * k + 1, be) + laurent(2, 2 * k + 1, be))
        f3 = firstdiff(d3, cone_neg(k, 1, be) + laurent(1, 1, be))
        f1 = OUT if f1 is None else f1
        f3 = OUT if f3 is None else f3
        print("    k = 5, l = %d: the terms with s <= %d, kappa <= %d summed from the tuples: F_1 agrees with -N^- below Q^%d, F_3 with +N^- below Q^%d" % (l, SMx, KMx, f1, f3))
        lo1 = f1 if lo1 is None else min(lo1, f1)
        lo3 = f3 if lo3 is None else min(lo3, f3)
    check("3. k = 5, the rule itself (cut at s <= 26, kappa <= 30): F_1 below Q^%d, F_3 below Q^%d" % (lo1, lo3), lo1 >= min(70, OUT) and lo3 >= min(50, OUT))

print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
sys.exit(0 if OK else 1)
