#!/usr/bin/env python3
"""Addendum v150: the six rules of k = 2 are the negative cone sums (Theorem 145), step by step.

Notation: s = Q^(1/2); gamma_n = sum_{j<n} Q^(j(n-1-j)); tau(N) = (-1)^floor(N/3) Q^(N(N+2)/6) for N != 2 mod 3, else 0;
Xi_eps(z) = sum_{d = eps mod 2} Q^(d^2/4) z^d;   T_eps(m) = sum_{N = m+eps mod 2} Q^((N-m)^2/4) tau(N);
T_1 .. T_4 the theta series of Rogers' identities (Theorem 118): (Q)_inf (z10, z00, z01, z11) = (T_1, T_2, T_3, T_4);
b_beta(m) (general odd P >= 3): (-1)^floor(m/P) Q^(m(m+2)/(2P) + ((P-2)^2 - beta^2)/(8P)) if m+1 = +-(P-beta)/2 mod P, else 0.

 1. Lemma P131: sum_kappa Q^(kappa^2/4 - j kappa/2) H_kappa(z)/(Q)_kappa = Q^(-j^2/4) H_j(z) Xi(z)/(Q)_inf, coefficient by coefficient.
 2. Lemma P132: the table of T_0(m), T_1(m) in terms of T_1 .. T_4.
 3. Lemma P133: T_1 T_2 - Q T_3 T_4 = (Q)_inf^2;  T_2 T_0(m) - Q^(1/4) T_3 T_1(m) = (Q)_inf^2 b_3(m),  Q^(1/4) T_1 T_1(m) - Q T_4 T_0(m) = (Q)_inf^2 b_1(m).
 4. Rogers' identities (Theorem 118), as used.
 5. The six single sums over the lattice values against Gamma_{j,eps} = sum_n gamma_n s^n (T_eps(n+j) - T_eps(n-j-2)).
 6. Theorem 145: the six rules (formulas of Theorems 111, 114, from the lattice values) against the cone sums of k = 2.
 7. Lemma P134: for odd P = 3, ..., 11, all alpha = P - 2j, all beta: the terms a >= b >= 0 of
        (1/2) Q^(-j/2) sum_{a,b>=0} Q^(ab+n/2) (b_beta(n+j) - b_beta(n-j-2))
    are the points of the cone of N^-_(alpha,beta) (p = P+2, p' = P), with signs and weights.
Exact arithmetic (python-flint).  Arguments: [ORD]  (default 300).
"""
from fractions import Fraction as Fr
from flint import fmpz_poly as Z
import sys, time
T0 = time.time()
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 300
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-150s %s" % (name, "ok" if cond else "FAIL"))

class Ser:
    """power series in Q^(1/unit) below Q^order, integer coefficients"""
    def __init__(self, unit, order):
        self.u, self.M = unit, unit * order
    def tr(self, p):
        c = p.coeffs()
        return Z(c[:self.M]) if len(c) > self.M else p
    def mono(self, e, c=1):
        """c Q^e, e a Fraction"""
        k = Fr(e) * self.u
        assert k.denominator == 1 and k >= 0, e
        k = int(k)
        if k >= self.M:
            return Z([0])
        l = [0] * (k + 1)
        l[k] = c
        return Z(l)
    def mul(self, a, b):
        return self.tr(a * b)
    def qinf(self):
        p, k = Z([1]), 1
        while k * self.u < self.M:
            p = self.tr(p * (1 - self.mono(k)))
            k += 1
        return p
    def inv(self, p):
        c = [int(v) for v in p.coeffs()] + [0] * self.M
        assert c[0] == 1
        out = [0] * self.M
        out[0] = 1
        nz = [l for l in range(1, self.M) if c[l]]
        for n in range(1, self.M):
            t = 0
            for l in nz:
                if l > n:
                    break
                t += c[l] * out[n - l]
            out[n] = -t
        return Z(out)
def tau(N):
    if N % 3 == 2:
        return None
    return (-1 if (N // 3) % 2 else 1, Fr(N * (N + 2), 6))

# ------------------------------------------------------------------ 1
S4 = Ser(4, 40)
x4 = S4.mono(1)                                   # Q
def qpoch(S, n):
    p = Z([1])
    for k in range(1, n + 1):
        p = S.tr(p * (1 - S.mono(k)))
    return p
iq4 = {}
def iqp(n):
    if n not in iq4:
        iq4[n] = S4.inv(qpoch(S4, min(n, 40)))
    return iq4[n]
qi4 = S4.inv(S4.qinf())
def gb4(A, B):
    if B < 0 or B > A:
        return Z([0])
    return S4.mul(S4.mul(qpoch(S4, A), iqp(B)), iqp(A - B))
ok, cases = True, 0
for j in range(0, 5):
    for d in range(-8, 9):
        ad = abs(d)
        lhs, b = Z([0]), 0
        while True:
            e = Fr((2 * b + ad - j) ** 2, 4)       # Q^(j^2/4) times Q^((2b+d)^2/4 - j(2b+d)/2)
            if e >= 40 and 2 * b + ad > j:
                break
            lhs = lhs + S4.mul(S4.mul(S4.mono(e), iqp(b)), iqp(b + ad))
            b += 1
        rhs = Z([0])
        for i in range(0, j + 1):
            rhs = rhs + S4.mul(gb4(j, i), S4.mono(Fr((d - j + 2 * i) ** 2, 4)))
        rhs = S4.mul(rhs, qi4)
        ok = ok and lhs == rhs
        cases += 1
check(" 1. Lemma P131: the coefficient of z^d in sum_kappa Q^(kappa^2/4 - j kappa/2) H_kappa/(Q)_kappa = Q^(-j^2/4) [z^d] H_j Xi/(Q)_inf: j <= 4, |d| <= 8, below Q^40: %d cases" % cases, ok)

# ------------------------------------------------------------------ 2, 3
S60 = Ser(60, 36)
def Teps(S, eps, m):
    out = Z([0])
    R = int((4 * S.M / S.u) ** 0.5) + abs(m) + 8
    for N in range(m - R, m + R + 1):
        if (N - m - eps) % 2:
            continue
        t = tau(N)
        if t is None:
            continue
        e = Fr((N - m) ** 2, 4) + t[1]
        if e * S.u < S.M:
            out = out + S.mono(e, t[0])
    return out
def theta15(S, l1, c1, l2, c2):
    out = Z([0])
    R = int((S.M / S.u / 15) ** 0.5) + 4
    for n in range(-R, R + 1):
        out = out + S.mono(15 * n * n + l1 * n + c1) - S.mono(15 * n * n + l2 * n + c2)
    return out
def Ts(S):
    return {1: theta15(S, 2, 0, 8, 1), 2: theta15(S, -1, 0, 11, 2), 3: theta15(S, -4, 0, 14, 3), 4: theta15(S, -7, 0, 17, 4)}
TT = Ts(S60)
def table(m):
    """(T_0(m), Q^(1/4) T_1(m)) = sigma Q^(m(m+2)/10) x (T_1, Q T_4) | Q^(1/5) (T_3, T_2) | 0"""
    sg = -1 if (m // 5) % 2 else 1
    e = Fr(m * (m + 2), 10)
    r = m % 5
    if r in (0, 3):
        return sg, e, (1, Fr(0)), (4, Fr(1))
    if r in (1, 2):
        return sg, e + Fr(1, 5), (3, Fr(0)), (2, Fr(0))
    return 0, e, None, None
ok = True
SH = Fr(4)                                        # shift by Q^4 so that all exponents are >= 0 for m >= -12
for m in range(-12, 23):
    sg, e, A, B = table(m)
    t0 = S60.mul(Teps(S60, 0, m), S60.mono(SH))
    t1 = S60.mul(S60.mul(Teps(S60, 1, m), S60.mono(Fr(1, 4))), S60.mono(SH))
    if sg == 0:
        ok = ok and t0 == 0 and t1 == 0
    else:
        ok = ok and t0 == sg * S60.mul(TT[A[0]], S60.mono(e + A[1] + SH)) and t1 == sg * S60.mul(TT[B[0]], S60.mono(e + B[1] + SH))
check(" 2. Lemma P132: (T_0(m), Q^(1/4) T_1(m)) = (-1)^floor(m/5) Q^(m(m+2)/10) x {(T_1, Q T_4): m = 0, 3;  Q^(1/5)(T_3, T_2): m = 1, 2;  0: m = 4 mod 5}, -12 <= m <= 22, below Q^32", ok)
q60 = S60.qinf()
q60sq = S60.mul(q60, q60)
ok = S60.mul(TT[1], TT[2]) - S60.mul(S60.mul(TT[3], TT[4]), S60.mono(1)) == q60sq
check(" 3. Lemma P83 at x = 1 with Theorem 118: T_1 T_2 - Q T_3 T_4 = (Q)_inf^2, below Q^36", ok)
def bbeta(P, be, m):
    """(sign, exponent) of b_beta(m), or None"""
    r = (m + 1) % P
    if r not in ((P - be) // 2 % P, (-(P - be) // 2) % P):
        return None
    return (-1 if (m // P) % 2 else 1, Fr(m * (m + 2), 2 * P) + Fr((P - 2) ** 2 - be * be, 8 * P))
ok = True
for m in range(-12, 23):
    t0 = Teps(S60, 0, m)
    t1 = Teps(S60, 1, m)
    k3 = S60.mul(S60.mul(TT[2], t0), S60.mono(SH)) - S60.mul(S60.mul(TT[3], t1), S60.mono(SH + Fr(1, 4)))
    k1 = S60.mul(S60.mul(TT[1], t1), S60.mono(SH + Fr(1, 4))) - S60.mul(S60.mul(TT[4], t0), S60.mono(SH + 1))
    for be, kk in ((3, k3), (1, k1)):
        bb = bbeta(5, be, m)
        rhs = Z([0]) if bb is None else S60.mul(q60sq, S60.mono(bb[1] + SH, bb[0]))
        ok = ok and kk == rhs
check("    Lemma P133: T_2 T_0(m) - Q^(1/4) T_3 T_1(m) = (Q)_inf^2 b_3(m) and Q^(1/4) T_1 T_1(m) - Q T_4 T_0(m) = (Q)_inf^2 b_1(m), -12 <= m <= 22, below Q^32", ok)

# ------------------------------------------------------------------ 4, 5, 6   (series in Q^(1/12), then in Q)
S1 = Ser(1, ORD)
xq = S1.mono(1)
qinf1 = S1.qinf()
iq1 = {}
def iq(n):
    if n not in iq1:
        iq1[n] = S1.inv(qpoch(S1, min(n, ORD)))
    return iq1[n]
def rogers(a, c, odd):
    """sum_j Q^(j^2 + a j + c)/(Q)_{2j + odd}"""
    out, j = Z([0]), 0
    while j * j + a * j + c < ORD:
        out = out + S1.mul(S1.mono(j * j + a * j + c), iq(2 * j + odd))
        j += 1
    return out
z00, z01, z10, z11 = rogers(0, 0, 0), rogers(1, 0, 1), rogers(1, 0, 0), rogers(2, 0, 1)
T1s = Ts(S1)
ok = all(S1.mul(qinf1, zz) == T1s[i] for zz, i in ((z10, 1), (z00, 2), (z01, 3), (z11, 4)))
check(" 4. Theorem 118: (Q)_inf (z10, z00, z01, z11) = (T_1, T_2, T_3, T_4), below Q^%d" % ORD, ok)
def cone2(k, al, be, n):
    """twice the negative cone sum N^-_(al,be) for p = 2k+3, p' = 2k+1"""
    p, pp = 2 * k + 3, 2 * k + 1
    Qa = Fr(al * al, 8 * p) - Fr(be * be, 8 * pp)
    d = {}
    R = int((n * 4 * p * pp) ** 0.5 / (2 * pp)) + 8
    for v in range(-R, R + 1):
        Y = 2 * pp * v + be
        for nn in range(-R, R + 1):
            X = 2 * p * nn + al
            if abs(X) > abs(Y):
                continue
            e = Fr(Y * Y, 8 * pp) - Fr(X * X, 8 * p) + Qa
            if e < n:
                assert e.denominator == 1
                d[int(e)] = d.get(int(e), 0) + (2 if abs(X) < abs(Y) else 1) * (1 if (nn + v) % 2 == 0 else -1)
    return Z([d.get(e, 0) for e in range(n)])
KM = 2 * int(ORD ** 0.5) + 14
U2 = {0: -1 * cone2(1, 3, 1, ORD), 1: S1.mul(-1 * xq, cone2(1, 1, 1, ORD))}      # 2 u_{-kappa}
for k in range(0, KM):
    U2[k + 2] = S1.mul(S1.mono(k + 2), U2[k] - 2) + S1.mul(xq, U2[k + 1])
def single(expo, parity, start, den_shift):
    """2 x sum_i Q^expo(i) u_{-(2i+parity)}/(Q)_{2i+parity-den_shift}"""
    out, i = Z([0]), start
    while expo(i) < ORD and 2 * i + parity <= KM:
        out = out + S1.mul(S1.mul(S1.mono(expo(i)), U2[2 * i + parity]), iq(2 * i + parity - den_shift))
        i += 1
    return out
up, um = single(lambda i: i * i - i, 0, 0, 0), single(lambda i: i * i, 1, 0, 0)
wp, wm = single(lambda i: i * i - 2 * i + 1, 0, 0, 0), single(lambda i: i * i - i + 1, 1, 0, 0)       # Q w_+, Q w_-
vp, vm = single(lambda i: (i - 1) * (i - 2), 0, 1, 1), single(lambda i: (i - 1) ** 2, 1, 0, 1)
S12 = Ser(12, ORD + 3)
def Gam(j, eps, pre):
    """Q^pre * Gamma_{j,eps} = Q^pre sum_n gamma_n s^n (T_eps(n+j) - T_eps(n-j-2)); returns the coefficients of Q (integral exponents only)"""
    d = {}
    lim = ORD + 2
    B = int((6 * lim) ** 0.5) + 14 + j
    for a in range(0, B):
        for b in range(0, B):
            n = a + b + 1
            base = a * b + Fr(n, 2) + pre
            for m, sg in ((n + j, 1), (n - j - 2, -1)):
                Rr = int((4 * lim) ** 0.5) + abs(m) + 8
                for N in range(m - Rr, m + Rr + 1):
                    if (N - m - eps) % 2:
                        continue
                    t = tau(N)
                    if t is None:
                        continue
                    e = base + Fr((N - m) ** 2, 4) + t[1]
                    if e < lim:
                        d[e] = d.get(e, 0) + sg * t[0]
    assert all(e.denominator == 1 and e >= 0 for e, v in d.items() if v), sorted((e, v) for e, v in d.items() if v and e.denominator != 1)[:4]
    return Z([d.get(Fr(e), 0) for e in range(ORD)])
ORDG = min(ORD, 90)
def low(p):
    c = p.coeffs()
    return Z(c[:ORDG])
if ORDG < ORD:
    print("    (part 5 is run below Q^%d)" % ORDG)
ORD_SAVE = ORD
ORD = ORDG
ok = True
for name, lhs, j, eps, pre in (("u+", up, 0, 0, Fr(0)), ("u-", um, 0, 1, Fr(1, 4)), ("Q w+", wp, 1, 1, Fr(3, 4)), ("Q w-", wm, 1, 0, Fr(3, 2)), ("v+", vp, 2, 0, Fr(1)), ("v-", vm, 2, 1, Fr(5, 4))):
    g = Gam(j, eps, pre)
    ok = ok and low(S1.mul(qinf1, lhs)) == low(-1 * g)
ORD = ORD_SAVE
check(" 5. (Q)_inf (u+, u-, w+, w-, v+, v-) = -(1/2) (1, Q^(1/4), Q^(-1/4), Q^(1/2), Q, Q^(5/4)) x Gamma_(0,0), (0,1), (1,1), (1,0), (2,0), (2,1): below Q^%d" % ORDG, ok)
# the six rules: 2 x rule, from the lattice values
def qinv(p, k):
    """divide by Q^k"""
    c = p.coeffs()
    assert all(v == 0 for v in c[:k])
    return Z(c[k:])
rules = {
    ("F1", 1): S1.mul(z00, up) - S1.mul(z01, um),
    ("F1", 2): S1.mul(z10, um) - S1.mul(S1.mul(xq, z11), up),
    ("A3", 1): qinv(S1.mul(z01, wp) - qinv(S1.mul(z00, wm), 1), 1),          # z01 w+ - Q^-1 z00 w-,  with Q w+, Q w-
    ("A3", 2): qinv(S1.mul(z11, wm) - S1.mul(z10, wp), 1),
    ("F3", 1): -1 * qinv(S1.mul(z00, vp) - S1.mul(z01, vm), 2),
    ("F3", 2): qinv(S1.mul(S1.mul(xq, z11), vp) - S1.mul(z10, vm), 2),
}
VAL = ORD - 4
def lowv(p):
    c = p.coeffs()
    return Z(c[:VAL])
ok = True
for (nm, l), r2 in rules.items():
    al = {"F1": 5, "A3": 3, "F3": 1}[nm]
    sgn = -1 if nm == "F1" else 1
    ok = ok and lowv(r2) == lowv(sgn * cone2(2, al, 5 - 2 * l, ORD))
check(" 6. Theorem 145: rule(F1(2,l)) = -N^-_(5,5-2l), rule(A3(2,l)) = N^-_(3,5-2l), rule(F3(2,l)) = N^-_(1,5-2l), l = 1, 2: below Q^%d" % VAL, ok)

# ------------------------------------------------------------------ 7
def cone_points(P, al, be, bound):
    p = P + 2
    d = {}
    R = int((bound / 2) ** 0.5 / 2) + 12
    for v in range(-R, R + 1):
        Y = 2 * P * v + be
        for nn in range(-R, R + 1):
            X = 2 * p * nn + al
            if abs(X) > abs(Y) or p * Y * Y - P * X * X >= bound:
                continue
            d[(X, Y)] = (2 if abs(X) < abs(Y) else 1) * (1 if (nn + v) % 2 == 0 else -1)
    return d
def double_points(P, j, be, bound):
    p = P + 2
    al = P - 2 * j
    d = {}
    R = int((bound / 2) ** 0.5 / 2) + 12
    for b in range(0, R):
        for a in range(b, 8 * R):
            n = a + b + 1
            wt = 2 if a > b else 1
            for m, sg, X, Ya in ((n + j, 1, -(2 * p * b + p + 2 * j + 2), 2 * a + 2 * (P + 1) * b + p + 2 * j + 2), (n - j - 2, -1, 2 * p * b + al, 2 * a + 2 * (P + 1) * b + al)):
                bb = bbeta(P, be, m)
                if bb is None:
                    continue
                if p * Ya * Ya - P * X * X >= bound:
                    continue
                Y = Ya if Ya % (2 * P) == be else -Ya
                assert Y % (2 * P) == be and X % (2 * p) == al
                e = a * b + Fr(n, 2) - Fr(j, 2) + bb[1]
                assert 8 * p * P * e == p * Y * Y - P * X * X + P * al * al - p * be * be
                assert (X, Y) not in d
                d[(X, Y)] = wt * sg * bb[0]
    return d
ok, cases, npts = True, 0, 0
for P in (3, 5, 7, 9, 11):
    for j in range(0, (P - 1) // 2 + 1):
        for be in range(1, P - 1, 2):
            bound = 8 * (P + 2) * P * 120
            c = cone_points(P, P - 2 * j, be, bound)
            ok = ok and c == double_points(P, j, be, bound)
            cases += 1
            npts += len(c)
check(" 7. Lemma P134: P = 3, 5, 7, 9, 11, every alpha = P - 2j >= 1 and every odd beta <= P - 2: points, signs, weights, exponents < 120: %d components, %d points" % (cases, npts), ok)
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
