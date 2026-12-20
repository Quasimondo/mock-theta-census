#!/usr/bin/env python3
"""Addendum v149: the proof of Observation M34 (a) (Theorem 144), step by step.

Notation: s = Q^(1/2); gamma_n = sum_{j<n} Q^(j(n-1-j)), gamma_0 = 0; L(x) = sum_n gamma_n x^n;
H_m(z) = sum_i [m;i] z^(m-2i); Theta(z) = (Q)_inf (z^2)_inf (z^-2)_inf; E(z) = 1/((sz)_inf (s/z)_inf);
e_{m,j} = (Q^j;Q)_m + Q^j (Q^(j+1);Q)_m;  phi_{m,j} = (-1)^j Q^(j(j+1)/2) [m+j;j], phi_m(1) = sum_j phi_{m,j};
x_m = Q^(m/2) CT[Theta H_m L(sz)];  y~_kappa = Q^(kappa/2) CT[Theta E H_kappa L(sz)]  (the claim: y~_kappa = -2 u_{-kappa}).

 1. Lemma P126: Theta(z) = sum_k (-1)^k Q^(k(k-1)/2) (1 + Q^k) z^(2k);  CT[Theta H_m z^(m+2j)] = (-1)^j Q^(j(j-1)/2) e_{m,j}, 0 otherwise.
 2. The identity (C):  e_{m+2,j-1} + Q^(m+j) e_{m,j} = (Q)_m ([m+j-1;j-1] + Q^(m+3j) [m+j;j]).
 3. Lemma P127: x_m from the definition; x_{m+2} = Q^(m+2) x_m + 2 Q^(m+2) (Q)_m phi_m(1).
 4. sum_{m>=i} [m;i] Q^m phi_m(1) = Q^i.
 5. Lemma P128 (i), the q-Mehler formula: (Qw)_inf / ((sz)(s/z)(swz)(sw/z))_inf = sum_n s^n h_n(w) H_n(z)/(Q)_n,  h_n(w) = sum_i [n;i] w^i.
 6. Lemma P129: the transform B_i = sum_kappa [i;kappa] (-1)^(i-kappa) Q^((i-kappa)(i-kappa+1)/2) v_kappa of the three-term relation.
 7. Lemma P128 (ii): G_i := the transform of y~ equals sum_l x_{i+l}/(Q)_l;  G_{i+2} + Q^(i+2) G_{i+1} - Q^(i+2) G_i = 2 Q^(i+2) (Q)_i.
 8. Lemma P130: the bijections between the double sums over a >= b >= 0 and the cone sums P_1, P_3 (points, signs, weights).
 9. Theorem 144: y~_kappa = -2 u_{-kappa} (lattice values from the cone sums and the three-term relation).
10. Corollary 25: Q^kappa (Q)_inf sum_n gamma_n (Q^n/(Q)_{kappa+n} - 1/(Q)_{kappa-n}) = -y~_kappa  (Lemma P80 of v102 against Theorem 144).
11. Remark: x_m/(Q)_m = Q^m gamma_m (Q^(m+1))_inf + 2 Q^m sum_{j>=1} C_{m,j} rho_{m,j}.
Exact arithmetic (python-flint).  Arguments: [ORD] [KMAX]  (default 160 24).
"""
from fractions import Fraction as Fr
from flint import fmpq_poly as P, fmpq
import random, sys, time
T0 = time.time()
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 160
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 24
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-150s %s" % (name, "ok" if cond else "FAIL"))
x = P([0, 1])
def tr(p, n=None):
    n = ORD if n is None else n
    c = p.coeffs()
    return P(c[:n]) if len(c) > n else p
def inv(p, n=None):
    """inverse of a power series with constant term 1"""
    n = ORD if n is None else n
    pc = p.coeffs() + [fmpq(0)] * n
    c = [fmpq(0)] * n
    c[0] = 1 / pc[0]
    for k in range(1, n):
        t = fmpq(0)
        for l in range(1, k + 1):
            if pc[l] != 0:
                t += pc[l] * c[k - l]
        c[k] = -t * c[0]
    return P(c)
NMAX = 2 * ORD + 2 * KMAX + 40
QPf = [P([1])]                                  # (Q)_n exactly, for small n
for j in range(1, 80):
    QPf.append(QPf[-1] * (1 - x ** j))
def gbp(A, B):
    """Gaussian binomial as a polynomial (A < 80)"""
    if B < 0 or B > A:
        return P([0])
    q, r = divmod(QPf[A], QPf[B] * QPf[A - B])
    assert r == 0
    return q
def poch(a, n):
    """(Q^a; Q)_n as a polynomial, a >= 0"""
    out = P([1])
    for k in range(n):
        out = out * (1 - x ** (a + k))
    return out
def gamma(n, N=None):
    N = ORD if N is None else N
    c = [0] * N
    for j in range(n):
        e = j * (n - 1 - j)
        if e < N:
            c[e] += 1
    return P(c)
def e_mj(m, j):
    return poch(j, m) + x ** j * poch(j + 1, m)
def same(a, b, n=None):
    n = ORD if n is None else n
    return tr(a - b, n) == 0
qinf = P([1])
for k in range(1, ORD + 1):
    qinf = tr(qinf * (1 - x ** k))
IQ = {}
def iq(n):
    """1/(Q)_n mod Q^ORD"""
    if n not in IQ:
        p = P([1])
        for k in range(1, min(n, ORD) + 1):
            p = tr(p * (1 - x ** k))
        IQ[n] = inv(p)
    return IQ[n]

# ------------------------------------------------------------------ 1
def lmul(A, B, R, N):
    out = {}
    for a, pa in A.items():
        for b, pb in B.items():
            if abs(a + b) > R:
                continue
            t = tr(pa * pb, N)
            out[a + b] = out.get(a + b, P([0])) + t
    return out
N1, R1 = 46, 60
Th = {0: P([1])}
for k in range(1, N1 + 1):
    Th = lmul(Th, {0: 1 - x ** k}, R1, N1)
for k in range(0, N1 + 1):
    Th = lmul(Th, {0: P([1]), 2: -1 * x ** k}, R1, N1)
    Th = lmul(Th, {0: P([1]), -2: -1 * x ** k}, R1, N1)
def vth(N):
    """CT[Theta z^N]"""
    if N % 2:
        return P([0])
    k = abs(N) // 2
    return (-1) ** k * x ** (k * (k - 1) // 2) * (1 + x ** k)
ok = all(tr(Th.get(r, P([0])) - vth(r), N1) == 0 for r in range(-16, 17))
check(" 1. Theta(z) = sum_k (-1)^k Q^(k(k-1)/2)(1 + Q^k) z^(2k): powers |r| <= 16, below Q^%d" % N1, ok)
ok, cases = True, 0
for m in range(0, 13):
    for N in range(0, 41):
        lhs = P([0])
        for i in range(m + 1):
            lhs = lhs + gbp(m, i) * vth(N + m - 2 * i)
        if (N - m) % 2 == 0 and N >= m:
            j = (N - m) // 2
            rhs = (-1) ** j * x ** (j * (j - 1) // 2) * e_mj(m, j)
        else:
            rhs = P([0])
        ok = ok and lhs == rhs
        cases += 1
check("    Lemma P126: CT[Theta H_m z^N] = (-1)^j Q^(j(j-1)/2) e_{m,j} for N = m+2j, j >= 0, and 0 for the other N >= 0: m <= 12, N <= 40, %d cases" % cases, ok)

# ------------------------------------------------------------------ 2
ok, cases = True, 0
for m in range(0, 16):
    for j in range(0, 16):
        if m == 0 and j == 0:
            continue
        lhs = (e_mj(m + 2, j - 1) if j >= 1 else P([0])) + x ** (m + j) * e_mj(m, j)
        rhs = QPf[m] * (gbp(m + j - 1, j - 1) + x ** (m + 3 * j) * gbp(m + j, j))
        ok = ok and lhs == rhs
        cases += 1
check(" 2. (C): e_{m+2,j-1} + Q^(m+j) e_{m,j} = (Q)_m ([m+j-1;j-1] + Q^(m+3j)[m+j;j]), m, j <= 15, (m,j) != (0,0): %d cases" % cases, ok)

# ------------------------------------------------------------------ 3
MMAX = KMAX + 40
def x_def(m):
    """Q^(m/2) CT[Theta H_m L(sz)] = sum_i [m;i] sum_n gamma_n Q^((n+m)/2) CT[Theta z^(n+m-2i)], from the definition"""
    out = P([0])
    n = 1
    while True:
        if (n + m) % 2 == 0:
            lo = (n + m) // 2
            if lo + max(0, (n - m) // 2) * (max(0, (n - m) // 2) - 1) // 2 >= ORD and n > m:
                break
            t = P([0])
            for i in range(m + 1):
                t = t + gbp(m, i) * vth(n + m - 2 * i)
            out = out + tr(tr(gamma(n) * tr(t)) * x ** lo)
        n += 1
        if n > 2 * ORD:
            break
    return out
def x_formula(m):
    out, j = P([0]), 0
    while m + j * (j + 1) // 2 < ORD:
        if m + 2 * j >= 1:
            out = out + (-1) ** j * tr(tr(tr(e_mj(m, j)) * gamma(m + 2 * j)) * x ** (m + j * (j + 1) // 2))
        j += 1
    return out
ok = all(same(x_def(m), x_formula(m)) for m in range(0, 9))
check(" 3. Lemma P127 (i): x_m from the definition = Q^m sum_j (-1)^j Q^(j(j+1)/2) e_{m,j} gamma_{m+2j}: m <= 8, below Q^%d" % ORD, ok)
def qpoch_tr(n):
    p = P([1])
    for k in range(1, min(n, ORD) + 1):
        p = tr(p * (1 - x ** k))
    return p
def gb(A, B):
    """Gaussian binomial mod Q^ORD (any size)"""
    if B < 0 or B > A:
        return P([0])
    return tr(tr(qpoch_tr(A) * iq(B)) * iq(A - B))
def phi1(m):
    out, j = P([0]), 0
    while j * (j + 1) // 2 < ORD:
        out = out + (-1) ** j * tr(gb(m + j, j) * x ** (j * (j + 1) // 2))
        j += 1
    return out
X = [x_formula(m) for m in range(0, MMAX + 3)]
PH = [phi1(m) for m in range(0, MMAX + 3)]
ok = all(same(X[m + 2], tr(x ** (m + 2) * X[m]) + 2 * tr(tr(qpoch_tr(m) * PH[m]) * x ** (m + 2))) for m in range(0, MMAX + 1))
check("    Lemma P127 (ii): x_{m+2} = Q^(m+2) x_m + 2 Q^(m+2) (Q)_m phi_m(1): m <= %d, below Q^%d" % (MMAX, ORD), ok)

# ------------------------------------------------------------------ 4
ok = True
for i in range(0, 13):
    t = P([0])
    for m in range(i, MMAX + 3):
        if m >= ORD:
            break
        t = t + tr(tr(gb(m, i) * PH[m]) * x ** m)
    ok = ok and same(t, x ** i, min(ORD, MMAX))
check(" 4. Lemma P127 (iii): sum_{m>=i} [m;i] Q^m phi_m(1) = Q^i: i <= 12, below Q^%d" % min(ORD, MMAX), ok)

# ------------------------------------------------------------------ 5   (series in s; Q = s^2)
N5, I5, R5 = 26, 4, 6
def trs(p):
    return tr(p, N5)
def toS(p):
    c = p.coeffs()
    out = [fmpq(0)] * (2 * len(c))
    for e, v in enumerate(c):
        out[2 * e] = v
    return P(out[:N5])
iqs = [inv(toS(QPf[n]), N5) for n in range(0, N5 + 2)]
def Kcoef(t_pow_w):
    """K_{s w^t_pow_w}(z) as a dict (r, i) -> series in s: sum_{a,b} s^(a+b) w^(t(a+b)) z^(a-b)/((Q)_a (Q)_b)"""
    out = {}
    for a in range(0, N5):
        for b in range(0, N5 - a):
            if t_pow_w * (a + b) > I5 or abs(a - b) > 2 * R5 + I5:
                continue
            key = (a - b, t_pow_w * (a + b))
            out[key] = out.get(key, P([0])) + trs(trs(iqs[a] * iqs[b]) * x ** (a + b))
    return out
def mul2(A, B):
    out = {}
    for (r1, i1), p1 in A.items():
        for (r2, i2), p2 in B.items():
            if i1 + i2 > I5:
                continue
            key = (r1 + r2, i1 + i2)
            out[key] = out.get(key, P([0])) + trs(p1 * p2)
    return out
qw = {}
for l in range(0, I5 + 1):
    qw[(0, l)] = (-1) ** l * trs(trs(x ** (l * (l + 1))) * iqs[l])          # (Qw)_inf = sum (-1)^l Q^(l(l+1)/2) w^l/(Q)_l
lhs = mul2(mul2(Kcoef(0), Kcoef(1)), qw)
rhs = {}
for n in range(0, N5):
    for i in range(0, min(n, I5) + 1):
        for a in range(0, n + 1):
            key = (n - 2 * a, i)
            rhs[key] = rhs.get(key, P([0])) + trs(trs(trs(toS(gbp(n, i)) * toS(gbp(n, a))) * iqs[n]) * x ** n)
ok = all(trs(lhs.get((r, i), P([0])) - rhs.get((r, i), P([0]))) == 0 for r in range(-R5, R5 + 1) for i in range(0, I5 + 1))
check(" 5. Lemma P128 (i), q-Mehler: (Qw)_inf K_s(z) K_{sw}(z) = sum_n s^n h_n(w) H_n(z)/(Q)_n: coefficients of w^i z^r, i <= %d, |r| <= %d, below s^%d" % (I5, R5, N5), ok)

# ------------------------------------------------------------------ 6
random.seed(149)
def rpoly():
    return P([random.randint(-5, 5) for _ in range(6)])
ok = True
for trial in range(4):
    v = [rpoly(), rpoly()]
    c0 = rpoly()
    for k in range(0, 14):
        v.append(x ** (k + 2) * (v[k] - c0) + x * v[k + 1])
    B = []
    for i in range(0, 15):
        t = P([0])
        for k in range(0, i + 1):
            t = t + (-1) ** (i - k) * gbp(i, k) * x ** ((i - k) * (i - k + 1) // 2) * v[k]
        B.append(t)
    ok = ok and all(B[i + 2] + x ** (i + 2) * B[i + 1] - x ** (i + 2) * B[i] == -1 * c0 * x ** (i + 2) * QPf[i] for i in range(0, 13))
    ok = ok and all(v[k] == sum((gbp(k, i) * x ** (k - i) * B[i] for i in range(k + 1)), P([0])) for k in range(0, 15))
check(" 6. Lemma P129: v_{k+2} = Q^(k+2)(v_k - c) + Q v_{k+1}  =>  B_{i+2} + Q^(i+2) B_{i+1} - Q^(i+2) B_i = -c Q^(i+2) (Q)_i;  v_k = sum_i [k;i] Q^(k-i) B_i (random v_0, v_1, c; k <= 14)", ok)

# ------------------------------------------------------------------ 7, 9
def tau(N):
    if N % 3 == 2:
        return None
    return (-1 if (N // 3) % 2 else 1, N * (N + 2) // 3)                    # (sign, exponent of s)
def ytilde(kap):
    """Q^(kappa/2) sum_m [kappa;m] sum_{a,b>=0} Q^(ab) s^n theta_{n+kappa-2m}, n = a+b+1"""
    out = [fmpq(0)] * ORD
    Bd = int((6 * ORD) ** 0.5) + kap + 12
    lam = {}
    for d in range(-kap, kap + 1, 2):
        dd = [0] * ORD
        for a in range(0, Bd):
            for b in range(0, Bd):
                n = a + b + 1
                for sg, tt in ((1, tau(n + d)), (-1, tau(n + d - 2))):
                    if tt is None:
                        continue
                    e2 = 2 * a * b + n + kap + tt[1]
                    if e2 < 2 * ORD:
                        assert e2 % 2 == 0
                        dd[e2 // 2] += sg * tt[0]
        lam[d] = P(dd)
    t = P([0])
    for m in range(0, kap + 1):
        t = t + tr(gbp(kap, m) * lam[kap - 2 * m])
    return t
YT = [ytilde(k) for k in range(0, KMAX + 1)]
def transform(seq, i):
    t = P([0])
    for k in range(0, i + 1):
        t = t + (-1) ** (i - k) * tr(tr(gbp(i, k) * x ** ((i - k) * (i - k + 1) // 2)) * seq[k])
    return t
G = []
for i in range(0, KMAX + 1):
    t = P([0])
    for l in range(0, MMAX + 3 - i):
        if i + l >= ORD:
            break
        t = t + tr(X[i + l] * iq(l))
    G.append(t)
VAL7 = min(ORD, MMAX)
ok = all(same(transform(YT, i), G[i], VAL7) for i in range(0, KMAX + 1))
check(" 7. Lemma P128 (ii): sum_kappa [i;kappa] (-1)^(i-kappa) Q^((i-kappa)(i-kappa+1)/2) y~_kappa = sum_l x_{i+l}/(Q)_l: i <= %d, below Q^%d" % (KMAX, VAL7), ok)
ok = all(same(G[i + 2] + tr(x ** (i + 2) * (G[i + 1] - G[i])), 2 * tr(x ** (i + 2) * qpoch_tr(i)), VAL7) for i in range(0, KMAX - 1))
check("    G_{i+2} + Q^(i+2) G_{i+1} - Q^(i+2) G_i = 2 Q^(i+2) (Q)_i: i <= %d" % (KMAX - 2), ok)

# ------------------------------------------------------------------ 8
def cone_points(al, be, bound120):
    """points (X, Y) of the cone sum: X = 10 nn + al, Y = 6 v + be, |X| <= |Y|, 5Y^2 - 3X^2 < bound120; value weight * sign"""
    d = {}
    Rr = int((bound120 / 2) ** 0.5) + 12
    for v in range(-Rr, Rr + 1):
        Y = 6 * v + be
        for nn in range(-Rr, Rr + 1):
            Xx = 10 * nn + al
            if abs(Xx) > abs(Y) or 5 * Y * Y - 3 * Xx * Xx >= bound120:
                continue
            d[(Xx, Y)] = (2 if abs(Xx) < abs(Y) else 1) * (1 if (nn + v) % 2 == 0 else -1)
    return d
def double_points(which, bound120):
    """the terms a >= b >= 0 of the double sums, as points with weight 2 (a > b) or 1 (a = b) times the sign"""
    d = {}
    Rr = int((bound120 / 2) ** 0.5) + 12
    for b in range(0, Rr):
        for a in range(b, 6 * Rr):
            n = a + b + 1
            wt = 2 if a > b else 1
            if which == 1:          # P_1: tau(n) -> (X, Y) = (-(10b+7), +-(2a+8b+7));  -tau(n-2) -> (10b+3, +-(2a+8b+3))
                fams = ((tau(n), 1, -(10 * b + 7), 2 * a + 8 * b + 7), (tau(n - 2), -1, 10 * b + 3, 2 * a + 8 * b + 3))
            else:                   # Q P_3: tau(n+1) -> (-(10b+9), +-(2a+8b+9));  -tau(n-3) -> (10b+1, +-(2a+8b+1))
                fams = ((tau(n + 1), 1, -(10 * b + 9), 2 * a + 8 * b + 9), (tau(n - 3), -1, 10 * b + 1, 2 * a + 8 * b + 1))
            for tt, sg, Xx, Ya in fams:
                if tt is None:
                    continue
                if 5 * Ya * Ya - 3 * Xx * Xx >= bound120:
                    continue
                Y = Ya if Ya % 6 == 1 else -Ya
                assert Y % 6 == 1 and Xx % 10 == (3 if which == 1 else 1)
                # the exponent: ab + n/2 + (exponent of tau) for P_1, ab + (n+1)/2 + (...) - 1 for P_3
                e2 = 2 * a * b + n + tt[1] if which == 1 else 2 * a * b + n + 1 + tt[1] - 2
                assert 60 * e2 == 5 * Y * Y - 3 * Xx * Xx + (22 if which == 1 else -2)
                key = (Xx, Y)
                assert key not in d
                d[key] = wt * sg * tt[0]
    return d
BND = 120 * 400
ok = cone_points(3, 1, BND) == double_points(1, BND) and cone_points(1, 1, BND) == double_points(3, BND)
npts = len(cone_points(3, 1, BND)) + len(cone_points(1, 1, BND))
check(" 8. Lemma P130: the terms a >= b >= 0 of the two double sums are the points of the cones of P_1, P_3 with the same signs and weights: exponents < 400, %d points" % npts, ok)

# ------------------------------------------------------------------ 9
def cone2(al, be, n):
    p, pp = 5, 3
    Qa = Fr(al * al, 8 * p) - Fr(be * be, 8 * pp)
    d = {}
    Rr = int((n * 4 * p * pp) ** 0.5 / (2 * pp)) + 6
    for v in range(-Rr, Rr + 1):
        Y = 2 * pp * v + be
        for nn in range(-Rr, Rr + 1):
            Xx = 2 * p * nn + al
            if abs(Xx) > abs(Y):
                continue
            e = Fr(Y * Y, 8 * pp) - Fr(Xx * Xx, 8 * p) + Qa
            if e < n:
                d[int(e)] = d.get(int(e), 0) + (2 if abs(Xx) < abs(Y) else 1) * (1 if (nn + v) % 2 == 0 else -1)
    return P([d.get(e, 0) for e in range(n)])
U2 = {0: -1 * cone2(3, 1, ORD), 1: tr(-1 * x * cone2(1, 1, ORD))}           # 2 u_0, 2 u_{-1}
for k in range(0, KMAX):
    U2[k + 2] = tr(x ** (k + 2) * (U2[k] - 2) + x * U2[k + 1])
ok = all(same(YT[k], -1 * U2[k]) for k in range(0, KMAX + 1))
check(" 9. Theorem 144: Q^(kappa/2) CT[Theta E H_kappa L(sz)] = -2 u_{-kappa}: kappa <= %d, below Q^%d" % (KMAX, ORD), ok)

# ------------------------------------------------------------------ 10
ok = True
for kap in range(0, min(12, KMAX) + 1):
    t = P([0])
    for n in range(1, ORD + 1):
        a = tr(tr(gamma(n) * iq(kap + n)) * x ** n)
        if kap - n >= 0:
            a = a - tr(gamma(n) * iq(kap - n))
        t = t + a
    t = tr(tr(t * qinf) * x ** kap)
    ok = ok and same(t, -1 * YT[kap])
check("10. Corollary 25: Q^kappa (Q)_inf sum_n gamma_n (Q^n/(Q)_{kappa+n} - 1/(Q)_{kappa-n}) = -y~_kappa: kappa <= %d, below Q^%d" % (min(12, KMAX), ORD), ok)

# ------------------------------------------------------------------ 11
ok = True
for m in range(0, 9):
    t, j = P([0]), 1
    while j * (j + 1) // 2 < ORD:
        rho = P([0])
        for i in range(0, j):
            rho = rho + tr(x ** (i * (m + 2 * j - 1 - i)))
        cmj = (-1) ** j * tr(tr(tr(e_mj(m, j)) * iq(m)) * x ** (j * (j + 1) // 2))
        t = t + tr(cmj * rho)
        j += 1
    rhs = tr(tr(tr(gamma(m) * qinf) * iq(m)) * x ** m) + 2 * tr(t * x ** m)
    ok = ok and same(tr(X[m] * iq(m)), rhs)
check("11. x_m/(Q)_m = Q^m gamma_m (Q^(m+1))_inf + 2 Q^m sum_{j>=1} (-1)^j Q^(j(j+1)/2) (e_{m,j}/(Q)_m) sum_{i<j} Q^(i(m+2j-1-i)): m <= 8, below Q^%d" % ORD, ok)
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
