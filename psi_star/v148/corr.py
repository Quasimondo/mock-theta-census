#!/usr/bin/env python3
"""Addendum v148: the generating function of the lattice values of k = 1 in closed form (Observation M34),
and the correction polynomials pi_kappa of Observation M33 (v147).

Notation: s = Q^(1/2); H_kappa(z) = sum_m [kappa;m] z^(kappa-2m); Theta(z) = (Q)_inf (z^2)_inf (z^-2)_inf;
E(z) = 1/((sz)_inf (s/z)_inf); L(x) = sum_{a,b>=0} Q^(ab) x^(a+b+1) = sum_{a>=0} x^(a+1)/(1 - x Q^a);
S(z) = sum_n (Q)_n Q^(n+1)/((sz)_{n+1} (s/z)_{n+1}).

1. Observation M34 (a):  u_{-kappa} = -(1/2) Q^(kappa/2) CT[ Theta(z) E(z) H_kappa(z) L(sz) ]   (lattice values from the cone sums of k = 1).
   Lemma P123: CT[Theta E z^N] = tau(N) - tau(N-2); the double sums over a, b >= 0 for P_1 and Q P_3 against the cone sums.
2. Observation M34 (b):  S(z) - Pi(z)/E(z) = -(L(sz) + L(s/z)),  Pi(z) = sum_kappa H_kappa(z) Q^(-kappa/2) pi_kappa/(Q)_kappa.
3. L(x) - L(Q/x) = x (Q)_inf^2 (x^2)_inf (Q/x^2)_inf / ((x)_inf (Q/x)_inf)^2;  the partial fractions of 1/((x)_inf (Q/x)_inf);
   the poles of S   (mpmath, 30 digits).
4. pi = -c + pi~;  pi~_k(1) = 2^k - F_{k+1};  lowest term k Q^k;  the Mehler formula for the source of pi~.
5. Observation M35 (a): the dual sequence of pi~.
6. Observation M35 (b): k = 2, the single sums with c, pi, pi~ in place of the lattice values.
Exact arithmetic (python-flint) except part 3.  Arguments: [M] [KMAX] [N] [ORD]  (default 400 40 40 160).
"""
from fractions import Fraction as Fr
from flint import fmpz_poly as Z
import sys, time
T0 = time.time()
M = int(sys.argv[1]) if len(sys.argv) > 1 else 400       # order in s in part 1
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 40     # kappa <= KMAX in part 1
N = int(sys.argv[3]) if len(sys.argv) > 3 else 40        # parts 4 to 6: kappa <= 2N + 2
ORD = int(sys.argv[4]) if len(sys.argv) > 4 else 160     # order in Q in part 6
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-126s %s" % (name, "ok" if cond else "FAIL"))
s = Z([0, 1])
x = Z([0, 1])

class Laurent:
    """Laurent series in z, |power| <= R, coefficients in Z[s] below s^M"""
    def __init__(self, M, R):
        self.M, self.R = M, R
    def tr(self, p):
        cc = p.coeffs()
        return Z(cc[:self.M]) if len(cc) > self.M else p
    def mul(self, A, B):
        out = {}
        for a, pa in A.items():
            for b, pb in B.items():
                rr = a + b
                if abs(rr) > self.R:
                    continue
                t = self.tr(pa * pb)
                out[rr] = out[rr] + t if rr in out else t
        return {rr: p for rr, p in out.items() if p != 0}
    def invs(self, n):
        """1/(Q)_n as a series in s"""
        out = [1] + [0] * (self.M - 1)
        for j in range(1, n + 1):
            for e in range(2 * j, self.M):
                out[e] += out[e - 2 * j]
        return Z(out)
    def geom(self, e, sign):
        out, m = {}, 0
        while e * m < self.M and m <= self.R:
            out[sign * m] = s ** (e * m)
            m += 1
        return out
def gcoef(r, M):
    """the coefficient of z^r and of z^-r in -(L(sz) + L(s/z)):  - sum_{j<r} s^(r + 2j(r-1-j))"""
    c = [0] * M
    for j in range(r):
        e = r + 2 * j * (r - 1 - j)
        if e < M:
            c[e] -= 1
    return Z(c)
def toS(p, M):
    cc = [int(t) for t in p.coeffs()]
    out = [0] * (2 * len(cc))
    for e, v in enumerate(cc):
        out[2 * e] = v
    return Z(out[:M])

# ---------------------------------------------------------------- 1. M34 (a)
La = Laurent(M, M)
IQ = [La.invs(n) for n in range(0, M + 2)]
E = {}
for r in range(0, M + 1):                      # E(z): coefficient of z^r = sum_j s^(r+2j)/((Q)_{r+j} (Q)_j)
    t, j = Z([0]), 0
    while r + 2 * j < M:
        t = t + La.tr(La.tr(IQ[r + j] * IQ[j]) * s ** (r + 2 * j))
        j += 1
    E[r] = t
    E[-r] = t
Th, m = {}, 0
while m * (m - 1) < M:                         # Theta(z) = sum_m (-1)^m Q^(m(m-1)/2) (1 + Q^m) z^(2m)
    for mm in {m, -m}:
        e = mm * (mm - 1)
        Th[2 * mm] = La.tr((-1 if mm % 2 else 1) * (s ** e + s ** (e + 2 * mm)))
    m += 1
g = {}
for r in range(1, M + 1):
    g[r] = gcoef(r, M)
    g[-r] = g[r]
W = La.mul(La.mul(Th, E), g)                   # Theta E g,  g = -(L(sz) + L(s/z));  4 u_{-kappa} = s^kappa CT[W H_kappa]
QP = [Z([1])]
for j in range(1, max(KMAX, 2 * N + 2) + 4):
    QP.append(QP[-1] * (1 - x ** j))
def gb(A, B):
    return QP[A] // (QP[B] * QP[A - B]) if 0 <= B <= A else Z([0])
ORDQ = M // 2
def cone2(al, be, n):
    """twice the negative cone sum of k = 1 (v103; weight 1/2 on |X| = |Y|)"""
    p, pp = 5, 3
    Qa = Fr(al * al, 8 * p) - Fr(be * be, 8 * pp)
    d = {}
    Rr = int((n * 4 * p * pp) ** 0.5 / (2 * pp)) + 6
    for v in range(-Rr, Rr + 1):
        Y = 2 * pp * v + be
        for nn in range(-Rr, Rr + 1):
            X = 2 * p * nn + al
            if abs(X) > abs(Y):
                continue
            e = Fr(Y * Y, 8 * pp) - Fr(X * X, 8 * p) + Qa
            if e < n:
                d[int(e)] = d.get(int(e), 0) + (2 if abs(X) < abs(Y) else 1) * (1 if (nn + v) % 2 == 0 else -1)
    return Z([d.get(e, 0) for e in range(n)])
def trq(p):
    cc = p.coeffs()
    return Z(cc[:ORDQ]) if len(cc) > ORDQ else p
U2 = {0: -1 * cone2(3, 1, ORDQ), -1: trq(-1 * x * cone2(1, 1, ORDQ))}       # 2 u_0 = -2 P_1, 2 u_{-1} = -2 Q P_3
j = 0
while j - 2 >= -(KMAX + 2):
    U2[j - 2] = trq(x ** (2 - j) * (U2[j] - 2) + x * U2[j - 1])
    j -= 1
ok, VAL = True, ORDQ - 2
for kap in range(0, KMAX + 1):
    t = Z([0])
    for m in range(0, kap + 1):
        t = t + La.tr(toS(gb(kap, m), M) * W.get(-(kap - 2 * m), Z([0])))
    t = La.tr(t * s ** kap)
    cc = ([int(v) for v in t.coeffs()] + [0] * M)[:M]
    rhs = ([2 * int(v) for v in U2[-kap].coeffs()] + [0] * ORDQ)[:VAL]
    ok = ok and not any(cc[1::2]) and cc[0::2][:VAL] == rhs
check("1. M34 (a): u_{-kappa} = -(1/2) Q^(kappa/2) CT[Theta E H_kappa L(sz)], kappa <= %d, below Q^%d" % (KMAX, VAL), ok)
print("   (%.1f s)" % (time.time() - T0))
# Lemma P123: theta_N = CT[Theta E z^N] = tau(N) - tau(N-2), tau(N) = (-1)^floor(N/3) Q^(N(N+2)/6) for N != 2 mod 3, 0 otherwise
def tau(Nn):
    """(sign, exponent of s) or None"""
    if Nn % 3 == 2:
        return None
    return (-1 if (Nn // 3) % 2 else 1, Nn * (Nn + 2) // 3)
def theta(Nn, M):
    c = [0] * M
    for sg, tt in ((1, tau(Nn)), (-1, tau(Nn - 2))):
        if tt is not None and tt[1] < M:
            c[tt[1]] += sg * tt[0]
    return Z(c)
TE = La.mul(Th, E)
NR = min(M - 1, 150)
ok = all(TE.get(Nn, Z([0])) == theta(-Nn, M) and theta(Nn, M) == theta(-Nn, M) for Nn in range(-NR, NR + 1))
check("   Lemma P123: CT[Theta E z^N] = tau(N) - tau(N-2), |N| <= %d, below s^%d" % (NR, M), ok)
# the double sums for kappa = 0, 1:  P_1 = (1/2) sum_{a,b>=0} Q^(ab) s^n theta_n,  Q P_3 = (1/2) s sum Q^(ab) s^n (theta_{n+1} + theta_{n-1}),  n = a+b+1
ND = 1000
def dsum(shifts, pre):
    """s^pre sum_{a,b>=0} Q^(ab) s^n sum_{d in shifts} theta_{n+d}, n = a+b+1: the coefficients of Q below Q^ND"""
    out = [0] * ND
    B = int((6 * ND) ** 0.5) + 10              # the exponent of s is at least (n+d)(n+d+2)/3
    for a in range(0, B):
        for b in range(0, B):
            n = a + b + 1
            for d in shifts:
                for sg, tt in ((1, tau(n + d)), (-1, tau(n + d - 2))):
                    if tt is None:
                        continue
                    e2 = 2 * a * b + n + pre + tt[1]
                    if e2 < 2 * ND:
                        assert e2 % 2 == 0
                        out[e2 // 2] += sg * tt[0]
    return out
c31 = [int(v) for v in cone2(3, 1, ND).coeffs()]
c11 = [int(v) for v in (x * cone2(1, 1, ND)).coeffs()][:ND]
c31 = (c31 + [0] * ND)[:ND]
c11 = (c11 + [0] * ND)[:ND]
ok = dsum((0,), 0) == c31 and dsum((1, -1), 1) == c11
check("   P_1 = (1/2) sum_{a,b>=0} Q^(ab+n/2) theta_n and Q P_3 = (1/2) sum Q^(ab+(n+1)/2) (theta_{n+1} + theta_{n-1}), n = a+b+1, below Q^%d" % ND, ok)
print("   (%.1f s)" % (time.time() - T0))

# ---------------------------------------------------------------- 2. M34 (b)
M2, R2, RG = 90, 50, 12
Lb = Laurent(M2, R2)
T = Lb.mul(Lb.mul({0: s ** 2}, Lb.geom(1, 1)), Lb.geom(1, -1))
S = dict(T)
n = 1
while 2 * (n + 1) < M2:
    T = Lb.mul(T, {0: s ** 2 - s ** (2 * n + 2)})
    T = Lb.mul(Lb.mul(T, Lb.geom(2 * n + 1, 1)), Lb.geom(2 * n + 1, -1))
    for r, p in T.items():
        S[r] = S.get(r, Z([0])) + p
    n += 1
def trx(p, n=M2):
    cc = p.coeffs()
    return Z(cc[:n]) if len(cc) > n else p
pi4 = {0: Z([0]), 1: x}
hh = {0: Z([1]), 1: 1 + x}                     # h_{k+1} = (1 + Q) h_k - Q (1 - Q^k) h_{k-1},  h_k = sum_m [k;m] Q^m
for k in range(1, M2 + 2):
    hh[k + 1] = trx((1 + x) * hh[k] - x * (1 - x ** k) * hh[k - 1])
for k in range(0, M2 + 1):
    pi4[k + 2] = trx(x ** (k + 2) * pi4[k] + x * pi4[k + 1] + x ** (k + 2) * (1 + hh[k]))
IQ2 = [Lb.invs(n) for n in range(0, M2 + 2)]
Pi = {}
ok = True
for i in range(0, M2 + 1):
    for j in range(0, M2 + 1 - i):
        k = i + j
        if abs(i - j) > R2:
            continue
        cc = [int(t) for t in toS(pi4[k], 2 * M2).coeffs()]
        if not cc:
            continue
        ok = ok and not any(cc[:k])
        Pi[i - j] = Pi.get(i - j, Z([0])) + Lb.tr(Lb.tr(Z(cc[k:]) * IQ2[i]) * IQ2[j])
D = dict(Pi)                                   # Pi/E
i = 0
while 2 * i + 1 < M2:
    D = Lb.mul(D, {0: Z([1]), 1: -1 * s ** (2 * i + 1)})
    D = Lb.mul(D, {0: Z([1]), -1: -1 * s ** (2 * i + 1)})
    i += 1
VAL2 = M2 - 2
for r in range(-RG, RG + 1):
    lhs = S.get(r, Z([0])) - D.get(r, Z([0]))
    rhs = gcoef(abs(r), M2) if r else Z([0])
    ok = ok and trx(lhs, VAL2) == trx(rhs, VAL2)
check("2. M34 (b): S(z) - Pi(z)/E(z) = -(L(sz) + L(s/z)), powers z^r with |r| <= %d, below s^%d" % (RG, VAL2), ok)

# ---------------------------------------------------------------- 3. L and S (mpmath)
from mpmath import mp, mpf, qp
mp.dps = 30
ok3a, ok3b, ok3c = True, True, True
for q0 in ("0.3", "0.55"):
    q = mpf(q0)
    def poch(a, n):
        r = mpf(1)
        for m in range(n):
            r *= (1 - a * q ** m)
        return r
    def Lf(xx):
        return sum(xx ** (a + 1) / (1 - xx * q ** a) for a in range(0, 600))
    for x0 in ("0.61", "0.8", "-0.7"):
        xx = mpf(x0)
        lhs = Lf(xx) - Lf(q / xx)
        rhs = xx * qp(q) ** 2 * qp(xx * xx, q) * qp(q / (xx * xx), q) / (qp(xx, q) * qp(q / xx, q)) ** 2
        ok3a = ok3a and abs(lhs - rhs) < mpf(10) ** (-22)
        lhs = 1 / (qp(xx, q) * qp(q / xx, q))
        rhs = sum((-1) ** j * q ** (mpf(j * (j + 1)) / 2) / (1 - xx * q ** j) for j in range(-90, 91)) / qp(q) ** 2
        ok3c = ok3c and abs(lhs / rhs - 1) < mpf(10) ** (-22)
    for i in range(0, 5):
        Rs = mpf(0)
        for n in range(i, 400):
            d = poch(q ** (1 + i), n + 1)
            for m in range(0, n + 1):
                if m != i:
                    d *= (1 - q ** (m - i))
            Rs += poch(q, n) * q ** (n + 1) / d
        A = mpf(0)
        for k in range(0, 200):
            A += (-1) ** k * q ** (mpf(k * (k + 3)) / 2 + k * i) * poch(q, i + k) / (poch(q, k) * poch(q, 2 * i + k + 1))
        A *= (-1) ** i * q ** (mpf((i + 1) * (i + 2)) / 2) / qp(q)
        ok3b = ok3b and abs(Rs / A - 1) < mpf(10) ** (-22)
check("3. L(x) - L(Q/x) = x (Q)^2 (x^2)(Q/x^2)/((x)(Q/x))^2: Q = 0.3, 0.55, x = 0.61, 0.8, -0.7, 22 digits", ok3a)
check("   1/((x)_inf (Q/x)_inf) = (Q)_inf^-2 sum_{j in Z} (-1)^j Q^(j(j+1)/2)/(1 - x Q^j): the same Q and x, 22 digits", ok3c)
check("   the coefficient of 1/(1 - x Q^i) in S (x = sz) = (-1)^i Q^((i+1)(i+2)/2)/(Q)_inf sum_k (-1)^k Q^(k(k+3)/2+ki) (Q)_{i+k}/((Q)_k (Q)_{2i+k+1}): i <= 4, 22 digits", ok3b)

# ---------------------------------------------------------------- 4. the correction polynomials
K = 2 * N + 2
pi, pt, c = {0: Z([0]), 1: x}, {0: Z([0]), 1: x}, {0: Z([0]), 1: Z([0])}
def hpoly(k):
    return sum((gb(k, m) * x ** m for m in range(k + 1)), Z([0]))
for k in range(0, K):
    h = hpoly(k)
    pi[k + 2] = x ** (k + 2) * pi[k] + x * pi[k + 1] + x ** (k + 2) * (1 + h)
    pt[k + 2] = x ** (k + 2) * pt[k] + x * pt[k + 1] + x ** (k + 2) * h
    c[k + 2] = x ** (k + 2) * c[k] + x * c[k + 1] - x ** (k + 2)
fib = [1, 1]
for k in range(2, K + 3):
    fib.append(fib[-1] + fib[-2])
ok = all(pi[k] == pt[k] - c[k] for k in range(K + 1))
ok = ok and all(int(pt[k](1)) == 2 ** k - fib[k] for k in range(K + 1))
ok = ok and all([int(t) for t in pt[k].coeffs()][:k + 1] == [0] * k + [k] for k in range(1, K + 1))
check("4. pi = -c + pi~;  pi~_k(1) = 2^k - F_{k+1};  pi~_k = k Q^k + higher terms: k <= %d" % K, ok)
ok, cases = True, 0
for i in range(0, 13):
    for j in range(0, 13):
        rhs = Z([0])
        for n in range(0, min(i, j) + 1):
            rhs = rhs + (-1) ** n * x ** (n * (n + 1) // 2) * QP[n] * gb(i, n) * gb(j, n) * hpoly(i - n) * hpoly(j - n)
        ok = ok and hpoly(i + j) == rhs
        cases += 1
check("   h_{i+j} = sum_n (-1)^n Q^(n(n+1)/2) (Q)_n [i;n][j;n] h_{i-n} h_{j-n} (Mehler for the Rogers-Szego polynomials at x = Q): i, j <= 12, %d cases" % cases, ok)

# ---------------------------------------------------------------- 5. M35 (a)
def dual(seq):
    out = {}
    for kap in range(0, K + 1):
        t = seq[kap] // (x ** (kap // 2))
        for r in range(kap % 2, kap, 2):
            t = t - out[r] * gb(kap, (kap - r) // 2)
        out[kap] = t
    return out
dp = dual(pt)
def base(r, j):
    return j * r - (5 * j * j + 7 * j) // 2
def model(r, J, n):
    out = [0] * n
    for j in range(J + 1):
        for shf, sg in ((0, 1), (2 * j + 1, -1)):
            for m in range(-j, j + 1):
                e = base(r, j) + shf + m * (3 * m - 1) // 2
                if 0 <= e < n:
                    out[e] -= 2 * (-1) ** j * sg * (-1) ** m
    return out
ok, cases = True, 0
for r in range(12, K + 1):
    co = [int(t) for t in dp[r].coeffs()]
    lo = (r + 1) // 2 - 1
    ok = ok and all(v == 0 for v in co[:lo])
    gg = co[lo:]
    for J in range(0, (2 * r - 7) // 10):
        n = base(r, J + 1)
        mo = model(r, J, n)
        ok = ok and all((gg[e] if e < len(gg) else 0) == mo[e] for e in range(n))
        cases += 1
check("5. M35 (a): the dual sequence of pi~ = the model with the pentagonal sums cut at |n| <= j, below the term j = J+1, 12 <= r <= %d: %d cases" % (K, cases), ok)

# ---------------------------------------------------------------- 6. M35 (b)
def tr(p):
    cc = p.coeffs()
    return Z(cc[:ORD]) if len(cc) > ORD else p
def invqp(n):
    out = [1] + [0] * (ORD - 1)
    for j in range(1, n + 1):
        for e in range(j, ORD):
            out[e] += out[e - j]
    return Z(out)
qinf = Z([1])
for n in range(1, ORD):
    qinf = tr(qinf * (1 - x ** n))
def sums(seq):
    up, um = Z([0]), Z([0])
    i = 0
    while i * i - i < ORD and 2 * i + 1 <= K:
        up = up + tr(tr(seq[2 * i] * x ** (i * i - i)) * invqp(2 * i))
        if i * i < ORD:
            um = um + tr(tr(seq[2 * i + 1] * x ** (i * i)) * invqp(2 * i + 1))
        i += 1
    return up, um
def stat(p, n):
    cc = [int(t) for t in p.coeffs()][:n]
    nz = [v for v in cc if v]
    return len(nz), max(abs(v) for v in nz)
VAL6 = min(ORD - 40, (N // 2) ** 2)
ok = True
print("6. k = 2: (number of nonzero coefficients, largest |coefficient|) below Q^%d of the sum and of (Q)_inf times the sum" % VAL6)
for name, seq in (("c", c), ("pi", pi), ("pi~", pt)):
    up, um = sums(seq)
    for nm, p in (("u_+", up), ("u_-", um)):
        s0, s1 = stat(p, VAL6), stat(tr(p * qinf), VAL6)
        print("     %-4s %s: %s   %s" % (name, nm, s0, s1))
        ok = ok and s0[1] > 10 ** 6 and s1[1] <= 12 and s1[0] > VAL6 // 2
check("   M35 (b): the sums grow; (Q)_inf times each has coefficients of absolute value <= 12 and is not sparse", ok)
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
