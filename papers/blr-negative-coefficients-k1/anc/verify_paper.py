#!/usr/bin/env python3
"""Checks, in exact arithmetic and from the definitions, of the statements of the paper
'The negative coefficients of two q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen'.

Power series in Q are lists of Fractions modulo Q^N; series in s = Q^(1/2) modulo s^(2N).
No external packages.  Run:  python3 verify_paper.py   (about a minute)
"""
from fractions import Fraction as F
import sys, time

N = 60            # precision in Q for the statements about power series in Q
t0 = time.time()
results = []


def check(name, ok, detail=""):
    results.append(ok)
    print(("PASS  " if ok else "FAIL  ") + name + ("   [" + detail + "]" if detail else ""))
    sys.stdout.flush()


# ---------- power series in one variable, modulo x^n -------------------------------------------
def mul(a, b, n):
    c = [F(0)] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[:n - i]):
                if y:
                    c[i + j] += x * y
    return c


def inv(a, n):
    b = [F(0)] * n
    b[0] = F(1) / a[0]
    for k in range(1, n):
        b[k] = -sum(a[j] * b[k - j] for j in range(1, min(k, len(a) - 1) + 1)) / a[0]
    return b


def one(n):
    return [F(1)] + [F(0)] * (n - 1)


def mono(e, n, c=1):
    v = [F(0)] * n
    if 0 <= e < n:
        v[e] = F(c)
    return v


def add(a, b, sb=1):
    return [x + sb * y for x, y in zip(a, b)]


_poch = {}


def poch(k, n=N):            # (Q)_k modulo Q^n ; k >= n is (Q)_infinity modulo Q^n
    k = min(k, n)
    if (k, n) not in _poch:
        p = one(n)
        for i in range(1, k + 1):
            p = add(p, [F(0)] * i + p[:n - i], -1)
        _poch[(k, n)] = p
    return _poch[(k, n)]


_ipoch = {}


def ipoch(k, n=N):
    k = min(k, n)
    if (k, n) not in _ipoch:
        _ipoch[(k, n)] = inv(poch(k, n), n)
    return _ipoch[(k, n)]


def qbin(a, b, n=N):
    if b < 0 or b > a:
        return [F(0)] * n
    return mul(mul(poch(a, n), ipoch(b, n), n), ipoch(a - b, n), n)


Qinf = poch(N)


def gamma(r, n=N):           # gamma_r = sum_{b<r} Q^{b(r-1-b)}
    v = [F(0)] * n
    for b in range(r):
        e = b * (r - 1 - b)
        if e < n:
            v[e] += 1
    return v


# ---------- 1. the cone sums (1.2), (1.3) and the series (1.1) ----------------------------------
def cone_minus(alpha):
    out = [F(0)] * N
    R = 60
    for n in range(-R, R + 1):
        X = 10 * n + alpha
        for nu in range(-R, R + 1):
            Y = 6 * nu + 1
            if abs(X) <= abs(Y):
                e = 5 * Y * Y - 3 * X * X + 3 * alpha * alpha - 5
                assert e % 120 == 0 and e >= 0
                e //= 120
                if e < N:
                    out[e] += (F(1, 2) if abs(X) == abs(Y) else F(1)) * (-1) ** (n + nu)
    return out


def cone_plus(alpha):
    out = [F(0)] * N
    R = 60
    for n in range(-R, R + 1):
        X = 10 * n + alpha
        for nu in range(-R, R + 1):
            Y = 6 * nu + 1
            if 3 * abs(X) > 5 * abs(Y):
                e = 3 * X * X - 5 * Y * Y - 3 * alpha * alpha + 5
                assert e % 120 == 0 and e >= 0
                e //= 120
                if e < N:
                    out[e] += (-1) ** (n + nu)
    return out


P1, P3 = cone_minus(3), cone_minus(1)
F1, F3 = [F(0)] * N, [F(0)] * N
n = 0
while n * (n + 1) // 2 < N:
    e = n * (n + 1) // 2
    F1 = add(F1, [F(0)] * e + poch(n)[:N - e], (-1) ** n)
    if n >= 1:
        F3 = add(F3, [F(0)] * e + poch(n - 1)[:N - e], (-1) ** n)
    n += 1
check("(1.5)  N+_3 = F_1 and N+_1 = -F_3, below q^%d" % N, cone_plus(3) == F1 and cone_plus(1) == [-x for x in F3])
check("expansions of P_1, P_3 quoted in Section 1.2",
      P1[:6] == [0, F(-1, 2), -1, F(-1, 2), -1, F(1, 2)] and P3[:7] == [F(1, 2), -1, F(-3, 2), -1, -1, 0, F(-1, 2)])


# ---------- 2. the double sums A_j of (1.8) -----------------------------------------------------
def Omega(M):
    if M >= 0:
        g = gamma(M)
        return [F(0)] * min(M, N) + g[:max(N - M, 0)]
    return [-x for x in gamma(-M)]


def A(j):
    tot = [F(0)] * N
    for NN in range(0, N + abs(j) + 2):
        tot = add(tot, mul(mul(Qinf, ipoch(NN), N), Omega(NN + j), N))
    return tot


KMAX = 34
Aneg = {k: A(-k) for k in range(0, KMAX + 1)}
A1 = A(1)
S0, S1 = [F(0)] * N, [F(0)] * N
for a in range(1, N):
    for b in range(1, N):
        if a * b < N:
            S0 = add(S0, [F(0)] * (a * b) + ipoch(a + b - 1)[:N - a * b])
            S1 = add(S1, [F(0)] * (a * b) + ipoch(a + b)[:N - a * b])
check("the forms of A_0 and A_{-1} stated after (1.8)", Aneg[0] == mul(Qinf, S0, N) and Aneg[1] == mul(Qinf, add(S1, one(N), -1), N))

h = lambda n: [sum(x) for x in zip(*[qbin(n, i) for i in range(n + 1)])]
T0, T1 = [F(0)] * N, [F(0)] * N
for n in range(0, N):
    hn = h(n)
    if n + 1 < N:
        T0 = add(T0, [F(0)] * (n + 1) + mul(poch(n), hn, N)[:N - n - 1])
    if n >= 1:
        T1 = add(T1, [F(0)] * n + mul(poch(n - 1), hn, N)[:N - n])
check("Lemma 3.2  A_0 = sum (Q)_n Q^(n+1) h_n,  A_{-1} = sum (Q)_(n-1) Q^n h_n - 1", Aneg[0] == T0 and Aneg[1] == add(T1, one(N), -1))
check("Theorem 1.1, all four forms against the cone sums, below Q^%d" % N,
      all(2 * P1[i] == -Aneg[0][i] == -T0[i] for i in range(N)) and all(2 * P3[i] == -Aneg[1][i] == (1 if i == 0 else 0) - T1[i] for i in range(N)))

ok = all(Omega(M + 1) == ([F(0)] * (M + 1) + add(Omega(M - 1), mono(0, N, 2))[:N - M - 1] if M + 1 >= 0 else None) for M in range(-1, 20))
for r in range(1, 12):       # M = -r-1: Q^r Omega(-r) = Omega(-r-2) + 2
    ok = ok and ([F(0)] * r + Omega(-r)[:N - r]) == add(Omega(-r - 2), mono(0, N, 2))
check("Lemma 3.1 (i)   Omega(M+1) = Q^(M+1) (Omega(M-1) + 2), -13 <= M <= 19", ok)
ok = True
for k in range(0, KMAX - 1):  # A_{-k-2} = A_{-k-1} + Q^k A_{-k} - 2
    ok = ok and Aneg[k + 2] == add(add(Aneg[k + 1], [F(0)] * k + Aneg[k][:N - k]), mono(0, N, 2), -1)
ok = ok and A1 == ([F(0)] + add(add(Aneg[1], Aneg[0], -1), mono(0, N, 2))[:N - 1])
check("Lemma 3.1 (ii)  three-term relation of the A_j, -%d <= j <= 1" % KMAX, ok)
calD = [F(0)] * N
for m in range(1, N):
    for k in range(m, N, m):
        calD[k] += 1
ok = True
for k in range(1, KMAX + 1):
    diff = add(Aneg[k], add(mono(0, N, -2 * k + 1), [2 * x for x in calD]), -1)
    ok = ok and all(x == 0 for x in diff[:max(k - 1, 0)])
check("Lemma 3.1 (iii) A_{-k} = -2k + 1 + 2D + O(Q^(k-1)), 1 <= k <= %d" % KMAX, ok)

# ---------- 3. the constant terms y_kappa from the definition (1.8) -----------------------------
NS = 2 * 31                  # precision in s
ZR = 44                      # powers of z kept: |j| <= ZR is more than is needed below


def smul(a, b):
    return mul(a, b, NS)


def lmul(A_, B_):            # product in Q[z,1/z][[s]], dicts z-power -> series in s
    C = {}
    for i, x in A_.items():
        for j, y in B_.items():
            if abs(i + j) <= ZR:
                p = smul(x, y)
                C[i + j] = add(C[i + j], p) if (i + j) in C else p
    return C


def spoch(k):                # (Q)_k as a series in s
    p = one(NS)
    for i in range(1, min(k, NS) + 1):
        if 2 * i < NS:
            p = add(p, [F(0)] * (2 * i) + p[:NS - 2 * i], -1)
    return p


# Theta = (Q)_inf (z^2)_inf (z^-2)_inf, expanded factor by factor
Th = {0: spoch(NS)}
for i in range(0, NS // 2 + 1):
    if 2 * i < NS:
        Th = lmul(Th, {0: one(NS), 2: mono(2 * i, NS, -1)})
        Th = lmul(Th, {0: one(NS), -2: mono(2 * i, NS, -1)})
# E = 1/((sz)_inf (s/z)_inf) = sum s^(a+b) z^(a-b) / ((Q)_a (Q)_b)
isp = [inv(spoch(k), NS) for k in range(NS + 1)]
E = {}
for a in range(NS):
    for b in range(NS - a):
        if abs(a - b) <= ZR:
            t = smul(isp[a], isp[b])
            t = [F(0)] * (a + b) + t[:NS - a - b]
            E[a - b] = add(E[a - b], t) if (a - b) in E else t
W = lmul(Th, E)              # Theta * E
zero = [F(0)] * NS
theta = lambda j: W.get(-j, zero)        # CT[Theta E z^j]


def sgamma(r):
    v = [F(0)] * NS
    for b in range(r):
        e = 2 * b * (r - 1 - b)
        if e < NS:
            v[e] += 1
    return v


def sqbin(a, b):
    return mul(mul(spoch(a), isp[b], NS), isp[a - b], NS)


def y(kappa):                # s^kappa CT[Theta E H_kappa L(sz)], as a series in s
    tot = [F(0)] * NS
    for m in range(kappa + 1):
        bq = sqbin(kappa, m)
        for n in range(1, NS):
            j = kappa - 2 * m + n
            e = kappa + n
            if e < NS and abs(j) <= ZR:
                term = smul(smul(bq, sgamma(n)), theta(j))
                tot = add(tot, [F(0)] * e + term[:NS - e])
    return tot


KY = 8
ys = {k: y(k) for k in range(KY + 1)}
check("Lemma 5.1  theta_0 = 2, theta_1 = s, theta_2 = -1, theta_3 = -s - s^5, theta_{-N} = theta_N",
      theta(0)[:8] == [2, 0, 0, 0, 0, 0, 0, 0] and theta(1)[:8] == [0, 1, 0, 0, 0, 0, 0, 0] and theta(2)[:8] == [-1, 0, 0, 0, 0, 0, 0, 0]
      and theta(3)[:8] == [0, -1, 0, 0, 0, -1, 0, 0] and all(theta(j) == theta(-j) for j in range(1, 12)))
check("y_kappa is a series in Q = s^2 (kappa <= %d)" % KY, all(all(v[i] == 0 for i in range(1, NS, 2)) for v in ys.values()))
yQ = {k: [ys[k][2 * i] for i in range(NS // 2)] for k in ys}
NQ = NS // 2 - 1             # reliable precision in Q for the y_kappa
check("Proposition 5.2  y_0 = 2 P_1, y_1 = 2 Q P_3, below Q^%d" % NQ,
      all(yQ[0][i] == 2 * P1[i] for i in range(NQ)) and all(yQ[1][i] == (2 * P3[i - 1] if i else 0) for i in range(NQ)))
ok = True
for k in range(KY + 1):
    ak = [F(0)] * k + [-x for x in Aneg[k]]
    ok = ok and all(yQ[k][i] == ak[i] for i in range(NQ))
check("Theorem 1.3  y_kappa = -Q^kappa A_{-kappa}, kappa <= %d, y from the constant terms, below Q^%d" % (KY, NQ), ok)
ok = True
for k in range(KY - 1):      # y_{k+2} = Q^{k+2}(y_k + 2) + Q y_{k+1}
    rhs = [F(0)] * NQ
    for i in range(NQ):
        if i - k - 2 >= 0:
            rhs[i] += yQ[k][i - k - 2] + (2 if i == k + 2 else 0)
        if i - 1 >= 0:
            rhs[i] += yQ[k + 1][i - 1]
    ok = ok and all(yQ[k + 2][i] == rhs[i] for i in range(NQ))
check("Proposition 4.6  recurrence of the y_kappa, kappa <= %d" % (KY - 2), ok)

# ---------- 4. the two conditions and the determinant ------------------------------------------
a = {k: [F(0)] * k + [-x for x in Aneg[k]][:N - k] for k in range(KMAX + 1)}
ok = all(all(x == 0 for x in add(add([-x for x in Aneg[k]], mono(0, N, 2 * k - 1), -1), [2 * x for x in calD])[:k - 1]) for k in range(1, KMAX + 1))
check("Proposition 6.2  Q^-k a_k = 2k - 1 - 2D + O(Q^(k-1)), k <= %d (and so for y_k, k <= %d, by Theorem 1.3)" % (KMAX, KY), ok)
tot = [F(0)] * N
for k in range(KMAX + 1):
    tot = add(tot, mul(a[k], ipoch(k), N))
check("Lemma 7.2  sum a_kappa/(Q)_kappa = 0 below Q^%d (terms with kappa > %d do not reach this order)" % (KMAX, KMAX), all(x == 0 for x in tot[:KMAX]))
g, hh = [[F(0)] * N, one(N)], [one(N), [F(0)] * N]
for k in range(0, N):
    g.append(add(g[k + 1], [F(0)] * k + g[k][:N - k]))
    hh.append(add(hh[k + 1], [F(0)] * k + hh[k][:N - k]))
ginf, hinf = g[N], hh[N]
gs, hs = [F(0)] * N, [F(0)] * N
for k in range(N):
    gs = add(gs, [F(0)] * k + mul(g[k], ipoch(k), N)[:N - k])
    hs = add(hs, [F(0)] * k + mul(hh[k], ipoch(k), N)[:N - k])
det = add(mul(hinf, gs, N), mul(ginf, hs, N), -1)
check("Remark 9.1  h_inf g* - g_inf h* = -1 below Q^%d" % (N - 2), det[:N - 2] == [-1] + [0] * (N - 3))
RR1, RR2 = [F(0)] * N, [F(0)] * N
n = 0
while n * n < N:
    RR1 = add(RR1, [F(0)] * (n * n) + ipoch(n)[:N - n * n])
    if n * n + n < N:
        RR2 = add(RR2, [F(0)] * (n * n + n) + ipoch(n)[:N - n * n - n])
    n += 1
check("Remark 9.1  g_inf = sum Q^(n^2)/(Q)_n, h_inf = sum Q^(n^2+n)/(Q)_n below Q^%d" % (N - 2), ginf[:N - 2] == RR1[:N - 2] and hinf[:N - 2] == RR2[:N - 2])

# ---------- 5. Theorem 1.5: the two identities in Z[q, 1/q], with their quotients --------------
# integer polynomials as lists; both sides are multiplied by q^E_, E_ = MH (MH + 1), to clear negative powers
MH = 14
E_ = MH * (MH + 1)
def _pm(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for jj, yy in enumerate(b):
                r[i + jj] += x * yy
    return r
def _pa(a, b, sb=1):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += sb * x
    return r
def _strip(a):
    a = a[:]
    while a and a[-1] == 0: a.pop()
    return a
pq = [[1]]
for k in range(1, MH + 1):
    pq.append(_pm(pq[-1], [1] + [0] * (k - 1) + [-1]))          # (q)_k
def _bin(m, i):                                                  # Gaussian binomial as a polynomial
    num = _pm(pq[m], [1]); den = _pm(pq[i], pq[m - i])
    num = _strip(num); out = [0] * (len(num) - len(den) + 1)
    while len(num) >= len(den):                                   # exact division, leading coefficient of den is 1 or -1
        c = num[-1] * den[-1]; sh = len(num) - len(den); out[sh] = c
        for t, x in enumerate(den): num[sh + t] -= c * x
        num = _strip(num)
    assert num == []
    return out
def _HS(m, j, e):                                                 # q^e H_m(q^(-j)); e is large enough
    r = [0]
    for i in range(m + 1):
        r = _pa(r, [0] * (e - j * i) + _bin(m, i))
    return r
S1, S3, ok = [0], [0], True
for M in range(0, MH + 1):
    if M >= 1:
        n = M - 1
        S1 = _pa(S1, _pm(pq[n], _pa([0] * (E_ + n + 1) + _HS(n, 0, 0), [0] * (E_ - n * (n + 1)) + [1], -1)))
        S3 = _pa(S3, _pm(pq[M - 1], _pa([0] * (E_ + M) + _HS(M, 0, 0), [0] * (E_ - M * M) + [1], -1)))
    R1 = [0]
    for j_ in range(M):
        R1 = _pa(R1, _HS(M - 1 - j_, j_, E_ - j_ * (j_ + 1)))
    R3 = [0]
    for j_ in range(M + 1):
        R3 = _pa(R3, _HS(M - j_, j_, E_ - j_ * j_))
    ok = ok and _strip(_pa(S1, _pm(pq[M], R1))) == [] and _strip(_pa(_pa(S3, _pm(pq[M], R3)), [0] * E_ + [1], -1)) == []
check("Theorem 1.5  the two identities with their quotients, 0 <= M <= %d" % MH, ok)

# ---------- 6. Theorem 1.6: the row sums (8.4) exactly, and the radial limits in floating point --
ok = True
for dl in (0, 1):
    for a_ in range(1, 7):
        lhs = [F(0)] * N                      # Q^(a(a-1+dl)) rho_a = sum_b Q^(ab + a(a-1+dl)) (Q^(a+b+dl))_inf
        b_ = 1
        while a_ * b_ + a_ * (a_ - 1 + dl) < N:
            e = a_ * b_ + a_ * (a_ - 1 + dl)
            tailp = mul(Qinf, ipoch(a_ + b_ + dl - 1), N)
            lhs = add(lhs, [F(0)] * e + tailp[:N - e])
            b_ += 1
        rhs = poch(a_ - 1)
        for r_ in range(0, a_ + dl):
            e = a_ * r_
            rhs = add(rhs, [F(0)] * e + mul(Qinf, ipoch(r_), N)[:N - e], -1)
        ok = ok and lhs == rhs
check("identity (8.4) for the rows a <= 6 of both double sums, below Q^%d" % N, ok)

import cmath, math
def _radial(tt, m, j):
    z = cmath.exp(2j * cmath.pi * j / m); zi = 1 / z
    Qc = z * math.exp(-tt)
    KM = int(40 / tt)
    tp = [1] * (KM + 3)                        # tp[n] = (Q^n)_infinity
    for k in range(KM + 1, 0, -1):
        tp[k] = tp[k + 1] * (1 - Qc ** k)
    T0 = T1 = 0
    for a_ in range(1, KM + 1):
        Qa = Qc ** a_; x = 1
        for b_ in range(1, KM // a_ + 1):
            x *= Qa
            n = a_ + b_
            T0 += x * (tp[n] if n <= KM else 1)
            T1 += x * (tp[n + 1] if n + 1 <= KM else 1)
    def qp(q, n):
        r = 1
        for k in range(1, n + 1): r *= 1 - q ** k
        return r
    F1v = sum((-1) ** n * zi ** (n * (n + 1) // 2) * qp(zi, n) for n in range(m))
    F3v = sum((-1) ** n * zi ** (n * (n + 1) // 2) * qp(zi, n - 1) for n in range(1, m + 1))
    return max(abs(-T0 / 2 + F1v), abs((tp[1] - T1) / 2 - F3v))
ok, worst = True, 0.0
for m_, j_ in ((1, 1), (2, 1), (3, 1), (3, 2)):
    e1, e2 = _radial(1 / 200, m_, j_), _radial(1 / 800, m_, j_)
    ok = ok and e2 < 0.1 and e2 < e1 / 2
    worst = max(worst, e2)
check("Theorem 1.6 (floating point)  |P_1 + F_1(1/zeta)|, |P_3 - F_3(1/zeta)| at Q = zeta e^(-t), orders 1, 2, 3: below 0.1 at t = 1/800 and less than half of t = 1/200", ok, "largest %.3f" % worst)

print("%d of %d checks passed; %.0f seconds" % (sum(results), len(results), time.time() - t0))
sys.exit(0 if all(results) else 1)
