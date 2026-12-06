#!/usr/bin/env python3
"""Addendum v154: the q-Hermite moments of Theta*E*S in closed form, and Observation M33 = M34 (b) for every kappa
(Theorem 149, Lemmas P145 to P147, Corollary 29).

s = Q^(1/2);  E_n(z) = E(z)/((sz)_{n+1}(s/z)_{n+1})  (E_{-1} = E);  y^(n)_kappa = s^kappa CT[Theta E_n H_kappa]/2;
S = sum_n (Q)_n Q^(n+1)/((sz)_{n+1}(s/z)_{n+1});  u'_{-kappa} = s^kappa CT[Theta E S H_kappa]/2;  H_m = H_m(1) = sum_j [m; j].

1. Lemma P145 (i):   y^(n-1)_k = (1+Q^(2n+1)) y^(n)_k - Q^(n+1)(1-Q^k) y^(n)_{k-1} - Q^n y^(n)_{k+1}, from the definition.
2. Lemma P145 (ii):  Q^n y^(n)_{k+1} - y^(n)_k = -((Q)_inf/(Q)_n^2) Q^k H_k, from the definition; the relation (R2); the
   solutions of the homogeneous relation.
3. Lemma P145 (iii): y^(n)_k = ((Q)_inf/(Q)_n^2) Q^k sum_l Q^((n+1)l) H_{k+l}, from the definition.
4. Lemma P146: u'_{-k} = Q^k sum_l (Q)_l Q^(l+1) H_{k+l}, against the moments of Theta*E*S from the definition; its recurrence.
5. Lemma P147: the two starting values, against the double sums of Lemma P80 of v102 and against the cone sums.
6. Theorem 149: Q^k sum_l (Q)_l Q^(l+1) H_{k+l} = 2 u_{-k} + pi_k, lattice values from the cone sums.
7. Corollary 29: CT[Theta E (S + L(sz) + L(s/z)) H_k] s^k/2 = pi_k, from the definitions (Observation M34 (b)).
8. Remark: S = sum_i w_i (1-Q^(2i+1))/((1-sQ^i z)(1-sQ^i/z)), w_i = Q^(-i(i+1)) (P_i/(Q)_inf - 1), P_i = sum_{|m|<=i} (-1)^m Q^(m(3m-1)/2).
9. Remark: Carlitz's extension of the q-Mehler formula at the arguments used in the addendum.
Exact arithmetic (python-flint).  Arguments: [KMAX] [ORD] [NMAX] [K2] [ORD2]  (default 10 40 5 40 300).
"""
import sys, time
from fractions import Fraction as Fr
from flint import fmpz_poly as Z, fmpq_poly as QQ, fmpq
T0 = time.time()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10    # kappa <= KMAX in the parts from the definition
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 40     # these parts are compared below Q^ORD
NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 5     # n <= NMAX in parts 1 to 3
K2 = int(sys.argv[4]) if len(sys.argv) > 4 else 40      # kappa <= K2 in parts 4 (recurrence), 6
ORD2 = int(sys.argv[5]) if len(sys.argv) > 5 else 300   # order in Q there
TR = 2 * ORD + KMAX + 8                                 # truncation in s of the series in s and z
R = TR                                                  # powers of z kept: |N| <= R (the coefficient of z^N has order >= |N| in s)
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-132s %s" % (name, "ok" if cond else "FAIL"))

# ---------------------------------------------------------------- series in s (lists of length TR) and Laurent series in z
def smul(a, b):
    c = (Z(a) * Z(b)).coeffs()[:TR]
    return [int(v) for v in c] + [0] * (TR - len(c))
def sadd(a, b):
    return [u + v for u, v in zip(a, b)]
ZERO = [0] * TR
def mono(e, c=1):
    out = [0] * TR
    if 0 <= e < TR:
        out[e] = c
    return out
def div_up(G, e):
    """G / (1 - s^e z)"""
    prev = ZERO
    for N in range(-R, R + 1):
        g = G[N][:]
        for j in range(e, TR):
            g[j] += prev[j - e]
        G[N] = g
        prev = g
def div_dn(G, e):
    """G / (1 - s^e / z)"""
    prev = ZERO
    for N in range(R, -R - 1, -1):
        g = G[N][:]
        for j in range(e, TR):
            g[j] += prev[j - e]
        G[N] = g
        prev = g
def one():
    G = {N: ZERO for N in range(-R, R + 1)}
    G[0] = mono(0)
    return G
x = Z([0, 1])
QPs = [Z([1])]                                          # (Q)_j as a polynomial in s
for j in range(1, max(TR, KMAX + 4) + 2):
    QPs.append(QPs[-1] * (1 - x ** (2 * j)))
def gbs(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QPs[A] // (QPs[B] * QPs[A - B])
def theta_coef(N):
    """coefficient of z^N in Theta(z) = sum_c (-1)^c Q^(c(c-1)/2) (1 + Q^c) z^(2c), truncated"""
    if N % 2:
        return Z([0])
    c = N // 2
    out = Z([0])
    for e in (c * (c - 1), c * (c + 1)):
        if e < TR:
            out = out + (-1) ** (c % 2) * x ** e
    return out
MU = {}
def mu(N, kap):
    """coefficient of z^N in Theta(z) H_kappa(z), truncated in s"""
    if (N, kap) not in MU:
        out = Z([0])
        if (N - kap) % 2 == 0:
            for m in range(kap + 1):
                out = out + gbs(kap, m) * theta_coef(N - kap + 2 * m)
        c = out.coeffs()[:TR]
        MU[(N, kap)] = Z(c)
    return MU[(N, kap)]
def moment(G, kap):
    """s^kappa CT[Theta G H_kappa]/2 for a symmetric G, as a list of the coefficients of Q^0 .. Q^(ORD-1)"""
    P = Z([0])
    for N in range(-R, R + 1):
        m = mu(N, kap)
        if m != 0:
            P = P + m * Z(G[N])
    c = [int(v) for v in P.coeffs()[:TR]] + [0] * TR
    out = []
    for j in range(ORD):
        e = 2 * j - kap
        v = c[e] if 0 <= e < TR else 0
        assert v % 2 == 0
        out.append(v // 2)
    for e in range(TR):
        if (e + kap) % 2 and e + kap < 2 * ORD:
            assert c[e] == 0
    return out

# ---------------------------------------------------------------- series in Q (lists of length ORD)
def qmul(a, b, n=ORD):
    c = (Z(a) * Z(b)).coeffs()[:n]
    return [int(v) for v in c] + [0] * (n - len(c))
def qshift(a, e, n=ORD):
    return ([0] * e + a)[:n]
def qsub(a, b):
    return [u - v for u, v in zip(a, b)]
def qadd(a, b):
    return [u + v for u, v in zip(a, b)]
def qscale(a, c):
    return [c * u for u in a]
def poch_inf(n):
    out = [1] + [0] * (n - 1)
    for i in range(1, n):
        for j in range(n - 1, i - 1, -1):
            out[j] -= out[j - i]
    return out
def div1(a, i):
    """a / (1 - Q^i)"""
    out = a[:]
    for j in range(i, len(out)):
        out[j] += out[j - i]
    return out
def mul1(a, i):
    out = a[:]
    for j in range(len(out) - 1, i - 1, -1):
        out[j] -= out[j - i]
    return out
def galois(n, count):
    """H_m(1) and h_m = sum_j [m; j] Q^j for m < count, truncated below Q^n"""
    H = [[1] + [0] * (n - 1), [2] + [0] * (n - 1)]
    for m in range(1, count + 1):
        H.append(qsub(qscale(H[m], 2), mul1(H[m - 1], m) if m < n else H[m - 1]))
    h = [qsub(H[m + 1], H[m]) for m in range(count + 1)]
    return H, h
HH, hh = galois(ORD, ORD + KMAX + 4)
PINF = poch_inf(ORD)
def rho(n):
    out = PINF
    for i in range(1, n + 1):
        out = div1(div1(out, i), i)
    return out

# ---------------------------------------------------------------- the series E, E_n, E*S, S
E = one()
i = 0
while 2 * i + 1 < TR:
    div_up(E, 2 * i + 1)
    div_dn(E, 2 * i + 1)
    i += 1
Y = {}                                                   # y^(n)_kappa
for kap in range(KMAX + 2):
    Y[(-1, kap)] = moment(E, kap)
check("0. y^(-1)_kappa = Q^kappa (orthogonality and the generating function of the H_kappa), kappa <= %d" % (KMAX + 1),
      all(Y[(-1, kap)] == qshift([1] + [0] * (ORD - 1), kap) for kap in range(KMAX + 2)))
ES = {N: ZERO for N in range(-R, R + 1)}
En = {N: E[N][:] for N in E}
n = 0
while 2 * (n + 1) < TR:
    div_up(En, 2 * n + 1)
    div_dn(En, 2 * n + 1)
    if n <= NMAX:
        for kap in range(KMAX + 2):
            Y[(n, kap)] = moment(En, kap)
    w = [int(v) for v in (QPs[n] * x ** (2 * n + 2)).coeffs()[:TR]]
    w = w + [0] * (TR - len(w))
    for N in range(-R, R + 1):
        ES[N] = sadd(ES[N], smul(w, En[N]))
    n += 1
print("   series in s below s^%d, |N| <= %d; E_n for n < %d                                  [%.0f s]" % (TR, R, n, time.time() - T0))

# ---------------------------------------------------------------- 1. Lemma P145 (i)
ok = True
for n in range(0, NMAX + 1):
    for kap in range(0, KMAX + 1):
        y, ym, yp = Y[(n, kap)], (Y[(n, kap - 1)] if kap else [0] * ORD), Y[(n, kap + 1)]
        rhs = qadd(y, qshift(y, 2 * n + 1))
        rhs = qsub(rhs, qshift(mul1(ym, kap) if kap else ym, n + 1))
        rhs = qsub(rhs, qshift(yp, n))
        ok = ok and rhs == Y[(n - 1, kap)]
check("1. Lemma P145 (i): y^(n-1)_k = (1+Q^(2n+1)) y^(n)_k - Q^(n+1)(1-Q^k) y^(n)_{k-1} - Q^n y^(n)_{k+1}, n <= %d, k <= %d, below Q^%d" % (NMAX, KMAX, ORD), ok)

# ---------------------------------------------------------------- 2. Lemma P145 (ii)
ok, ok2 = True, True
X = {}
for n in range(-1, NMAX + 1):
    for kap in range(0, KMAX + 1):
        if n >= 0:
            X[(n, kap)] = qsub(qshift(Y[(n, kap + 1)], n), Y[(n, kap)])
        else:                                            # x^(-1)_k = Q^(-1) y^(-1)_{k+1} - y^(-1)_k = 0
            X[(n, kap)] = qsub(Y[(n, kap + 1)][1:] + [0], Y[(n, kap)])
            ok = ok and all(v == 0 for v in X[(n, kap)][:ORD - 1])
for n in range(0, NMAX + 1):
    r = rho(n)
    for kap in range(0, KMAX + 1):
        ok = ok and X[(n, kap)] == qscale(qshift(qmul(r, HH[kap]), kap), -1)
check("2. Lemma P145 (ii): Q^n y^(n)_{k+1} - y^(n)_k = -((Q)_inf/(Q)_n^2) Q^k H_k(1), n <= %d, k <= %d, below Q^%d" % (NMAX, KMAX, ORD), ok)
for n in range(1, NMAX + 1):                             # (R2), multiplied by Q
    for kap in range(0, KMAX):
        xk, xm, xp = X[(n, kap)], (X[(n, kap - 1)] if kap else [0] * ORD), X[(n, kap + 1)]
        lhs = qshift(xp, n)
        rhs = qshift(qadd(xk, qshift(xk, 2 * n)), 1)
        rhs = qsub(rhs, qshift(mul1(xm, kap) if kap else xm, n + 2))
        rhs = qsub(rhs, qshift(X[(n - 1, kap)], 1))
        ok2 = ok2 and lhs[:ORD - 1] == rhs[:ORD - 1]
check("   (R2): Q^(n-1) x^(n)_{k+1} = (1+Q^(2n)) x^(n)_k - Q^(n+1)(1-Q^k) x^(n)_{k-1} - x^(n-1)_k, 1 <= n <= %d, k < %d" % (NMAX, KMAX), ok2)
xq = Z([0, 1])
QP = [Z([1])]
for j in range(1, 80):
    QP.append(QP[-1] * (1 - xq ** j))
def gb(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QP[A] // (QP[B] * QP[A - B])
ok = True
for n in range(1, 7):                                    # delta_k = Q^((1-n)k) D_k, D_k = sum_j [k; j] Q^(2n(k-j))
    D = [sum((gb(k, j) * xq ** (2 * n * (k - j)) for j in range(k + 1)), Z([0])) for k in range(0, 14)]
    for k in range(1, 13):
        ok = ok and D[k + 1] == (1 + xq ** (2 * n)) * D[k] - xq ** (2 * n) * (1 - xq ** k) * D[k - 1]
        ok = ok and D[k].coeffs()[0] == 1
check("   the solution of the homogeneous relation: delta_k = Q^((1-n)k) sum_j [k; j] Q^(2n(k-j)), lowest term Q^((1-n)k); n <= 6, k <= 12", ok)
ok = True
Hp = [Z([1]), Z([2])]
for m in range(1, 16):
    Hp.append(2 * Hp[m] - (1 - xq ** m) * Hp[m - 1])
for m in range(0, 15):
    ok = ok and Hp[m] == sum((gb(m, j) for j in range(m + 1)), Z([0]))
    hm = sum((gb(m, j) * xq ** j for j in range(m + 1)), Z([0]))
    ok = ok and Hp[m + 1] - Hp[m] == hm
    hm1 = sum((gb(m + 1, j) * xq ** j for j in range(m + 2)), Z([0]))
    ok = ok and hm1 - hm == xq ** (m + 1) * Hp[m]
check("   H_{m+1} = 2H_m - (1-Q^m)H_{m-1};  H_{m+1} - H_m = h_m;  h_{m+1} - h_m = Q^(m+1) H_m   (polynomials, m <= 14)", ok)
check("   (Q)_inf h_m -> 1: (Q)_inf h_m = 1 below Q^(m+1), m < %d" % (ORD - 1),
      all(qmul(PINF, hh[m])[:m + 1] == [1] + [0] * m for m in range(ORD - 1)))

# ---------------------------------------------------------------- 3. Lemma P145 (iii)
ok = True
for n in range(0, NMAX + 1):
    r = rho(n)
    for kap in range(0, KMAX + 2):
        t = [0] * ORD
        l = 0
        while (n + 1) * l < ORD:
            t = qadd(t, qshift(HH[kap + l], (n + 1) * l))
            l += 1
        ok = ok and Y[(n, kap)] == qshift(qmul(r, t), kap)
check("3. Lemma P145 (iii): y^(n)_k = ((Q)_inf/(Q)_n^2) Q^k sum_l Q^((n+1)l) H_{k+l}(1), n <= %d, k <= %d, below Q^%d" % (NMAX, KMAX + 1, ORD), ok)

# ---------------------------------------------------------------- 4. Lemma P146
def closed(kap, H, n):
    """Q^kappa sum_l (Q)_l Q^(l+1) H_{kappa+l}, below Q^n"""
    t = [0] * n
    pl = [1] + [0] * (n - 1)
    for l in range(0, n):
        if l:
            pl = mul1(pl, l)
        t = qadd(t, qshift(qmul(pl, H[kap + l], n), l + 1, n))
    return qshift(t, kap, n)
UP = {}
ok = True
for kap in range(0, KMAX + 1):
    UP[kap] = moment(ES, kap)
    ok = ok and UP[kap] == closed(kap, HH, ORD)
check("4. Lemma P146: s^k CT[Theta E S H_k]/2 (from the definition) = Q^k sum_l (Q)_l Q^(l+1) H_{k+l}(1), k <= %d, below Q^%d" % (KMAX, ORD), ok)
H2, h2 = galois(ORD2, ORD2 + K2 + 6)
V = [closed(kap, H2, ORD2) for kap in range(0, K2 + 3)]
ok = True
for kap in range(0, K2 + 1):
    src = qsub(h2[kap], [1] + [0] * (ORD2 - 1))
    rhs = qadd(qshift(qadd(V[kap], src), kap + 2, ORD2), qshift(V[kap + 1], 1, ORD2))
    ok = ok and V[kap + 2] == rhs
check("   the recurrence v_{k+2} = Q^(k+2)(v_k + h_k - 1) + Q v_{k+1} of the closed form, k <= %d, below Q^%d" % (K2, ORD2), ok)

# ---------------------------------------------------------------- 5. Lemma P147
P2 = poch_inf(ORD2)
def gam(n, N):
    out = [0] * N
    for j in range(n):
        e = j * (n - 1 - j)
        if e < N:
            out[e] += 1
    return out
t0, t1 = [0] * ORD2, [0] * ORD2
inv = [1] + [0] * (ORD2 - 1)                             # 1/(Q)_n
for n in range(1, ORD2):
    inv = div1(inv, n)
    g = gam(n, ORD2)
    t0 = qadd(t0, qshift(qmul(g, inv, ORD2), n, ORD2))                 # sum_{a,B>=1} Q^(aB)/(Q)_(a+B-1)
    t1 = qadd(t1, qshift(qmul(g, div1(inv, n + 1), ORD2), n, ORD2))    # sum_{a,B>=1} Q^(aB)/(Q)_(a+B)
twou0 = qmul(P2, t0, ORD2)
twoum1 = qshift(qmul(P2, qsub(t1, [1] + [0] * (ORD2 - 1)), ORD2), 1, ORD2)
check("5. Lemma P147: v_0 = (Q)_inf sum_{a,B>=1} Q^(aB)/(Q)_(a+B-1)  (= 2u_0 by Lemma P80 of v102), below Q^%d" % ORD2, V[0] == twou0)
check("   v_1 - Q = Q (Q)_inf [sum_{a,B>=1} Q^(aB)/(Q)_(a+B) - 1]  (= 2u_{-1} by Lemma P80 of v102), below Q^%d" % ORD2,
      qsub(V[1], [0, 1] + [0] * (ORD2 - 2)) == twoum1)
def cone_neg(al, be, n):
    p, pp = 5, 3
    Qa = Fr(al * al, 8 * p) - Fr(be * be, 8 * pp)
    d = {}
    Rr = int((n * 4 * p * pp) ** 0.5 / (2 * pp)) + 6
    for v in range(-Rr, Rr + 1):
        Yv = 2 * pp * v + be
        for nn in range(-Rr, Rr + 1):
            Xv = 2 * p * nn + al
            if abs(Xv) > abs(Yv):
                continue
            e = Fr(Yv * Yv, 8 * pp) - Fr(Xv * Xv, 8 * p) + Qa
            if e < n:
                d[int(e)] = d.get(int(e), 0) + (Fr(1) if abs(Xv) < abs(Yv) else Fr(1, 2)) * (1 if (nn + v) % 2 == 0 else -1)
    return [d.get(e, Fr(0)) for e in range(n)]
P1, P3 = cone_neg(3, 1, ORD2), cone_neg(1, 1, ORD2)
check("   v_0 = -2 P_1 and v_1 = Q - 2Q P_3 with the cone sums P_1 = N^-_(3,1), P_3 = N^-_(1,1) of k = 1, below Q^%d" % ORD2,
      all(V[0][e] == -2 * P1[e] for e in range(ORD2)) and all(V[1][e] == (1 if e == 1 else 0) - (2 * P3[e - 1] if e else 0) for e in range(ORD2)))

# ---------------------------------------------------------------- 6. Theorem 149
U2 = {0: [int(-2 * v) for v in P1], -1: [0] + [int(-2 * v) for v in P3[:ORD2 - 1]]}      # 2 u_j
for kap in range(0, K2 + 1):
    a = qsub(U2[-kap], [2] + [0] * (ORD2 - 1))
    U2[-kap - 2] = qadd(qshift(a, kap + 2, ORD2), qshift(U2[-kap - 1], 1, ORD2))
pi = [[0] * ORD2, [0, 1] + [0] * (ORD2 - 2)]
for kap in range(0, K2 + 1):
    src = qadd(h2[kap], [1] + [0] * (ORD2 - 1))
    pi.append(qadd(qshift(qadd(pi[kap], src), kap + 2, ORD2), qshift(pi[kap + 1], 1, ORD2)))
check("6. Theorem 149: Q^k sum_l (Q)_l Q^(l+1) H_{k+l}(1) = 2u_{-k} + pi_k, lattice values from the cone sums, k <= %d, below Q^%d" % (K2, ORD2),
      all(V[kap] == qadd(U2[-kap], pi[kap]) for kap in range(0, K2 + 1)))
check("   the moments from the definition: s^k CT[Theta E S H_k]/2 = 2u_{-k} + pi_k, k <= %d, below Q^%d" % (KMAX, ORD),
      all(UP[kap] == qadd(U2[-kap], pi[kap])[:ORD] for kap in range(0, KMAX + 1)))

# ---------------------------------------------------------------- 7. Corollary 29
EL = {N: ZERO for N in range(-R, R + 1)}                 # E(z) (L(sz) + L(s/z))
Ls = {}
for N in range(1, R + 1):
    g = [0] * TR
    for j in range(N):
        e = 2 * j * (N - 1 - j) + N
        if e < TR:
            g[e] += 1
    Ls[N] = Z(g)
for N in range(-R, R + 1):
    acc = Z([0])
    for M in range(1, R + 1):
        for sg in (M, -M):
            if abs(N - sg) <= R and N - sg in E:
                acc = acc + Ls[M] * Z(E[N - sg])
    c = [int(v) for v in acc.coeffs()[:TR]]
    EL[N] = c + [0] * (TR - len(c))
ok = True
for kap in range(0, KMAX + 1):
    tot = {N: sadd(ES[N], EL[N]) for N in range(-R, R + 1)}
    m = moment(tot, kap)
    ok = ok and m == pi[kap][:ORD]
    ok = ok and moment(EL, kap) == qscale(U2[-kap][:ORD], -1)
check("7. Corollary 29: s^k CT[Theta E (S + L(sz) + L(s/z)) H_k]/2 = pi_k, from the definitions (the part of L alone is -2u_{-k}), k <= %d, below Q^%d" % (KMAX, ORD), ok)

# ---------------------------------------------------------------- 8. Remark: S as a sum of simple fractions
Sz = {N: ZERO for N in range(-R, R + 1)}
fn = one()
n = 0
while 2 * (n + 1) < TR:
    div_up(fn, 2 * n + 1)
    div_dn(fn, 2 * n + 1)
    w = [int(v) for v in (QPs[n] * x ** (2 * n + 2)).coeffs()[:TR]]
    w = w + [0] * (TR - len(w))
    for N in range(0, 9):
        Sz[N] = sadd(Sz[N], smul(w, fn[N]))
    n += 1
ok = True
for N in range(0, 9):
    direct = [Sz[N][2 * j + N] if 2 * j + N < TR else 0 for j in range(ORD)]
    tot = [0] * ORD
    i = 0
    while (i + 1) * (i + 2) // 2 + i * N < ORD:
        prec = ORD + i * (i + 1) + 2
        pent = [0] * prec
        for m in range(-i, i + 1):
            e = m * (3 * m - 1) // 2
            if e < prec:
                pent[e] += (-1) ** (m % 2)
        t = pent
        for j in range(1, prec):                         # divide by (Q)_inf
            t = div1(t, j)
        t[0] -= 1
        assert all(v == 0 for v in t[:i * (i + 1)])
        w_i = t[i * (i + 1):][:ORD]
        w_i = w_i + [0] * (ORD - len(w_i))
        tot = qadd(tot, qshift(w_i, i * N))
        i += 1
    ok = ok and direct == tot
check("8. Remark: [z^N] S = s^N sum_i w_i Q^(iN), w_i = Q^(-i(i+1)) (P_i/(Q)_inf - 1), P_i the partial pentagonal sums; N <= 8, below Q^%d" % ORD, ok)

# ---------------------------------------------------------------- 9. Remark: Carlitz's formula at a = b = 1, (u, v) = (z, 1/z), t = s
# sum_k H_{k+l}(1) H_k(z) s^k/(Q)_k = (Q)_inf E(z)^2 sum_{j<=l} [l; j] (sz)_j (s/z)_j/(Q)_j, and E(z)^2 (sz)_j (s/z)_j = E(z) K_j(z),
# K_j(z) = 1/((s Q^j z)_inf (s Q^j/z)_inf).  Compared through the moments: the moments of the left side are s^k H_{k+l}(1).
LMAX = 3
EK = []
for j in range(LMAX + 1):
    G = {N: E[N][:] for N in E}
    i = j
    while 2 * i + 1 < TR:
        div_up(G, 2 * i + 1)
        div_dn(G, 2 * i + 1)
        i += 1
    EK.append([moment(G, kap) for kap in range(KMAX + 1)])
ok = True
for l in range(LMAX + 1):
    for kap in range(KMAX + 1):
        tot = [0] * ORD
        for j in range(l + 1):
            c = [int(v) for v in gb(l, j).coeffs()]
            c = (c + [0] * ORD)[:ORD]
            for i in range(1, j + 1):
                c = div1(c, i)
            tot = qadd(tot, qmul(qmul(PINF, c), EK[j][kap]))
        ok = ok and tot == qshift(HH[kap + l], kap)
check("9. Remark: the formula of Carlitz at a = b = 1, (u, v) = (z, 1/z), t = s, through the moments; l <= %d, k <= %d, below Q^%d" % (LMAX, KMAX, ORD), ok)

print("\nall checks passed: %s   [%.0f s]" % (OK, time.time() - T0))
sys.exit(0 if OK else 1)
