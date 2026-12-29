#!/usr/bin/env python3
"""Checks for docs/addendum-v292.md (the identity (★) of v55 = (13.1) of z-family Part III).

Python 3 with mpmath; run without arguments (about 40 s).  Self-contained.

Part A (exact, integer power series to Q^N, N = 150):
  A1  Theorem 342:  sum_k q^{2k^2+2k}/((q^2;q^2)_k (1-q^{2k+1})) = (1/2)[H(q^2)A(q) + G(q^2)B(q)]
  A2  Lemma P418:   Q^{1/2} H S0 + G H + Q^{1/2} G S1 = (Q;Q)_inf
  A3  Corollary 161: -Q^{1/2} H T0 + G H + Q^{1/2} G T1 = (-Q;Q)_inf [G(Q)A(Q^2) - Q H(Q)B(Q^2)]
Part B (numerical, 25 digits, two points x below the axis; integrals by quadrature along L*):
  B1  Lemma P417 (a), (b)
  B2  the two forms of the function Psi in the proof of Theorem 342, piece by piece
  B3  the classical inputs: the S-matrix of the Rogers-Ramanujan pair, the eta quotient r0, eta
"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, quad, qp, matrix, nstr

results = []


def report(name, ok, extra=''):
    results.append(bool(ok))
    print(('PASS  ' if ok else 'FAIL  ') + name + ('   [' + extra + ']' if extra else ''))
    sys.stdout.flush()


# ------------------------------------------------------------------ Part A
N = 150
M = 2 * N            # series in h = Q^{1/2}


def mul(a, b):
    r = [0] * M
    for i, x in enumerate(a):
        if x:
            for j in range(M - i):
                y = b[j]
                if y:
                    r[i + j] += x * y
    return r


def inv(a):
    r = [0] * M
    r[0] = 1
    for n in range(1, M):
        r[n] = -sum(a[k] * r[n - k] for k in range(1, n + 1))
    return r


def mono(e2, c=1):
    r = [0] * M
    if 0 <= e2 < M:
        r[e2] = c
    return r


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def scal(c, a):
    return [c * x for x in a]


def prod_1mQ(exps2):
    r = mono(0)
    for e2 in exps2:
        if e2 < M:
            f = mono(0)
            f[e2] -= 1
            r = mul(r, f)
    return r


def chi_A(n):
    return {1: 1, 11: 1, 19: 1, 29: 1, 31: -1, 41: -1, 49: -1, 59: -1}.get(n % 60, 0)


def chi_B(n):
    return {7: 1, 13: 1, 17: 1, 23: 1, 37: -1, 43: -1, 47: -1, 53: -1}.get(n % 60, 0)


KMAX = 14
JMAX = 26
invp = [inv(prod_1mQ([2 * i for i in range(1, j + 1)])) for j in range(JMAX)]     # 1/(Q;Q)_j
G = [0] * M
H = [0] * M
for k in range(KMAX):
    G = add(G, mul(mono(2 * k * k), invp[k]))
    H = add(H, mul(mono(2 * (k * k + k)), invp[k]))


def subst2(a):
    """a(Q) -> a(Q^2), as series in h = Q^{1/2}: exponent e2 -> 2 e2"""
    r = [0] * M
    for e2, c in enumerate(a):
        if c and 2 * e2 < M:
            r[2 * e2] = c
    return r


def false_theta(chi, shift, step2):
    """sum chi(n) Q^{step*(n^2 - shift)/120} as series in h; step2 = 2*step (step = 1/2, 1 or 2)"""
    r = [0] * M
    n = 1
    while True:
        e2 = step2 * (n * n - shift) // 120
        if e2 >= M:
            break
        if chi(n):
            assert (step2 * (n * n - shift)) % 120 == 0
            r[e2] += chi(n)
        n += 1
    return r


# A1: with Q = q^2, h = q:  sum_k Q^{k^2+k}/((Q;Q)_k (1 - Q^{k+1/2}))  vs  (1/2)[H(Q) A(h) + G(Q) B(h)]
lhs = [0] * M
for k in range(KMAX):
    if 2 * (k * k + k) < M:
        lhs = add(lhs, mul(mul(mono(2 * (k * k + k)), invp[k]), inv(prod_1mQ([2 * k + 1]))))
A_h = false_theta(chi_A, 1, 1)      # A(q) with q = h
B_h = false_theta(chi_B, 49, 1)
rhs2 = add(mul(H, A_h), mul(G, B_h))
report('A1  Theorem 342 as power series in q to q^%d' % M, scal(2, lhs) == rhs2 and lhs[:7] == [1, 1, 1, 1, 2, 1, 2])

S0 = [0] * M
S1 = [0] * M
T0 = [0] * M
T1 = [0] * M
for j in range(1, JMAX):
    for m in range(0, j):
        e2 = j * j + 2 * j * m - m * m + j - m - 1          # twice the exponent of Q; always odd
        assert e2 % 2 == 1
        if e2 < M:
            S0 = add(S0, mul(mono(e2, (-1) ** (j + m)), invp[j]))
            T0 = add(T0, mul(mono(e2), invp[j]))
        if e2 + 2 * m < M:
            S1 = add(S1, mul(mono(e2 + 2 * m, (-1) ** (j + m)), invp[j]))
            T1 = add(T1, mul(mono(e2 + 2 * m), invp[j]))
euler = prod_1mQ([2 * i for i in range(1, N + 1)])                                   # (Q;Q)_inf
Bser = add(add(mul(mono(1), mul(H, S0)), mul(G, H)), mul(mono(1), mul(G, S1)))
report('A2  Lemma P418: Q^{1/2} H S0 + G H + Q^{1/2} G S1 = (Q;Q)_inf to Q^%d' % N, Bser == euler)
Aser = add(add(mul(mono(1, -1), mul(H, T0)), mul(G, H)), mul(mono(1), mul(G, T1)))
mQ = inv(prod_1mQ([2 * (2 * i - 1) for i in range(1, N + 1)]))                      # (-Q;Q)_inf = 1/(Q;Q^2)_inf
A_Q2 = false_theta(chi_A, 1, 4)
B_Q2 = false_theta(chi_B, 49, 4)
rhsA = mul(mQ, add(mul(G, A_Q2), scal(-1, mul(mono(2), mul(H, B_Q2)))))
report('A3  Corollary 161: -Q^{1/2} H T0 + G H + Q^{1/2} G T1 = (-Q;Q)_inf [G A(Q^2) - Q H B(Q^2)] to Q^%d' % N,
       Aser == rhsA and Aser[:8:2] == [1, 1, 3, 4])

# ------------------------------------------------------------------ Part B
mp.dps = 25
TOL = mpf(10) ** (-18)
half = mpf(1) / 2
s1 = sin(pi / 5)
s2 = sin(2 * pi / 5)
S = matrix([[s2, s1], [s1, -s2]]) * 2 / sqrt(5)


def nchk(name, err):
    report(name, err < TOL, nstr(err, 3))


def run(x):
    b = sqrt(x)
    Qp = lambda al: exp(-2j * pi * x * al)          # Q^alpha, Q = e^{-2 pi i x}
    Pp = lambda al: exp(1j * pi * al / x)           # P^alpha, P = e^{pi i/x}
    Q = Qp(1)
    P = Pp(1)
    sig = -1j / (2 * x)

    def phi(s):
        return qp(-Qp(half) * exp(2 * pi * x * s), Q) / qp(-P * exp(2 * pi * s), P * P)

    def direct(expo, kernel):
        def f(t):
            s = t * sig
            v = exp(-1j * pi * x * s * s + 2 * pi * expo * s) * phi(s)
            if kernel:
                v /= (1 + exp(2 * pi * s))
            return v * sig
        return b * quad(f, [-30, -10, -4, -1, 0, 1, 4, 10, 30])

    JJ, K = 60, 40
    e = lambda j: Qp(mpf(j * j) / 2) / qp(Q, Q, j)
    Gq = sum(Q ** (k * k) / qp(Q, Q, k) for k in range(JJ))
    Hq = sum(Q ** (k * k + k) / qp(Q, Q, k) for k in range(JJ))
    P2inf = qp(P * P, P * P)
    r0 = 1 / qp(P, P * P)
    # C(1), C''(1) of v55 (Part III, Section 12.1) at a = 1: e^{-pi i/x} = P^{-1}, zeta = P^{-2}
    C1 = -(Pp(mpf(1) / 4) / P2inf) * sum(P ** (2 * k * k + 2 * k) / (qp(P * P, P * P, k) * (1 - P ** (2 * k + 1))) for k in range(K))
    Cpp1 = (Pp(-mpf(3) / 4) / P2inf) * sum(P ** (2 * k * k) / qp(P * P, P * P, k) for k in range(K))

    def dsum(sign, extra):
        return sum((sign ** (j + m)) * e(j) * Qp(mpf(2 * j * m + j - 1 - m - m * m) / 2 + (m if extra else 0))
                   for j in range(1, JJ) for m in range(j))
    S0n, S1n, T0n, T1n = dsum(-1, False), dsum(-1, True), dsum(1, False), dsum(1, True)
    q38 = Qp(mpf(3) / 8)
    Bc = q38 * (Qp(half) * Hq * S0n + Gq * Hq + Qp(half) * Gq * S1n)
    Ac = 1j * q38 * (-Qp(half) * Hq * T0n + Gq * Hq + Qp(half) * Gq * T1n)
    J1 = direct(1, True)
    Jx = direct(1 + x, True)
    I1 = direct(1, False)
    Ix = direct(1 + x, False)
    lhsJ = (Qp(half) * Hq * J1 - Gq * Jx) / b
    nchk('B1  Lemma P417 (a) at x = %s' % nstr(x, 3), abs(lhsJ - (r0 * Ac + C1 * Bc)))
    nchk('B1  Lemma P417 (b)', abs((Qp(half) * Hq * I1 - Gq * Ix) / b - Cpp1 * Bc))
    nchk('B1  the state integrals I(1/b), I(b+1/b) are the pure powers of Part I, Theorem 2.6 (i)',
         abs(I1 - exp(-1j * pi / 4) * 2 / sqrt(5) * s1 * Qp(mpf(1) / 60) * Pp(-mpf(19) / 30))
         + abs(Ix + exp(-1j * pi / 4) * 2 / sqrt(5) * s2 * Qp(mpf(19) / 60) * Pp(-mpf(19) / 30)))
    nchk('B1  Lemma P418 numerically: B = Q^{3/8}(Q;Q)_inf', abs(Bc - q38 * qp(Q, Q)))

    # false theta functions and the kernel integrals M (Part III, Lemma 8.2 (iii))
    def ft(chi, tau):
        return sum(chi(n) * exp(-1j * pi * n * n * tau / 120) for n in range(1, 2500)
                   if chi(n) and abs(exp(-1j * pi * n * n * tau / 120)) > mpf(10) ** (-40))
    ThA4, ThB4 = ft(chi_A, 4 * x), ft(chi_B, 4 * x)
    ThAd, ThBd = ft(chi_A, -1 / x), ft(chi_B, -1 / x)
    c0 = exp(1j * pi / 4) / sqrt(2 * x)
    low = c0 * S * matrix([ThAd, -ThBd])
    t = -2j * pi * x
    Pb = exp(pi ** 2 / (12 * t) + t / 6) / sqrt(2)                  # P*b of Part I, (2.3)
    M1 = 2j * Qp(-mpf(11) / 60) * (Pb / b) * J1
    M0 = 2j * Qp(-mpf(29) / 60) * (Pb / b) * Jx
    nchk('B2  M from the kernel integrals = (Theta_B, Theta_A)(4x) + c0 S Theta^{AB}(-1/x)',
         abs(M1 - ThB4 - low[0]) + abs(M0 - ThA4 - low[1]))
    known_a = (Qp(half + mpf(11) / 60) * Hq * ThB4 - Qp(mpf(29) / 60) * Gq * ThA4) / (2j * Pb)
    known_b = (Qp(half + mpf(11) / 60) * Hq * low[0] - Qp(mpf(29) / 60) * Gq * low[1]) / (2j * Pb)
    nchk('B2  known_a + known_b = the left side of Lemma P417 (a)', abs(known_a + known_b - lhsJ))
    # the function Psi, two forms, piece by piece
    norm = Qp(-mpf(1) / 3) * Pp(mpf(1) / 24)
    L = sum(P ** (2 * k * k + 2 * k) / (qp(P * P, P * P, k) * (1 - P ** (2 * k + 1))) for k in range(K))
    GP = sum(P ** (2 * k * k) / qp(P * P, P * P, k) for k in range(K))
    HP = sum(P ** (2 * k * k + 2 * k) / qp(P * P, P * P, k) for k in range(K))
    AP = sum(chi_A(n) * P ** ((n * n - 1) // 120) for n in range(1, 500) if chi_A(n))
    BP = sum(chi_B(n) * P ** ((n * n - 49) // 120) for n in range(1, 500) if chi_B(n))
    AQ2 = sum(chi_A(n) * Q ** ((n * n - 1) // 60) for n in range(1, 500) if chi_A(n))
    BQ2 = sum(chi_B(n) * Q ** ((n * n - 49) // 60) for n in range(1, 500) if chi_B(n))
    pref = exp(-1j * pi / 4) * x ** (-half) * Pp(mpf(3) / 8)
    nchk('B2  P-side: known_b Q^{-1/3} P^{1/24} = -(1/2) e^{-pi i/4} x^{-1/2} P^{3/8} [G(P^2)B(P) + H(P^2)A(P)]',
         abs(known_b * norm + pref * (GP * BP + HP * AP) / 2))
    nchk('B2  P-side: C(1) B Q^{-1/3} P^{1/24} = -e^{-pi i/4} x^{-1/2} P^{3/8} L(P)', abs(C1 * Bc * norm + pref * L))
    nchk('B2  Q-side: known_a Q^{-1/3} P^{1/24} = (1/(i sqrt2)) [Q H(Q) B(Q^2) - G(Q) A(Q^2)]',
         abs(known_a * norm - (Q * Hq * BQ2 - Gq * AQ2) / (1j * sqrt(2))))
    nchk('B2  Q-side: r0 A Q^{-1/3} P^{1/24} = (i/sqrt2) [..]/(-Q;Q)_inf',
         abs(r0 * Ac * norm - (1j / sqrt(2)) * (-Qp(half) * Hq * T0n + Gq * Hq + Qp(half) * Gq * T1n) / qp(-Q, Q)))
    nchk('B2  Psi = 0 in both forms (Theorem 342 and Corollary 161 at this point)',
         abs(L - (HP * AP + GP * BP) / 2) + abs((r0 * Ac - known_a) * norm))
    # classical inputs
    eG, eH = Qp(-mpf(1) / 60) * Gq, Qp(mpf(11) / 60) * Hq
    v = S * matrix([Pp(-mpf(1) / 30) * GP, Pp(mpf(11) / 30) * HP])
    nchk('B3  (eta_G, eta_H)(Q) = S (eta_G, eta_H)(P^2)', abs(v[0] - eG) + abs(v[1] - eH))
    nchk('B3  1/(P;P^2)_inf = P^{-1/24} Q^{-1/24}/(sqrt2 (-Q;Q)_inf)',
         abs(r0 - Pp(-mpf(1) / 24) * Qp(-mpf(1) / 24) / (sqrt(2) * qp(-Q, Q))))
    nchk('B3  Q^{1/24}(Q;Q)_inf = (ix)^{-1/2} P^{1/12}(P^2;P^2)_inf',
         abs(Qp(mpf(1) / 24) * qp(Q, Q) - (1j * x) ** (-half) * Pp(mpf(1) / 12) * P2inf))


for x in [mpc(mpf(3) / 10, -mpf(8) / 10), mpc(-mpf(2) / 10, -mpf(6) / 10)]:
    run(x)
print('%d checks, %d passed' % (len(results), sum(results)))
sys.exit(0 if all(results) else 1)
