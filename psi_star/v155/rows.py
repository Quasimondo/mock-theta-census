#!/usr/bin/env python3
"""Addendum v155: the method of v154 for k >= 2 (a negative result, Observation M37).

theta_r(z) = (z^r - z^-r) z^-1 B_beta(z) = sum_M b[M] (z^(r-M) - z^(-r-M)),  P = 2k+1, beta = P - 2l,
b[M] = eps (-1)^t Q^((M^2-l^2)/(2P) + (l-1)/2) for M = P t + eps l, else 0.
For a symmetric series f(z) = sum_N f_N z^N:   <f>_r = s^(1-r) CT[f theta_r] = s^(1-r) sum_M b[M] (f_(M-r) - f_(M+r)),  a series in Q.
F = S + L(sz) + L(s/z);  the coefficient of z^N in S is s^|N| sum_i w_i Q^(i|N|), w_i = Q^(-i(i+1)) (P_i/(Q)_inf - 1) (v154 section 6).

1. <L(sz) + L(s/z)>_r = 4 N^-_(2k+3-2r, beta) for 1 <= r <= k+1 (Lemma P137 of v151), against the cone sums.
2. k = 1: <F>_r is the finite sum s^(1-r) sum_j sum_kappa s^(-kappa) pi_kappa mu_(r-1-2j,kappa)/(Q)_kappa (Corollary 29 of v154): polynomials.
3. k = 2: <F>_r = 2 s^(1-r) sum_rho C_(l,rho) sum_kappa s^(-kappa) Y_kappa(r,rho) pi_kappa/(Q)_kappa  (the row sums with pi in place of the lattice values).
4. Observation M37 (a): for k = 2, 3, 4 the series <F>_r is not a polynomial; signs, size, and products with (Q)_inf, (Q^2;Q^2)_inf.
5. The partner made of partial theta functions, w_i = -2 Q^(-i(i+1)) T_i/Bhat(s): for k = 1 it is S; Observation M37 (b): for k = 2, 3, 4
   its <.>_r is not a polynomial either, also not after multiplication with the theta constant.
Exact arithmetic (python-flint).  Arguments: [ORD] [KMAX]  (default 60 4).
"""
import sys, time
from fractions import Fraction as Fr
from flint import fmpz_poly as Z
T0 = time.time()
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 60
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-130s %s" % (name, "ok" if cond else "FAIL"))

# ---------------------------------------------------------------- series in Q: lists
def mul(a, c, n=None):
    n = n or ORD
    r = (Z(a) * Z(c)).coeffs()[:n]
    return [int(v) for v in r] + [0] * (n - len(r))
def div1(a, i):
    out = a[:]
    for j in range(i, len(out)):
        out[j] += out[j - i]
    return out
def mul1(a, i):
    out = a[:]
    for j in range(len(out) - 1, i - 1, -1):
        out[j] -= out[j - i]
    return out
def poch_inf(n):
    out = [1] + [0] * (n - 1)
    for i in range(1, n):
        out = mul1(out, i)
    return out
def inv(a, n):
    assert a[0] == 1
    out = [0] * n
    out[0] = 1
    for j in range(1, n):
        out[j] = -sum(a[i] * out[j - i] for i in range(1, min(j, len(a) - 1) + 1))
    return out
def b(k, l, M):
    """(sign, exponent of s) of b[M], or None"""
    P = 2 * k + 1
    for eps in (1, -1):
        if (M - eps * l) % P == 0:
            t = (M - eps * l) // P
            return (eps * (-1) ** (t % 2), (M * M - l * l) // P + (l - 1))
    return None
def gam(N, n=None):
    n = n or ORD
    out = [0] * n
    for j in range(N):
        e = j * (N - 1 - j)
        if e < n:
            out[e] += 1
    return out
def pentagonal_weights(n):
    """w_i = Q^(-i(i+1)) (P_i/(Q)_inf - 1), below Q^n"""
    W = []
    i = 0
    while (i + 1) * (i + 2) // 2 < n:
        prec = n + i * (i + 1) + 2
        pent = [0] * prec
        for m in range(-i, i + 1):
            e = m * (3 * m - 1) // 2
            if e < prec:
                pent[e] += (-1) ** (m % 2)
        t = pent
        for j in range(1, prec):
            t = div1(t, j)
        t[0] -= 1
        assert all(v == 0 for v in t[:i * (i + 1)])
        r = t[i * (i + 1):][:n]
        W.append(r + [0] * (n - len(r)))
        i += 1
    return W
def theta_const(k, l, n):
    """-s Bhat(s)/2 = -(s/2) sum_M b[M] s^M, a series in Q with constant term 1"""
    P = 2 * k + 1
    Mmax = int((2 * n * P) ** 0.5) + 3 * P
    U = [0] * n
    for M in range(-Mmax, Mmax + 1):
        bb = b(k, l, M)
        if bb:
            e = bb[1] + M + 1
            assert e % 2 == 0 and e >= 0
            if e // 2 < n:
                U[e // 2] -= bb[0]
    assert all(v % 2 == 0 for v in U)
    return [v // 2 for v in U]
def theta_weights(k, l, n):
    """w_i = -2 Q^(-i(i+1)) T_i/Bhat(s), T_i = sum_{M > P i} b[M] s^M, below Q^n"""
    P = 2 * k + 1
    BIG = n + 400
    Mmax = int((2 * BIG * P) ** 0.5) + 3 * P
    Ui = inv(theta_const(k, l, BIG), BIG)
    W = []
    i = 0
    while i * (i + 1) + n < BIG - 5:
        V = [0] * BIG
        for M in range(P * i + 1, Mmax + 1):
            bb = b(k, l, M)
            if bb:
                e = (bb[1] + M + 1) // 2
                if e < BIG:
                    V[e] += bb[0]
        t = mul(V, Ui, BIG)
        sh = i * (i + 1)
        assert all(v == 0 for v in t[:sh])
        wi = t[sh:sh + n]
        if all(v == 0 for v in wi):
            break
        W.append(wi + [0] * (n - len(wi)))
        i += 1
    return W
def bracket(k, l, r, W, withL=True, withS=True):
    """<f>_r for f = (S-like series with the weights W) + (L(sz) + L(s/z)), as a list of the coefficients of Q^0 .. Q^(ORD-1)"""
    out = [0] * ORD
    Mmax = int((2 * ORD * (2 * k + 1)) ** 0.5) + 2 * k + r + 6
    cache = {}
    for M in range(-Mmax, Mmax + 1):
        bb = b(k, l, M)
        if bb is None:
            continue
        sg, e2 = bb
        for N, sgn in ((M - r, 1), (M + r, -1)):
            a = abs(N)
            tot = e2 + a - (r - 1)
            assert tot % 2 == 0 and tot >= 0
            sh = tot // 2
            if sh >= ORD:
                continue
            if a not in cache:
                c = [0] * ORD
                if withS:
                    for i, wi in enumerate(W):
                        for e, v in enumerate(wi):
                            if v and e + i * a < ORD:
                                c[e + i * a] += v
                if withL and a > 0:
                    c = [u + v for u, v in zip(c, gam(a))]
                cache[a] = c
            for e, v in enumerate(cache[a]):
                if v and e + sh < ORD:
                    out[e + sh] += sg * sgn * v
    return out
def cone_neg(k, al, be, n):
    p, pp = 2 * k + 3, 2 * k + 1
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
                assert e.denominator == 1
                d[int(e)] = d.get(int(e), 0) + (Fr(1) if abs(Xv) < abs(Yv) else Fr(1, 2)) * (1 if (nn + v) % 2 == 0 else -1)
    return [d.get(e, Fr(0)) for e in range(n)]
def show(a, n=14):
    return "[" + ", ".join(str(v) for v in a[:n]) + ", ...]"
def polynomial(a):
    nz = [e for e, v in enumerate(a) if v]
    return (not nz) or nz[-1] < ORD // 3

WS = pentagonal_weights(ORD + 5)

# ---------------------------------------------------------------- 1. the part of L
ok, cases = True, 0
for k in range(1, min(KMAX, 3) + 1):
    for l in range(1, k + 1):
        for r in range(1, k + 2):
            L = bracket(k, l, r, [], withS=False)
            cn = cone_neg(k, 2 * k + 3 - 2 * r, 2 * k + 1 - 2 * l, ORD)
            ok = ok and all(L[e] == 4 * cn[e] for e in range(ORD))
            cases += 1
check("1. <L(sz) + L(s/z)>_r = 4 N^-_(2k+3-2r, beta), k <= %d, all l, 1 <= r <= k+1 (%d cases), below Q^%d" % (min(KMAX, 3), cases, ORD), ok)

# ---------------------------------------------------------------- 2. k = 1
x = Z([0, 1])
QP = [Z([1])]
for j in range(1, 2 * ORD + 40):
    QP.append(QP[-1] * (1 - x ** j) if j < 400 else QP[-1])
def gb(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QP[A] // (QP[B] * QP[A - B])
def trunc(p, n):
    c = [int(v) for v in p.coeffs()[:n]]
    return c + [0] * (n - len(c))
KAPMAX = 7
hk = [sum((gb(kap, m) * x ** m for m in range(kap + 1)), Z([0])) for kap in range(KAPMAX + 2)]
pi = [Z([0]), x]
for kap in range(0, KAPMAX):
    pi.append(x ** (kap + 2) * pi[kap] + x * pi[kap + 1] + x ** (kap + 2) * (1 + hk[kap]))
def theta_coef_s(N):
    """coefficient of z^N in Theta, as {exponent of s: coefficient}"""
    if N % 2:
        return {}
    c = N // 2
    d = {}
    for e in (c * (c - 1), c * (c + 1)):
        d[e] = d.get(e, 0) + (-1) ** (c % 2)
    return d
ok = True
vals = []
for r in range(1, 8):
    # s^(1-r) sum_{j=0}^{r-1} sum_kappa s^(-kappa) pi_kappa mu_(r-1-2j, kappa)/(Q)_kappa, mu_(N,kappa) = sum_m [kappa; m] Theta_(N-kappa+2m)
    tot = {}                                                      # exponent of s -> coefficient
    for j in range(r):
        N = r - 1 - 2 * j
        for kap in range(0, r):
            if (N - kap) % 2:
                continue
            for m in range(kap + 1):
                for e, cth in theta_coef_s(N - kap + 2 * m).items():
                    num = trunc(pi[kap] * gb(kap, m), ORD + 20)
                    for i in range(1, kap + 1):
                        num = div1(num, i)
                    sh = e - kap + 1 - r
                    for q, v in enumerate(num):
                        if v:
                            tot[2 * q + sh] = tot.get(2 * q + sh, 0) + cth * v
    assert all(v == 0 for e, v in tot.items() if e < 0 or e % 2)
    fin = [tot.get(2 * e, 0) for e in range(ORD)]
    F = bracket(1, 1, r, WS)
    ok = ok and F == fin and polynomial(F)
    vals.append([(e, v) for e, v in enumerate(F) if v])
check("2. k = 1: <F>_r equals the finite sum of Corollary 29 and is a polynomial, r <= 7, below Q^%d" % ORD, ok)
print("   k = 1, r = 1..7, (exponent, coefficient):", vals)

# ---------------------------------------------------------------- 3. k = 2: <F>_r as the row sums with pi_kappa
def numer(k, rho, sig, n):
    p, pp = k + 1, 2 * k + 1
    out = [0] * n
    for nn in range(-30, 31):
        for ex, c in ((nn * (p * pp * nn + pp * rho - p * sig), 1), ((p * nn + rho) * (pp * nn + sig), -1)):
            if 0 <= ex < n:
                out[ex] += c
    return out
def Ypol(k, L, r, rho, n):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        for e, tm, sg in (((k + 1) * j * j - rho * j, L - r + rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, L - r - rho - 2 * (k + 1) * j, -1)):
            if tm % 2 == 0 and e < n:
                out = out + sg * x ** e * Z(trunc(gb(L, tm // 2), n))
    return trunc(out, n)
ORD3 = min(ORD, 36)
k = 2
KAP = ORD3 + 5 * k + 12
NB = ORD3 + KAP + 10
hser = [trunc(sum((gb(kap, m) * x ** m for m in range(kap + 1)), Z([0])), NB) for kap in range(KAP + 1)]
piS = [[0] * NB, [0, 1] + [0] * (NB - 2)]
one = [1] + [0] * (NB - 1)
for kap in range(0, KAP):
    src = [u + v for u, v in zip(hser[kap], one)]
    a = ([0] * (kap + 2) + [u + v for u, v in zip(piS[kap], src)])[:NB]
    c = ([0] + piS[kap + 1])[:NB]
    piS.append([u + v for u, v in zip(a, c)])
PINF = poch_inf(NB)
PINV = inv(PINF, NB)
ok = True
for l in (1, 2):
    for r in (1, 2, 3):
        tot = {}                                                  # exponent of s -> coefficient
        for rho in (1, 2):
            Cq = mul(numer(k, rho, 2 * l, NB), PINV, NB)
            cs = (l - rho) ** 2 + l - 1                           # exponent of s in C
            csg = (-1) ** ((l - rho) % 2)
            for kap in range(0, KAP + 1):
                if (kap - r - rho) % 2:
                    continue
                t = mul(Ypol(k, kap, r, rho, NB), piS[kap], NB)
                for i in range(1, kap + 1):
                    t = div1(t, i)
                t = mul(t, Cq, NB)
                sh = cs - kap
                for q, v in enumerate(t):
                    if v:
                        tot[2 * q + sh] = tot.get(2 * q + sh, 0) + csg * v
        F = bracket(k, l, r, WS)
        for e in range(ORD3):
            ok = ok and 2 * tot.get(2 * e + r - 1, 0) == F[e]
        ok = ok and all(v == 0 for e, v in tot.items() if e < r - 1 or (e - r + 1) % 2)
check("3. k = 2: <F>_r = 2 s^(1-r) sum_rho C_(l,rho) sum_kappa s^(-kappa) Y_kappa(r,rho) pi_kappa/(Q)_kappa, l = 1, 2, r = 1, 2, 3, below Q^%d" % ORD3, ok)

# ---------------------------------------------------------------- 4. Observation M37 (a)
PQ = poch_inf(ORD)
PQ2 = [1] + [0] * (ORD - 1)
for i in range(2, ORD, 2):
    PQ2 = mul1(PQ2, i)
print("4. Observation M37 (a): <F>_r for k >= 2 (the first coefficients; the number of nonzero coefficients of the products, of %d)" % ORD)
allnot, allpos = True, True
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        for r in range(1, k + 2):
            F = bracket(k, l, r, WS)
            allnot = allnot and not polynomial(F)
            allpos = allpos and all(v > 0 for v in F[ORD // 2:])
            n1 = sum(1 for v in mul(F, PQ) if v)
            n2 = sum(1 for v in mul(F, PQ2) if v)
            if k == 2 or (l, r) == (1, 1):
                print("   k=%d l=%d r=%d: %s  last: %d;  times (Q)_inf: %d nonzero, times (Q^2;Q^2)_inf: %d nonzero" % (k, l, r, show(F, 12), F[-1], n1, n2))
check("   <F>_r is not a polynomial, 2 <= k <= %d, all l, 1 <= r <= k+1: nonzero coefficients beyond Q^%d" % (KMAX, ORD // 3), allnot)
check("   all coefficients from Q^%d to Q^%d are positive in every case" % (ORD // 2, ORD - 1), allpos)

# ---------------------------------------------------------------- 5. the partner made of partial theta functions
W1 = theta_weights(1, 1, ORD + 5)
check("5. k = 1: the weights -2 Q^(-i(i+1)) T_i/Bhat(s) are the weights of S (%d weights below Q^%d)" % (len(W1), ORD + 5),
      len(W1) == len(WS) and all(a == c for a, c in zip(W1, WS)))
print("   Observation M37 (b): the partner for k >= 2")
allnot = True
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        W = theta_weights(k, l, ORD + 5)
        U = theta_const(k, l, ORD)
        for r in range(1, k + 2):
            F = bracket(k, l, r, W)
            allnot = allnot and not polynomial(F)
            G = mul(F, U)
            if k == 2 or (l, r) == (1, 1):
                print("   k=%d l=%d r=%d: %s  max |coefficient| %d;  times the theta constant: %d nonzero of %d" % (k, l, r, show(F, 12), max(abs(v) for v in F), sum(1 for v in G if v), ORD))
check("   the bracket of the partner is not a polynomial, 2 <= k <= %d, all l, 1 <= r <= k+1" % KMAX, allnot)

print("\nall checks passed: %s   [%.0f s]" % (OK, time.time() - T0))
sys.exit(0 if OK else 1)
