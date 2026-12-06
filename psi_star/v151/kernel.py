#!/usr/bin/env python3
"""Addendum v151: the kernel as a Laurent series (a cross-check of the proof of Theorem 146, and Observation M36).

Notation (v143 to v151): X^(k)_L(r,s) the finitized characters of M(k,k+1), X~ the same at 1/Q;
N^(k)(rho,sigma) the numerators of M(k+1,2k+1); C_{l,rho} = (-1)^(l-rho) Q^(((l-rho)^2+l-1)/2) N^(k)(rho,2l)/(Q)_inf;
calX_{r,rho}(z) = sum_kappa Q^((kappa^2-(rho-r)^2)/4) X~_kappa(r,rho) H_kappa(z)/(Q)_kappa, xi_d = its coefficient of z^d;
theta_N = CT[Theta E z^N] = tau(N) - tau(N-2);  P = 2k+1, beta = 2k+1-2l, j = r-1;
b_beta(m) = (-1)^floor(m/P) Q^(m(m+2)/(2P) + ((P-2)^2-beta^2)/(8P)) if m+1 = +-(P-beta)/2 mod P, else 0.

1. Lemma P137 (ii), from the Laurent coefficients:  sum_rho C_{l,rho} sum_d xi^(r,rho)_d theta_{n+d} = b_beta(n+j) - b_beta(n-j-2)
   for every row r = 1..k+1, every l = 1..k and -2 <= n <= NMAX.
2. Lemma P135 (iv), from the Laurent coefficients: (a) xi^(r,rho)_d = sum_{i<r} xi^(1,rho)_{d-(r-1)+2i}  (calX_{r,rho} = U_{r-1} calX_{1,rho});
   Observation M36 (a): xi^(1,rho)_{d+2(k-1)} = Q^(d+k-1) xi^(1,rho)_d  (the first row consists of theta functions of degree 2(k-1)).
   Both are compared on at least 10 orders of Q beyond the leading term (the number is printed).
3. Lemma P135 (iv): Theta(z) calX_{1,rho}(z) = (1/z - z)(vartheta_rho(z) - vartheta_{-rho}(z)), coefficients of z^n for |n| <= 12.
4. Observation M36 (b), k = 3: (Q)_inf xi^(1,rho)_d = a power of Q times a character of the Ising model M(3,4).

The sums over kappa are cut at KAP. The proved bound (Lemma P135 (iv): ord Y_kappa >= kappa/2 - const) covers this cut only to a low
order; the observed order of Y_kappa is about kappa^2/(4(k-1)) (printed by proof.py), and KAP is chosen for that. So this script is a
numerical cross-check and not a step of the proof; the steps of the proof are checked exactly in proof.py.
Exact arithmetic (python-flint).  Arguments: [list of k] [ORD] [NMAX]   (default 1,2,3,4,5,6,7,8 70 16).
"""
import sys, time
from fractions import Fraction as Fr
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time()
KS = [int(v) for v in sys.argv[1].split(",")] if len(sys.argv) > 1 else [1, 2, 3, 4, 5, 6, 7, 8]
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 70          # order in Q
NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 16
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-140s %s" % (name, "ok" if cond else "FAIL"))
M = 2 * ORD                                                  # series in s = Q^(1/2)
SH = 2 * 60                                                  # carried times s^SH
LEN = M + SH
def tr(p):
    c = p.coeffs()
    return Z(c[:LEN]) if len(c) > LEN else p
def mono(e2, c=1):
    """c s^e2"""
    assert e2 >= 0, e2
    if e2 >= LEN:
        return Z([0])
    l = [0] * (e2 + 1)
    l[e2] = c
    return Z(l)
@lru_cache(maxsize=None)
def gbd(n, kk):
    if kk < 0 or n < 0 or kk > n:
        return {}
    if kk == 0 or kk == n:
        return {0: 1}
    r = dict(gbd(n - 1, kk - 1))
    for e, v in gbd(n - 1, kk).items():
        r[e + kk] = r.get(e + kk, 0) + v
    return {e: v for e, v in r.items() if v}
_iq = {}
def ipoch(n):
    if n not in _iq:
        out = [0] * LEN
        out[0] = 1
        for j in range(1, n + 1):
            for e in range(2 * j, LEN):
                out[e] += out[e - 2 * j]
        _iq[n] = Z(out)
    return _iq[n]
def series_inv(p):
    c = [int(v) for v in p.coeffs()] + [0] * LEN
    out = [0] * LEN
    out[0] = 1
    nz = [l for l in range(1, LEN) if c[l]]
    for n in range(1, LEN):
        t = 0
        for l in nz:
            if l > n:
                break
            t += c[l] * out[n - l]
        out[n] = -t
    return Z(out)
qinf = Z([1])
n = 1
while 2 * n < LEN:
    qinf = tr(qinf * (1 - mono(2 * n)))
    n += 1
iqinf = series_inv(qinf)
def tau(N):
    if N % 3 == 2:
        return None
    return (-1 if (N // 3) % 2 else 1, N * (N + 2) // 3)     # exponent in s
def theta(N):
    out = Z([0])
    for sg, t in ((1, tau(N)), (-1, tau(N - 2))):
        if t is not None:
            out = out + mono(t[1], sg * t[0])
    return out
VALID = M + SH - 2 * 30                                      # compare below this length
def low(p):
    c = p.coeffs()
    return Z(c[:VALID])

for k in KS:
    KAP = int((4 * k * (ORD + 30)) ** 0.5) + 16              # kappa <= KAP
    DR = KAP - 6
    P = 2 * k + 1
    @lru_cache(maxsize=None)
    def Xk(Lv, r, s):
        p, pp = k, k + 1
        d = {}
        for j in range(-(Lv + abs(r) + abs(s)) // pp - 2, (Lv + abs(r) + abs(s)) // pp + 3):
            for e, v in gbd(Lv, (Lv - r + s) // 2 - pp * j).items():
                ee = e + j * (p * pp * j + pp * r - p * s)
                d[ee] = d.get(ee, 0) + v
            for e, v in gbd(Lv, (Lv - r - s) // 2 - pp * j).items():
                ee = e + (p * j + r) * (pp * j + s)
                d[ee] = d.get(ee, 0) - v
        return {e: v for e, v in d.items() if v}
    @lru_cache(maxsize=None)
    def xi(r, rho, d):
        """s^SH times the coefficient of z^d in calX_{r,rho}"""
        out = Z([0])
        b = max(0, -d)
        while True:
            a = b + d
            kap = a + b
            if kap > KAP:
                break
            if (kap - r + rho) % 2 == 0:
                X = Xk(kap, r, rho)
                if X:
                    e0 = (kap * kap - (rho - r) ** 2) // 4
                    pol = Z([0])
                    for e, v in X.items():                   # at 1/Q
                        pol = pol + mono(2 * (e0 - e) + SH, v)
                    out = out + tr(tr(pol * ipoch(a)) * ipoch(b))
            b += 1
        return out
    def num(rho, sig):
        p, pp = k + 1, 2 * k + 1
        out = Z([0])
        for nn in range(-14, 15):
            for ex, v in ((nn * (p * pp * nn + pp * rho - p * sig), 1), ((p * nn + rho) * (pp * nn + sig), -1)):
                if 0 <= 2 * ex < LEN:
                    out = out + mono(2 * ex, v)
        return out
    def bb(be, m):
        r = (m + 1) % P
        if r not in ((P - be) // 2 % P, (-(P - be) // 2) % P):
            return None
        return (-1 if (m // P) % 2 else 1, Fr(m * (m + 2), 2 * P) + Fr((P - 2) ** 2 - be * be, 8 * P))
    # ---------------------------------------------------------- 1
    bad, cases, nonzero = 0, 0, 0
    for r in range(1, k + 2):
        j = r - 1
        for l in range(1, k + 1):
            be = 2 * k + 1 - 2 * l
            for n in range(-2, NMAX + 1):
                tot = Z([0])
                for rho in range(1, k + 1):
                    inner = Z([0])
                    for d in range(-DR, DR + 1):
                        if (d - r - rho) % 2:
                            continue
                        th = theta(n + d)
                        if th != 0:
                            inner = inner + tr(xi(r, rho, d) * th)
                    e2 = (l - rho) ** 2 + l - 1
                    tot = tot + (-1 if (l - rho) % 2 else 1) * tr(tr(tr(inner * num(rho, 2 * l)) * mono(e2)) * iqinf)
                want = Z([0])
                for m, sg in ((n + j, 1), (n - j - 2, -1)):
                    t = bb(be, m)
                    if t is not None:
                        e2 = 2 * t[1]
                        assert e2.denominator == 1
                        want = want + mono(int(e2) + SH, sg * t[0])
                cases += 1
                nonzero += 1 if low(want) != 0 else 0
                bad += 0 if low(tot) == low(want) else 1
    check("1. k = %d, Lemma P137 (ii): all %d rows r, all l, -2 <= n <= %d (%d >= P = %d consecutive n): %d cases, %d with a nonzero right side, below Q^%d"
          % (k, k + 1, NMAX, NMAX + 3, P, cases, nonzero, (VALID - SH) // 2), bad == 0 and NMAX + 3 >= P)
    # ---------------------------------------------------------- 2
    D = 2 * (k - 1)
    oka, okb, ca, cb, depth = True, True, 0, 0, 10 ** 9
    def val(p):
        for i, v in enumerate(p.coeffs()):
            if v:
                return i
        return None
    for rho in range(1, k + 1):
        for r in range(1, k + 2):
            for d in range(-5, 6):
                if (d - r - rho) % 2:
                    continue
                if r >= 2:
                    rhs = Z([0])
                    for i in range(r):
                        rhs = rhs + xi(1, rho, d - (r - 1) + 2 * i)
                    oka = oka and low(xi(r, rho, d)) == low(rhs)
                    if val(low(rhs)) is not None:
                        depth = min(depth, (VALID - val(low(rhs))) // 2)
                    ca += 1
                if r == 1:
                    lhs = low(tr(xi(1, rho, d) * mono(2 * (d + k - 1) + 12)))
                    okb = okb and lhs == low(tr(xi(1, rho, d + D) * mono(12)))
                    if val(lhs) is not None:
                        depth = min(depth, (VALID - val(lhs)) // 2)
                    cb += 1
    check("2. k = %d, Lemma P135 (iv): calX_{r,rho} = U_{r-1} calX_{1,rho}, coefficients |d| <= 5: %d cases" % (k, ca), oka)
    check("   k = %d, M36 (a): xi^(1,rho)_{d+2(k-1)} = Q^(d+k-1) xi^(1,rho)_d, |d| <= 5: %d cases; both compared on >= %d orders of Q" % (k, cb, depth), okb and depth >= 10)
    # ---------------------------------------------------------- 3
    def thc(e):
        if e % 2:
            return Z([0])
        c = e // 2
        return (-1 if c % 2 else 1) * (mono(c * (c - 1)) + mono(c * (c + 1)))
    okw, cw, nzw = True, 0, 0
    for rho in range(1, k + 1):
        want = {}
        for jj in range(-12, 13):
            for e, d, sg in (((k + 1) * jj * jj - rho * jj, rho - 2 * (k + 1) * jj, 1), ((k + 1) * jj * jj + rho * jj, -rho - 2 * (k + 1) * jj, -1)):
                for dd, s2 in ((d - 1, 1), (d + 1, -1)):
                    want[dd] = want.get(dd, Z([0])) + mono(2 * e + SH, sg * s2)
        for n in range(-12, 13):
            tot = Z([0])
            for d in range(-DR, DR + 1):
                if (d - 1 - rho) % 2 == 0:
                    c = thc(n - d)
                    if c != 0:
                        tot = tot + tr(xi(1, rho, d) * c)
            w = want.get(n, Z([0]))
            okw = okw and low(tot) == low(w)
            cw += 1
            nzw += 1 if low(w) != 0 else 0
    check("3. k = %d, Lemma P135 (iv): Theta calX_{1,rho} = (1/z - z)(vartheta_rho - vartheta_-rho), |n| <= 12: %d coefficients, %d nonzero" % (k, cw, nzw), okw)
    # ---------------------------------------------------------- 4
    if k == 3:
        def ising(a, b):
            """(Q)_inf chi_{a,b} of M(3,4), normalised to start with 1: sum_n (Q^(n(12n+4a-3b)) - Q^((3n+a)(4n+b)))"""
            out = Z([0])
            for nn in range(-12, 13):
                for ex, v in ((nn * (12 * nn + 4 * a - 3 * b), 1), ((3 * nn + a) * (4 * nn + b), -1)):
                    if 0 <= 2 * ex < LEN:
                        out = out + mono(2 * ex, v)
            return out
        vac, sig, eps = ising(1, 1), ising(1, 2), ising(1, 3)
        ok3 = True
        for d in range(-8, 9):
            for rho, lab in ((1, None), (2, None), (3, None)):
                if (d - 1 - rho) % 2:
                    continue
                if rho == 1:
                    ch, e8 = (vac, d * d) if d % 4 == 0 else (eps, d * d + 4)
                elif rho == 2:
                    ch, e8 = sig, d * d - 1
                else:
                    ch, e8 = (eps, d * d) if d % 4 == 0 else (vac, d * d - 4)
                assert e8 % 8 == 0
                lhs = tr(tr(xi(1, rho, d) * qinf) * qinf)     # (Q)_inf^2 xi = Q^e times the numerator (Q)_inf chi
                ok3 = ok3 and low(lhs) == low(tr(ch * mono(2 * (e8 // 8) + SH)))
        check("4. k = 3, M36 (b): (Q)_inf xi^(1,rho)_d = Q^e chi with chi the vacuum, sigma, epsilon characters of M(3,4) as in the text, |d| <= 8", ok3)
    print("    time so far %.0f s" % (time.time() - T0))
    sys.stdout.flush()
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
