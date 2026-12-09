"""
addendum v198, Theorem 208 from the definitions (adapted from part 5 of psi_star/v151/proof.py).

For k <= KMAX, 1 <= l <= k, 1 <= r <= k+1, beta = 2k+1-2l, (p, P) = (2k+2, 2k+1):

    sum_rho C_{l,rho} N_{r,rho}[V]  =  -1/2 Q^((r-1)/2) N^-_(2k+2-2r, beta),

    N_{r,rho}[V] = sum_kappa Q^(-kappa/2) Y_kappa(r,rho) V_(-kappa) / (Q)_kappa      (Lemma P135 (i) of v151),
    C_{l,rho}    = (-1)^(l-rho) Q^(((l-rho)^2+l-1)/2) N^(k)(rho,2l) / (Q)_inf        (v143).

V_0, V_(-1) from the definition (the double sums script-A_0, script-A_(-1) of v196), the other V_(-kappa) by
Lemma P209 (i) of v196; the cone sums from their definition.  Nothing of Observation M79 is used.

usage: python3 rows.py [KMAX [ORD]]      (default 5 40)
"""
import sys, time
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 40
M = 2 * ORD; SH = 8; LEN = M + SH                      # series in s = Q^(1/2), carried times s^SH
@lru_cache(maxsize=None)
def gb(n, m):
    if n < 0 or m < 0 or m > n: return Z([0])
    if m == 0 or m == n: return Z([1])
    return gb(n - 1, m - 1) + Z([0] * m + [1]) * gb(n - 1, m)
def gbh(n, twice_m):
    return gb(n, twice_m // 2) if twice_m % 2 == 0 else Z([0])
def qm(e, c=1):
    assert e >= 0
    return Z([0] * e + [c])
@lru_cache(maxsize=None)
def Y(k, L, r, rho):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        out = out + qm((k + 1) * j * j - rho * j) * gbh(L, L - r + rho - 2 * (k + 1) * j)
        out = out - qm((k + 1) * j * j + rho * j) * gbh(L, L - r - rho - 2 * (k + 1) * j)
    return out
def tr(p):
    c = p.coeffs()
    return Z(c[:LEN]) if len(c) > LEN else p
def mono(e2, c=1):
    assert e2 >= 0, e2
    return Z([0]) if e2 >= LEN else Z([0] * e2 + [c])
def inQ(p):
    out = [0] * LEN
    for e, v in enumerate(p.coeffs()):
        if v and 2 * e < LEN: out[2 * e] = int(v)
    return Z(out)
def series_inv(p):
    c = [int(v) for v in p.coeffs()] + [0] * LEN
    out = [0] * LEN; out[0] = 1
    nzl = [i for i in range(1, LEN) if c[i]]
    for n in range(1, LEN):
        t = 0
        for i in nzl:
            if i > n: break
            t += c[i] * out[n - i]
        out[n] = -t
    return Z(out)
def numer(k, rho, sig):
    p, pp = k + 1, 2 * k + 1
    out = Z([0])
    for n in range(-16, 17):
        for ex, v in ((n * (p * pp * n + pp * rho - p * sig), 1), ((p * n + rho) * (pp * n + sig), -1)):
            assert ex >= 0
            out = out + mono(2 * ex, v)
    return out
def cone(k, al, be):
    """N^-_(alpha,beta) for (p, P) = (2k+2, 2k+1), as a series in s"""
    p, pp = 2 * k + 2, 2 * k + 1
    out = [0] * LEN
    B = int((8 * p * pp * (ORD + 4)) ** 0.5) + 4 * p * pp
    for nu in range(-B // (2 * pp) - 2, B // (2 * pp) + 3):
        Yv = 2 * pp * nu + be
        for n1 in range(-(abs(Yv) + al) // (2 * p) - 2, (abs(Yv) + al) // (2 * p) + 3):
            Xv = 2 * p * n1 + al
            if abs(Xv) > abs(Yv): continue
            assert abs(Xv) != abs(Yv)
            num = p * Yv * Yv - pp * Xv * Xv + pp * al * al - p * be * be
            assert num % (8 * p * pp) == 0
            e = num // (8 * p * pp)
            assert e >= 0
            if 2 * e < LEN: out[2 * e] += (-1 if (nu + n1) % 2 else 1)
    return Z(out)
# ---- 2 V_0 = script-A_0 and 2 V_(-1) = Q script-A_(-1) from the definition, as series in Q below Q^LQ
LQ = LEN // 2 + 2
def OmegaP(K):
    r = {}
    rng, sg = (range(1, K + 1), 1) if K >= 0 else (range(K + 1, 1), -1)
    for a in rng:
        e = a * (K + 1 - a); r[e] = r.get(e, 0) + sg
    return r
def scriptA(j):
    tails = {}; cur = Z([1])
    for N in range(LQ, -1, -1):
        if 2 * (N + 1) < LQ: cur = Z((cur * (1 - Z([0] * (2 * N + 2) + [1]))).coeffs()[:LQ])
        tails[N] = cur
    out = Z([0])
    for N in range(0, LQ + 1):
        for e, c in OmegaP(2 * N + j).items():
            assert e >= 0
            if e < LQ: out = out + Z([0] * e + [c]) * tails[N]
    return Z(out.coeffs()[:LQ])
KAP = 2 * ORD + 8
V2 = [inQ(scriptA(0)), tr(mono(2) * inQ(scriptA(-1)))]             # 2 V_0, 2 V_(-1)
for kap in range(0, KAP):                                          # 2V_(-kap-2) = (Q^2 + Q^(kap+2)) 2V_(-kap) - 2 Q^(kap+2)
    V2.append(tr((mono(4) + mono(2 * kap + 4)) * V2[kap]) - mono(2 * kap + 4, 2))
qinf = Z([1]); n = 1
while 2 * n < LEN:
    qinf = tr(qinf * (1 - mono(2 * n))); n += 1
iqinf = series_inv(qinf)
ipo = [Z([1])]
for i in range(1, KAP + 1):
    ipo.append(tr(ipo[-1] * series_inv(1 - mono(2 * i))) if 2 * i < LEN else ipo[-1])
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    Nrr = {}
    for r in range(1, k + 2):
        for rho in range(1, k + 1):
            tot = Z([0])                                           # 2 s^SH N_{r,rho}[V]
            for kap in range(0, KAP + 1):
                if (kap - r - rho) % 2: continue
                y = Y(k, kap, r, rho)
                if y != 0:
                    vc = [int(v) for v in V2[kap].coeffs()]
                    assert all(v == 0 for v in vc[:2 * kap][:LEN])  # ord V_(-kappa) >= kappa
                    vsh = Z(vc[kap:]) if len(vc) > kap else Z([0])
                    tot = tot + tr(tr(tr(inQ(y) * vsh) * ipo[kap]) * mono(SH))
            Nrr[(r, rho)] = tot
    for r in range(1, k + 2):
        for l in range(1, k + 1):
            lhs = Z([0])
            for rho in range(1, k + 1):
                e2 = (l - rho) ** 2 + l - 1
                lhs = lhs + (-1 if (l - rho) % 2 else 1) * tr(tr(tr(Nrr[(r, rho)] * numer(k, rho, 2 * l)) * mono(e2)) * iqinf)
            rhs = -tr(cone(k, 2 * k + 2 - 2 * r, 2 * k + 1 - 2 * l) * mono(r - 1 + SH))
            ok = ok and Z(lhs.coeffs()[:M]) == Z(rhs.coeffs()[:M])
            cnt += 1
print("%s  Theorem 208 from the definitions: 2 sum_rho C N_{r,rho}[V] = -Q^((r-1)/2) N^-_(2k+2-2r,beta): k <= %d, all rows r <= k+1, all l: %d identities below Q^%d"
      % ("ok  " if ok else "FAIL", KMAX, cnt, (M - SH) // 2))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", ok)
