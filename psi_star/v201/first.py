"""
addendum v201: Theorem 103 of v96 (the first family at k = 1) by the method of v200, without the period relations.

 1  Lemma P216: Theta(z) E(z)^2 = (z^-1 - z)(L(sz) - L(s/z)) / (s (Q)_inf)      (Laurent coefficients in z)
 2  Lemma P217 (a): sum_kappa y_kappa/(Q)_kappa = 0 for the constant terms y_kappa = Q^(kappa/2) CT[Theta E H_kappa L(sz)]
 3  Lemma P217 (b): sum_kappa Q^kappa A'_(-kappa)/(Q)_kappa = 0 for the lattice values, from their definition
 4  Lemma P218: phi_L(N) = 2N - 1 + D + O(Q^(N-1)), psi_L(N) = D + O(Q^(N+2)); Theorem 212: Q^(-kappa) y_kappa = 2 kappa - 1 - 2D + O(Q^(kappa-1))
 5  the same size for -A'_(-kappa) (Lemma P207 of v195)
 6  the determinant: H g* - G h* = -1 + O(Q)   (g* = sum Q^kappa g_kappa/(Q)_kappa, h* likewise)
 7  Theorem 213: y_kappa = -Q^kappa A'_(-kappa), both from their definitions
 8  Theorem 103 of v96: P_1 = -A'_0/2, P_3 = -A'_(-1)/2, cone sums of (5, 3) with the weight 1/2 on the edge

usage: python3 first.py [ORD [KMAX]]     (default 60 12; series below Q^ORD)
"""
import sys, time
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time(); OK = True
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 60
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 12
def report(name, ok):
    global OK
    OK = OK and bool(ok)
    print("%-4s %s" % ("ok" if ok else "FAIL", name)); sys.stdout.flush()
def tr(p):
    c = p.coeffs()
    return Z(c[:ORD]) if len(c) > ORD else p
def qm(e, c=1):
    assert e >= 0
    return Z([0] * e + [c]) if e < ORD else Z([0])
def sinv(p):
    c = [int(v) for v in p.coeffs()] + [0] * ORD
    assert c[0] == 1
    out = [0] * ORD; out[0] = 1
    for n in range(1, ORD):
        out[n] = -sum(c[i] * out[n - i] for i in range(1, n + 1) if c[i])
    return Z(out)
def order(p):
    for e, v in enumerate(p.coeffs()):
        if v: return e
    return ORD
def low(p, n):
    return Z(p.coeffs()[:n])
@lru_cache(maxsize=None)
def poch(n):
    return Z([1]) if n == 0 else tr(poch(n - 1) * (1 - qm(n)))
QINF = poch(ORD); IQINF = sinv(QINF)
ipo = [sinv(poch(l)) for l in range(ORD + 2)]
@lru_cache(maxsize=None)
def gam(n):                                    # gamma_n = sum_(b<n) Q^(b(n-1-b))
    o = Z([0])
    for b in range(n):
        o = o + qm(b * (n - 1 - b))
    return o
@lru_cache(maxsize=None)
def S(i):
    o = Z([0]); j = 0
    while j * (j + 1) // 2 + j * i < ORD:
        o = o + qm(j * (j + 1) // 2 + j * i, (-1) ** j); j += 1
    return o
def geom(k):
    return Z([1 if e % k == 0 else 0 for e in range(ORD)])
D1 = Z([0])
for n in range(1, ORD): D1 = D1 + tr(qm(n) * geom(n))
# ---------------------------------------------------------------- 1   (series in s, below s^LEN)
LEN = 2 * ORD
def trs(p):
    c = p.coeffs()
    return Z(c[:LEN]) if len(c) > LEN else p
def sm(e, c=1):
    return Z([0] * e + [c]) if 0 <= e < LEN else Z([0])
def inQ(p):                                    # Q -> s^2
    out = [0] * LEN
    for e, v in enumerate(p.coeffs()):
        if v and 2 * e < LEN: out[2 * e] = int(v)
    return Z(out)
def sinvs(p):
    c = [int(v) for v in p.coeffs()] + [0] * LEN
    out = [0] * LEN; out[0] = 1
    for n in range(1, LEN):
        out[n] = -sum(c[i] * out[n - i] for i in range(1, n + 1) if c[i])
    return Z(out)
qinf_s = Z([1]); n = 1
while 2 * n < LEN:
    qinf_s = trs(qinf_s * (1 - sm(2 * n))); n += 1
iqinf_s = sinvs(qinf_s)
def S_s(i):
    o = Z([0]); j = 0
    while j * (j + 1) + 2 * j * i < LEN:
        o = o + sm(j * (j + 1) + 2 * j * i, (-1) ** j); j += 1
    return o
NN = 14
Ecoef = {i: trs(trs(trs(sm(abs(i)) * S_s(abs(i))) * iqinf_s) * iqinf_s) for i in range(-LEN - NN, LEN + NN + 1)}     # E_i
def E2(N):                                     # coefficient of z^N in E^2
    o = Z([0])
    for i in range(-LEN, LEN + 1):
        if abs(i) + abs(N - i) < LEN:
            o = o + trs(Ecoef[i] * Ecoef[N - i])
    return o
E2c = {N: E2(N) for N in range(-NN - 2 * 12, NN + 2 * 12 + 1)}
def ThE2(N):                                   # Theta = sum_k (-1)^k (Q^(k(k-1)/2) + Q^(k(k+1)/2)) z^(2k)   (Lemma P126 (i) of v149)
    o = Z([0])
    for k in range(-12, 13):
        if (N - 2 * k) in E2c:
            o = o + trs((sm(k * (k - 1), 1 - 2 * (k % 2)) + sm(k * (k + 1), 1 - 2 * (k % 2))) * E2c[N - 2 * k])
    return o
def gam_s(n):
    out = [0] * LEN
    for b in range(n):
        e = 2 * b * (n - 1 - b)
        if e < LEN: out[e] += 1
    return Z(out)
def M(n):                                      # coefficient of z^n in L(sz) - L(s/z)
    if n == 0: return Z([0])
    return (1 if n > 0 else -1) * trs(sm(abs(n)) * gam_s(abs(n)))
ok = True
for N in range(-NN, NN + 1):
    lhs = trs(trs(sm(1) * qinf_s) * ThE2(N))
    rhs = M(N + 1) - M(N - 1)
    ok = ok and Z(lhs.coeffs()[:LEN - 30]) == Z(rhs.coeffs()[:LEN - 30])
report("1  Lemma P216: s (Q)_inf [z^N] Theta E^2 = [z^N] (1/z - z)(L(sz) - L(s/z)), |N| <= %d, below s^%d" % (NN, LEN - 30), ok)
# ---------------------------------------------------------------- constant terms of the first family
@lru_cache(maxsize=None)
def gb(n, k):
    if k < 0 or k > n: return Z([0])
    if k == 0 or k == n: return Z([1])
    return tr(gb(n - 1, k - 1) + qm(k) * gb(n - 1, k))
def tau(N):
    if N % 3 == 2: return None
    return (-1 if (N // 3) % 2 else 1, N * (N + 2) // 3)
def theta(N):
    N = abs(N); r = {}
    for K, sg in ((N, 1), (N - 2, -1)):
        t = tau(K)
        if t: r[t[1]] = r.get(t[1], 0) + sg * t[0]
    return r
def yc(kap):                                   # y_kappa = s^kappa sum_n gamma_n s^n sum_m [kappa; m] theta_(n + kappa - 2m)
    out = [0] * LEN
    for n in range(1, LEN + 1):
        gcs = [(2 * e, int(v)) for e, v in enumerate(gam(n).coeffs()) if v]
        for mm in range(0, kap + 1):
            bc = [(2 * e, int(v)) for e, v in enumerate(gb(kap, mm).coeffs()) if v]
            for te, tv in theta(n + kap - 2 * mm).items():
                base = kap + n + te
                if base >= LEN: continue
                for ge, gv in gcs:
                    if base + ge >= LEN: break
                    for be, bv in bc:
                        if base + ge + be >= LEN: break
                        out[base + ge + be] += tv * gv * bv
    assert all(v == 0 for v in out[1::2])
    return Z(out[0::2])
Y = [yc(k) for k in range(0, KMAX + 1)]
ok = all(Y[k + 2] == tr(qm(k + 2) * (Y[k] + 2)) + tr(qm(1) * Y[k + 1]) for k in range(0, KMAX - 1))
for k in range(KMAX - 1, ORD):                 # beyond KMAX by the recurrence of v149 (checked for kappa <= KMAX - 2 in the line above)
    Y.append(tr(qm(k + 2) * (Y[k] + 2)) + tr(qm(1) * Y[k + 1]))
s2 = Z([0])
for k in range(0, ORD): s2 = s2 + tr(Y[k] * ipo[k])
report("2  Lemma P217 (a): sum_kappa y_kappa/(Q)_kappa = 0 below Q^%d (y_kappa from the constant terms for kappa <= %d, where the recurrence of v149 is checked; by it beyond)" % (ORD, KMAX), ok and s2 == 0)
# ---------------------------------------------------------------- lattice values
def OmegaP(K):
    r = {}
    rng, sg = (range(1, K + 1), 1) if K >= 0 else (range(K + 1, 1), -1)
    for a in rng:
        e = a * (K + 1 - a); r[e] = r.get(e, 0) + sg
    return r
tails = {}; cur = Z([1])
for N in range(ORD + KMAX + 2, -1, -1):
    if N + 1 < ORD: cur = tr(cur * (1 - qm(N + 1)))
    tails[N] = cur
def Ap(j):                                     # A'_j = sum_N (Q^(N+1))_inf Omega'(N + j)
    out = Z([0])
    for N in range(0, ORD + KMAX + 2):
        for e, c in OmegaP(N + j).items():
            assert e >= 0
            if e < ORD: out = out + tr(qm(e, c) * tails[N])
    return out
A = [Ap(-k) for k in range(0, KMAX + 1)]
ok = all(A[k + 2] == tr(qm(k) * A[k]) + A[k + 1] - 2 for k in range(0, KMAX - 1))
for k in range(KMAX - 1, ORD): A.append(tr(qm(k) * A[k]) + A[k + 1] - 2)
s3 = Z([0])
for k in range(0, ORD): s3 = s3 + tr(tr(qm(k) * A[k]) * ipo[k])
report("3  Lemma P217 (b): sum_kappa Q^kappa A'_(-kappa)/(Q)_kappa = 0 below Q^%d (A' from the definition for kappa <= %d; by Lemma P207 (ii) of v195 beyond)" % (ORD, KMAX), ok and s3 == 0)
# ---------------------------------------------------------------- 4, 5
def phi(N):
    o = Z([0])
    for n in range(1, N + 1): o = o + tr(gam(n) * S(N - n))
    for d in range(1, ORD): o = o + tr(tr(qm(d) * gam(N + d)) * S(d))
    return o
def psi(N):
    o = Z([0])
    for n in range(1, ORD): o = o + tr(tr(qm(n) * gam(n)) * S(N + n))
    return o
def down(p, k):
    c = [int(v) for v in p.coeffs()]
    assert all(v == 0 for v in c[:k])
    return Z(c[k:])
ok = True; m1 = []; m2 = []; m3 = []
for N in range(1, 25):
    a = order(phi(N) - (2 * N - 1) - D1) - (N - 1); m1.append(a); ok = ok and a >= 0
for N in range(0, 25):
    a = order(psi(N) - D1) - (N + 2); m2.append(a); ok = ok and a >= 0
for kap in range(1, KMAX + 1):
    eta = down(Y[kap], kap)
    a = order(low(eta - (2 * kap - 1) + 2 * D1, ORD - kap)) - (kap - 1); m3.append(a); ok = ok and a >= 0
report("4  Lemma P218 and Theorem 212: phi_L(N) = 2N - 1 + D + O(Q^(N-1)), psi_L(N) = D + O(Q^(N+2)), N <= 24; Q^(-kappa) y_kappa = 2 kappa - 1 - 2D + O(Q^(kappa-1)), kappa <= %d (least order minus bound: %d, %d, %d)"
       % (KMAX, min(m1), min(m2), min(m3)), ok)
ok = True; m = []
for kap in range(1, KMAX + 1):
    a = order(-A[kap] - (2 * kap - 1) + 2 * D1) - (kap - 1); m.append(a); ok = ok and a >= 0
report("5  -A'_(-kappa) = 2 kappa - 1 - 2D + O(Q^(kappa-1)), kappa <= %d (least order minus bound: %d)" % (KMAX, min(m)), ok)
# ---------------------------------------------------------------- 6
G = Z([0]); H = Z([0]); n = 0
while n * n < ORD:
    G = G + tr(qm(n * n) * ipo[n])
    if n * n + n < ORD: H = H + tr(qm(n * n + n) * ipo[n])
    n += 1
g = [Z([0]), Z([1])]; h = [Z([1]), Z([0])]
for k in range(0, ORD):
    g.append(g[k + 1] + tr(qm(k) * g[k])); h.append(h[k + 1] + tr(qm(k) * h[k]))
gs = Z([0]); hs = Z([0])
for k in range(0, ORD):
    gs = gs + tr(tr(qm(k) * g[k]) * ipo[k]); hs = hs + tr(tr(qm(k) * h[k]) * ipo[k])
det = tr(H * gs) - tr(G * hs)
report("6  the determinant H g* - G h* has constant term -1 (it is %s below Q^%d); g_kappa -> G, h_kappa -> H"
       % ("-1" if det == Z([-1]) else "not -1", ORD), int(det.coeffs()[0]) == -1 and low(g[ORD - 1], ORD // 2) == low(G, ORD // 2) and low(h[ORD - 1], ORD // 2) == low(H, ORD // 2))
# ---------------------------------------------------------------- 7, 8
report("7  Theorem 213: y_kappa = -Q^kappa A'_(-kappa), 0 <= kappa <= %d, below Q^%d (both from their definitions)" % (KMAX, ORD),
       all(Y[k] == -tr(qm(k) * A[k]) for k in range(0, KMAX + 1)))
def cone2(al):                                 # 2 N^-_(alpha,1) for (p, P) = (5, 3), weight 1/2 on the edge
    p, pp, be = 5, 3, 1
    out = [0] * ORD
    B = int((8 * p * pp * ORD) ** 0.5) // 6 + 12
    for nu in range(-B, B + 1):
        Yv = 2 * pp * nu + be
        for n1 in range(-B, B + 1):
            Xv = 2 * p * n1 + al
            if abs(Xv) <= abs(Yv):
                num = p * Yv * Yv - pp * Xv * Xv + pp * al * al - p * be * be
                assert num % (8 * p * pp) == 0
                e = num // (8 * p * pp)
                if 0 <= e < ORD: out[e] += (1 if abs(Xv) == abs(Yv) else 2) * (-1 if (nu + n1) % 2 else 1)
    return Z(out)
report("8  Theorem 103 of v96: 2 P_1 = -A'_0 and 2 P_3 = -A'_(-1) (cone sums of (5, 3) against the double sums), below Q^%d" % ORD,
       cone2(3) == -A[0] and cone2(1) == -A[1])
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", OK)
