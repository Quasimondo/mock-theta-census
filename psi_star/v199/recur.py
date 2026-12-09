"""
addendum v199: the recurrence (R) of v198 for the constant terms y~_kappa = Q^(kappa/2) CT[Theta E H_kappa L~(sz)].

 1  the polynomial identities (P1), (P2) of Lemma P212 and the identity (G4)_i = Delta_i + (Q^(i+1) - Q) Delta_(i-1) of Lemma P213 (sympy)
 2  Lemma P212: x~_(m+2) = Q^(m+2) x~_m - Q x~_(m+1) + 2 Q^(m+2) (Q)_m phi_m(1), x~_m from its definition
 3  Lemma P213: G_(i+2) + (Q + Q^(i+2)) G_(i+1) - Q^(i+2) G_i = 2 Q^(i+2) (Q)_i, G_i = sum_l x~_(i+l)/(Q)_l
 4  Lemma P128 (ii) of v149 for L~: G_i = sum_kappa [i;kappa] (-1)^(i-kappa) Q^((i-kappa)(i-kappa+1)/2) y~_kappa, y~_kappa from the constant terms
 5  Theorem 209: y~_(kappa+2) = (Q^2 + Q^(kappa+2)) y~_kappa + 2 Q^(kappa+2)
 6  the starting values: y~_0 = N^-_(2,1), y~_1 = Q N^-_(0,1) for (p, P) = (4, 3)
 7  sigma*(-q) as the sum over the positive cone (literature), 8  (H2) in explicit form

usage: python3 recur.py [ORD]     (default 80; all series below Q^ORD)
"""
import sys, time
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time(); OK = True
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 80
def report(name, ok):
    global OK
    OK = OK and bool(ok)
    print("%-4s %s" % ("ok" if ok else "FAIL", name)); sys.stdout.flush()
# ---------------------------------------------------------------- 1
try:
    from sympy import symbols, expand
    Q, M, X, G0, G1, G2, G3, qi, P0, P1s = symbols('Q M X G0 G1 G2 G3 qi P0 P1s')
    S = lambda x: 1 + x - M * x * x
    c = (1 - M * X**2) - X**2 * (1 - M * X) * (1 - Q * M * X**2) - Q * M * X**4 * (1 - M * X) * (1 - Q * M * X) * (1 - Q**2 * M * X**2)
    p1 = expand(c - ((1 - X) * S(X) + Q**2 * M**2 * X**5 * (1 - M * X) * S(Q * X)))
    d = (1 - M * X**2) + X**2 * (1 - M * X) * (1 - Q * M * X) * (1 - Q**2 * M * X**2)
    p2 = expand((1 - X) * S(X) - d + 2 * X**2 * (1 - M * X) - Q * M * X**3 * (1 - M * X) * S(Q * X))
    # Delta_i with qi = Q^i, P0 = (Q)_(i-1), (Q)_i = (1 - qi) P0;  G0..G3 = G_(i-1)..G_(i+2)
    Di = G3 + (Q + Q**2 * qi) * G2 - Q**2 * qi * G1 - 2 * Q**2 * qi * (1 - qi) * P0
    Dm = G2 + (Q + Q * qi) * G1 - Q * qi * G0 - 2 * Q * qi * P0
    g4 = G3 + (1 + Q) * Q * qi * G2 + (Q**2 * qi**2 - Q**2 - Q**2 * qi) * G1 + Q**2 * qi * (1 - qi) * G0
    p3 = expand(g4 - (Di + (Q * qi - Q) * Dm))
    report("1  (P1), (P2) of Lemma P212 and (G4)_i = Delta_i + (Q^(i+1) - Q) Delta_(i-1), symbolically", p1 == 0 and p2 == 0 and p3 == 0)
except ImportError:
    print("skip 1  (sympy not installed)")
# ---------------------------------------------------------------- series in Q below Q^ORD
def tr(p):
    c = p.coeffs()
    return Z(c[:ORD]) if len(c) > ORD else p
def qm(e, c=1):
    assert e >= 0
    return Z([0] * e + [c]) if e < ORD else Z([0])
@lru_cache(maxsize=None)
def poch(n):
    return Z([1]) if n == 0 else tr(poch(n - 1) * (1 - qm(n)))
def e_(m, j):                                  # e_{m,j} of Lemma P126 of v149
    if j == 0:
        return Z([2]) if m == 0 else poch(m)
    if m == 0:
        return 1 + qm(j)
    o = Z([1])
    for i in range(j + 1, m + j):
        o = tr(o * (1 - qm(i)))
    return tr(o * (1 - qm(m + 2 * j)))
@lru_cache(maxsize=None)
def gt(n):                                     # gamma~_n
    o = Z([0])
    for b in range(n):
        o = o + qm(b * (2 * n - 1 - b) // 2)
    return o
@lru_cache(maxsize=None)
def xt(m):                                     # x~_m = Q^m sum_j (-1)^j Q^(j(j+1)/2) e_{m,j} gamma~_(m+2j)
    o = Z([0]); j = 0
    while m + j * (j + 1) // 2 < ORD:
        o = o + tr(tr(qm(m + j * (j + 1) // 2, (-1) ** j) * e_(m, j)) * gt(m + 2 * j)); j += 1
    return o
@lru_cache(maxsize=None)
def gb(n, k):
    if k < 0 or k > n: return Z([0])
    if k == 0 or k == n: return Z([1])
    return tr(gb(n - 1, k - 1) + qm(k) * gb(n - 1, k))
def sinv(p):                                   # 1/p, p(0) = 1
    c = [int(v) for v in p.coeffs()] + [0] * ORD
    out = [0] * ORD; out[0] = 1
    for n in range(1, ORD):
        out[n] = -sum(c[i] * out[n - i] for i in range(1, n + 1) if c[i])
    return Z(out)
def phi1(m):                                   # phi_m(1) = sum_j (-1)^j Q^(j(j+1)/2) [m+j; j]
    o = Z([0]); j = 0
    while j * (j + 1) // 2 < ORD:
        o = o + tr(qm(j * (j + 1) // 2, (-1) ** j) * gb(m + j, j)); j += 1
    return o
MM = 14
ok = True
for m in range(0, MM + 1):
    lhs = xt(m + 2)
    rhs = tr(qm(m + 2) * xt(m)) - tr(qm(1) * xt(m + 1)) + 2 * tr(tr(qm(m + 2) * poch(m)) * phi1(m))
    ok = ok and lhs == rhs
report("2  Lemma P212: x~_(m+2) = Q^(m+2) x~_m - Q x~_(m+1) + 2 Q^(m+2) (Q)_m phi_m(1), 0 <= m <= %d, below Q^%d" % (MM, ORD), ok)
ipo = [sinv(poch(l)) for l in range(ORD)]
@lru_cache(maxsize=None)
def G(i):
    o = Z([0])
    for l in range(0, ORD - i):
        o = o + tr(xt(i + l) * ipo[l])
    return o
ok = True
for i in range(0, MM + 1):
    lhs = G(i + 2) + tr((qm(1) + qm(i + 2)) * G(i + 1)) - tr(qm(i + 2) * G(i))
    ok = ok and lhs == 2 * tr(qm(i + 2) * poch(i))
report("3  Lemma P213: G_(i+2) + (Q + Q^(i+2)) G_(i+1) - Q^(i+2) G_i = 2 Q^(i+2) (Q)_i, 0 <= i <= %d, below Q^%d" % (MM, ORD), ok)
# ---------------------------------------------------------------- constant terms (series in s = Q^(1/2), below s^(2 ORD))
LEN = 2 * ORD
def tau(N):
    if N % 3 == 2: return None
    return (-1 if (N // 3) % 2 else 1, N * (N + 2) // 3)
def theta(N):                                  # CT[Theta E z^N] (Lemma P123 of v148), dict s-exponent -> coefficient
    N = abs(N); r = {}
    for K, sg in ((N, 1), (N - 2, -1)):
        t = tau(K)
        if t: r[t[1]] = r.get(t[1], 0) + sg * t[0]
    return r
def yt(kap):                                   # y~_kappa = s^kappa sum_n gamma~_n s^n sum_m [kappa; m] theta_(n + kappa - 2m), as a series in s
    out = [0] * LEN
    n = 1
    while n + kap < LEN + 2 * kap:
        gcs = [(2 * e, int(v)) for e, v in enumerate(gt_full(n)) if v]
        for mm in range(0, kap + 1):
            bc = [(2 * e, int(v)) for e, v in enumerate(gb_full(kap, mm)) if v]
            for te, tv in theta(n + kap - 2 * mm).items():
                base = kap + n + te
                if base >= LEN: continue
                for ge, gv in gcs:
                    if base + ge >= LEN: break
                    for be, bv in bc:
                        if base + ge + be >= LEN: break
                        out[base + ge + be] += tv * gv * bv
        n += 1
        if n > LEN: break
    assert all(v == 0 for v in out[1::2])
    return Z(out[0::2])
def gt_full(n):
    r = {}
    for b in range(n):
        e = b * (2 * n - 1 - b) // 2
        if 2 * e < LEN: r[e] = r.get(e, 0) + 1
    return [r.get(e, 0) for e in range(max(r) + 1)] if r else [0]
@lru_cache(maxsize=None)
def gb_full(n, k):
    return [int(v) for v in gb(n, k).coeffs()]
KK = 12
Y = [yt(k) for k in range(0, KK + 1)]
ok = True
for i in range(0, KK + 1):
    rhs = Z([0])
    for kap in range(0, i + 1):
        d = i - kap
        rhs = rhs + tr(tr(qm(d * (d + 1) // 2, (-1) ** d) * gb(i, kap)) * Y[kap])
    ok = ok and G(i) == rhs
report("4  G_i = sum_kappa [i;kappa] (-1)^(i-kappa) Q^((i-kappa)(i-kappa+1)/2) y~_kappa (Lemma P128 (ii) of v149 with L~), 0 <= i <= %d, below Q^%d" % (KK, ORD), ok)
ok = all(Y[k + 2] == tr((qm(2) + qm(k + 2)) * Y[k]) + qm(k + 2, 2) for k in range(0, KK - 1))
report("5  Theorem 209: y~_(kappa+2) = (Q^2 + Q^(kappa+2)) y~_kappa + 2 Q^(kappa+2), 0 <= kappa <= %d, below Q^%d" % (KK - 2, ORD), ok)
def cone(al, be):                              # N^-_(alpha,beta) for (p, P) = (4, 3)
    p, pp = 4, 3
    out = [0] * ORD
    B = int((8 * p * pp * ORD) ** 0.5) // 6 + 12
    for nu in range(-B, B + 1):
        Yv = 2 * pp * nu + be
        for n1 in range(-B, B + 1):
            Xv = 2 * p * n1 + al
            if abs(Xv) < abs(Yv):
                num = p * Yv * Yv - pp * Xv * Xv + pp * al * al - p * be * be
                assert num % (8 * p * pp) == 0
                e = num // (8 * p * pp)
                if 0 <= e < ORD: out[e] += (-1 if (nu + n1) % 2 else 1)
    return Z(out)
report("6  y~_0 = N^-_(2,1) and y~_1 = Q N^-_(0,1) for (p, P) = (4, 3), below Q^%d" % ORD, Y[0] == cone(2, 1) and Y[1] == tr(qm(1) * cone(0, 1)))
# sigma*(q) = -2 sum_(n>=0) q^(n+1) (q^2;q^2)_n;  the positive-cone sum of the same lattice (Bringmann, Lovejoy, Rolen, Proposition 3.2 at k = 1)
ss = Z([0]); pr = Z([1]); n = 0
while n + 1 < ORD:
    ss = ss - 2 * tr(qm(n + 1) * pr); n += 1
    pr = tr(pr * (1 - qm(2 * n))) if 2 * n < ORD else pr
ssm = Z([(-1) ** e * int(v) for e, v in enumerate(ss.coeffs())])            # sigma*(-q)
hs = [0] * ORD
for n in range(1, ORD):
    for nu in range(-n, n):
        e = 2 * n * n - nu * (3 * nu + 1) // 2
        if 0 <= e < ORD: hs[e] += 2 * (-1) ** (n + nu)
report("7  sigma*(-q) = 2 sum_(n>=1, -n<=nu<n) (-1)^(n+nu) q^(2n^2 - nu(3nu+1)/2) (the positive cone; literature), below q^%d" % ORD, ssm == Z(hs))
h2 = [0] * ORD
for nu in range(-ORD, ORD):
    for n in range(-ORD, ORD):
        if abs(8 * n + 2) < abs(6 * nu + 1):
            e = nu * (3 * nu + 1) // 2 - n * (2 * n + 1)
            if 0 <= e < ORD: h2[e] += (-1) ** (nu + n)
report("8  (H2) in explicit form: sum_(|8n+2| < |6nu+1|) (-1)^(nu+n) Q^(nu(3nu+1)/2 - n(2n+1)) = sigma*(Q^2), below Q^%d" % ORD,
       all(h2[e] == (int(ss.coeffs()[e // 2]) if e % 2 == 0 and e // 2 < len(ss.coeffs()) else 0) for e in range(ORD)))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", OK)
