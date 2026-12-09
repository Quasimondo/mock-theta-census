"""
addendum v200: the constant terms y~_kappa of v198 at large kappa, and the proof of (H), Observation M79 and Observation M78.

 1  Lemma P214 (i): sum_b Q^b/((Q)_b (Q)_(b+i)) = (1/(Q)_inf^2) sum_j (-1)^j Q^(j(j+1)/2 + j i)
 2  Lemma P214 (ii), (iii): phi(N) = N + R + O(Q^N), psi(N) = R + O(Q^(N+2)); R = sum_i Q^(i(i+1)/2)/(1-Q^i)
 3  R = D(Q) - D(Q^2) (Sylvester);  sum_i [1 - (Q^i)_inf] = D(Q);  sum_j (-1)^j j Q^(j(j+1)/2)/(Q)_j = -(Q)_inf D(Q)
 4  Lemma P215: (Q)_inf^2 Q^(-kappa) y~_kappa = sum_j (-1)^j Q^(j(j+1)/2) e_(kappa,j) (phi(kappa+2j) + psi(kappa+2j)),
    y~_kappa from the constant terms
 5  Theorem 210: Q^(-kappa) y~_kappa = kappa - 2 D(Q^2) + O(Q^kappa)
 6  the lattice values: -script-A_(-kappa) = kappa - 2 D(Q^2) + O(Q^(kappa-1)), script-A from its definition
 7  Theorem 211: y~_kappa = -Q^kappa script-A_(-kappa) = -2 V_(-kappa)  (Observation M79 of v198)
 8  (H): N^-_(2,1) = sigma*(Q^2), N^-_(0,1) = sigma(-Q) for (p, P) = (4, 3), sigma and sigma* from their q-series

usage: python3 limit.py [ORD [KMAX]]     (default 60 12; all series below Q^ORD)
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
    c = p.coeffs()
    for e, v in enumerate(c):
        if v: return e
    return ORD
@lru_cache(maxsize=None)
def poch(n):
    return Z([1]) if n == 0 else tr(poch(n - 1) * (1 - qm(n)))
QINF = poch(ORD); IQINF = sinv(QINF)
ipo = [sinv(poch(l)) for l in range(ORD + 1)]
@lru_cache(maxsize=None)
def gt(n):                                     # gamma~_n
    o = Z([0])
    for b in range(n):
        o = o + qm(b * (2 * n - 1 - b) // 2)
    return o
@lru_cache(maxsize=None)
def S(i):                                      # S(i) = sum_j (-1)^j Q^(j(j+1)/2 + j i)
    o = Z([0]); j = 0
    while j * (j + 1) // 2 + j * i < ORD:
        o = o + qm(j * (j + 1) // 2 + j * i, (-1) ** j); j += 1
    return o
def geom(k):                                   # 1/(1 - Q^k)
    return Z([1 if e % k == 0 else 0 for e in range(ORD)])
D1 = Z([0]); D2 = Z([0]); R = Z([0])
for n in range(1, ORD):
    D1 = D1 + tr(qm(n) * geom(n))
    if 2 * n < ORD: D2 = D2 + tr(qm(2 * n) * geom(2 * n))
    if n * (n + 1) // 2 < ORD: R = R + tr(qm(n * (n + 1) // 2) * geom(n))
# ---------------------------------------------------------------- 1
ok = True
for i in range(0, 11):
    lhs = Z([0])
    for b in range(ORD):
        lhs = lhs + tr(tr(qm(b) * ipo[b]) * ipo[min(b + i, ORD)])
    ok = ok and lhs == tr(tr(S(i) * IQINF) * IQINF)
report("1  Lemma P214 (i): sum_b Q^b/((Q)_b (Q)_(b+i)) = S(i)/(Q)_inf^2, 0 <= i <= 10, below Q^%d" % ORD, ok)
# ---------------------------------------------------------------- 2
def phi(N):
    o = Z([0])
    for n in range(1, N + 1):
        o = o + tr(gt(n) * S(N - n))
    for d in range(1, ORD):
        o = o + tr(tr(qm(d) * gt(N + d)) * S(d))
    return o
def psi(N):
    o = Z([0])
    for n in range(1, ORD):
        o = o + tr(tr(qm(n) * gt(n)) * S(N + n))
    return o
ok = True; mo1 = []; mo2 = []
for N in range(1, 25):
    a = order(phi(N) - N - R) - N; ok = ok and a >= 0; mo1.append(a)
for N in range(0, 25):
    a = order(psi(N) - R) - (N + 2); ok = ok and a >= 0; mo2.append(a)
report("2  Lemma P214 (ii), (iii): phi(N) - N - R = O(Q^N), 1 <= N <= 24; psi(N) - R = O(Q^(N+2)), 0 <= N <= 24 (below Q^%d; least order minus bound: %d, %d)"
       % (ORD, min(mo1), min(mo2)), ok)
# ---------------------------------------------------------------- 3
T = Z([0])
for i in range(1, ORD):
    pr = Z([1])
    for l in range(i, ORD): pr = tr(pr * (1 - qm(l)))
    T = T + (1 - pr)
J = Z([0]); j = 1
while j * (j + 1) // 2 < ORD:
    J = J + tr(qm(j * (j + 1) // 2, (-1) ** j * j) * ipo[j]); j += 1
report("3  R = D(Q) - D(Q^2);  sum_i [1 - (Q^i)_inf] = D(Q);  sum_j (-1)^j j Q^(j(j+1)/2)/(Q)_j = -(Q)_inf D(Q), below Q^%d" % ORD,
       R == D1 - D2 and T == D1 and J == -tr(QINF * D1))
# ---------------------------------------------------------------- constant terms (as in psi_star/v199/recur.py)
LEN = 2 * ORD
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
def yt(kap):                                   # y~_kappa = s^kappa sum_n gamma~_n s^n sum_m [kappa; m] theta_(n + kappa - 2m)
    out = [0] * LEN
    for n in range(1, LEN + 1):
        gcs = [(2 * e, int(v)) for e, v in enumerate(gt(n).coeffs()) if v]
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
def down(p, k):
    c = [int(v) for v in p.coeffs()]
    assert all(v == 0 for v in c[:k])
    return Z(c[k:])
def e_(m, j):                                  # e_{m,j}, m >= 1
    if j == 0: return poch(m)
    o = Z([1])
    for i in range(j + 1, m + j):
        o = tr(o * (1 - qm(i)))
    return tr(o * (1 - qm(m + 2 * j)))
Y = [yt(k) for k in range(0, KMAX + 1)]
ETA = [down(Y[k], k) for k in range(0, KMAX + 1)]          # Q^(-kappa) y~_kappa, exact below Q^(ORD - kappa)
ok = True
for kap in range(1, KMAX + 1):
    rhs = Z([0]); j = 0
    while j * (j + 1) // 2 < ORD:
        rhs = rhs + tr(tr(qm(j * (j + 1) // 2, (-1) ** j) * e_(kap, j)) * (phi(kap + 2 * j) + psi(kap + 2 * j))); j += 1
    lhs = tr(tr(QINF * QINF) * ETA[kap])
    ok = ok and Z(lhs.coeffs()[:ORD - kap]) == Z(rhs.coeffs()[:ORD - kap])
report("4  Lemma P215: (Q)_inf^2 Q^(-kappa) y~_kappa = sum_j (-1)^j Q^(j(j+1)/2) e_(kappa,j) (phi(kappa+2j) + psi(kappa+2j)), 1 <= kappa <= %d, below Q^%d"
       % (KMAX, ORD - KMAX), ok)
ok = True; mo = []
for kap in range(1, KMAX + 1):
    dlt = Z((ETA[kap] - kap + 2 * D2).coeffs()[:ORD - kap])
    a = order(dlt) - kap; mo.append(a); ok = ok and a >= 0
report("5  Theorem 210: Q^(-kappa) y~_kappa - kappa + 2 D(Q^2) = O(Q^kappa), 1 <= kappa <= %d (below Q^%d; least order minus bound: %d)" % (KMAX, ORD - KMAX, min(mo)), ok)
# ---------------------------------------------------------------- the lattice values from the definition
def OmegaP(K):
    r = {}
    rng, sg = (range(1, K + 1), 1) if K >= 0 else (range(K + 1, 1), -1)
    for a in rng:
        e = a * (K + 1 - a); r[e] = r.get(e, 0) + sg
    return r
tails = {}; cur = Z([1])
for N in range(ORD + KMAX, -1, -1):
    if 2 * (N + 1) < ORD: cur = tr(cur * (1 - qm(2 * N + 2)))
    tails[N] = cur
def scriptA(j):                                # sum_N (Q^(2N+2);Q^2)_inf Omega'(2N+j); for j <= 0 a Laurent series times Q^(-shift)
    out = {}
    for N in range(0, ORD + KMAX + 1):
        for e, c in OmegaP(2 * N + j).items():
            for i, v in enumerate(tails[N].coeffs()):
                if v and e + i < ORD: out[e + i] = out.get(e + i, 0) + c * int(v)
    assert all(e >= 0 for e, v in out.items() if v)
    return Z([out.get(e, 0) for e in range(ORD)])
AS = [scriptA(-k) for k in range(0, KMAX + 1)]
ok = True; mo = []
for kap in range(1, KMAX + 1):
    a = order(-AS[kap] - kap + 2 * D2) - (kap - 1); mo.append(a); ok = ok and a >= 0
report("6  -script-A_(-kappa) - kappa + 2 D(Q^2) = O(Q^(kappa-1)), 1 <= kappa <= %d (least order minus bound: %d)" % (KMAX, min(mo)), ok)
ok = all(Z(ETA[k].coeffs()[:ORD - k]) == Z((-AS[k]).coeffs()[:ORD - k]) for k in range(0, KMAX + 1))
report("7  Theorem 211: Q^(-kappa) y~_kappa = -script-A_(-kappa), 0 <= kappa <= %d, below Q^%d (script-A from its definition)" % (KMAX, ORD - KMAX), ok)
# ---------------------------------------------------------------- 8
def cone(al, be):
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
sg = Z([0]); den = Z([1]); n = 0                # sigma(q) = sum q^(n(n+1)/2)/(-q;q)_n
while n * (n + 1) // 2 < ORD:
    sg = sg + tr(qm(n * (n + 1) // 2) * sinv(den)); n += 1
    den = tr(den * (1 + qm(n)))
ss = Z([0]); pr = Z([1]); n = 0                 # sigma*(q) = -2 sum q^(n+1) (q^2;q^2)_n
while n + 1 < ORD:
    ss = ss - 2 * tr(qm(n + 1) * pr); n += 1
    pr = tr(pr * (1 - qm(2 * n))) if 2 * n < ORD else pr
sgm = Z([(-1) ** e * int(v) for e, v in enumerate(sg.coeffs())])
ss2 = Z([int(ss.coeffs()[e // 2]) if e % 2 == 0 and e // 2 < len(ss.coeffs()) else 0 for e in range(ORD)])
report("8  (H): N^-_(2,1) = sigma*(Q^2) and N^-_(0,1) = sigma(-Q) for (p, P) = (4, 3), below Q^%d" % ORD, cone(2, 1) == ss2 and cone(0, 1) == sgm)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", OK)
