"""
addendum v205: the homogeneous solutions of the lattice relation of the second family in closed form
(Observation M81 of v203 is proved).

 1  Lemma P226 (connection formula), as an identity of the coefficients of t^N, N <= 10, at rational Q and beta:
      (beta t z)_inf (beta t/z)_inf / ((t z)_inf (t/z)_inf)
        = sum_kappa H_kappa(z)/(Q)_kappa t^kappa sum_k (-beta)^k Q^(k(k-1)/2) (beta;Q)_(kappa+k) t^(2k)/(Q)_k
 2  the same, symbolically in Q, beta, z for N <= 4; and the identity of the step of its proof
 3  Lebesgue's identity sum_k Q^(k(k+1)/2) (a;Q)_k/(Q)_k = (aQ;Q^2)_inf (-Q;Q)_inf for a = -Q^kappa and four numbers a
 4  CT[Theta H_kappa H_lambda] = 2 (Q)_kappa delta, kappa, lambda <= 6
 5  Theorem 215: h_kappa = Q^(kappa/2) CT[Theta E H_kappa sum_n s^(n^2) z^n] (from the definition, as in v203)
      = 2 (Q^2;Q^2)_inf Q^kappa (-1;Q)_kappa (-Q^(kappa+1);Q^2)_inf, kappa <= 8; h_0 = 2 (-Q;-Q)_inf, h_1 = 4Q (Q^4;Q^4)_inf
 6  Corollary 68: the row sums of h (notation of rows.py of v198) are unary theta series:
      sum_rho C_{l,rho} N_{r,rho}[h] = sum_{n in Z} Q^(n^2/2) (b_beta(n+r-1) - b_beta(n-r-1)),  k <= KMAX

usage: python3 hom.py [KMAX [ORD]]      (default 4 30)
"""
import sys, time
from fractions import Fraction as Fr
from functools import lru_cache
import sympy as sp
from flint import fmpz_poly as Z
T0 = time.time(); ALL = []
def report(name, ok):
    ALL.append(bool(ok)); print("%-4s %s" % ("ok" if ok else "FAIL", name)); sys.stdout.flush()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 30

# ---------------------------------------------------------------- 1, 2
def po(a, Q, n):
    r = Q**0                                                           # 1 in the arithmetic of Q (Fraction or sympy)
    for i in range(n): r = r * (1 - a * Q**i)
    return r
def gbv(n, k, Q):
    if k < 0 or k > n: return 0
    return po(Q**(n - k + 1), Q, k) / po(Q, Q, k)
def lhs_coeff(N, Q, be):
    """coefficient of t^N of the left side: {power of z: value}"""
    A = [sum((-be)**a * Q**(a * (a - 1) // 2) / (po(Q, Q, a) * po(Q, Q, m - a)) for a in range(m + 1)) for m in range(N + 1)]
    return {m - (N - m): A[m] * A[N - m] for m in range(N + 1)}
def rhs_coeff(N, Q, be):
    out = {}
    for k in range(N // 2 + 1):
        kap = N - 2 * k
        c = (-be)**k * Q**(k * (k - 1) // 2) * po(be, Q, kap + k) / (po(Q, Q, k) * po(Q, Q, kap))
        for i in range(kap + 1):
            out[kap - 2 * i] = out.get(kap - 2 * i, 0) + c * gbv(kap, i, Q)
    return out
ok = True
for Qv, bv in ((Fr(2, 7), Fr(-1)), (Fr(2, 7), Fr(3, 5)), (Fr(-3, 4), Fr(7, 2)), (Fr(5, 3), Fr(-2, 9))):
    for N in range(0, 11):
        L, R = lhs_coeff(N, Qv, bv), rhs_coeff(N, Qv, bv)
        ok = ok and all(L.get(e, 0) == R.get(e, 0) for e in set(L) | set(R))
report("1  Lemma P226: the coefficients of t^N z^e of both sides agree, N <= 10, at four rational points (Q, beta), exactly", ok)
Qs, bs, Us, Ks = sp.symbols('Q beta U K')
ok = True
for N in range(0, 5):
    L, R = lhs_coeff(N, Qs, bs), rhs_coeff(N, Qs, bs)
    ok = ok and all(sp.cancel(L.get(e, 0) - R.get(e, 0)) == 0 for e in set(L) | set(R))
report("2a Lemma P226 symbolically in Q, beta: N <= 4", ok)
step = Ks * (1 - bs * Us * Ks) - bs * (1 - Ks) - bs * (1 - Us) * Ks + (1 - Ks) * (1 - bs * Us * Ks) - (1 - bs)
report("2b the step of the proof: K(1 - bUK) - b(1 - K) - b(1 - U)K + (1 - K)(1 - bUK) = 1 - b  (U = Q^kappa, K = Q^k)", sp.expand(step) == 0)
# the step written out with the coefficients A(kappa, k; beta)
def Acoef(kap, k, be):
    if k < 0 or kap < 0: return sp.Integer(0)
    return (-be)**k * Qs**(k * (k - 1) // 2) * po(be, Qs, kap + k) / po(Qs, Qs, k)
ok = True
for kap in range(0, 5):
    for k in range(0, 5):
        d = Acoef(kap, k, bs) - (Acoef(kap, k, Qs * bs) + bs**2 * Acoef(kap, k - 1, Qs * bs) - bs * (1 - Qs**kap) * Acoef(kap - 1, k, Qs * bs) - bs * Acoef(kap + 1, k - 1, Qs * bs))
        ok = ok and sp.cancel(d) == 0
report("2c A(kappa,k;b) = A(kappa,k;Qb) + b^2 A(kappa,k-1;Qb) - b(1-Q^kappa) A(kappa-1,k;Qb) - b A(kappa+1,k-1;Qb), kappa, k <= 4", ok)

# ---------------------------------------------------------------- series in Q below Q^LQ (flint)
LQ = 2 * ORD + 20
def trq(p):
    c = p.coeffs()
    return Z(c[:LQ]) if len(c) > LQ else p
def mq(e, c=1): return Z([0]) if e >= LQ else Z([0] * e + [c])
def inv(p):
    c = [int(v) for v in p.coeffs()] + [0] * LQ
    assert c[0] in (1, -1)
    out = [0] * LQ; out[0] = c[0]
    nz = [i for i in range(1, LQ) if c[i]]
    for n in range(1, LQ):
        t = 0
        for i in nz:
            if i > n: break
            t += c[i] * out[n - i]
        out[n] = -t * c[0]
    return Z(out)
def poq(a_e, a_c, step, n):
    """(a_c Q^a_e; Q^step)_n, n finite or None for infinity"""
    r = Z([1]); i = 0
    while (n is None or i < n) and a_e + step * i < LQ:
        r = trq(r * (1 - mq(a_e + step * i, a_c))); i += 1
    return r
# ---------------------------------------------------------------- 3
ok = True
mQinf = poq(1, -1, 1, None)
for a_e, a_c in [(kap, -1) for kap in range(0, 13)] + [(0, 2), (0, -3), (0, 5), (1, 1)]:
    tot = Z([0]); k = 0; num = Z([1]); den = Z([1])
    while k * (k + 1) // 2 < LQ:
        tot = tot + trq(trq(num * inv(den)) * mq(k * (k + 1) // 2))
        num = trq(num * (1 - mq(a_e + k, a_c))); den = trq(den * (1 - mq(k + 1))); k += 1
    ok = ok and trq(tot) == trq(poq(a_e + 1, a_c, 2, None) * mQinf)
report("3  Lebesgue's identity for a = -Q^kappa (kappa <= 12) and a = 2, -3, 5, Q, below Q^%d" % LQ, ok)

# ---------------------------------------------------------------- 4: orthogonality, from Lemma P126 (i) of v149
@lru_cache(maxsize=None)
def gb(n, m):
    if n < 0 or m < 0 or m > n: return Z([0])
    if m == 0 or m == n: return Z([1])
    return gb(n - 1, m - 1) + Z([0] * m + [1]) * gb(n - 1, m)
def thcoef(twok):
    """coefficient of z^(2k) in Theta: (-1)^k Q^(k(k-1)/2) (1 + Q^k); 0 for odd powers"""
    if twok % 2: return Z([0])
    k = abs(twok // 2)
    return (mq(k * (k - 1) // 2) + mq(k * (k + 1) // 2)) * (-1 if k % 2 else 1)
ok = True
for kap in range(0, 7):
    for lam in range(0, 7):
        tot = Z([0])
        for i in range(kap + 1):
            for j in range(lam + 1):
                tot = tot + trq(gb(kap, i) * gb(lam, j)) * thcoef(-(kap - 2 * i + lam - 2 * j))
        want = 2 * poq(1, 1, 1, kap) if kap == lam else Z([0])
        ok = ok and trq(tot) == trq(want)
report("4  CT[Theta H_kappa H_lambda] = 2 (Q)_kappa delta, kappa, lambda <= 6 (Q-series below Q^%d)" % LQ, ok)

# ---------------------------------------------------------------- 5: Theorem 215
LEN = 2 * LQ
def tau(N):
    if N % 3 == 2: return None
    return (-1 if (N // 3) % 2 else 1, N * (N + 2) // 3)
def theta(N):                                                          # CT[Theta E z^N] (Lemma P123 of v148), {s-exponent: coefficient}
    N = abs(N); r = {}
    for K, sg in ((N, 1), (N - 2, -1)):
        t = tau(K)
        if t: r[t[1]] = r.get(t[1], 0) + sg * t[0]
    return r
def hom_def(kap):                                                      # Q^(kappa/2) CT[Theta E H_kappa sum_n s^(n^2) z^n], series in Q
    out = [0] * LEN
    R = int(LEN ** 0.5) + 2
    for n in range(-R, R + 1):
        for mm in range(kap + 1):
            g = [int(c) for c in gb(kap, mm).coeffs()]
            for te, tv in theta(n + kap - 2 * mm).items():
                for be, bv in enumerate(g):
                    e = kap + n * n + te + 2 * be
                    if bv and e < LEN: out[e] += tv * bv
    assert all(c == 0 for c in out[1::2])
    return Z(out[0::2])
def hom_closed(kap):
    return trq(trq(trq(2 * poq(2, 1, 2, None) * mq(kap)) * poq(0, -1, 1, kap)) * poq(kap + 1, -1, 2, None))
HD = [hom_def(k) for k in range(0, 9)]
ok = all(trq(HD[k]) == hom_closed(k) for k in range(0, 9))
report("5a Theorem 215: h_kappa from the definition = 2 (Q^2;Q^2)_inf Q^kappa (-1;Q)_kappa (-Q^(kappa+1);Q^2)_inf, kappa <= 8, below Q^%d" % LQ, ok)
eu_minus = Z([1]); n = 1                                               # (-Q;-Q)_inf = prod (1 - (-Q)^n)
while n < LQ:
    eu_minus = trq(eu_minus * (1 - mq(n, -1 if n % 2 else 1))); n += 1
report("5b h_0 = 2 (-Q;-Q)_inf and h_1 = 4 Q (Q^4;Q^4)_inf", hom_closed(0) == trq(2 * eu_minus) and hom_closed(1) == trq(4 * mq(1) * poq(4, 1, 4, None)))
report("5c h_(kappa+2) = (Q^2 + Q^(kappa+2)) h_kappa for the closed form, kappa <= 40",
       all(hom_closed(k + 2) == trq((mq(2) + mq(k + 2)) * hom_closed(k)) for k in range(0, 41)))

# ---------------------------------------------------------------- 6: Corollary 68 (series in s, as rows.py of v198)
M = 2 * ORD; SH = 8; LS = M + SH
def trs(p):
    c = p.coeffs()
    return Z(c[:LS]) if len(c) > LS else p
def ms(e2, c=1):
    assert e2 >= 0
    return Z([0]) if e2 >= LS else Z([0] * e2 + [c])
def inQ(p):
    out = [0] * LS
    for e, v in enumerate(p.coeffs()):
        if v and 2 * e < LS: out[2 * e] = int(v)
    return Z(out)
def gbh(n, twice_m):
    return gb(n, twice_m // 2) if twice_m % 2 == 0 else Z([0])
@lru_cache(maxsize=None)
def Y(k, L, r, rho):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        out = out + mq0((k + 1) * j * j - rho * j) * gbh(L, L - r + rho - 2 * (k + 1) * j)
        out = out - mq0((k + 1) * j * j + rho * j) * gbh(L, L - r - rho - 2 * (k + 1) * j)
    return out
def mq0(e):
    assert e >= 0
    return Z([0] * e + [1])
def series_inv_s(p):
    c = [int(v) for v in p.coeffs()] + [0] * LS
    out = [0] * LS; out[0] = 1
    nz = [i for i in range(1, LS) if c[i]]
    for n in range(1, LS):
        t = 0
        for i in nz:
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
            out = out + ms(2 * ex, v)
    return out
KAP = 2 * ORD + 8
qinf = Z([1]); n = 1
while 2 * n < LS:
    qinf = trs(qinf * (1 - ms(2 * n))); n += 1
iqinf = series_inv_s(qinf)
ipo = [Z([1])]
for i in range(1, KAP + 1):
    ipo.append(trs(ipo[-1] * series_inv_s(1 - ms(2 * i))) if 2 * i < LS else ipo[-1])
Hs = [inQ(hom_closed(k)) for k in range(0, KAP + 1)]                   # h_kappa as series in s
def theta_row(k, l, r):
    """s^SH sum_n s^(n^2) (b_beta(n+r-1) - b_beta(n-r-1)), b_beta(m) = eps (-1)^t Q^((M^2-l^2)/(2P)+(l-1)/2) for M = m+1 = P t + eps l"""
    P = 2 * k + 1; out = [0] * LS
    T = int((LS) ** 0.5) + 6
    for t in range(-T, T + 1):
        for eps in (1, -1):
            Mv = P * t + eps * l
            eb = (Mv * Mv - l * l) // P + l - 1                        # exponent of s
            for shift, sg in ((r, 1), (-r, -1)):                       # M = n + r  or  M = n - r
                n = Mv - shift
                e = n * n + eb + SH
                if e < LS: out[e] += sg * eps * (-1 if t % 2 else 1)
    return Z(out)
ok, cnt, nonzero = True, 0, 0
for k in range(1, KMAX + 1):
    Nrr = {}
    for r in range(1, k + 2):
        for rho in range(1, k + 1):
            tot = Z([0])                                               # s^SH N_{r,rho}[h]
            for kap in range(0, KAP + 1):
                if (kap - r - rho) % 2: continue
                y = Y(k, kap, r, rho)
                if y != 0:
                    vc = [int(v) for v in Hs[kap].coeffs()]
                    assert all(v == 0 for v in vc[:2 * kap][:LS])      # ord h_kappa >= kappa
                    vsh = Z(vc[kap:]) if len(vc) > kap else Z([0])
                    tot = tot + trs(trs(trs(inQ(y) * vsh) * ipo[kap]) * ms(SH))
            Nrr[(r, rho)] = tot
    for r in range(1, k + 2):
        for l in range(1, k + 1):
            lhs = Z([0])
            for rho in range(1, k + 1):
                e2 = (l - rho) ** 2 + l - 1
                lhs = lhs + (-1 if (l - rho) % 2 else 1) * trs(trs(trs(Nrr[(r, rho)] * numer(k, rho, 2 * l)) * ms(e2)) * iqinf)
            rhs = theta_row(k, l, r)
            ok = ok and Z(lhs.coeffs()[:M]) == Z(rhs.coeffs()[:M])
            cnt += 1; nonzero += any(int(c) for c in rhs.coeffs()[:M])
report("6  Corollary 68: sum_rho C N_{r,rho}[h] = sum_n Q^(n^2/2) (b_beta(n+r-1) - b_beta(n-r-1)): k <= %d, rows r <= k+1, all l: %d identities below Q^%d (%d of the theta series are not zero there)" % (KMAX, cnt, (M - SH) // 2, nonzero), ok)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
