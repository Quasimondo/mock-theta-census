#!/usr/bin/env python3
"""Addendum v151: the steps of the proof of Theorem 146, each checked separately (exact arithmetic, python-flint).

Notation: s = Q^(1/2); [L; m] Gaussian binomials in Q (0 unless m is an integer with 0 <= m <= L);
X_L(r, s) = X^(k)_L(r, s) the finitized characters of M(k, k+1):
    X_L(r,s) = sum_j ( Q^(j(k(k+1)j+(k+1)r-ks)) [L; (L-r+s)/2-(k+1)j] - Q^((kj+r)((k+1)j+s)) [L; (L-r-s)/2-(k+1)j] );
Y_L(r, rho) = sum_j ( Q^((k+1)j^2-rho j) [L; (L-r+rho)/2-(k+1)j] - Q^((k+1)j^2+rho j) [L; (L-r-rho)/2-(k+1)j] );
Theta(z) = sum_c (-1)^c Q^(c(c-1)/2) (1+Q^c) z^(2c);  H_L(z) = sum_m [L; m] z^(L-2m);  mu(N, L) = CT[Theta z^N H_L];
vartheta_rho(z) = sum_j Q^((k+1)j^2-rho j) z^(rho-2(k+1)j);  G_{r,rho} = (z^-r - z^r)(vartheta_rho - vartheta_{-rho});
N^(k)(rho, sigma) = sum_n ( Q^(n(pp'n+p'rho-p sigma)) - Q^((pn+rho)(p'n+sigma)) ), p = k+1, p' = 2k+1;
C_{l,rho} = (-1)^(l-rho) Q^(((l-rho)^2+l-1)/2) N^(k)(rho, 2l)/(Q)_inf;  J(z) = sum_n (-1)^n Q^(n^2/2) z^n;
P = 2k+1, beta = P-2l, b_beta(m) = (-1)^floor(m/P) Q^(m(m+2)/(2P)+((P-2)^2-beta^2)/(8P)) if m+1 = +-l mod P, else 0;
B_beta(z) = sum_m b_beta(m) z^(-m).

1. Lemma P135 (i):   Q^((L^2-(rho-r)^2)/4) X_L(r, rho)(1/Q) = Y_L(r, rho), as polynomials;
                     Lemma P135 (iv): ord Y_L(r, rho) >= (L - |r| - 5k - 2)/2 (the observed order is printed).
2. Lemma P135 (ii):  mu(N, L) = 0 for |N| < L, mu(+-L, L) = (Q)_L (L >= 1), mu(0,0) = 2; (Q)_L divides mu(N, L);
                     sum_L [L; (L+t)/2] mu(N, L)/(Q)_L = [t = N] + [t = -N], as polynomials.
3. Lemma P135 (iii): sum_L Y_L(r, rho) mu(N, L)/(Q)_L = coefficient of z^N in G_{r,rho}, as polynomials.
4. Lemma P136:       sum_rho (-1)^(l-rho) Q^(((l-rho)^2+l-1)/2) N^(k)(rho, 2l) (vartheta_rho - vartheta_{-rho}) = -z^-1 J(z) B_beta(z),
                     coefficient by coefficient, as power series in s.
5. Theorem 146 from the definitions: sum_rho C_{l,rho} N_{r,rho} = -Q^((r-1)/2) N^-_{(2k+3-2r, 2k+1-2l)},
   N_{r,rho} = sum_kappa Q^(-kappa/2) Y_kappa(r,rho) u_{-kappa}/(Q)_kappa from the lattice values (the recurrence, from the cone sums of k = 1),
   the right side from the cone sums of k.
Arguments: [KMAX] [ORD]  (default 6 40).
"""
import sys, time
from fractions import Fraction as Fr
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 40
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-150s %s" % (name, "ok" if cond else "FAIL"))
    sys.stdout.flush()
@lru_cache(maxsize=None)
def gb(n, m):
    """[n; m] as a polynomial in Q"""
    if n < 0 or m < 0 or m > n:
        return Z([0])
    if m == 0 or m == n:
        return Z([1])
    return gb(n - 1, m - 1) + Z([0] * m + [1]) * gb(n - 1, m)
def gbh(n, twice_m):
    """[n; m] with m = twice_m/2; 0 if m is not an integer"""
    return gb(n, twice_m // 2) if twice_m % 2 == 0 else Z([0])
def qm(e, c=1):
    assert e >= 0
    return Z([0] * e + [c])
@lru_cache(maxsize=None)
def poch(n):
    out = Z([1])
    for i in range(1, n + 1):
        out = out * (1 - qm(i))
    return out
def Xdict(k, L, r, s):
    """X_L(r,s) as {exponent: coefficient}; exponents may be negative for general r"""
    d = {}
    J = (L + abs(r) + abs(s)) // (k + 1) + 3
    for j in range(-J, J + 1):
        for e0, tm, sg in ((j * (k * (k + 1) * j + (k + 1) * r - k * s), L - r + s - 2 * (k + 1) * j, 1),
                           ((k * j + r) * ((k + 1) * j + s), L - r - s - 2 * (k + 1) * j, -1)):
            for e, v in enumerate(gbh(L, tm).coeffs()):
                if v:
                    d[e0 + e] = d.get(e0 + e, 0) + sg * int(v)
    return {e: v for e, v in d.items() if v}
@lru_cache(maxsize=None)
def Y(k, L, r, rho):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        out = out + qm((k + 1) * j * j - rho * j) * gbh(L, L - r + rho - 2 * (k + 1) * j)
        out = out - qm((k + 1) * j * j + rho * j) * gbh(L, L - r - rho - 2 * (k + 1) * j)
    return out
# ---------------------------------------------------------------- 1
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for L in range(0, 25):
        for r in range(-1, k + 3):
            for rho in range(1, k + 1):
                X = Xdict(k, L, r, rho)
                e4 = L * L - (rho - r) ** 2
                lhs = {}
                for e, v in X.items():
                    assert e4 % 4 == 0
                    lhs[e4 // 4 - e] = v
                rhs = {e: int(v) for e, v in enumerate(Y(k, L, r, rho).coeffs()) if v}
                ok = ok and lhs == rhs
                cnt += 1
check("1. Lemma P135 (i): Q^((L^2-(rho-r)^2)/4) X_L(r,rho)(1/Q) = Y_L(r,rho): k <= %d, L <= 24, -1 <= r <= k+2, all rho: %d polynomials" % (KMAX, cnt), ok)
def ordp(p):
    for i, v in enumerate(p.coeffs()):
        if v:
            return i
    return 10 ** 9
ok, cnt, obs = True, 0, {}
for k in range(1, KMAX + 1):
    for L in range(0, 61):
        for r in range(-1, k + 3):
            for rho in range(1, k + 1):
                if (L - r - rho) % 2:
                    continue
                o = ordp(Y(k, L, r, rho))
                ok = ok and 2 * o >= L - abs(r) - 5 * k - 2
                cnt += 1
                if L in (59, 60) and 1 <= r <= k + 1:
                    obs[k] = min(obs.get(k, 10 ** 9), o)
check("   Lemma P135 (iv): ord Y_L(r,rho) >= (L - |r| - 5k - 2)/2: k <= %d, L <= 60: %d polynomials" % (KMAX, cnt), ok)
print("     observed: min ord Y_L(r,rho) over 1 <= r <= k+1, rho, L = 59, 60:  " + ",  ".join("k = %d: %s" % (k, "0 polynomial" if v == 10 ** 9 else v) for k, v in sorted(obs.items())))
# ---------------------------------------------------------------- 2
def thc(e):
    """coefficient of z^e in Theta"""
    if e % 2:
        return Z([0])
    c = e // 2
    return (-1 if c % 2 else 1) * (qm(c * (c - 1) // 2) + qm(c * (c + 1) // 2))
@lru_cache(maxsize=None)
def mu(N, L):
    out = Z([0])
    for m in range(L + 1):
        out = out + gb(L, m) * thc(-(N + L - 2 * m))
    return out
@lru_cache(maxsize=None)
def muq(N, L):
    """mu(N, L)/(Q)_L, exact"""
    q, rem = divmod(mu(N, L), poch(L))
    assert rem == 0
    return q
NM = 40
ok1 = all(mu(N, L) == 0 for L in range(0, NM + 6) for N in range(-L + 1, L))
ok2 = mu(0, 0) == 2 and all(mu(L, L) == poch(L) and mu(-L, L) == poch(L) for L in range(1, NM + 6))
ok3 = all(mu(N, L) == mu(-N, L) for L in range(0, 30) for N in range(0, NM + 1))
check("2. Lemma P135 (ii): mu(N,L) = 0 for |N| < L; mu(+-L,L) = (Q)_L, mu(0,0) = 2; mu(N,L) = mu(-N,L): L <= %d" % (NM + 5), ok1 and ok2 and ok3)
ok, cnt = True, 0
for N in range(-NM, NM + 1):
    for t in range(-NM - 4, NM + 5):
        tot = Z([0])
        for L in range(0, abs(N) + 1):
            if (L + t) % 2 == 0 and (L - N) % 2 == 0:
                tot = tot + gb(L, (L + t) // 2) * muq(N, L)
        ok = ok and tot == (1 if t == N else 0) + (1 if t == -N else 0)
        cnt += 1
check("   sum_L [L; (L+t)/2] mu(N,L)/(Q)_L = [t = N] + [t = -N]: |N| <= %d, |t| <= %d: %d polynomial identities (the divisions are exact)" % (NM, NM + 4, cnt), ok)
# ---------------------------------------------------------------- 3
def Gcoef(k, r, rho, N):
    """coefficient of z^N in (z^-r - z^r)(vartheta_rho - vartheta_{-rho})"""
    out = Z([0])
    for j in range(-(abs(N) + abs(r) + k + 2), abs(N) + abs(r) + k + 3):
        for e, d, sg in (((k + 1) * j * j - rho * j, rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, -rho - 2 * (k + 1) * j, -1)):
            if d - r == N:
                out = out + qm(e, sg)
            if d + r == N:
                out = out - qm(e, sg)
    return out
ok, cnt, nz = True, 0, 0
for k in range(1, KMAX + 1):
    for r in range(-1, k + 3):
        for rho in range(1, k + 1):
            for N in range(-NM, NM + 1):
                tot = Z([0])
                for L in range(0, abs(N) + 1):
                    if (L - N) % 2 == 0:
                        tot = tot + Y(k, L, r, rho) * muq(N, L)
                g = Gcoef(k, r, rho, N)
                ok = ok and tot == g and g == Gcoef(k, r, rho, -N)
                cnt += 1
                nz += 1 if g != 0 else 0
check("3. Lemma P135 (iii): sum_L Y_L(r,rho) mu(N,L)/(Q)_L = [z^N] (z^-r - z^r)(vartheta_rho - vartheta_-rho): k <= %d, -1 <= r <= k+2, |N| <= %d: %d cases, %d nonzero"
      % (KMAX, NM, cnt, nz), ok)
print("    time so far %.0f s" % (time.time() - T0))
# ---------------------------------------------------------------- 4   (series in s, below s^M4)
M4 = 2 * 120
def sm(e2, c=1):
    assert e2 >= 0, e2
    if e2 >= M4:
        return Z([0])
    return Z([0] * e2 + [c])
def tr4(p):
    c = p.coeffs()
    return Z(c[:M4]) if len(c) > M4 else p
def numer(k, rho, sig):
    p, pp = k + 1, 2 * k + 1
    out = Z([0])
    for n in range(-16, 17):
        for ex, v in ((n * (p * pp * n + pp * rho - p * sig), 1), ((p * n + rho) * (pp * n + sig), -1)):
            assert ex >= 0
            out = out + sm(2 * ex, v)
    return out
def bbeta(P, be, m):
    """b_beta(m) as (sign, exponent) or None, from the definition"""
    if (m + 1) % P not in ((P - be) // 2 % P, (-(P - be) // 2) % P):
        return None
    return (-1 if (m // P) % 2 else 1, Fr(m * (m + 2), 2 * P) + Fr((P - 2) ** 2 - be * be, 8 * P))
K4 = max(KMAX, 10)
DM = 60
ok, cnt, nz = True, 0, 0
for k in range(1, K4 + 1):
    P = 2 * k + 1
    for l in range(1, k + 1):
        be = P - 2 * l
        nums = {rho: numer(k, rho, 2 * l) for rho in range(1, k + 1)}
        for d in range(-DM, DM + 1):
            # left side: coefficient of z^d
            lhs = Z([0])
            for rho in range(1, k + 1):
                for j in range(-(DM // (2 * k + 2)) - 2, DM // (2 * k + 2) + 3):
                    for e, dd, sg in (((k + 1) * j * j - rho * j, rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, -rho - 2 * (k + 1) * j, -1)):
                        if dd == d:
                            lhs = lhs + (-1 if (l - rho) % 2 else 1) * sg * tr4(nums[rho] * sm(2 * e + (l - rho) ** 2 + l - 1))
            # right side: - coefficient of z^(d+1) in J(z) B(z): n - m = d + 1
            rhs = Z([0])
            for n in range(-24, 25):
                t = bbeta(P, be, n - d - 1)
                if t is not None:
                    e2 = 2 * t[1] + n * n
                    assert e2.denominator == 1
                    rhs = rhs - sm(int(e2), (-1 if n % 2 else 1) * t[0])
            ok = ok and lhs == rhs
            cnt += 1
            nz += 1 if rhs != 0 else 0
check("4. Lemma P136: sum_rho (+-) Q^(..) N^(k)(rho,2l) (vartheta_rho - vartheta_-rho) = -z^-1 J B_beta: k <= %d, all l, |d| <= %d: %d coefficients, %d nonzero, below Q^%d"
      % (K4, DM, cnt, nz, M4 // 2), ok)
print("    time so far %.0f s" % (time.time() - T0))
# ---------------------------------------------------------------- 5   (series in s, carried times s^SH)
M = 2 * ORD
SH = 8
LEN = M + SH
def tr(p):
    c = p.coeffs()
    return Z(c[:LEN]) if len(c) > LEN else p
def mono(e2, c=1):
    assert e2 >= 0, e2
    if e2 >= LEN:
        return Z([0])
    return Z([0] * e2 + [c])
def inQ(p):
    """a polynomial in Q as a series in s"""
    out = [0] * LEN
    for e, v in enumerate(p.coeffs()):
        if v and 2 * e < LEN:
            out[2 * e] = int(v)
    return Z(out)
def series_inv(p):
    c = [int(v) for v in p.coeffs()] + [0] * LEN
    out = [0] * LEN
    out[0] = 1
    nzl = [i for i in range(1, LEN) if c[i]]
    for n in range(1, LEN):
        t = 0
        for i in nzl:
            if i > n:
                break
            t += c[i] * out[n - i]
        out[n] = -t
    return Z(out)
def cone2(k, al, be):
    """2 N^-_{(alpha,beta)} for the parameter k, as a series in s (the exponents are integers in Q)"""
    p, pp = 2 * k + 3, 2 * k + 1
    out = [0] * LEN
    B = int((8 * p * pp * (ORD + 4)) ** 0.5) + 4 * p * pp
    for nu in range(-B // (2 * pp) - 2, B // (2 * pp) + 3):
        Yv = 2 * pp * nu + be
        for n1 in range(-(abs(Yv) + al) // (2 * p) - 2, (abs(Yv) + al) // (2 * p) + 3):
            Xv = 2 * p * n1 + al
            if abs(Xv) > abs(Yv):
                continue
            num = p * Yv * Yv - pp * Xv * Xv + pp * al * al - p * be * be
            assert num % (8 * p * pp) == 0
            e = num // (8 * p * pp)
            assert e >= 0
            if 2 * e < LEN:
                out[2 * e] += (1 if abs(Xv) == abs(Yv) else 2) * (-1 if (nu + n1) % 2 else 1)
    return Z(out)
P1x2, P3x2 = cone2(1, 3, 1), cone2(1, 1, 1)
KAP = 2 * ORD + 8                                            # the kappa-th term of N_{r,rho} has order >= kappa/2 (Theorem 141 (b))
u2 = [-P1x2, -tr(mono(2) * P3x2)]                            # 2 u_0, 2 u_{-1}
for kap in range(0, KAP):
    u2.append(tr(mono(2 * (kap + 2)) * (u2[kap] - 2)) + tr(mono(2) * u2[kap + 1]))
qinf = Z([1])
n = 1
while 2 * n < LEN:
    qinf = tr(qinf * (1 - mono(2 * n)))
    n += 1
iqinf = series_inv(qinf)
ipo = [Z([1])]
for i in range(1, KAP + 1):
    ipo.append(tr(ipo[-1] * series_inv(1 - mono(2 * i))) if 2 * i < LEN else ipo[-1])
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    Nrr = {}
    for r in range(1, k + 2):
        for rho in range(1, k + 1):
            tot = Z([0])                                     # 2 s^SH N_{r,rho}
            for kap in range(0, KAP + 1):
                if (kap - r - rho) % 2:
                    continue
                y = Y(k, kap, r, rho)
                if y != 0:
                    # Q^(-kappa/2) Y u / (Q)_kappa: u has order >= kappa, so divide u by s^kappa first
                    uc = [int(v) for v in u2[kap].coeffs()]
                    assert all(v == 0 for v in uc[:2 * kap][:LEN])
                    ush = Z(uc[kap:]) if len(uc) > kap else Z([0])
                    tot = tot + tr(tr(tr(inQ(y) * ush) * ipo[kap]) * mono(SH))
            Nrr[(r, rho)] = tot
    for r in range(1, k + 2):
        for l in range(1, k + 1):
            lhs = Z([0])
            for rho in range(1, k + 1):
                e2 = (l - rho) ** 2 + l - 1
                lhs = lhs + (-1 if (l - rho) % 2 else 1) * tr(tr(tr(Nrr[(r, rho)] * numer(k, rho, 2 * l)) * mono(e2)) * iqinf)
            rhs = -tr(cone2(k, 2 * k + 3 - 2 * r, 2 * k + 1 - 2 * l) * mono(r - 1 + SH))
            ok = ok and Z(lhs.coeffs()[:M]) == Z(rhs.coeffs()[:M])
            cnt += 1
check("5. Theorem 146 from the definitions (lattice values by the recurrence, cone sums): k <= %d, all rows r <= k+1, all l: %d identities below Q^%d"
      % (KMAX, cnt, (M - SH) // 2), ok)
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
