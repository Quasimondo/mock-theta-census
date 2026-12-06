#!/usr/bin/env python3
"""Addendum v153: the series A_alpha, every k (Theorem 148). Each step of the proof on its own; exact arithmetic.

Notation of v151, v152: s = Q^(1/2); H_kappa, U_c, Theta, E, gamma_n, b_beta(m), C_{l,rho}, Y_kappa(r, rho);
vartheta_rho(z) = sum_j Q^((k+1)j^2 - rho j) z^(rho - 2(k+1)j);  T H_lambda = s^(-lambda-1) H_{lambda+1};
m_j(x') = phi_{2j+3}(x')/x' at q = 1/Q (m_-1 = 1);  rho' = k+1-rho;
w_c(n) = s^(-k-1) sum_{i=0}^{c} ( s^(c-2i) b_beta(n+k-c+2i) - s^(2i-c) b_beta(n-k-2-c+2i) );
calU(a) = sum_{n>=1} gamma_n s^(n-a) b_beta(n+a),  calW(a) = calU(a) - Q^(-a-1) calU(-a-2).

1. Lemma P141: H_kappa(z/s) - H_kappa(sz) = (z - 1/z) s^-kappa (1 - Q^kappa) H_{kappa-1};
   2 CT[Theta z^N T H_lambda] = (s^-N - s^N) CT[Theta U_{N-1} H_lambda]   (U_{-n-1} = -U_{n-1}).
2. Lemma P142: (a) s^-rho (vartheta_{k+1-rho} - vartheta_{-(k+1-rho)})(z) = -z^-(k+1) (vartheta_rho - vartheta_-rho)(z/s);
   (b) (1/2) sum_rho C_{l,rho} s^-rho sum_i E_i (s^-(n+i) - s^(n+i)) CT[U_{n+i-1} G_{c+1,rho'}] = w_c(n), as series.
3. Lemma P143: calW(k+1+t) = calW(k-t) + 2([l >= k-t+1] + [l >= k-t]) for 0 <= t <= k-1; calW(a) = 2 N^-_{(2k+1-2a, beta)} for 0 <= a <= k;
   w_c(0) = 2 s^-1 [c >= k-l].
4. Lemma P144: m_n(x' = 1/Q) = Q^(n+1) gamma_{n+1} - Q^n gamma_n; the telescoping step of its proof.
5. Theorem 148 from the definitions: rule(A_alpha) = -s sum_rho C_{l,rho} M^3_rho[phi_alpha] = N^-_{(alpha,beta)} - sum_{i=1}^{d-1} Q^(i(d-i)), d = (alpha-beta)/2
   (lattice values of all indices by the three-term relation from the cone sums of k = 1; cone sums of k).
Arguments: [KMAX] [ORD]  (default 4 30).
"""
import sys, time
from fractions import Fraction as Fr
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 30
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-150s %s" % (name, "ok" if cond else "FAIL"))
    sys.stdout.flush()
# ---- exact Laurent polynomials in s (dicts) and polynomials in z or x with such coefficients
def add(a, b, c=1):
    r = dict(a)
    for e, v in b.items():
        r[e] = r.get(e, 0) + c * v
        if r[e] == 0:
            del r[e]
    return r
def mul(a, b):
    r = {}
    for e, v in a.items():
        for f, w in b.items():
            r[e + f] = r.get(e + f, 0) + v * w
    return {e: v for e, v in r.items() if v}
def mono(e2, c=1):
    return {e2: c}
ONE = {0: 1}
def padd(a, b, c=ONE):
    r = dict(a)
    for e, v in b.items():
        r[e] = add(r.get(e, {}), mul(c, v))
        if not r[e]:
            del r[e]
    return r
def pmul(a, b):
    r = {}
    for e, c in a.items():
        for f, d in b.items():
            r[e + f] = add(r.get(e + f, {}), mul(c, d))
    return {e: c for e, c in r.items() if c}
def pshift(a, n):
    return {e + n: v for e, v in a.items()}
def dil(a, n2):                          # F(s^n2 z)
    return {e: mul(mono(n2 * e), v) for e, v in a.items()}
def ev(a, n):                            # value at x = Q^n
    r = {}
    for e, v in a.items():
        r = add(r, mul(mono(2 * n * e), v))
    return r
@lru_cache(maxsize=None)
def gb(n, m):
    if n < 0 or m < 0 or m > n:
        return {}
    if m == 0 or m == n:
        return ONE
    return add(gb(n - 1, m - 1), mul(mono(2 * m), gb(n - 1, m)))
def inv(a):
    return {-e: v for e, v in a.items()}
def gam(n):
    r = {}
    for j in range(n):
        r = add(r, mono(2 * j * (n - 1 - j)))
    return r
def H(kap):
    return {kap - 2 * m: gb(kap, m) for m in range(kap + 1)} if kap >= 0 else {}
def U(c):
    if c >= 0:
        return {c - 2 * i: ONE for i in range(c + 1)}
    return {e: {0: -1} for e in U(-c - 2)} if c <= -2 else {}
def thc(e):
    if e % 2:
        return {}
    c = e // 2
    return mul(add(mono(c * (c - 1)), mono(c * (c + 1))), {0: -1 if c % 2 else 1})
def CTtheta(p):
    r = {}
    for e, c in p.items():
        r = add(r, mul(c, thc(-e)))
    return r
# ---------------------------------------------------------------- 1
ok = True
for kap in range(0, 17):
    lhs = padd(dil(H(kap), -1), dil(H(kap), 1), {0: -1})
    rhs = pmul({1: ONE, -1: {0: -1}}, {e: mul(mul(mono(-kap), add(ONE, mono(2 * kap), -1)), c) for e, c in H(kap - 1).items()})
    ok = ok and lhs == {e: c for e, c in rhs.items() if c}
check("1. Lemma P141 (i): H_kappa(z/s) - H_kappa(sz) = (z - 1/z) s^-kappa (1 - Q^kappa) H_{kappa-1}: kappa <= 16", ok)
ok, cnt = True, 0
for lam in range(0, 11):
    for N in range(-12, 13):
        lhs = mul(mono(-lam - 1, 2), CTtheta(pshift(H(lam + 1), N)))
        rhs = mul(add(mono(-N), mono(N), -1), CTtheta(pmul(U(N - 1), H(lam))))
        ok = ok and lhs == rhs
        cnt += 1
check("   Lemma P141 (ii): 2 CT[Theta z^N T H_lambda] = (s^-N - s^N) CT[Theta U_{N-1} H_lambda]: lambda <= 10, |N| <= 12: %d identities" % cnt, ok)
# ---------------------------------------------------------------- 2a
def vth(k, rho, DM):
    """vartheta_rho - vartheta_-rho as {d: {exponent in s: coefficient}}"""
    out = {}
    for j in range(-DM, DM + 1):
        for e, d, sg in (((k + 1) * j * j - rho * j, rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, -rho - 2 * (k + 1) * j, -1)):
            if abs(d) <= DM:
                out[d] = add(out.get(d, {}), mono(2 * e, sg))
    return out
ok, cnt = True, 0
DM = 60
for k in range(1, 7):
    for rho in range(1, k + 1):
        lhs = {d: mul(mono(-rho), c) for d, c in vth(k, k + 1 - rho, DM + 2 * k + 4).items()}
        base = vth(k, rho, DM + 2 * k + 4)
        rhs = {d - (k + 1): mul(mono(-d, -1), c) for d, c in base.items()}
        for d in range(-DM, DM + 1):
            ok = ok and lhs.get(d, {}) == rhs.get(d, {})
            cnt += 1
check("2. Lemma P142 (a): s^-rho (vartheta_{k+1-rho} - vartheta_-(k+1-rho))(z) = -z^-(k+1) (vartheta_rho - vartheta_-rho)(z/s): k <= 6, |d| <= %d" % DM, ok)
# ---- series in s: value = s^(-off) * poly, truncated below s^TR
TR = 2 * ORD + 4 * KMAX + 32            # negative shifts up to s^-(4k+2) occur in calW
class Ser:
    __slots__ = ("p", "o")
    def __init__(self, p, o=0):
        c = p.coeffs()
        n = TR + o
        self.p = Z(c[:n]) if len(c) > n else p
        self.o = o
    def __mul__(self, other):
        return Ser(self.p * other.p, self.o + other.o)
    def __add__(self, other):
        o = max(self.o, other.o)
        return Ser(self.p * Z([0] * (o - self.o) + [1]) + other.p * Z([0] * (o - other.o) + [1]), o)
    def __neg__(self):
        return Ser(-self.p, self.o)
    def __sub__(self, other):
        return self + (-other)
    def low(self, n2):
        """coefficients of s^e for e < n2, as a dict"""
        return {i - self.o: int(v) for i, v in enumerate(self.p.coeffs()) if v and i - self.o < n2}
def sm(e2, c=1):
    if e2 >= 0:
        return Ser(Z([0] * e2 + [c]) if e2 < TR else Z([0]), 0)
    return Ser(Z([c]), -e2)
def fromdict(d):
    out = Ser(Z([0]))
    for e, c in d.items():
        out = out + sm(e, c)
    return out
SZERO = Ser(Z([0]))
def series_inv(p, n):
    c = [int(x) for x in p.coeffs()] + [0] * n
    out = [0] * n
    out[0] = 1
    nz = [i for i in range(1, n) if c[i]]
    for m in range(1, n):
        t = 0
        for i in nz:
            if i > m:
                break
            t += c[i] * out[m - i]
        out[m] = -t
    return Z(out)
LEN = TR + 64
qinf = Z([1])
n = 1
while 2 * n < LEN:
    qinf = qinf * (1 - Z([0] * (2 * n) + [1]))
    qinf = Z(qinf.coeffs()[:LEN])
    n += 1
IQINF = Ser(series_inv(qinf, LEN))
_ipo = {0: Z([1])}
def ipo(n):
    if n not in _ipo:
        _ipo[n] = Z((ipo(n - 1) * series_inv(1 - Z([0] * (2 * n) + [1]), LEN)).coeffs()[:LEN]) if 2 * n < LEN else ipo(n - 1)
    return _ipo[n]
@lru_cache(maxsize=None)
def Ecoef(i):
    """E_i = sum_{a-b=i} s^(a+b)/((Q)_a (Q)_b)"""
    i = abs(i)
    out = Z([0])
    b = 0
    while 2 * b + i < LEN:
        out = out + Z((Z([0] * (2 * b + i) + [1]) * ipo(b + i) * ipo(b)).coeffs()[:LEN])
        b += 1
    return Ser(out)
def numer(k, rho, sig):
    p, pp = k + 1, 2 * k + 1
    out = Z([0])
    for nn in range(-16, 17):
        for ex, c in ((nn * (p * pp * nn + pp * rho - p * sig), 1), ((p * nn + rho) * (pp * nn + sig), -1)):
            if 2 * ex < LEN:
                out = out + Z([0] * (2 * ex) + [c])
    return Ser(out)
def bb(k, l, m):
    """b_beta(m) as {exponent in s: sign} (a monomial) or {}"""
    P = 2 * k + 1
    be = P - 2 * l
    if (m + 1) % P not in (l % P, (-l) % P):
        return {}
    e = Fr(m * (m + 2), 2 * P) + Fr((P - 2) ** 2 - be * be, 8 * P)
    e2 = 2 * e
    assert e2.denominator == 1
    return {int(e2): -1 if (m // P) % 2 else 1}
def wc(k, l, c, n):
    out = {}
    for i in range(c + 1):
        out = add(out, mul(mono(c - 2 * i - k - 1), bb(k, l, n + k - c + 2 * i)))
        out = add(out, mul(mono(2 * i - c - k - 1, -1), bb(k, l, n - k - 2 - c + 2 * i)))
    return out
# ---------------------------------------------------------------- 2b
K2 = min(KMAX, 4)
CUT = 2 * min(ORD, 20)
ok, cnt, nzc = True, 0, 0
for k in range(2, K2 + 1):
    DMX = int((4 * (k + 1) * (ORD + 12)) ** 0.5) + 3 * k + 8
    for l in range(1, k + 1):
        for c in range(0, k):
            hp = {}
            for rho in range(1, k + 1):
                hp[rho] = pmul(U(c), vth(k, k + 1 - rho, DMX + c + 2))       # coefficients h'(m) of U_c (vartheta_rho' - vartheta_-rho')
            for n in range(0, 7):
                tot = SZERO
                for rho in range(1, k + 1):
                    inner = SZERO
                    for i in range(-DMX - n, DMX - n + 1):
                        h = hp[rho].get(n + i, {})
                        if h:
                            inner = inner + Ecoef(i) * fromdict(mul(add(mono(-(n + i)), mono(n + i), -1), h))
                    tot = tot + sm((l - rho) ** 2 + l - 1 - rho, -1 if (l - rho) % 2 else 1) * numer(k, rho, 2 * l) * IQINF * inner
                want = {e: v for e, v in wc(k, l, c, n).items() if e < CUT}
                ok = ok and tot.low(CUT) == want
                cnt += 1
                nzc += 1 if want else 0
check("   Lemma P142 (b): the sum over rho and i against w_c(n): 2 <= k <= %d, all l, c < k, 0 <= n <= 6: %d series (%d nonzero), below Q^%d" % (K2, cnt, nzc, CUT // 2), ok)
print("    time so far %.0f s" % (time.time() - T0))
# ---------------------------------------------------------------- 3
def gamS(n):
    return fromdict(gam(n))
def cone2(k, al, be):
    p, pp = 2 * k + 3, 2 * k + 1
    out = [0] * LEN
    B = int((8 * p * pp * (LEN // 2 + 4)) ** 0.5) + 4 * p * pp
    for nu in range(-B // (2 * pp) - 2, B // (2 * pp) + 3):
        Yv = 2 * pp * nu + be
        for n1 in range(-(abs(Yv) + abs(al)) // (2 * p) - 2, (abs(Yv) + abs(al)) // (2 * p) + 3):
            Xv = 2 * p * n1 + al
            if abs(Xv) > abs(Yv):
                continue
            num = p * Yv * Yv - pp * Xv * Xv + pp * al * al - p * be * be
            assert num % (8 * p * pp) == 0
            e = num // (8 * p * pp)
            if 0 <= 2 * e < LEN:
                out[2 * e] += (1 if abs(Xv) == abs(Yv) else 2) * (-1 if (nu + n1) % 2 else 1)
    return Ser(Z(out))
def calU(k, l, a):
    out = SZERO
    for n in range(1, 2 * LEN):
        b = bb(k, l, n + a)
        if b:
            (e, sg), = b.items()
            if e + n - a < TR:
                out = out + gamS(n) * sm(e + n - a, sg)
        if n - a > TR and n > 4 * (2 * k + 1):
            break
    return out
def calW(k, l, a):
    return calU(k, l, a) - sm(-2 * (a + 1)) * calU(k, l, -a - 2)
C3 = 2 * ORD
ok, ok0, okw, cnt = True, True, True, 0
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        W = {a: calW(k, l, a) for a in range(0, 2 * k + 1)}
        for a in range(0, k + 1):
            ok0 = ok0 and W[a].low(C3) == cone2(k, 2 * k + 1 - 2 * a, 2 * k + 1 - 2 * l).low(C3)
        for t in range(0, k):
            d = (W[k + 1 + t] - W[k - t]).low(C3)
            want = 2 * ((1 if l >= k - t + 1 else 0) + (1 if l >= k - t else 0))
            ok = ok and d == ({0: want} if want else {})
            cnt += 1
        for c in range(0, k):
            okw = okw and wc(k, l, c, 0) == ({-1: 2} if c >= k - l else {})
check("3. Lemma P143: calW(a) = 2 N^-_{(2k+1-2a,beta)} (0 <= a <= k); calW(k+1+t) - calW(k-t) = 2([l >= k-t+1] + [l >= k-t]): 2 <= k <= %d: %d series below Q^%d; w_c(0)"
      % (KMAX, cnt, C3 // 2), ok and ok0 and okw)
# ---------------------------------------------------------------- 4
@lru_cache(maxsize=None)
def mA(j):
    """m_j as a Laurent polynomial in x' """
    if j < 0:
        return {0: ONE}
    out = {1: ONE}
    for i in range(j + 1):
        c = mul(mono(2 * (i + 1) * (j - i)), inv(gb(j + i + 2, 2 * i + 2)))
        p = {0: ONE}
        for t in range(0, i + 1):
            p = padd(p, pshift(p, 1), mono(-2 * t, -1))
        out = padd(out, pshift(p, -i), c)
    return pshift(out, -1)
ok = all(ev(mA(nn), -1) == add(mul(mono(2 * (nn + 1)), gam(nn + 1)), mul(mono(2 * nn), gam(nn)), -1) for nn in range(0, 14))
def qp(e):
    return mono(-2 * e)
def lin(e):
    return {0: ONE, 1: mul(qp(e), {0: -1})}
def An(nn):
    return {0: add(ONE, qp(nn), -1), 1: mul(qp(-1), {0: -1}), 2: qp(nn - 1)}
okt = True
for nn in range(1, 9):
    lhs = padd(pmul({0: add(ONE, qp(nn), -1)}, lin(0)), pshift(pmul(pmul(lin(-1), lin(nn)), lin(nn + 1)), 1), mul(qp(-nn - 1), {0: -1}))
    rhs = padd(pmul(An(nn), pmul(lin(-nn - 1), lin(nn + 1))), pshift(An(nn + 1), 1), mul(add(ONE, qp(nn), -1), {0: -1}))
    okt = okt and lhs == rhs
check("4. Lemma P144: m_n(1/Q) = Q^(n+1) gamma_{n+1} - Q^n gamma_n (n < 14); the telescoping step, n <= 8, as polynomial identities in w", ok and okt)
# ---------------------------------------------------------------- 5
@lru_cache(maxsize=None)
def gbZ(n, m):
    if n < 0 or m < 0 or m > n:
        return Z([0])
    if m == 0 or m == n:
        return Z([1])
    return gbZ(n - 1, m - 1) + Z([0] * m + [1]) * gbZ(n - 1, m)
@lru_cache(maxsize=None)
def Y(k, L, r, rho):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        for e, tm, sg in (((k + 1) * j * j - rho * j, L - r + rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, L - r - rho - 2 * (k + 1) * j, -1)):
            if tm % 2 == 0:
                out = out + sg * Z([0] * e + [1]) * gbZ(L, tm // 2)
    return out
def inQ(p):
    out = [0] * LEN
    for e, x in enumerate(p.coeffs()):
        if x and 2 * e < LEN:
            out[2 * e] = int(x)
    return Ser(Z(out))
KAP = 2 * ORD + 5 * KMAX + 24            # ord Y_kappa(1, rho) >= (kappa - 5k - 3)/2 (Lemma P135 (iv)); the other factors have order >= 0
u2 = {0: -cone2(1, 3, 1), -1: -(sm(2) * cone2(1, 1, 1))}
TWO = Ser(Z([2]))
for kap in range(0, KAP + KMAX + 4):
    u2[-kap - 2] = sm(2 * (kap + 2)) * (u2[-kap] - TWO) + sm(2) * u2[-kap - 1]
for j in range(1, KMAX + 3):
    u2[j] = TWO - sm(2 * (j - 1)) * u2[j - 1] + sm(2 * (j - 2)) * u2[j - 2]
C5 = 2 * ORD
ok, cnt, npol = True, 0, 0
for k in range(2, KMAX + 1):
    for al in range(1, 2 * k + 2, 2):
        j = (al - 3) // 2
        phi = pshift(mA(j), 1)                       # phi~_alpha(x') = x' m_j(x')
        M3 = {}
        for rho in range(1, k + 1):
            rp = k + 1 - rho
            tot = SZERO                               # 2 M^3_rho[phi_alpha] = 2 s^-rho sum_kappa Y_kappa(1, rho') Lambda[x'^kappa phi~]/(Q)_kappa
            for kap in range(0, KAP + 1):
                if (kap - 1 - rp) % 2:
                    continue
                y = Y(k, kap, 1, rp)
                if y == 0:
                    continue
                lam = SZERO
                for i, c in phi.items():              # Lambda[x'^e] = Q^-e u_-e
                    lam = lam + fromdict(mul(c, mono(-2 * (kap + i)))) * u2[-kap - i]
                tot = tot + inQ(y) * lam * Ser(ipo(kap))
            M3[rho] = sm(-rho) * tot
        for l in range(1, k + 1):
            be = 2 * k + 1 - 2 * l
            lhs = SZERO
            for rho in range(1, k + 1):
                lhs = lhs + sm((l - rho) ** 2 + l - 1, -1 if (l - rho) % 2 else 1) * numer(k, rho, 2 * l) * IQINF * M3[rho]
            lhs = -(sm(1) * lhs)                      # 2 rule(A_alpha)
            d = (al - be) // 2
            want = cone2(k, al, be)
            if d >= 2:
                pol = {}
                for i in range(1, d):
                    pol = add(pol, mono(2 * i * (d - i), -2))
                want = want + fromdict(pol)
                npol += 1
            ok = ok and lhs.low(C5) == want.low(C5)
            cnt += 1
check("5. Theorem 148 from the definitions: 2 <= k <= %d, all components: %d identities (%d with a polynomial), below Q^%d" % (KMAX, cnt, npol, C5 // 2), ok)
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
