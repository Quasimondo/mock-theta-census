#!/usr/bin/env python3
"""Addendum v152: the series B_alpha, every k (Theorem 147). Each step of the proof on its own; exact arithmetic.

Notation: s = Q^(1/2); eta F(x) = F(Qx); V = Laurent polynomials in x over Z[s, 1/s];
D G(x) = G(x) + Q^-1 x (1 - x/Q) G(x/Q)                      (the three-term relation: Lambda[D G] = G(1));
Zop F(x) = s ( (x/Q) F(x) + x^-1 (F(x) - F(Qx)) )            (multiplication by z + 1/z, seen through tau);
tau(H_kappa) = s^-kappa x^kappa;   H_kappa(z) = sum_m [kappa; m] z^(kappa-2m);
psi~_r(x) = psi_r(x) at q = 1/Q, psi_r(x) = sum_{j<r} q^(-j(r-1-j)) [r+j; 2j+1]_q x^-j (qx; q)_j   (Lemma P104 of v128);
gamma_n = sum_{j<n} Q^(j(n-1-j));   U_c(z) = z^c + z^(c-2) + ... + z^-c;
P_r(z) = sum_{m=1}^{r-1} gamma_m s^(1+m-r) U_{r-m-1}(z).

1. Lemma P138 (i): psi~_{r+1}(x) = (1/x + x/Q) psi~_r(x) + (1 - x/Q) psi~_r(x/Q) - psi~_{r-1}(x)/Q, from the closed form;
   (ii): psi~_r(1) = gamma_r;  the two series of the proof of (ii) agree coefficient by coefficient.
2. Lemma P139 (i): [(1/x + x/Q) psi + (1 - x/Q) psi(x/Q)] F - psi (Zop F)/s = D( psi(x) F(Qx)/x ), for Laurent polynomials psi, F;
   (ii): tau((z + 1/z) H_kappa) = Zop tau(H_kappa);  CT[Theta E H_kappa] = 2 s^kappa.
3. Lemma P139 (iii), in the free module over Z[s, 1/s] on 1, v_0, v_-1 (the three-term relation only, any solution):
   s^-kappa Lambda[x^kappa psi~_r] - s^(1-r) M[U_{r-1} H_kappa] = (tau(P_r H_kappa))(x = Q),   M[H_lambda] = s^-lambda v_-lambda.
4. Theorem 147 from the definitions: sum_rho C_{l,rho} M_rho[psi_r] = -N^-_{(2k+3-2r, 2k+1-2l)} + gamma_{r-l}
   (lattice values of all indices by the three-term relation from the cone sums of k = 1; cone sums of k).
5. Lemma P140 (prepared for the series A_alpha), with x' = x/Q, m_j(x') = phi_{2j+3}(x')/x' at q = 1/Q (Lemma P104 of v128):
   (i) m_j = (1/x' + x') m_{j-1} + (1 - x') m_{j-1}(x'/Q) - m_{j-2}, m_{-1} = m_{-2} = 1;
   (ii) in the free module: Lambda[m_j(x') x'^(kappa+1)] - M''[(U_{j+1} - U_j) H_kappa] = sum_{i=-1}^{j-1} m_i(1/Q) Sigma(U_{j-1-i} H_kappa),
        M''[H_lambda] = Q^(-lambda-1) v_{-lambda-1}, Sigma(H_lambda) = 1.
Arguments: [KMAX] [ORD]  (default 5 30).
"""
import sys, time, random
from functools import lru_cache
from flint import fmpz_poly as Z
T0 = time.time()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 30
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-150s %s" % (name, "ok" if cond else "FAIL"))
    sys.stdout.flush()
# ---- Laurent polynomials in s as dicts {exponent: integer}; polynomials in x (or z) as dicts {exponent: Laurent polynomial in s}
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
def pscale(c, a):
    return {e: mul(c, v) for e, v in a.items() if mul(c, v)}
def pshift(a, n):                       # times x^n
    return {e + n: v for e, v in a.items()}
def dil(a, n):                          # F(Q^n x)
    return {e: mul(mono(2 * n * e), v) for e, v in a.items()}
def ev(a, n):                           # value at x = Q^n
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
@lru_cache(maxsize=None)
def psi_closed(r):
    """psi_r at q = 1/Q from the closed form, as {exponent of x: Laurent polynomial in s}"""
    out = {}
    for j in range(r):
        c = mul(mono(2 * j * (r - 1 - j)), inv(gb(r + j, 2 * j + 1)))
        p = {0: ONE}
        for i in range(1, j + 1):       # (qx; q)_j at q = 1/Q
            p = padd(p, pshift(p, 1), mono(-2 * i, -1))
        out = padd(out, pshift(p, -j), c)
    return out
def D(G):
    """G + Q^-1 x (1 - x/Q) G(x/Q)"""
    g = dil(G, -1)
    return padd(padd(G, pshift(g, 1), mono(-2)), pshift(g, 2), mono(-4, -1))
def Zop(F):
    """s ( (x/Q) F + x^-1 (F - F(Qx)) )"""
    r = pshift(F, 1)
    r = pscale(mono(-1), r)
    r = padd(r, pshift(F, -1), mono(1))
    return padd(r, pshift(dil(F, 1), -1), mono(1, -1))
def Xop(psi):
    """(1/x + x/Q) psi + (1 - x/Q) psi(x/Q)"""
    g = dil(psi, -1)
    r = padd(pshift(psi, -1), pshift(psi, 1), mono(-2))
    return padd(padd(r, g), pshift(g, 1), mono(-2, -1))
# ---------------------------------------------------------------- 1
RM = 14
ok = psi_closed(1) == {0: ONE}
for r in range(1, RM):
    rhs = padd(Xop(psi_closed(r)), psi_closed(r - 1) if r > 1 else {}, mono(-2, -1))
    ok = ok and rhs == psi_closed(r + 1)
check("1. Lemma P138 (i): the recurrence of psi~_r against the closed form of Lemma P104 at q = 1/Q: r < %d" % RM, ok)
ok1 = all(ev(psi_closed(r), 0) == gam(r) for r in range(1, 2 * RM))
ok2 = all(ev(psi_closed(r), 1) == {-2 * i: 1 for i in range(r)} for r in range(1, RM))
ok3 = all(add(gam(n + 2), mul(mono(2 * n), gam(n)), -1) == {0: 2} for n in range(0, 30))
check("   Lemma P138 (ii): psi~_r(1) = gamma_r (r < %d); psi~_r(Q) = 1 + 1/Q + ... + Q^(1-r); gamma_{n+2} = Q^n gamma_n + 2" % (2 * RM), ok1 and ok2 and ok3)
# the telescoping in the proof of (ii), with q = 1/Q:  t_n - t_{n+1} = (the n-th term of T(w)) - w^2 q^-1 (the (n-1)-th term of T(w/q)),
# t_n = w^n (q)_{n-1} (1 - q^n - q^n w)/((w; 1/q)_n (wq; q)_n); checked as an identity of polynomials in w after clearing denominators
def wpoly_mul(a, b):
    return pmul(a, b)
def qp(e):                              # q^e = Q^-e as a Laurent polynomial in s
    return mono(-2 * e)
def lin(e):                             # 1 - w q^e
    return {0: ONE, 1: mul(qp(e), {0: -1})}
okt = True
for n in range(1, 9):
    qn = ONE
    for i in range(1, n):
        qn = mul(qn, add(ONE, qp(i), -1))               # (q)_{n-1}
    # common denominator: (w; 1/q)_{n+1} (wq; q)_{n+1}; all three terms carry w^n (q)_{n-1}
    lhs = pmul({0: add(add(ONE, qp(n), -1), {}), 1: mul(qp(n), {0: -1})}, pmul(lin(-n), lin(n + 1)))            # t_n: (1-q^n-q^n w)(1-wq^-n)(1-wq^(n+1))
    lhs = padd(lhs, pshift({0: add(add(ONE, qp(n + 1), -1), {}), 1: mul(qp(n + 1), {0: -1})}, 1), mul(add(ONE, qp(n), -1), {0: -1}))   # - t_{n+1}: w (1-q^n)(1-q^(n+1)-q^(n+1) w)
    rhs = {0: add(ONE, qp(n), -1)}                                                                              # term n of T(w): (1 - q^n)
    rhs = padd(rhs, pshift(pmul(lin(n), lin(n + 1)), 1), mul(qp(-n), {0: -1}))                                   # - w q^-n (1-wq^n)(1-wq^(n+1))
    okt = okt and lhs == rhs
check("   the telescoping step of the proof of (ii), n <= 8, as polynomial identities in w", okt)
# ---------------------------------------------------------------- 2
random.seed(7)
def rnd(lo, hi):
    return {e: {random.randint(-3, 3): random.randint(-3, 3) or 1} for e in range(lo, hi + 1)}
ok = True
for trial in range(40):
    psi, F = rnd(-3, 2), rnd(-2, 3)
    lhs = padd(pmul(Xop(psi), F), pmul(psi, Zop(F)), mono(-1, -1))
    rhs = D(pshift(pmul(psi, dil(F, 1)), -1))
    ok = ok and lhs == rhs
check("2. Lemma P139 (i): the operator identity on 40 random pairs of Laurent polynomials", ok)
def H(kap):
    return {kap - 2 * m: gb(kap, m) for m in range(kap + 1)}
def U(c):
    return {c - 2 * i: ONE for i in range(c + 1)}
def tau(f):
    """f symmetric in z -> polynomial in x: H_lambda -> s^-lambda x^lambda"""
    f = dict(f)
    out = {}
    while f:
        top = max(f)
        c = f[top]
        out[top] = mul(c, mono(-top))
        f = padd(f, H(top), mul(c, {0: -1}))
    return out
ZETA = {1: ONE, -1: ONE}
ok = all(tau(pmul(ZETA, H(kap))) == Zop(tau(H(kap))) for kap in range(0, 16))
def tauN(N):
    if N % 3 == 2:
        return {}
    return mono(N * (N + 2) // 3, -1 if (N // 3) % 2 else 1)
def theta(N):
    return add(tauN(N), tauN(N - 2), -1)
okn = True
for kap in range(0, 16):
    tot = {}
    for m in range(kap + 1):
        tot = add(tot, mul(gb(kap, m), theta(kap - 2 * m)))
    okn = okn and tot == mono(kap, 2)
check("   Lemma P139 (ii): tau((z + 1/z) H_kappa) = Zop tau(H_kappa); CT[Theta E H_kappa] = 2 s^kappa: kappa < 16", ok and okn)
# ---------------------------------------------------------------- 3   (the free module on 1, v_0, v_-1)
def madd(A, B, c=ONE):
    return tuple(add(A[i], mul(c, B[i])) for i in range(3))
MZERO = ({}, {}, {})
@lru_cache(maxsize=None)
def v(j):
    if j == 0:
        return ({}, ONE, {})
    if j == -1:
        return ({}, {}, ONE)
    if j > 0:                           # v_j = 1 - Q^(j-1) v_{j-1} + Q^(j-2) v_{j-2}
        return madd(madd((ONE, {}, {}), v(j - 1), mono(2 * (j - 1), -1)), v(j - 2), mono(2 * (j - 2)))
    kap = -j - 2                        # v_{-kap-2} = Q^(kap+2)(v_{-kap} - 1) + Q v_{-kap-1}
    return madd(madd((mono(2 * (kap + 2), -1), {}, {}), v(-kap), mono(2 * (kap + 2))), v(-kap - 1), mono(2))
def Lam(poly):                          # Lambda[x^e] = v_{-e}
    r = MZERO
    for e, c in poly.items():
        r = madd(r, v(-e), c)
    return r
def Pr(r):
    out = {}
    for m in range(1, r):
        out = padd(out, U(r - m - 1), mul(gam(m), mono(1 + m - r)))
    return out
ok, cnt = True, 0
for r in range(1, 9):
    for kap in range(0, 13):
        lhs = Lam(pscale(mono(-kap), pshift(psi_closed(r), kap)))
        rhs = Lam(pscale(mono(1 - r), tau(pmul(U(r - 1), H(kap)))))
        const = ev(tau(pmul(Pr(r), H(kap))), 1) if r > 1 else {}
        ok = ok and madd(lhs, rhs, {0: -1}) == (const, {}, {})
        cnt += 1
check("3. Lemma P139 (iii) in the free module (any solution of the three-term relation): r <= 8, kappa <= 12: %d identities" % cnt, ok)
print("    time so far %.0f s" % (time.time() - T0))
# ---------------------------------------------------------------- 4   (series in s, carried times s^SH)
SH = 2 * 40
M = 2 * ORD + SH                                  # compare below s^M, that is below Q^ORD
LEN = M + 8
def tr(p):
    c = p.coeffs()
    return Z(c[:LEN]) if len(c) > LEN else p
def sm(e2, c=1):
    assert e2 >= 0, e2
    if e2 >= LEN:
        return Z([0])
    return Z([0] * e2 + [c])
def shift(p, n):
    """p times s^n; for n < 0 the dropped coefficients must vanish"""
    if n >= 0:
        return tr(p * sm(n)) if n < LEN else Z([0])
    c = [int(x) for x in p.coeffs()]
    assert all(x == 0 for x in c[:-n]), "negative order"
    return Z(c[-n:])
def series_inv(p):
    c = [int(x) for x in p.coeffs()] + [0] * LEN
    out = [0] * LEN
    out[0] = 1
    nz = [i for i in range(1, LEN) if c[i]]
    for n in range(1, LEN):
        t = 0
        for i in nz:
            if i > n:
                break
            t += c[i] * out[n - i]
        out[n] = -t
    return Z(out)
@lru_cache(maxsize=None)
def gbZ(n, m):
    if n < 0 or m < 0 or m > n:
        return Z([0])
    if m == 0 or m == n:
        return Z([1])
    return gbZ(n - 1, m - 1) + Z([0] * m + [1]) * gbZ(n - 1, m)
def inQ(p):
    out = [0] * LEN
    for e, x in enumerate(p.coeffs()):
        if x and 2 * e < LEN:
            out[2 * e] = int(x)
    return Z(out)
@lru_cache(maxsize=None)
def Y(k, L, r, rho):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        for e, tm, sg in (((k + 1) * j * j - rho * j, L - r + rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, L - r - rho - 2 * (k + 1) * j, -1)):
            if tm % 2 == 0:
                out = out + sg * Z([0] * e + [1]) * gbZ(L, tm // 2)
    return out
def numer(k, rho, sig):
    p, pp = k + 1, 2 * k + 1
    out = Z([0])
    for n in range(-16, 17):
        for ex, c in ((n * (p * pp * n + pp * rho - p * sig), 1), ((p * n + rho) * (pp * n + sig), -1)):
            out = out + sm(2 * ex, c)
    return out
def cone2(k, al, be):
    """2 N^-_{(alpha,beta)} for the parameter k"""
    p, pp = 2 * k + 3, 2 * k + 1
    out = [0] * LEN
    B = int((8 * p * pp * (LEN // 2 + 4)) ** 0.5) + 4 * p * pp
    for nu in range(-B // (2 * pp) - 2, B // (2 * pp) + 3):
        Yv = 2 * pp * nu + be
        for n1 in range(-(abs(Yv) + al) // (2 * p) - 2, (abs(Yv) + al) // (2 * p) + 3):
            Xv = 2 * p * n1 + al
            if abs(Xv) > abs(Yv):
                continue
            num = p * Yv * Yv - pp * Xv * Xv + pp * al * al - p * be * be
            assert num % (8 * p * pp) == 0
            e = num // (8 * p * pp)
            if 2 * e < LEN:
                out[2 * e] += (1 if abs(Xv) == abs(Yv) else 2) * (-1 if (nu + n1) % 2 else 1)
    return Z(out)
RMAX = KMAX + 1
KAP = 2 * ORD + 2 * RMAX + RMAX * RMAX + 16         # the kappa-th term has order >= kappa/2 - (r - 1) - r^2/4
u2 = {0: -cone2(1, 3, 1), -1: -tr(sm(2) * cone2(1, 1, 1))}        # 2 u_0, 2 u_-1
for kap in range(0, KAP + RMAX):
    u2[-kap - 2] = tr(sm(2 * (kap + 2)) * (u2[-kap] - 2)) + tr(sm(2) * u2[-kap - 1])
for j in range(1, RMAX + 1):
    u2[j] = 2 - tr(sm(2 * (j - 1)) * u2[j - 1]) + (tr(sm(2 * (j - 2)) * u2[j - 2]) if j >= 2 else shift(u2[-1], -2))
qinf = Z([1])
n = 1
while 2 * n < LEN:
    qinf = tr(qinf * (1 - sm(2 * n)))
    n += 1
iqinf = series_inv(qinf)
ipo = [Z([1])]
for i in range(1, KAP + 1):
    ipo.append(tr(ipo[-1] * series_inv(1 - sm(2 * i))) if 2 * i < LEN else ipo[-1])
def gamZ(n):
    out = Z([0])
    for j in range(n):
        out = out + sm(2 * j * (n - 1 - j) + SH)
    return out
ok, cnt, npol = True, 0, 0
for k in range(2, KMAX + 1):
    for r in range(1, k + 2):
        ps = psi_closed(r)
        Mr = {}
        for rho in range(1, k + 1):
            tot = Z([0])                             # 2 s^SH M_rho[psi_r]
            for kap in range(0, KAP + 1):
                if (kap - 1 - rho) % 2:
                    continue
                y = Y(k, kap, 1, rho)
                if y == 0:
                    continue
                lam = Z([0])                         # s^SH s^-kappa sum_i psi~_{r,i} 2 u_{-kappa-i}
                for i, c in ps.items():
                    for e2, cc in c.items():
                        lam = lam + cc * shift(u2[-kap - i], SH - kap + e2)
                tot = tot + tr(tr(inQ(y) * lam) * ipo[kap])
            Mr[rho] = tot
        for l in range(1, k + 1):
            lhs = Z([0])
            for rho in range(1, k + 1):
                e2 = (l - rho) ** 2 + l - 1
                lhs = lhs + (-1 if (l - rho) % 2 else 1) * tr(tr(tr(Mr[rho] * numer(k, rho, 2 * l)) * sm(e2)) * iqinf)
            rhs = -tr(cone2(k, 2 * k + 3 - 2 * r, 2 * k + 1 - 2 * l) * sm(SH))
            if r - l >= 1:
                rhs = rhs + 2 * gamZ(r - l)
                npol += 1
            ok = ok and Z(lhs.coeffs()[:M]) == Z(rhs.coeffs()[:M])
            cnt += 1
check("4. Theorem 147 from the definitions: 2 <= k <= %d, all components: %d identities (%d with a polynomial), below Q^%d"
      % (KMAX, cnt, npol, ORD), ok)
# ---------------------------------------------------------------- 5
@lru_cache(maxsize=None)
def mA(j):
    """m_j as a Laurent polynomial in x' (the variable is called x here)"""
    if j < 0:
        return {0: ONE}
    out = {1: ONE}                                    # phi = x + sum_i A_{j,i} x^-i (x; q)_{i+1}
    for i in range(j + 1):
        c = mul(mono(2 * (i + 1) * (j - i)), inv(gb(j + i + 2, 2 * i + 2)))
        p = {0: ONE}
        for t in range(0, i + 1):
            p = padd(p, pshift(p, 1), mono(-2 * t, -1))
        out = padd(out, pshift(p, -i), c)
    return pshift(out, -1)
def XopA(psi):
    g = dil(psi, -1)
    return padd(padd(padd(pshift(psi, -1), pshift(psi, 1)), g), pshift(g, 1), {0: -1})
ok = all(padd(XopA(mA(j - 1)), mA(j - 2), {0: -1}) == mA(j) for j in range(0, 10))
check("5. Lemma P140 (i): the recurrence of m_j against the closed form of phi_{2j+3} at q = 1/Q: j < 10", ok)
def LamA(poly):                                       # Lambda[x'^e] = Q^-e v_-e
    r = MZERO
    for e, c in poly.items():
        r = madd(r, v(-e), mul(c, mono(-2 * e)))
    return r
def coef_H(f):
    """f symmetric in z -> {lambda: coefficient of H_lambda}"""
    f = dict(f)
    out = {}
    while f:
        top = max(f)
        out[top] = f[top]
        f = padd(f, H(top), mul(f[top], {0: -1}))
    return out
def Sig(f):
    r = {}
    for lam, c in coef_H(f).items():
        r = add(r, c)
    return r
ok, cnt = True, 0
for j in range(-1, 6):
    Cj = padd(U(j + 1), U(j) if j >= 0 else {}, {0: -1})
    for kap in range(0, 10):
        lhs = LamA(pshift(mA(j), kap + 1))
        rhs = MZERO
        for lam, c in coef_H(pmul(Cj, H(kap))).items():
            rhs = madd(rhs, v(-lam - 1), mul(c, mono(-2 * (lam + 1))))
        const = {}
        for i in range(-1, j):
            const = add(const, mul(ev(mA(i), -1), Sig(pmul(U(j - 1 - i), H(kap)))))
        ok = ok and madd(lhs, rhs, {0: -1}) == (const, {}, {})
        cnt += 1
check("   Lemma P140 (ii) in the free module: -1 <= j <= 5, kappa <= 9: %d identities" % cnt, ok)
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
