"""Checks for Section 6 of the paper (the matrix C, the rows, moments, the product of two theta series, the folding).

Series are dicts (4 * exponent of Q) -> Fraction, truncated above Q^T; s = Q^{1/2} has the key 2.
 1. Lemma 6.1 (the sums over L of the finitized characters).
 2. Lemma 6.2: V_kappa(r, rho) is the polynomial stated; the rows k and k + 1; the order of V_kappa(1, rho).
 3. Theorem 2.2, second statement, as quoted from [K1]: u_{-kappa} = -(1/2) Q^{kappa/2} CT[Theta E H_kappa L(sz)].
 4. Lemma 6.4: the moments; sum_kappa V_kappa(r, rho) mu_{N,kappa} / (Q)_kappa = coefficient of z^N in G_{r,rho}.
 5. Lemma 6.5: sum_rho C_{l,rho} E G_{r,rho} = (z^{r-1} - z^{-r-1}) B_beta, coefficient by coefficient.
 6. Lemma 6.7 (the folding) against the cone sums of (2.4).
 7. Theorem 6.8: sum_rho C_{l,rho} N_{r,rho} = -s^{r-1} N^-_{(2k+3-2r, beta)}, from the lattice values of (2.8), (2.9).
 8. Proposition 6.3 for every component: the collapsed sums against the right sides of Theorem 2.6.
Usage: python3 verify_rows.py [kmax] [T]
"""
import sys
from fractions import Fraction as Fr
from functools import lru_cache
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
T = int(sys.argv[2]) if len(sys.argv) > 2 else 24
T4 = 4 * T

def add(a, b, c=1):
    r = dict(a)
    for e, v in b.items():
        w = r.get(e, 0) + c * v
        if w: r[e] = w
        else: r.pop(e, None)
    return r
def mul(a, b):
    r = {}
    for e, v in a.items():
        for f, w in b.items():
            if e + f <= T4: r[e + f] = r.get(e + f, 0) + v * w
    return {e: v for e, v in r.items() if v}
def sh(a, d): return {e + d: v for e, v in a.items() if e + d <= T4}
def inv(a): return {-e: v for e, v in a.items()}
def scal(a, c): return {e: v * c for e, v in a.items()}
ONE = {0: Fr(1)}
def mono(e4, c=1): return {e4: Fr(c)} if e4 <= T4 else {}
@lru_cache(None)
def _qb(A, B):
    if B < 0 or B > A: return ()
    if B == 0 or B == A: return ((0, 1),)
    d = dict(_qb(A - 1, B - 1))
    for e, v in _qb(A - 1, B): d[e + 4 * B] = d.get(e + 4 * B, 0) + v
    return tuple(sorted(d.items()))
def qb(A, B): return {e: Fr(v) for e, v in _qb(A, B)}          # exact, not truncated
def qbt(A, B): return {e: Fr(v) for e, v in _qb(A, B) if e <= T4}
@lru_cache(None)
def _ipoch(n):                                                # 1/(Q)_n, n = -1 for infinity
    r = dict(ONE)
    top = T if n < 0 else min(n, T)
    for i in range(1, top + 1):
        g = {}
        for e, v in r.items():
            f = e
            while f <= T4:
                g[f] = g.get(f, 0) + v; f += 4 * i
        r = g
    return tuple(sorted(r.items()))
def ipoch(n): return dict(_ipoch(n))
@lru_cache(None)
def _poch(n):
    r = dict(ONE)
    for i in range(1, n + 1):
        r = add(r, sh(r, 4 * i), -1)
    return tuple(sorted(r.items()))
def poch(n): return dict(_poch(n))
fails = 0
def report(name, ok, n):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + "  (" + str(n) + ")")
    if not ok: fails += 1

def X(k, L, r, s, trunc=False):
    out = {}
    if (L - r + s) % 2: return out
    for j in range(-L - abs(r) - 2, L + abs(r) + 3):
        out = add(out, {e + 4 * j * (k * (k + 1) * j + (k + 1) * r - k * s): v for e, v in qb(L, (L - r + s) // 2 - (k + 1) * j).items()})
        out = add(out, {e + 4 * (k * j + r) * ((k + 1) * j + s): v for e, v in qb(L, (L - r - s) // 2 - (k + 1) * j).items()}, -1)
    return out
def V(k, ka, r, rho):
    out = {}
    if (ka - r + rho) % 2: return out
    for j in range(-ka - abs(r) - 2, ka + abs(r) + 3):
        out = add(out, {e + 4 * ((k + 1) * j * j - rho * j): v for e, v in qb(ka, (ka - r + rho) // 2 - (k + 1) * j).items()})
        out = add(out, {e + 4 * ((k + 1) * j * j + rho * j): v for e, v in qb(ka, (ka - r - rho) // 2 - (k + 1) * j).items()}, -1)
    return out
def Nn(k, rho, sig):
    out = {}
    for n in range(-T - 2, T + 3):
        e1 = n * ((k + 1) * (2 * k + 1) * n + (2 * k + 1) * rho - (k + 1) * sig)
        e2 = ((k + 1) * n + rho) * ((2 * k + 1) * n + sig)
        if 0 <= 4 * e1 <= T4: out = add(out, mono(4 * e1))
        if 0 <= 4 * e2 <= T4: out = add(out, mono(4 * e2), -1)
    return out
def Cm(k, l, rho):
    return scal(sh(mul(Nn(k, rho, 2 * l), ipoch(-1)), 2 * ((l - rho) ** 2 + l - 1)), (-1) ** (l - rho))

# 1 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for r in range(1, k + 1):
        for s in range(1, k + 1):
            lhs = {}
            for L in range(0, 2 * int(T ** 0.5) + 6):
                if (L - r + s) % 2 or L * L > T4 + 4 * L * k: continue
                lhs = add(lhs, mul({e + L * L: v for e, v in X(k, L, r, s).items() if e + L * L <= T4}, ipoch(L)))
            rhs = sh(mul(Nn(k, s, 2 * r), ipoch(-1)), (r - s) ** 2)
            ok &= (lhs == rhs); cnt += 1
report("1. Lemma 6.1: sums of the finitized characters, k <= %d, below Q^%d" % (KMAX, T), ok, cnt)

# 2 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in range(1, KMAX + 2):
    for ka in range(0, 9):
        for rho in range(1, k + 1):
            for r in range(-2, k + 3):
                if (ka - r + rho) % 2: continue
                xt = inv(X(k, ka, r, rho))
                v = V(k, ka, r, rho)
                ok &= (v == {e + ka * ka - (rho - r) ** 2: c for e, c in xt.items()}); cnt += 1
                ok &= all(e >= 0 and e % 4 == 0 for e in v); cnt += 1
            if (ka - k + rho) % 2 == 0:
                ok &= (V(k, ka, k, rho) == {e + 2 * (k - rho - ka): c for e, c in V(k, ka, 1, k + 1 - rho).items()}); cnt += 1
            if (ka - k - 1 + rho) % 2 == 0:
                if ka == 0: ok &= (V(k, 0, k + 1, rho) == {})
                else:
                    w = V(k, ka - 1, 1, k + 1 - rho)
                    w = add(w, {e + 4 * ka: c for e, c in w.items()}, -1)
                    ok &= (V(k, ka, k + 1, rho) == {e + 2 * (k + 1 - rho - ka): c for e, c in w.items()})
                cnt += 1
            v1 = V(k, ka, 1, rho)
            if v1: ok &= (min(v1) >= ka - rho + 1); cnt += 1
report("2. Lemma 6.2: the polynomials V, the rows k and k + 1, the order of V_kappa(1, rho), k <= %d, kappa <= 8" % (KMAX + 1), ok, cnt)

# lattice values -----------------------------------------------------------------------------------------
def lattice(J):
    u0, um1 = {}, {}
    for i in range(0, T + 1):
        for j in range(0, T + 1 - i):
            if i + j + 1 <= T:
                t = mul(mul(mul(poch(i + j), poch(i + j)), ipoch(i)), ipoch(j))
                u0 = add(u0, sh(t, 4 * (i + j + 1)), Fr(1, 2))
            if i + j >= 1 and i + j <= T:
                t = mul(mul(mul(poch(i + j - 1), poch(i + j)), ipoch(i)), ipoch(j))
                um1 = add(um1, sh(t, 4 * (i + j)))
    W = {0: u0, 1: scal(add(ONE, um1, -1), Fr(-1, 2))}          # W_kappa = Q^{-kappa} u_{-kappa}, to the full order
    for ka in range(0, J):                                   # (2.9): W_{kappa+2} = W_{kappa+1} + Q^kappa W_kappa - 1
        W[ka + 2] = add(add(W[ka + 1], sh(W[ka], 4 * ka)), ONE, -1)
    U = {-ka: sh(W[ka], 4 * ka) for ka in W}
    for j in range(1, 2 * KMAX + 8):                         # u_j = 1 - Q^{j-1} u_{j-1} + Q^{j-2} u_{j-2}
        low = W[1] if j == 1 else sh(U[j - 2], 4 * (j - 2))
        U[j] = add(add(ONE, sh(U[j - 1], 4 * (j - 1)), -1), low)
    return U, W
J = 2 * T + 8
U, W = lattice(J)
def useries(t, extra):                                       # Q^{extra/4} u_{-t}
    return sh(W[t], 4 * t + extra) if t >= 0 else sh(U[-t], extra)
SL = 2 * KMAX * KMAX + 6
TR4 = 4 * (T - SL)
def low(a): return {e: v for e, v in a.items() if e <= TR4}
# theta, E, moments -------------------------------------------------------------------------------------
def theta_coeff(d):                                          # coefficient of z^d in Theta, exact
    if d % 2: return {}
    m = d // 2
    return add({4 * (m * (m - 1) // 2): Fr((-1) ** m)}, {4 * (m * (m - 1) // 2 + m): Fr((-1) ** m)})
def mu(N, ka):                                               # CT[Theta z^N H_kappa], exact
    out = {}
    for m in range(0, ka + 1):
        th = theta_coeff(-(N + ka - 2 * m))
        for e, v in qb(ka, m).items():
            for f, w in th.items(): out[e + f] = out.get(e + f, 0) + v * w
    return {e: v for e, v in out.items() if v}
@lru_cache(None)
def _E(i):
    i = abs(i); out = {}
    for b in range(0, T + 1):
        a = b + i
        if 2 * (a + b) > T4: break
        out = add(out, sh(mul(ipoch(a), ipoch(b)), 2 * (a + b)))
    return tuple(sorted(out.items()))
def Ec(i): return dict(_E(i))
def gamma(n):
    out = {}
    for b in range(0, n): out = add(out, mono(4 * b * (n - 1 - b)))
    return out
# 3 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for ka in range(0, 7):
    y = {}
    for n in range(1, 2 * T + 1):
        inner = {}
        for i in range(-2 * T, 2 * T + 1):
            if 2 * abs(i) + 2 * n > T4: continue
            m_ = mu(n + i, ka)
            if m_: inner = add(inner, mul(Ec(i), {e: v for e, v in m_.items() if e <= T4}))
        y = add(y, sh(mul(gamma(n), inner), 2 * n))
    ok &= (scal(sh(y, 2 * ka), Fr(-1, 2)) == U[-ka]); cnt += 1
report("3. Theorem 2.2 as quoted: the lattice values are constant terms, kappa <= 6, below Q^%d" % T, ok, cnt)
# G, B --------------------------------------------------------------------------------------------------
def Gc(k, r, rho, D):
    """dict d -> series: the coefficients of z^d, |d| <= D, of (z^-r - z^r)(theta_rho - theta_{-rho})"""
    th = {}
    for j in range(-D - 2, D + 3):
        for sg in (1, -1):
            d = sg * rho - 2 * (k + 1) * j
            e = 4 * ((k + 1) * j * j - sg * rho * j)
            if e <= T4: th[d] = add(th.get(d, {}), mono(e, sg))
    out = {}
    for d, c in th.items():
        for (dd, sg) in ((d - r, 1), (d + r, -1)):
            if abs(dd) <= D: out[dd] = add(out.get(dd, {}), c, sg)
    return {d: c for d, c in out.items() if c}
def bb(k, l, m):
    P = 2 * k + 1; beta = P - 2 * l
    if (m + 1) % P not in (l % P, (-l) % P): return {}
    num = 4 * m * (m + 2) + (P - 2) ** 2 - beta ** 2
    assert num % (2 * P) == 0
    return mono(num // (2 * P), (-1) ** (m // P))
# 4 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for rho in range(1, k + 1):
        for r in range(-1, k + 3):
            for N in range(-12, 13):
                lhs = {}
                for ka in range(0, abs(N) + 1):
                    v = V(k, ka, r, rho); m_ = mu(N, ka)
                    if not v or not m_: continue
                    lhs = add(lhs, mul(mul({e: c for e, c in v.items() if e <= T4}, {e: c for e, c in m_.items() if e <= T4}), ipoch(ka)))
                g = {}
                for j in range(-20, 21):
                    for sg in (1, -1):
                        d = sg * rho - 2 * (k + 1) * j
                        e = 4 * ((k + 1) * j * j - sg * rho * j)
                        if d - r == N: g = add(g, mono(e, sg))
                        if d + r == N: g = add(g, mono(e, -sg))
                ok &= (lhs == g); cnt += 1
report("4. Lemma 6.4: moments of the V against Theta are the coefficients of G, k <= %d, |N| <= 12, below Q^%d" % (KMAX, T), ok, cnt)
# 5 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
D = 14
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        for r in range(0, k + 3):
            Gs = {rho: Gc(k, r, rho, D + 2 * T) for rho in range(1, k + 1)}
            for d in range(-D, D + 1):
                lhs = {}
                for rho in range(1, k + 1):
                    eg = {}
                    for dd, c in Gs[rho].items():
                        i = d - dd
                        if 2 * abs(i) <= T4: eg = add(eg, mul(Ec(i), c))
                    lhs = add(lhs, mul(Cm(k, l, rho), eg))
                rhs = add(bb(k, l, -(d - (r - 1))), bb(k, l, -(d + r + 1)), -1)
                ok &= (lhs == rhs); cnt += 1
report("5. Lemma 6.5: the product of two theta series, k <= %d, |d| <= %d, below Q^%d" % (KMAX, D, T), ok, cnt)
# cone sums ----------------------------------------------------------------------------------------------
def cone_minus(k, alpha, beta):
    p, pp = 2 * k + 3, 2 * k + 1
    out = {}
    R = 4 * T + 40
    for n in range(-R, R + 1):
        Xv = 2 * p * n + alpha
        for nu in range(-R, R + 1):
            Yv = 2 * pp * nu + beta
            if abs(Xv) > abs(Yv): continue
            num = p * Yv * Yv - pp * Xv * Xv + pp * alpha * alpha - p * beta * beta
            assert num % (8 * p * pp) == 0
            e = num // (8 * p * pp)
            if e > T: continue
            w = Fr(1, 2) if abs(Xv) == abs(Yv) else Fr(1)
            out = add(out, {4 * e: w * (-1) ** (n + nu)})
    return out
CONE = {}
def cone(k, alpha, beta):
    if (k, alpha, beta) not in CONE: CONE[(k, alpha, beta)] = cone_minus(k, alpha, beta)
    return CONE[(k, alpha, beta)]
def dsum(k, l, f):
    """sum over a, b >= 0 of Q^{ab + n/2} f(n), n = a + b + 1"""
    out = {}
    for n in range(1, 2 * T + 1):
        fn = f(n)
        if fn: out = add(out, sh(mul(gamma(n), fn), 2 * n))
    return out
# 6 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        beta = 2 * k + 1 - 2 * l
        for j in range(0, k + 1):
            alpha = 2 * k + 1 - 2 * j
            lhs = sh(scal(cone(k, alpha, beta), 2), 2 * j)
            rhs = dsum(k, l, lambda n: add(bb(k, l, n + j), bb(k, l, n - j - 2), -1))
            ok &= (lhs == rhs); cnt += 1
report("6. Lemma 6.7: the folding, k <= %d, below Q^%d" % (KMAX, T), ok, cnt)
# 7 --------------------------------------------------------------------------------------------------
def Vt(k, ka, r, rho): return {e: v for e, v in V(k, ka, r, rho).items() if e <= T4}
def rowN(k, r, rho):
    out = {}
    for ka in range(0, 2 * T + 2):
        v = Vt(k, ka, r, rho)
        if v: out = add(out, sh(mul(mul(v, W[ka]), ipoch(ka)), 2 * ka))
    return out
ok, cnt = True, 0
CM = {}
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        for rho in range(1, k + 1): CM[(k, l, rho)] = Cm(k, l, rho)
    rows = {(r, rho): rowN(k, r, rho) for r in range(1, k + 2) for rho in range(1, k + 1)}
    for l in range(1, k + 1):
        beta = 2 * k + 1 - 2 * l
        for r in range(1, k + 2):
            lhs = {}
            for rho in range(1, k + 1): lhs = add(lhs, mul(CM[(k, l, rho)], rows[(r, rho)]))
            rhs = scal(sh(cone(k, 2 * k + 3 - 2 * r, beta), 2 * (r - 1)), -1)
            ok &= (lhs == rhs); cnt += 1
report("7. Theorem 6.8: the rows against the cone sums, k <= %d, below Q^%d" % (KMAX, T), ok, cnt)
# 8 --------------------------------------------------------------------------------------------------
def p2mul(a, b):
    r = {}
    for (i, e), v in a.items():
        for (j, f), w in b.items(): r[(i + j, e + f)] = r.get((i + j, e + f), 0) + v * w
    return {k_: v for k_, v in r.items() if v}
def p2add(a, b, c=1):
    r = dict(a)
    for k_, v in b.items():
        r[k_] = r.get(k_, 0) + c * v
        if r[k_] == 0: del r[k_]
    return r
def qb2(A, B): return {(0, e // 4): int(v) for e, v in _qb(A, B)}
def xpoch(n, shq):                                           # (q^shq x; q)_n in x and q
    r = {(0, 0): 1}
    for i in range(n): r = p2add(r, p2mul(r, {(1, shq + i): 1}), -1)
    return r
def phi(alpha):
    if alpha == 1: return {(1, 0): 1}
    j = (alpha - 3) // 2
    out = {(1, 0): 1}
    for r in range(0, j + 1):
        out = p2add(out, p2mul(p2mul({(-r, -(r + 1) * (j - r)): 1}, qb2(j + r + 2, 2 * r + 2)), xpoch(r + 1, 0)))
    return out
def psi(m):
    out = {}
    for r in range(0, m):
        out = p2add(out, p2mul(p2mul({(-r, -r * (m - 1 - r)): 1}, qb2(m + r, 2 * r + 1)), xpoch(r, 1)))
    return out
def Lam(w, ka):                                              # s^{-kappa} Lambda[x^{-kappa} w^vee(x)]
    out = {}
    for (i, e), c in w.items(): out = add(out, useries(ka + i, -4 * e - 2 * ka), c)
    return out
def Lamp(w, ka):                                             # Lambda'[x^{1-kappa} w^vee(x)]
    out = {}
    for (i, e), c in w.items(): out = add(out, useries(ka + i, -4 * e - 4 * (ka + i)), c)
    return out
def poly(e_):                                                # sum_{i=0}^{e} Q^{i(e-i)}
    out = {}
    for i in range(0, e_ + 1): out = add(out, mono(4 * i * (e_ - i)))
    return out
ok, cnt = True, 0
K8 = min(KMAX, 3)
for k in range(2, K8 + 1):
    for alpha in range(1, 2 * k + 2, 2):
        m = (2 * k + 3 - alpha) // 2
        wB, wA = psi(m), phi(alpha)
        MB, MA = {}, {}
        for rho in range(1, k + 1):
            sb, sa = {}, {}
            for ka in range(0, 2 * T + 2):
                v = Vt(k, ka, 1, rho)
                if v: sb = add(sb, mul(mul(v, Lam(wB, ka)), ipoch(ka)))
                v = Vt(k, ka, 1, k + 1 - rho)
                if v: sa = add(sa, mul(mul(v, Lamp(wA, ka)), ipoch(ka)))
            MB[rho] = sb; MA[rho] = sh(sa, -2 * rho)
        for l in range(1, k + 1):
            beta = 2 * k + 1 - 2 * l
            rb, ra = {}, {}
            for rho in range(1, k + 1):
                rb = add(rb, mul(CM[(k, l, rho)], MB[rho])); ra = add(ra, mul(CM[(k, l, rho)], MA[rho]))
            ra = scal(sh(ra, 2), -1)
            d_ = (alpha - beta) // 2; e_ = (beta - alpha) // 2
            polA = {}
            for i in range(1, d_): polA = add(polA, mono(4 * i * (d_ - i)))
            tB = add(scal(cone(k, alpha, beta), -1), poly(e_) if e_ >= 0 else {})
            tA = add(cone(k, alpha, beta), polA, -1)
            ok &= (low(rb) == low(tB)); cnt += 1
            ok &= (low(ra) == low(tA)); cnt += 1
report("8. Proposition 6.3 with Theorem 2.6: the collapsed sums of every component, k <= %d, below Q^%d" % (K8, T - SL), ok, cnt)
print("failures:", fails)
sys.exit(1 if fails else 0)
