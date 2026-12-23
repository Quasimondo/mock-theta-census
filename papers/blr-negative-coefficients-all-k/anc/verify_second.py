"""Checks for Sections 8, 9 and 10 of the paper (the second family: lattice values, constant terms, Theorems 2.7, 2.8).

Functions of verify_rows.py (series arithmetic, V, Cm, gamma, ipoch, ...) and of verify_collapse.py (Phi, the sums
over the tuples) are loaded without running their checks. Series: dicts (4 * exponent of Q) -> Fraction, below Q^T.
 1. Lemma 8.1 (i).
 2. Lemma 8.2: (i) the relation of the A_j; (ii) A_0 = -sigma*(Q^2), A_{-1} = -sigma(-Q), with sigma, sigma* from
    both of their series; (iii) the size of A_{-kappa}.
 3. Corollary 8.3: V_j = Q^{-j} A_j / 2 satisfies the relation of (2.11); orders.
 4. (8.4) for k = 2: the rule of F_2 and of F_4 from the tuples against sum_rho C N_{r,rho}[V].
 6 to 10. Section 9: the identities (P1), (P2); the recurrences of Lemmas 9.2, 9.3; Lemma 9.4; Proposition 9.5 and
    Theorem 9.1 (y~_kappa = -2 V_{-kappa}); Lemma 9.6 (the folding).
 5. Theorem 2.7 through (8.4), and more generally sum_rho C_{l,rho} N_{r,rho}[V] = -(1/2) Q^{(r-1)/2} N^-_{(2k+2-2r, beta)}
    (cone sums of p = 2k + 2, p' = 2k + 1) for 1 <= r <= k + 1; k = 1 from the single term.
11 to 15. Section 10: Lemma 10.1 (the weights omega~_r: closed form, recurrence, value at 1); Lemma 10.2 (ii);
    Theorem 2.8 through (10.1) for k <= kmax and, for k = 2, from the sums over the tuples; Remark 10.3 (c)
    (the row r = k + 2; k = 1, r = 4, 5).
Usage: python3 verify_second.py [kmax] [T]
"""
import sys, ast, os
from fractions import Fraction as Fr
from functools import lru_cache
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
T = int(sys.argv[2]) if len(sys.argv) > 2 else 30
T4 = 4 * T
HERE = os.path.dirname(os.path.abspath(__file__))
def load(name, ns):
    tree = ast.parse(open(os.path.join(HERE, name)).read())
    keep = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    exec(compile(ast.Module(body=keep, type_ignores=[]), name + ":functions", "exec"), ns)
load("verify_rows.py", globals())
COL = {"lru_cache": lru_cache, "itertools": __import__("itertools")}
load("verify_collapse.py", COL)
ONE = {0: Fr(1)}
fails = 0
def report(name, ok, n):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + "  (" + str(n) + ")")
    if not ok: fails += 1
def ipoch2(n):                                               # 1/(Q^2; Q^2)_n, n = -1 for infinity
    return {2 * e: v for e, v in ipoch(n if n < 0 else n).items() if 2 * e <= T4}
def poch2(n): return {2 * e: v for e, v in poch(n).items() if 2 * e <= T4}
def tail2(N):                                                # (Q^{2N+2}; Q^2)_infinity
    return mul(inv_series(ipoch2(-1)), ipoch2(N)) if False else mul(P2INF, ipoch2(N))
def geom(a):                                                 # 1/a for a series with constant term 1
    out = dict(ONE); cur = dict(ONE); b = add(ONE, a, -1)
    for _ in range(T + 1):
        cur = mul(cur, b)
        if not cur: break
        out = add(out, cur)
    return out
P2INF = geom(ipoch2(-1))                                     # (Q^2; Q^2)_infinity
def Omega(r):
    if r >= 0: return sh(gamma(r), 4 * r) if r > 0 else {}
    return scal(gamma(-r), -1)
def calA(j):
    out = {}
    for N in range(0, T + abs(j) + 3):
        om = Omega(2 * N + j)
        if om: out = add(out, mul(tail2(N), om))
    return out
# sigma and sigma* ---------------------------------------------------------------------------------------
def sub(a, f):                                               # a(f(Q)): Q -> c Q^m, f = (c, m)
    c, m = f
    return {e * m: v * (c ** (e // 4)) for e, v in a.items() if e * m <= T4}
def sigma_star_1():                                          # -2 sum Q^{n+1} (Q^2; Q^2)_n
    out = {}
    for n in range(0, T + 1): out = add(out, sh(poch2(n), 4 * (n + 1)), -2)
    return out
def sigma_star_2():                                          # 2 sum_{n>=1} (-1)^n Q^{n^2} / (Q; Q^2)_n
    out = {}; den = dict(ONE)
    for n in range(1, T + 1):
        if n * n > T: break
        den = mul(den, add(ONE, mono(4 * (2 * n - 1)), -1))
        out = add(out, sh(geom(den), 4 * n * n), 2 * (-1) ** n)
    return out
def sigma_1():                                               # sum Q^{n(n+1)/2} / (-Q; Q)_n
    out = dict(ONE); den = dict(ONE)
    for n in range(1, T + 1):
        if n * (n + 1) // 2 > T: break
        den = mul(den, add(ONE, mono(4 * n)))
        out = add(out, sh(geom(den), 2 * n * (n + 1)))
    return out
def sigma_2():                                               # 1 + sum (-1)^n Q^{n+1} (Q)_n
    out = dict(ONE)
    for n in range(0, T + 1): out = add(out, sh(poch(n), 4 * (n + 1)), (-1) ** n)
    return out
# 1 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
PINF = geom(ipoch(-1))
for i in range(0, 6):
    lhs = {}
    for N in range(i + 1, T + 2): lhs = add(lhs, sh(mul(PINF, ipoch(N)), 4 * (i + 1) * N))
    rhs = {}
    for n in range(i, T + 1): rhs = add(rhs, sh(mul(poch(n), qbt(n, i)), 4 * (n + 1 + i * (i + 1))))
    ok &= (lhs == rhs); cnt += 1
report("1. Lemma 8.1 (i), i <= 5, below Q^%d" % T, ok, cnt)
# 2 --------------------------------------------------------------------------------------------------
A = {j: calA(j) for j in range(-24, 13)}
ok, cnt = True, 0
for j in range(-22, 13):
    rhs = add(add(A[j], sh(A[j], -4 * j)), ONE, -2)
    cut = T4 - 4 * max(0, j)
    ok &= ({e: v for e, v in A[j - 2].items() if e <= cut} == {e: v for e, v in rhs.items() if e <= cut}); cnt += 1
ss1, ss2, s1, s2 = sigma_star_1(), sigma_star_2(), sigma_1(), sigma_2()
ok &= (ss1 == ss2); ok &= (s1 == s2); cnt += 2
ok &= (A[0] == scal(sub(ss1, (1, 2)), -1)); ok &= (A[-1] == scal(sub(s1, (-1, 1)), -1)); cnt += 2
DQ2 = {}
for n in range(1, T + 1):
    for m in range(1, T // (2 * n) + 1): DQ2 = add(DQ2, mono(8 * n * m))
for ka in range(1, 23):
    d = add(add(A[-ka], scal(ONE, ka)), DQ2, -2)
    ok &= (not d or min(d) >= 4 * ka); cnt += 1
report("2. Lemma 8.2 (i), (ii), (iii): the series A_j, j from -24 to 12, below Q^%d" % T, ok, cnt)
# 3 --------------------------------------------------------------------------------------------------
def Vser(j):                                                 # V_j = Q^{-j} A_j / 2 (exact up to the cut for j > 0)
    return scal(sh(A[j], -4 * j), Fr(1, 2))
ok, cnt = True, 0
ok &= (Vser(0) == scal(sub(ss1, (1, 2)), Fr(-1, 2))); ok &= (Vser(-1) == sh(scal(sub(s1, (-1, 1)), Fr(-1, 2)), 4)); cnt += 2
for j in range(-20, 13):
    lhs = add(Vser(j), sh(Vser(j), 4 * j))
    rhs = add(ONE, sh(Vser(j - 2), 4 * (j - 2)))
    cut = T4 - 4 * (abs(j) + 2)                               # shifts by Q^j and Q^{j-2} of truncated series
    ok &= ({e: v for e, v in lhs.items() if e <= cut} == {e: v for e, v in rhs.items() if e <= cut}); cnt += 1
for j in range(-20, 13):
    v = Vser(j)
    ok &= all(e >= 0 and e % 4 == 0 and (2 * c).denominator == 1 for e, c in v.items()); cnt += 1
    if j <= 0 and v: ok &= (min(v) >= -4 * j)
report("3. Corollary 8.3: the V_j, the relation of (2.11), integrality and orders, j from -20 to 12", ok, cnt)
# rows with V -----------------------------------------------------------------------------------------------
WV = {}
def Wv(ka):                                                  # Q^{-kappa} V_{-kappa} = A_{-kappa} / 2, to the full order
    if ka not in WV: WV[ka] = scal(calA(-ka), Fr(1, 2))
    return WV[ka]
def rowNV(k, r, rho):
    out = {}
    for ka in range(0, 2 * T + 2):
        v = {e: c for e, c in V(k, ka, r, rho).items() if e <= T4}
        if v: out = add(out, sh(mul(mul(v, Wv(ka)), ipoch(ka)), 2 * ka))
    return out
def cone2(k, alpha, beta):                                   # N^-_{(alpha,beta)} with p = 2k + 2, p' = 2k + 1
    p, pp = 2 * k + 2, 2 * k + 1
    out = {}
    R = 4 * T + 40
    for n in range(-R, R + 1):
        Xv = 2 * p * n + alpha
        for nu in range(-R, R + 1):
            Yv = 2 * pp * nu + beta
            if abs(Xv) >= abs(Yv): continue
            num = p * Yv * Yv - pp * Xv * Xv + pp * alpha * alpha - p * beta * beta
            assert num % (8 * p * pp) == 0
            e = num // (8 * p * pp)
            if e <= T: out = add(out, {4 * e: Fr((-1) ** (n + nu))})
    return out
# 4 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
k = 2
T10 = 4 * min(T, 12)
def lowq(a): return {e: v for e, v in a.items() if e <= T10}
for l in (1, 2):
    for b in (0, 1):
        rule = {}
        for s_ in range(0, 14):
            for ka in range(0, 16):
                ph = COL["Phi"](k, l, b, s_ + ka)
                if not ph: continue
                num = {}
                for mu_, pol in ph.items():
                    for e, c in pol.items():
                        ee = e + 4 * (s_ * (s_ + 1) // 2 - mu_ * s_)
                        num[ee] = num.get(ee, 0) + c
                num = {e: Fr(c) for e, c in num.items() if c and e <= T4}
                if not num: continue
                lat = sh(Wv(ka), 4 * ka) if b == 0 else Wv(ka + 1)      # V_{-kappa}, resp. Q^{-kappa-1} V_{-kappa-1}
                term = mul(mul(mul(num, lat), ipoch(s_)), ipoch(ka))
                rule = add(rule, term, (-1) ** s_ * (1 if b == 0 else -2))
        rhs = {}
        r = 1 if b == 0 else k + 1
        for rho in range(1, k + 1): rhs = add(rhs, mul(Cm(k, l, rho), rowNV(k, r, rho)))
        if b == 1: rhs = scal(sh(rhs, -2 * k), -2)
        ok &= (lowq(rule) == lowq(rhs)); cnt += 1
report("4. (8.4) for k = 2: the two rules from the tuples against the rows, below Q^%d" % (T10 // 4), ok, cnt)
# 5 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
ok &= (Vser(0) == scal(cone2(1, 2, 1), Fr(-1, 2))); cnt += 1                    # rule(F_2(1,1)) = V_0
ok &= (scal(Wv(1), -2) == cone2(1, 0, 1)); cnt += 1                             # rule(F_4(1,1)) = -2 V_{-1} / Q
for k in range(1, KMAX + 1):
    rows = {(r, rho): rowNV(k, r, rho) for r in range(1, k + 2) for rho in range(1, k + 1)}
    for l in range(1, k + 1):
        beta = 2 * k + 1 - 2 * l
        for r in range(1, k + 2):
            lhs = {}
            for rho in range(1, k + 1): lhs = add(lhs, mul(Cm(k, l, rho), rows[(r, rho)]))
            rhs = scal(sh(cone2(k, 2 * k + 2 - 2 * r, beta), 2 * (r - 1)), Fr(-1, 2))
            ok &= (lhs == rhs); cnt += 1
report("5. Theorem 2.7 through (8.4), and all rows r <= k + 1 against the cone sums of (2k+2, 2k+1), k <= %d, below Q^%d" % (KMAX, T), ok, cnt)
# ---- Section 9 ------------------------------------------------------------------------------------------
def gt(n):                                                   # gamma-tilde_n
    out = {}
    for b in range(0, n):
        e = b * (2 * n - 1 - b)
        assert e % 2 == 0
        out = add(out, mono(2 * e))
    return out
def pochs(start, m):                                         # (Q^start; Q)_m
    r = dict(ONE)
    for i in range(m): r = add(r, sh(r, 4 * (start + i)), -1)
    return r
def emj(m, j): return add(pochs(j, m), sh(pochs(j + 1, m), 4 * j))
def phim(m):
    out = {}
    for j in range(0, 2 * T):
        if j * (j + 1) // 2 > T: break
        out = add(out, sh(qbt(m + j, j), 2 * j * (j + 1)), (-1) ** j)
    return out
def xt(m):
    out = {}
    for j in range(0, 2 * T):
        if j * (j + 1) // 2 + m > T: break
        out = add(out, sh(mul(emj(m, j), gt(m + 2 * j)), 2 * j * (j + 1)), (-1) ** j)
    return sh(out, 4 * m)
def yt(ka):                                                  # y-tilde_kappa from the constant term
    y = {}
    for n in range(1, 2 * T + 1):
        inner = {}
        for i in range(-2 * T, 2 * T + 1):
            if 2 * abs(i) + 2 * n > T4: continue
            m_ = mu(n + i, ka)
            if m_: inner = add(inner, mul(Ec(i), {e: v for e, v in m_.items() if e <= T4}))
        y = add(y, sh(mul(gt(n), inner), 2 * n))
    return sh(y, 2 * ka)
# 6: the two polynomial identities of the proof of Lemma 9.2
ok, cnt = True, 0
for Qv in (Fr(2), Fr(3, 5), Fr(-7, 4), Fr(5, 3), Fr(1, 6)):
    for th in (Fr(3), Fr(2, 7), Fr(-5, 2), Fr(7, 5), Fr(1, 4), Fr(-3, 8)):
        for xi in (Fr(2), Fr(-3), Fr(1, 3), Fr(5, 2), Fr(-4, 7), Fr(7), Fr(9, 5), Fr(-1, 6), Fr(11, 3)):
            pi_ = lambda x: 1 + x - th * x * x
            c_ = (1 - th * xi ** 2) / (th * xi ** 2) - (1 - th * xi) * (1 - Qv * th * xi ** 2) / th - Qv * xi ** 2 * (1 - th * xi) * (1 - Qv * th * xi) * (1 - Qv ** 2 * th * xi ** 2)
            d_ = (1 - th * xi ** 2) / (th * xi ** 2) + (1 - th * xi) * (1 - Qv * th * xi) * (1 - Qv ** 2 * th * xi ** 2) / th
            ok &= (th * xi ** 2 * c_ == (1 - xi) * pi_(xi) + Qv ** 2 * th ** 2 * xi ** 5 * (1 - th * xi) * pi_(Qv * xi)); cnt += 1
            ok &= ((1 - xi) * pi_(xi) - th * xi ** 2 * d_ + 2 * xi ** 2 * (1 - th * xi) == Qv * th * xi ** 3 * (1 - th * xi) * pi_(Qv * xi)); cnt += 1
report("6. Lemma 9.2: the identities (P1), (P2), on a grid of rational points", ok, cnt)
# 7: Lemma 9.2 (ii), Lemma 9.3
XT = {m: xt(m) for m in range(0, 14)}
ok, cnt = True, 0
for m in range(0, 10):
    rhs = add(add(sh(XT[m], 4 * (m + 2)), sh(XT[m + 1], 4), -1), sh(mul(pochs(1, m), phim(m)), 4 * (m + 2)), 2)
    ok &= (XT[m + 2] == rhs); cnt += 1
YT = {ka: yt(ka) for ka in range(0, 10)}
def Gt(i):
    out = {}
    for l in range(0, T + 1):
        if i + l > T: break
        out = add(out, mul(xt(i + l) if i + l not in XT else XT[i + l], ipoch(l)))
    return out
GT = {i: Gt(i) for i in range(0, 9)}
for i in range(0, 8):
    alt = {}
    for ka in range(0, i + 1):
        alt = add(alt, sh(mul(qbt(i, ka), YT[ka]), 2 * (i - ka) * (i - ka + 1)), (-1) ** (i - ka))
    ok &= (GT[i] == alt); cnt += 1
for i in range(0, 7):
    lhs = add(add(GT[i + 2], add(sh(GT[i + 1], 4), sh(GT[i + 1], 4 * (i + 2)))), sh(GT[i], 4 * (i + 2)), -1)
    ok &= (lhs == scal(sh(pochs(1, i), 4 * (i + 2)), 2)); cnt += 1
for ka in range(0, 8):
    rhs = add(add(sh(YT[ka], 8), sh(YT[ka], 4 * (ka + 2))), mono(4 * (ka + 2)), 2)
    ok &= (YT[ka + 2] == rhs); cnt += 1
    ok &= (not YT[ka] or min(YT[ka]) >= 4 * ka); cnt += 1
report("7. Lemma 9.2 (ii) and Lemma 9.3 (i), (ii), (iii): the recurrences of x~, G~, y~, below Q^%d" % T, ok, cnt)
# 8: Lemma 9.4
ok, cnt = True, 0
DQ = {}
for n in range(1, T + 1):
    for m_ in range(1, T // n + 1): DQ = add(DQ, mono(4 * n * m_))
rr = {}
for i in range(1, T + 1):
    for t_ in range(0, T + 1):
        e = i * (i + 1 + 2 * t_)
        if e // 2 > T: break
        rr = add(rr, mono(2 * e))
ok &= (rr == add(DQ, DQ2, -1)); cnt += 1
PINF2 = mul(PINF, PINF)
def fN(N):
    out = {}
    for n in range(1, 2 * T + 1):
        if 2 * n + 2 * abs(N - n) > T4: continue
        out = add(out, sh(mul(gt(n), Ec(N - n)), 2 * n))
    return out
for N in range(1, 12):
    ap = sh(mul(PINF2, fN(N)), -2 * N)
    d = add(add(ap, scal(ONE, N), -1), rr, -1)
    ok &= all(e >= 4 * N for e in d if e <= T4 - 2 * N); cnt += 1
for N in range(0, 12):
    am = sh(mul(PINF2, fN(-N)), -2 * N)
    d = add(am, rr, -1)
    ok &= all(e >= 4 * (N + 2) for e in d if e <= T4 - 2 * N); cnt += 1
report("8. Lemma 9.4: the Laurent coefficients of E L~, and r = D(Q) - D(Q^2), N <= 11", ok, cnt)
# 9: Proposition 9.5 and Theorem 9.1
ok, cnt = True, 0
for ka in range(1, 10):
    d = add(add(sh(YT[ka], -4 * ka), scal(ONE, ka), -1), DQ2, 2)
    ok &= all(e >= 4 * ka for e in d if e <= T4 - 4 * ka); cnt += 1
for ka in range(0, 10):
    ok &= (YT[ka] == scal(sh(Wv(ka), 4 * ka), -2)); cnt += 1
report("9. Proposition 9.5 and Theorem 9.1: y~_kappa = -2 V_{-kappa}, kappa <= 9, below Q^%d" % T, ok, cnt)
# 10: Lemma 9.6 (the folding of the second family)
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        beta = 2 * k + 1 - 2 * l
        for j in range(0, k + 1):
            alpha = 2 * k - 2 * j
            rhs = {}
            for a_ in range(0, 2 * T + 2):
                for b_ in range(0, 2 * T + 2):
                    n = a_ + b_ + 1
                    e4 = 4 * a_ * b_ + 2 * b_ * (b_ + 1) + 2 * n
                    if e4 > T4: break
                    f = add(bb(k, l, n + j), bb(k, l, n - j - 2), -1)
                    if f: rhs = add(rhs, sh(f, e4))
            ok &= (sh(cone2(k, alpha, beta), 2 * j) == rhs); cnt += 1
report("10. Lemma 9.6: the folding of the second family, k <= %d, below Q^%d" % (KMAX, T), ok, cnt)
# ---- Section 10 -----------------------------------------------------------------------------------------
def pmul(a, b):                                              # exact product (no cut)
    r = {}
    for e, v in a.items():
        for f, w in b.items(): r[e + f] = r.get(e + f, 0) + v * w
    return {e: v for e, v in r.items() if v}
def padd(a, b, c=1):
    r = dict(a)
    for e, v in b.items():
        w = r.get(e, 0) + c * v
        if w: r[e] = w
        else: r.pop(e, None)
    return r
def psh(a, d): return {e + d: v for e, v in a.items()}
def negpoch(m):                                              # (-Q; Q)_m, exact
    out = {0: Fr(1)}
    for i in range(1, m + 1): out = pmul(out, {0: Fr(1), 4 * i: Fr(1)})
    return out
def qb_sq(A, B): return {2 * e: v for e, v in qb(A, B).items()}          # Gaussian binomial in the base Q^2
OM = {}
def om(r):                                                   # omega~_r: {i: coefficient of x^{-i}}, closed form of Lemma 10.1 (i)
    if r not in OM:
        d = {}
        for t in range(0, (r - 1) // 2 + 1 if r >= 1 else 0):
            m = r - 1 - 2 * t
            d[m] = psh(scal(pmul(negpoch(m), qb_sq(r - 1 - t, t)), (-1) ** t), 4 * t * t)
        OM[r] = d
    return OM[r]
def om_from_q(r):                                            # the formula of Theorem 2.8 in q, then q -> 1/Q
    d = {}
    for t in range(0, (r - 1) // 2 + 1):
        m = r - 1 - 2 * t
        cq = psh(scal(pmul(negpoch(m), qb_sq(r - 1 - t, t)), (-1) ** t), -4 * (t * t + 2 * t * m + m * (m + 1) // 2))
        d[m] = inv(cq)
    return d
def xpadd(P, i, c):
    v = padd(P.get(i, {}), c)
    if v: P[i] = v
    else: P.pop(i, None)
def om_step(r):                                              # the right side of Lemma 10.1 (ii), from the operations on x
    P = {}
    for i, a in om(r).items():                               # a x^{-i}
        xpadd(P, i - 1, psh(a, -4)); xpadd(P, i + 1, a)                               # (x/Q + 1/x) a x^{-i}
        xpadd(P, i - 1, scal(psh(a, 4 * i - 4), -1)); xpadd(P, i + 1, psh(a, 4 * i + 4))   # -(x/Q - Q/x) a Q^i x^{-i}
    for i, a in om(r - 1).items(): xpadd(P, i, scal(psh(a, -4), -1))
    return P
ok, cnt = True, 0
for r in range(1, 10):
    ok &= (om(r) == om_from_q(r)); cnt += 1
    ok &= (om_step(r) == om(r + 1)); cnt += 1
    ok &= all(0 <= i <= r - 1 and (r - 1 - i) % 2 == 0 for i in om(r)); cnt += 1
for r in range(0, 7):
    tot = {}
    for a in om(r).values(): tot = padd(tot, a)
    ok &= (tot == gt(r)); cnt += 1
ok &= (om(2) == {1: {0: Fr(1), 4: Fr(1)}}) and (om(3) == {2: pmul({0: Fr(1), 4: Fr(1)}, {0: Fr(1), 8: Fr(1)}), 0: {4: Fr(-1)}}); cnt += 1
report("11. Lemma 10.1: the weights in closed form, the recurrence (r <= 9), the value at 1 (r <= 6)", ok, cnt)
# 12: Lemma 10.2 (ii)
def Vfull(j):                                                # V_j; exact below Q^(T - max(j, 0))
    return sh(Wv(-j), -4 * j) if j <= 0 else Vser(j)
def zeta(vec):                                               # multiplication by z + 1/z in the basis H_lambda
    out = {}
    for la, c in vec.items():
        xpadd(out, la + 1, c)
        if la >= 1: xpadd(out, la - 1, padd(c, psh(c, 4 * la), -1))
    return out
def Uz(c, vec):                                              # U_c(z) vec
    if c < 0: return {}
    a, b = {}, dict(vec)
    for _ in range(c):
        n = zeta(b)
        for la, v in a.items(): xpadd(n, la, scal(v, -1))
        a, b = b, n
    return b
def cutq(a, c4): return {e: v for e, v in a.items() if e <= c4}
ok, cnt = True, 0
CUT = T4 - 4 * 10
for r in range(0, 6):
    for ka in range(0, 6):
        lhs = {}
        for i, a in om(r).items(): lhs = add(lhs, sh(mul(a, Vfull(i - ka)), -2 * ka))
        rhs = {}
        if r >= 1:
            for la, c in Uz(r - 1, {ka: ONE}).items():       # M_2[U_r H_kappa], U_r = q^{(1-r)/2} U_{r-1}
                rhs = add(rhs, sh(mul(c, Vfull(-la)), 2 * (1 - r) - 2 * la))
        for i in range(1, r):                                # (tau(Gamma~_r H_kappa))(Q)
            for la, c in Uz(r - i - 1, {ka: ONE}).items():
                rhs = add(rhs, sh(mul(c, gt(i)), 2 * (1 - (r - i)) + 2 * la))
        ok &= (cutq(lhs, CUT) == cutq(rhs, CUT)); cnt += 1
report("12. Lemma 10.2 (ii), r <= 5, kappa <= 5, below Q^%d" % (CUT // 4), ok, cnt)
# 13: Theorem 2.8
def tiltrow(k, r, rho):                                      # M_rho[omega_r; V] of (10.1)
    out = {}
    for ka in range(0, 2 * T + 2):
        v = {e: c for e, c in V(k, ka, 1, rho).items() if e <= T4}
        if not v: continue
        lam = {}
        for i, a in om(r).items(): lam = add(lam, mul(a, Vfull(i - ka)))
        out = add(out, sh(mul(mul(v, lam), ipoch(ka)), -2 * ka))
    return out
def target(k, l, r):
    return add(scal(cone2(k, 2 * k + 2 - 2 * r, 2 * k + 1 - 2 * l), Fr(-1, 2)), gt(r - l) if r - l >= 1 else {})
def rule_T(k, l, r):                                         # (10.1); k = 1: the single term
    if k == 1:
        out = {}
        for i, a in om(r).items(): out = add(out, mul(a, Vfull(i)))
        return out
    out = {}
    for rho in range(1, k + 1): out = add(out, mul(Cm(k, l, rho), tiltrow(k, r, rho)))
    return out
ok, cnt = True, 0
CUT = T4 - 4 * 12
RT = {}
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        for r in range(1, k + 3):
            RT[(k, l, r)] = rule_T(k, l, r)
            if r <= k + 1: ok &= (cutq(RT[(k, l, r)], CUT) == cutq(target(k, l, r), CUT)); cnt += 1
report("13. Theorem 2.8 through (10.1), k <= %d, all l, 1 <= r <= k + 1, below Q^%d" % (KMAX, CUT // 4), ok, cnt)
ok, cnt = True, 0
k = 2
for l in (1, 2):
    for r in (2, 3):
        rule = {}
        for s_ in range(0, 14):
            for ka in range(0, 18):
                ph = COL["Phi"](k, l, 0, s_ + ka)
                if not ph: continue
                num = {}
                for mu_, pol in ph.items():
                    for e, c in pol.items():
                        ee = e + 4 * (s_ * (s_ + 1) // 2 - mu_ * s_)
                        num[ee] = num.get(ee, 0) + c
                num = {e: Fr(c) for e, c in num.items() if c and e <= T4}
                if not num: continue
                lat = {}
                for i, a in om(r).items(): lat = add(lat, mul(a, Vfull(i - ka)))
                rule = add(rule, mul(mul(mul(num, lat), ipoch(s_)), ipoch(ka)), (-1) ** s_)
        c4 = 4 * min(T - 12, 10)
        ok &= (cutq(rule, c4) == cutq(target(k, l, r), c4)); cnt += 1
report("14. Theorem 2.8 for k = 2, r = 2, 3: the rule from the tuples, below Q^%d" % min(T - 12, 10), ok, cnt)
# 15: outside the theorem (Remark 10.3)
ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        ok &= (cutq(RT[(k, l, k + 2)], CUT) == cutq(target(k, l, k + 2), CUT)); cnt += 1
d4 = add(rule_T(1, 1, 4), target(1, 1, 4), -1); d5 = add(rule_T(1, 1, 5), target(1, 1, 5), -1)
ok &= (cutq(d4, CUT) == {4: Fr(1)}) and (cutq(d5, CUT) == {8: Fr(1), 12: Fr(1)}); cnt += 2
report("15. Remark 10.3: the row r = k + 2 (k <= %d) has the formula of the theorem; k = 1, r = 4, 5 differ by Q and Q^2 + Q^3" % KMAX, ok, cnt)
print("failures:", fails)
sys.exit(1 if fails else 0)
