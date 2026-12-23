"""Checks for Section 7 of the paper (the weights; Theorem 2.6 for all components).

The series arithmetic and the functions V, Cm, lattice, mu, Ec, gamma, bb, cone_minus, phi, psi are taken from
verify_rows.py (its function definitions only; its checks are not run). Series: dicts (4 * exponent of Q) -> Fraction.
 1. Lemma 7.2: the recurrence of psi~_m (exact), psi~_m(1) = gamma_m, and the polynomial identity of its proof.
 2. Lemma 7.3 (ii): Lambda_-[psi~_m tau H_kappa] = M[U_m H_kappa] + (1/2) CT[Theta E Gamma_m H_kappa].
 3. Lemma 7.5: (i) the recurrence of phi*_j (exact); (iii) phi*_n(1/Q) (exact), the polynomial identity of its proof;
    (ii) Lambda_-[phi*_j(x/Q) tau' H_kappa] = M'[(U_{j+1} - U_j) H_kappa] + constants.
 4. Lemma 7.6 (i), (ii) (exact).
 5. Lemma 7.7 (i), (ii), and (iii): the sums R_c, S_c with the matrix C against w_c.
 6. Lemma 7.8 (i) to (iv).
 7. Theorem 2.6 for A_alpha from the two parts of its proof (the sums over w_c).
Usage: python3 verify_weights.py [kmax] [T]
"""
import sys, ast, os
from fractions import Fraction as Fr
from functools import lru_cache
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
T = int(sys.argv[2]) if len(sys.argv) > 2 else 44
T4 = 4 * T
_src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_rows.py")).read()
_tree = ast.parse(_src)
_keep = [n for n in _tree.body if isinstance(n, ast.FunctionDef)]
exec(compile(ast.Module(body=_keep, type_ignores=[]), "verify_rows_functions", "exec"))
ONE = {0: Fr(1)}
fails = 0
J = 2 * T + 5 * KMAX + 12
U, W = lattice(J)
SL = 2 * KMAX * KMAX + 8
TR4 = 4 * (T - SL)
def low(a): return {e: v for e, v in a.items() if e <= TR4}
def useries(t, extra): return sh(W[t], 4 * t + extra) if t >= 0 else sh(U[-t], extra)
def ser(poly4):                                              # exact dict (4e -> c) to a truncated series
    return {e: Fr(v) for e, v in poly4.items() if e <= T4 and v}
# ---- Laurent polynomials in x over Z[Q, 1/Q]: dicts (i, e) -> c for c x^i Q^e -------------------------------
def tilde(w): return {(i, -e): c for (i, e), c in w.items()}                 # q -> 1/Q
def xq(w): return {(i, e - i): c for (i, e), c in w.items()}                 # F(x/Q)
def at_x(w, n):                                                              # value at x = Q^n: dict 4e -> c
    out = {}
    for (i, e), c in w.items(): out[4 * (e + n * i)] = out.get(4 * (e + n * i), 0) + c
    return {e: c for e, c in out.items() if c}
def gam_exact(n):
    out = {}
    for b in range(0, n): out[4 * b * (n - 1 - b)] = out.get(4 * b * (n - 1 - b), 0) + 1
    return out
def padd4(a, b, c=1):
    r = dict(a)
    for e, v in b.items():
        r[e] = r.get(e, 0) + c * v
        if r[e] == 0: del r[e]
    return r
def pshift4(a, d): return {e + d: v for e, v in a.items()}
PSI = {m: tilde(psi(m)) for m in range(0, 8)}
PHS = {-2: {(0, 0): 1}}
for j in range(-1, 7): PHS[j] = {(i - 1, e): c for (i, e), c in tilde(phi(2 * j + 3)).items()}
# 1 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for m in range(1, 7):
    rhs = p2add(p2mul({(-1, 0): 1, (1, -1): 1}, PSI[m]), p2mul({(0, 0): 1, (1, -1): -1}, xq(PSI[m])))
    rhs = p2add(rhs, p2mul({(0, -1): 1}, PSI[m - 1]), -1)
    ok &= (PSI[m + 1] == rhs); cnt += 1
for m in range(0, 8):
    ok &= (at_x(PSI[m], 0) == gam_exact(m)); cnt += 1
def grid():
    for qb_ in (Fr(2), Fr(3, 5), Fr(-7, 4), Fr(5, 3), Fr(1, 6)):
        for Y in (Fr(3), Fr(2, 7), Fr(-5, 2), Fr(7, 5), Fr(1, 4)):
            for y in (Fr(2), Fr(-3), Fr(1, 3), Fr(5, 2), Fr(-4, 7), Fr(7), Fr(9, 5)):
                yield qb_, Y, y
for qb_, Y, y in grid():
    A0, A1 = 1 - Y - Y * y, 1 - qb_ * Y - qb_ * Y * y
    l = (1 - Y) - y / Y * (1 - y * Y) * (1 - y * qb_ * Y)
    r = A0 * (1 - y / Y) * (1 - y * qb_ * Y) - y * (1 - Y) * A1
    c = 1 - Y - y / Y + (1 + qb_) * y * y - qb_ * Y * y ** 3
    ok &= (l == r == c); cnt += 1
def report(name, ok, n):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + "  (" + str(n) + ")")
    if not ok: fails += 1
report("1. Lemma 7.2: recurrence of the weights psi at 1/Q, their values at x = 1, the identity of the proof", ok, cnt)
# ---- Sym in the basis H: dicts lambda -> series -------------------------------------------------------------
def zeta(f):
    out = {}
    for la, c in f.items():
        out[la + 1] = add(out.get(la + 1, {}), c)
        if la >= 1: out[la - 1] = add(out.get(la - 1, {}), add(c, sh(c, 4 * la), -1))
    return {la: c for la, c in out.items() if c}
def sadd(f, g, c=1):
    out = dict(f)
    for la, v in g.items():
        out[la] = add(out.get(la, {}), v, c)
        if not out[la]: del out[la]
    return out
def Umul(c, f):                                              # U_c f, c >= -1
    if c < 0: return {}
    a, b = {}, f                                             # U_{-1} f, U_0 f
    for _ in range(c): a, b = b, sadd(zeta(b), a, -1)
    return b
def Mf(f):                                                   # M[f] = sum f_la q^{-la/2} u_{-la}
    out = {}
    for la, c in f.items(): out = add(out, mul(c, sh(W[la], 2 * la)))
    return out
def Mpf(f):                                                  # M'[f] = sum f_la Q^{-la-1} u_{-la-1}
    out = {}
    for la, c in f.items(): out = add(out, mul(c, W[la + 1]))
    return out
def halfCT(f):                                               # (1/2) CT[Theta E f] = sum f_la Q^{la/2}
    out = {}
    for la, c in f.items(): out = add(out, sh(c, 2 * la))
    return out
def Sig(f):
    out = {}
    for la, c in f.items(): out = add(out, c)
    return out
def Lminus(F, extra=0):                                      # Lambda_-[F], F a dict (i, e) -> c; times Q^{extra/4}
    out = {}
    for (i, e), c in F.items(): out = add(out, useries(i, 4 * e + extra), c)
    return out
# 2 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for m in range(0, 5):
    for ka in range(0, 6):
        lhs = Lminus(p2mul(PSI[m], {(ka, 0): 1}), -2 * ka)
        H = {ka: dict(ONE)}
        rhs = sh(Mf(Umul(m - 1, H)), 2 * (1 - m)) if m >= 1 else {}
        for i in range(1, m):
            rhs = add(rhs, sh(mul(gamma(i), halfCT(Umul(m - i - 1, H))), 2 * (1 + i - m)))
        ok &= (low(lhs) == low(rhs)); cnt += 1
report("2. Lemma 7.3 (ii): multiplication by the weight psi on the lattice values, m <= 4, kappa <= 5, below Q^%d" % (T - SL), ok, cnt)
# 3 --------------------------------------------------------------------------------------------------
ok, cnt = True, 0
for j in range(0, 6):
    rhs = p2add(p2mul({(-1, 0): 1, (1, 0): 1}, PHS[j - 1]), p2mul({(0, 0): 1, (1, 0): -1}, xq(PHS[j - 1])))
    rhs = p2add(rhs, PHS[j - 2], -1)
    ok &= (PHS[j] == rhs); cnt += 1
for n in range(0, 6):
    ok &= (at_x(PHS[n], -1) == padd4(pshift4(gam_exact(n + 1), 4 * (n + 1)), pshift4(gam_exact(n), 4 * n), -1)); cnt += 1
for qb_, Y, y in grid():
    A0 = 1 - Y - y / qb_ + Y * y * y / qb_
    A1 = 1 - qb_ * Y - y / qb_ + Y * y * y
    l = (1 - Y) * (1 - y) - y / (Y * qb_) * (1 - y / qb_) * (1 - y * Y) * (1 - y * qb_ * Y)
    r = A0 * (1 - y / (Y * qb_)) * (1 - y * qb_ * Y) - y * (1 - Y) * A1
    c = (1 - Y) - (1 - Y + 1 / (Y * qb_)) * y + (1 + 1 / qb_ + 1 / (Y * qb_ ** 2)) * y ** 2 - (qb_ ** -2 + 1 / qb_ + Y) * y ** 3 + Y / qb_ * y ** 4
    ok &= (l == r == c); cnt += 1
PHV = {i: ser(at_x(PHS[i], -1)) for i in range(-1, 6)}        # phi*_i(1/Q)
for j in range(-1, 4):
    for ka in range(0, 6):
        lhs = Lminus(p2mul(xq(PHS[j]), {(ka + 1, -(ka + 1)): 1}))
        H = {ka: dict(ONE)}
        rhs = Mpf(sadd(Umul(j + 1, H), Umul(j, H), -1))
        for i in range(-1, j):
            rhs = add(rhs, mul(PHV[i], Sig(Umul(j - 1 - i, H))))
        ok &= (low(lhs) == low(rhs)); cnt += 1
report("3. Lemma 7.5: recurrence of phi*, values at 1/Q, the identity of the proof, and (ii) for j <= 3, kappa <= 5", ok, cnt)
# 4 --------------------------------------------------------------------------------------------------
def Hpoly(ka, zs):                                           # H_kappa(Q^{zs/4} z): dict d -> exact poly (4e -> c)
    out = {}
    for m in range(0, ka + 1):
        d = ka - 2 * m
        out[d] = padd4(out.get(d, {}), pshift4({e: v for e, v in _qb(ka, m)}, zs * d))
    return out
ok, cnt = True, 0
for ka in range(0, 8):
    a, b = Hpoly(ka, -2), Hpoly(ka, 2)
    lhs = {d: padd4(a.get(d, {}), b.get(d, {}), -1) for d in set(a) | set(b)}
    lhs = {d: v for d, v in lhs.items() if v}
    rhs = {}
    if ka >= 1:
        for d, v in Hpoly(ka - 1, 0).items():
            w = pshift4(padd4(v, pshift4(v, 4 * ka), -1), -2 * ka)
            rhs[d + 1] = padd4(rhs.get(d + 1, {}), w); rhs[d - 1] = padd4(rhs.get(d - 1, {}), w, -1)
    rhs = {d: v for d, v in rhs.items() if v}
    ok &= (lhs == rhs); cnt += 1
def mu_exact(N, ka): return {e: v for e, v in mu(N, ka).items() if v}
for la in range(0, 6):
    for N in range(-7, 8):
        lhs = pshift4(mu_exact(N, la + 1), -2 * (la + 1))
        n_ = abs(N); sg = 1 if N >= 0 else -1                 # U_{N-1} = sg * U_{|N|-1}
        s_ = {}
        for t in range(0, n_): s_ = padd4(s_, mu_exact(n_ - 1 - 2 * t, la))
        rhs = padd4(pshift4(s_, -2 * N), pshift4(s_, 2 * N), -1)
        rhs = {e: Fr(v) * sg / 2 for e, v in rhs.items()}
        ok &= ({e: Fr(v) for e, v in lhs.items()} == rhs); cnt += 1
report("4. Lemma 7.6: the divided difference on the q-Hermite polynomials and its adjoint, exact", ok, cnt)
# 5, 6, 7 -------------------------------------------------------------------------------------------
def wc(k, l, c, n):
    out = {}
    for i in range(0, c + 1):
        out = add(out, sh(bb(k, l, n + k - c + 2 * i), 2 * (c - 2 * i)))
        out = add(out, sh(bb(k, l, n - k - 2 - c + 2 * i), 2 * (2 * i - c)), -1)
    return sh(out, -2 * (k + 1))
def gsum(f):                                                 # sum_{n >= 1} gamma_n q^{n/2} f(n)
    out = {}
    for n in range(1, 2 * T + 2 * KMAX + 8):
        fn = f(n)
        if fn: out = add(out, sh(mul(gamma(n), fn), 2 * n))
    return out
ok5, c5, ok6, c6, ok7, c7 = True, 0, True, 0, True, 0
for k in range(2, KMAX + 1):
    P = 2 * k + 1; K = k + 1
    KA = 2 * T + 5 * k + 4
    Vs = {(ka, rp): {e: v for e, v in V(k, ka, 1, rp).items() if e <= T4} for ka in range(0, KA + 1) for rp in range(1, k + 1)}
    RS = {}
    for c in range(0, k + 1):
        for rp in range(1, k + 1):
            R, S = {}, {}
            for ka in range(0, KA + 1):
                v = Vs[(ka, rp)]
                if not v: continue
                f = Umul(c, {ka: dict(ONE)})
                vq = mul(v, ipoch(ka))
                R = add(R, mul(vq, Mpf(f))); S = add(S, mul(vq, Sig(f)))
            RS[(c, rp)] = (R, S)
    for l in range(1, k + 1):
        beta = P - 2 * l
        Cs = {rho: Cm(k, l, rho) for rho in range(1, k + 1)}
        # Lemma 7.7 (i)
        for m in range(-3 * P, 3 * P):
            ok5 &= (bb(k, l, -m - 2) == scal(bb(k, l, m), -1)); c5 += 1
            b1 = bb(k, l, m + P); b0 = {e + 4 * m + 2 * P + 4: -v for e, v in bb(k, l, m).items() if e + 4 * m + 2 * P + 4 <= T4}
            ok5 &= (b1 == b0); c5 += 1
        # Lemma 7.7 (iii)
        for c in range(0, k + 1):
            lr, ls = {}, {}
            for rho in range(1, k + 1):
                R, S = RS[(c, k + 1 - rho)]
                lr = add(lr, sh(mul(Cs[rho], R), -2 * rho)); ls = add(ls, sh(mul(Cs[rho], S), -2 * rho))
            ok5 &= (low(lr) == low(scal(gsum(lambda n: wc(k, l, c, n)), Fr(-1, 2)))); c5 += 1
            ok5 &= (low(ls) == low(scal(wc(k, l, c, 0), Fr(1, 2)))); c5 += 1
        # Lemma 7.8
        def bbar(m): return sh(bb(k, l, m), -2 * m)
        for m in range(-2 * P, 2 * P):
            ok6 &= (low(bbar(P - 2 - m)) == low(bbar(m))); c6 += 1
        for m in range(0, P - 1):
            ok6 &= (bbar(m) == (dict(ONE) if m in (l - 1, P - l - 1) else {})); c6 += 1
        def Acal(a): return sh(gsum(lambda n: bb(k, l, n + a)), -2 * a)
        def Wcal(a): return add(Acal(a), sh(Acal(-a - 2), -4 * (a + 1)), -1)
        Wc = {a: Wcal(a) for a in range(0, P + 1)}
        for a in range(0, k + 1):
            ok6 &= (low(Wc[a]) == low(scal(cone_minus(k, P - 2 * a, beta), 2))); c6 += 1
        for a in range(1, k + 1):
            ok6 &= (low(add(Wc[P - a], Wc[a], -1)) == ({0: Fr(2 * ((l >= a + 1) + (l >= a)))} if l >= a else {})); c6 += 1
        for c in range(0, k + 1):
            rhs = {}
            for i in range(0, c + 1): rhs = add(rhs, Wc[k - c + 2 * i])
            ok6 &= (low(gsum(lambda n: wc(k, l, c, n))) == low(sh(rhs, -2))); c6 += 1
            if c <= k - 1:
                ok6 &= (wc(k, l, c, 0) == (sh(scal(ONE, 2), -2) if c >= k - l else {})); c6 += 1
        # Theorem 2.6 for A_alpha from the two parts of the proof
        for j in range(-1, k):
            alpha = 2 * j + 3; d = (alpha - beta) // 2
            first = gsum(lambda n: add(wc(k, l, j + 1, n), wc(k, l, j, n) if j >= 0 else {}, -1))
            second = {}
            for i in range(-1, j): second = add(second, mul(PHV[i], wc(k, l, j - 1 - i, 0)))
            rule = scal(sh(add(first, second, -1), 2), Fr(1, 2))
            want = cone_minus(k, alpha, beta)
            for i in range(1, d): want = add(want, mono(4 * i * (d - i)), -1)
            ok7 &= (low(rule) == low(want)); c7 += 1
report("5. Lemma 7.7: symmetries of b, and the sums R_c, S_c against w_c, k <= %d, below Q^%d" % (KMAX, T - SL), ok5, c5)
report("6. Lemma 7.8 (i) to (iv), k <= %d, below Q^%d" % (KMAX, T - SL), ok6, c6)
report("7. Theorem 2.6 for A_alpha from the sums over w_c, k <= %d, below Q^%d" % (KMAX, T - SL), ok7, c7)
# Lemma 7.7 (ii), coefficient by coefficient
ok, cnt = True, 0
for k in range(2, KMAX + 1):
    K = k + 1
    for rho in range(1, k + 1):
        rp = K - rho
        for d in range(-14, 15):
            lhs, rhs = {}, {}
            for j in range(-12, 13):
                for sg in (1, -1):
                    if sg * rp - 2 * K * j == d: lhs = padd4(lhs, {4 * (K * j * j - sg * rp * j) - 2 * rho: sg})
                    dd = sg * rho - 2 * K * j                 # the term of theta_{sg rho}(z/q): z^dd q^{-dd/2}
                    if dd - K == d: rhs = padd4(rhs, {4 * (K * j * j - sg * rho * j) - 2 * dd: -sg})
            ok &= (lhs == rhs); cnt += 1
report("5b. Lemma 7.7 (ii): the theta series at z/q^(1/2), k <= %d, |d| <= 14, exact" % KMAX, ok, cnt)
print("failures:", fails)
sys.exit(1 if fails else 0)
