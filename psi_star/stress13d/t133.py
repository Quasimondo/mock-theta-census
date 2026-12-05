"""Round 13d, block 4: Theorems 133, 134 and Lemma P112 (v139); Corollaries 15, 16, 17.

Own code.
 a  (E), (O) termwise: every summand of P^{(1,0)} against the matching summand of the
    J-difference (and the Pascal step K - L termwise); exponent identities in sympy
 b  Lemma P112 on finite sums and on the z-series (with the m = -1 case of P111 (b))
 c  Theorem 133 (b), (c): the coefficients g, h, g deg, h deg; the minors; i, m <= 20
 d  Theorem 134 (star), (b), (c); i <= 15, -1 <= n <= 12
 e  Corollaries 15, 16: exact identities of Laurent polynomials (denominators cleared)
    against the rule terms, i, m <= 12
 f  Corollary 17: the rows T_l[s, .] in the span of the two weights, l = 1..4, s <= 15,
    i <= 11, exact (3x3 determinants); the splitting F = f_l(kappa) + g_l(s) (sympy)
"""
import sys, time
import sympy as sp
from lp import L, gb, ONE, ZERO
from sums import K, Lsum, J, Ko, Lo, Jo, Pfam, E
from t131 import FH_series
from t135 import rule_terms, lsum, CHI

q = L.mono(1)


def mono(k):
    return L.mono(k)


# ----------------------------- termwise -----------------------------

def Kterm(i, m, a, d, top, off, kap):
    return (gb(d + top, 2 * a) * gb(i + m + off + a, 2 * d)).shift(E(a, d) - kap * d)


def jterm(i, m, a, d):        # last form of J, a -> a+1
    return -(gb(d, 2 * a + 1) * gb(i + m + a + 1, 2 * d)).shift(E(a, d) + 2 * a + 1 - d - 2 * i * d)


def joterm(i, m, a, d):
    return -(gb(d, 2 * a + 1) * gb(i + m + a + 2, 2 * d)).shift(E(a, d) + 2 * a + 1 - 2 * d - 2 * i * d)


def p10term(M, ka, a, d):
    return (gb(d + 1, 2 * a + 1) * gb(M + a + 1, 2 * d + 1)).shift(E(a, d) + a + (1 - ka) * d)


def block_a(I=9, Mx=7):
    print("== 13d.4a (E), (O) termwise ==")
    a_, d_, i_, m_ = sp.symbols("a d i m")
    Ee = lambda a, d: 2 * (a * a - a * d + d * d)
    exE = sp.expand(Ee(a_, d_ + 1) + 2 * a_ + 1 - (d_ + 1) - 2 * i_ * (d_ + 1) + (i_ + m_ + a_ + 2 - 2 * (d_ + 1))
                    + (i_ - m_ - 2) - (Ee(a_, d_) + a_ + (1 - 2 * i_) * d_))
    exO = sp.expand(Ee(a_, d_ + 1) + 2 * a_ + 1 - 2 * (d_ + 1) - 2 * i_ * (d_ + 1) + (i_ + m_ + a_ + 2 - 2 * (d_ + 1))
                    + (i_ - m_ - 1) - (Ee(a_, d_) + a_ + (1 - 2 * i_ - 1) * d_))
    print("  exponent identities (E), (O):", exE, exO)
    bad = {"pascalJ": 0, "pascalJo": 0, "E": 0, "O": 0, "Ed0": 0, "Od0": 0}
    n = 0
    for m in range(0, Mx + 1):
        for i in range(-m, I + 1):
            for d in range(0, i + m + 6):
                for a in range(0, d // 2 + 2):
                    n += 1
                    # Pascal step termwise: K-term - L-term at a+1 equals jterm at a
                    if not (Kterm(i, m, a + 1, d, 0, 0, 2 * i) - Kterm(i, m, a + 1, d, 1, 0, 2 * i) == jterm(i, m, a, d)):
                        bad["pascalJ"] += 1
                    if not (Kterm(i, m, a + 1, d, 0, 1, 2 * i + 1) - Kterm(i, m, a + 1, d, 1, 1, 2 * i + 1) == joterm(i, m, a, d)):
                        bad["pascalJo"] += 1
                    if not (p10term(i + m, 2 * i, a, d) == (jterm(i, m, a, d + 1) - jterm(i, m + 1, a, d + 1)).shift(i - m - 2)):
                        bad["E"] += 1
                    if i + m - 1 + 2 >= 0:  # J deg(i, m-1) defined
                        if not (p10term(i + m, 2 * i + 1, a, d) == (joterm(i, m - 1, a, d + 1) - joterm(i, m, a, d + 1)).shift(i - m - 1)):
                            bad["O"] += 1
                # the terms d = 0 of the differences vanish
                for a in range(0, 3):
                    if not (jterm(i, m, a, 0) - jterm(i, m + 1, a, 0)).iszero():
                        bad["Ed0"] += 1
                    if not (joterm(i, m - 1, a, 0) - joterm(i, m, a, 0)).iszero():
                        bad["Od0"] += 1
            # the a = 0 terms of K - L vanish (so the a-shift loses nothing)
    print(f"  {n} index tuples (i, m, a, d); failures:", bad)
    # summed forms, including negative i
    oks = True
    for m in range(0, Mx + 1):
        for i in range(-m, I + 1):
            oks &= Pfam(1, 0, i + m, 2 * i) == (J(i, m) - J(i, m + 1)).shift(i - m - 2)
            if i + m + 1 >= 0:
                oks &= Pfam(1, 0, i + m, 2 * i + 1) == (Jo(i, m - 1) - Jo(i, m)).shift(i - m - 1)
    print("  summed (E), (O), -m <= i <= 9, m <= 7:", oks)
    return exE == 0 and exO == 0 and all(v == 0 for v in bad.values()) and oks


def block_b(N=7):
    print("== 13d.4b Lemma P112 ==")
    ok = all(Jo(i, -1) == Jo(i, 0) + q * Ko(i, 0) for i in range(0, 20))
    print("  J deg(i,-1) = J deg(i,0) + Q U_i, i < 20:", ok)
    # z-series: H_{-1} - H_0 = Q F_0 + Q(1 - w); H_1 = (1+Q)H_0 - Q(1-Q)H_{-1} - Q^3 F_0
    Hm1 = FH_series(-1, N, "H", off=2)
    H0 = FH_series(0, N, "H", off=2)
    H1 = FH_series(1, N, "H", off=2)
    F0 = FH_series(0, N, "F", off=2)
    keys = set(Hm1) | set(H0) | set(F0) | set(H1) | {-1, 0}
    ok1 = ok2 = True
    for k in keys:
        if k > N - 2:
            continue
        lhs = Hm1.get(k, ZERO) - H0.get(k, ZERO)
        rhs = q * F0.get(k, ZERO) + (q if k == 0 else ZERO) - (q if k == -1 else ZERO)
        ok1 &= lhs == rhs
        l2 = H1.get(k, ZERO)
        r2 = (1 + q) * H0.get(k, ZERO) - q * (1 - q) * Hm1.get(k, ZERO) - mono(3) * F0.get(k, ZERO)
        ok2 &= l2 == r2
    # sum over i >= 0 of z^i J deg(i,-1) = H_{-1}/(1-z)
    acc = ZERO
    ok3 = True
    for i in range(min(Hm1), N + 1):
        acc = acc + Hm1.get(i, ZERO)
        ok3 &= acc == (Jo(i, -1) if i >= 0 else ZERO)
    print("  series identity H_{-1} - H_0 = Q F_0 + Q(1-w):", ok1, "; P111 (b) at m = -1:", ok2,
          "; generating function of J deg(., -1):", ok3, "(through z^%d)" % (N - 2))
    return ok and ok1 and ok2 and ok3


def seqs131(N):
    a = [ONE, ONE]; b = [ZERO, -ONE]; c = [ZERO, -mono(2)]; e = [ONE, 1 + q]
    for m in range(0, N):
        a.append((1 + q) * a[m + 1] - q * (1 - mono(2 * m + 1)) * a[m] - mono(2 * m + 2) * c[m])
        c.append((1 + q) * c[m + 1] - q * (1 - mono(2 * m + 2)) * c[m] - mono(2 * m + 4) * a[m + 1])
        b.append((1 + q) * b[m + 1] - q * (1 - mono(2 * m + 1)) * b[m] - mono(2 * m + 2) * e[m])
        e.append((1 + q) * e[m + 1] - q * (1 - mono(2 * m + 2)) * e[m] - mono(2 * m + 4) * b[m + 1])
    return a, b, c, e


def seqs132(N):
    A = [ONE, ZERO]; B = [ZERO, ONE]
    c = [1 + q - mono(2), 1 + q - mono(4)]; e = [-ONE, -(1 + mono(2))]
    for m in range(0, N):
        A.append((1 + q) * A[m + 1] - q * (1 - mono(2 * m + 2)) * A[m] - mono(2 * m + 2) * c[m])
        c.append((1 + q) * c[m + 1] - q * (1 - mono(2 * m + 3)) * c[m] - mono(2 * m + 6) * A[m + 1])
        B.append((1 + q) * B[m + 1] - q * (1 - mono(2 * m + 2)) * B[m] - mono(2 * m + 2) * e[m])
        e.append((1 + q) * e[m + 1] - q * (1 - mono(2 * m + 3)) * e[m] - mono(2 * m + 6) * B[m + 1])
    return A, B, c, e


def block_c(N=20):
    print(f"== 13d.4c Theorem 133 (b), (c), i, m <= {N} ==")
    a, b, c, e = seqs131(N + 4)
    A, B, co, eo = seqs132(N + 4)
    g = [(c[m] - c[m + 1]).shift(-m - 2) for m in range(N + 3)]
    h = [(e[m] - e[m + 1]).shift(-m - 2) for m in range(N + 3)]
    go = [ONE] + [(co[m - 1] - co[m]).shift(-m - 2) for m in range(1, N + 3)]
    ho = [ZERO] + [(eo[m - 1] - eo[m]).shift(-m - 2) for m in range(1, N + 3)]
    okE = okO = True
    for i in range(N + 1):
        K0, J0, U, V = K(i, 0), J(i, 0), Ko(i, 0), Ko(i, 1)
        for m in range(N + 1):
            okE &= Pfam(1, 0, i + m, 2 * i) == (g[m] * K0 + h[m] * J0).shift(i)
            okO &= Pfam(1, 0, i + m, 2 * i + 1) == (go[m] * U + ho[m] * V).shift(i)
    print("  even:", okE, "; odd (incl. O_0):", okO)
    me = [[Pfam(1, 0, i + m, 2 * i) for m in (0, 1)] for i in (0, 1)]
    mo = [[Pfam(1, 0, i + m, 2 * i + 1) for m in (0, 1)] for i in (0, 1)]
    de = me[0][0] * me[1][1] - me[0][1] * me[1][0]
    do = mo[0][0] * mo[1][1] - mo[0][1] * mo[1][0]
    print("  even values:", me, " minor:", de)
    print("  odd minor:", do)
    print("  g_0..2:", g[:3], "| h_0..2:", h[:3])
    return okE and okO and de == mono(2) and do == ONE, (a, b, c, e, A, B, co, eo, g, h, go, ho)


def block_d(seqs, I=15, Nn=12):
    print(f"== 13d.4d Theorem 134, i <= {I}, -1 <= n <= {Nn} ==")
    a, b, c, e, A, B, co, eo, g, h, go, ho = seqs
    okst = True
    for M in range(0, 13):
        for ka in range(-2, 11):
            okst &= Pfam(1, 1, M - 2, ka) == ((Pfam(1, 0, M, ka) - Pfam(1, 0, M - 1, ka)).shift(-M) - Pfam(0, 0, M, ka)).shift(ka - 1)
    print("  (star), M <= 12, -2 <= kappa <= 10:", okst)
    G = {}; H = {}; Go = {}; Ho = {}
    for n in range(-1, Nn + 1):
        G[n] = (g[n + 2] - g[n + 1]).shift(-n - 3) - a[n + 2].shift(-1)
        H[n] = (h[n + 2] - h[n + 1]).shift(-n - 3) - b[n + 2].shift(-1)
        Go[n] = (go[n + 2] - go[n + 1]).shift(-n - 2) - A[n + 1]
        Ho[n] = (ho[n + 2] - ho[n + 1]).shift(-n - 2) - B[n + 1]
    okb = True
    for i in range(I + 1):
        K0, J0, U, V = K(i, 0), J(i, 0), Ko(i, 0), Ko(i, 1)
        for n in range(-1, Nn + 1):
            okb &= Pfam(1, 1, i + n, 2 * i) == (G[n] * K0 + H[n] * J0).shift(2 * i)
            okb &= Pfam(1, 1, i + n, 2 * i + 1) == (Go[n] * U + Ho[n] * V).shift(2 * i)
    print("  (b) even and odd:", okb)
    print("  G_-1 =", G[-1], " H_-1 =", H[-1], " Go_-1 =", Go[-1], " Ho_-1 =", Ho[-1])
    me = [[Pfam(1, 1, i + n, 2 * i) for n in (0, 1)] for i in (0, 1)]
    mo = [[Pfam(1, 1, i + n, 2 * i + 1) for n in (0, 1)] for i in (0, 1)]
    de = me[0][0] * me[1][1] - me[0][1] * me[1][0]
    do = mo[0][0] * mo[1][1] - mo[0][1] * mo[1][0]
    print("  minors at i, n in {0,1}: even", de, "; odd", do)
    return okst and okb and de == mono(4) - mono(2) - q and do == -q


def block_e(N=12):
    print(f"== 13d.4e Corollaries 15, 16 against the rule terms, i, m <= {N} ==")
    A, B, co, eo = seqs132(N + 2)
    ok15 = ok16 = True
    for m in range(N + 1):
        C, Dm = K(0, m), K(1, m)
        for i in range(N + 1):
            num = lsum(rule_terms(1, 2 * m, 2 * i))   # T * (Q)_{2i}(Q)_{2m} * (-1)^s
            rhs = (2 * C - Dm).shift(m * m + i * i - i) * K(i, 0) + (Dm - C).shift(m * m - 1 + i * i - i + 1) * K(i, 1)
            ok15 &= num == rhs
            numo = -lsum(rule_terms(1, 2 * m + 1, 2 * i + 1))
            rhso = -(A[m] * Ko(i, 0) + B[m] * Ko(i, 1)).shift(m * m + m + i * i)
            ok16 &= numo == rhso
    print("  Corollary 15:", ok15, "; Corollary 16:", ok16)
    return ok15 and ok16


def det3(r):
    (a, b, c), (d, e, f), (g, h, k) = r
    return a * (e * k - f * h) - b * (d * k - f * g) + c * (d * h - e * g)


def block_f(S=15, I=11):
    print(f"== 13d.4f Corollary 17, l = 1..4, s <= {S}, i <= {I} ==")
    # F splitting
    s_, ka_ = sp.symbols("s kappa")
    oksplit = True
    for l in range(1, 5):
        x1, x2, x3 = CHI[l]
        chi = x1 + x2 + x3
        M = (s_ + ka_ - chi) / 2
        F = M ** 2 + M * (x1 + x2 + 2 * x3 - ka_) + chi + x1 * x2 + x1 * x3 + x2 * x3 - ka_ * chi + ka_ * (ka_ - 1) / 2
        Fe = sp.expand(F)
        mixed = sp.Poly(Fe, s_, ka_).coeff_monomial(s_ * ka_)
        fk = sp.expand(Fe.subs(s_, 0) - Fe.subs({s_: 0, ka_: 0}))
        oksplit &= mixed == 0 and sp.expand(fk - (ka_ ** 2 / 4 - ka_ * (1 + x1 + x2) / 2)) == 0
        # exponent check of the proof: f(2i) + (chi1+chi2) i = i^2 - i
        i_ = sp.symbols("i")
        oksplit &= sp.expand(fk.subs(ka_, 2 * i_) + (x1 + x2) * i_ - (i_ ** 2 - i_)) == 0
        oksplit &= sp.expand(fk.subs(ka_, 2 * i_ + 1) + (x1 + x2) * i_ - i_ ** 2).free_symbols == set()
    print("  F = f_l(kappa) + g_l(s), f_l as stated, exponents i^2 - i / i^2 + const:", oksplit)
    we = [(K(i, 0).shift(i * i - i), K(i, 1).shift(i * i - i + 1)) for i in range(I + 1)]
    wo = [(Ko(i, 0).shift(i * i), Ko(i, 1).shift(i * i + 2)) for i in range(I + 1)]
    ok = True
    rows = 0
    for l in range(1, 5):
        chi = sum(CHI[l])
        for s in range(S + 1):
            for par, base in ((0, we), (1, wo)):
                Ns = []
                for i in range(I + 1):
                    ka = 2 * i + par
                    if (s + ka - chi) % 2:
                        Ns = None
                        break
                    Ns.append(lsum(rule_terms(l, s, ka)))
                if Ns is None:
                    continue
                rows += 1
                for i in range(2, I + 1):
                    dt = det3([[Ns[0], base[0][0], base[0][1]], [Ns[1], base[1][0], base[1][1]], [Ns[i], base[i][0], base[i][1]]])
                    if not dt.iszero():
                        ok = False
                        print("   not in span:", l, s, par, i)
    m2e = we[0][0] * we[1][1] - we[0][1] * we[1][0]
    m2o = wo[0][0] * wo[1][1] - wo[0][1] * wo[1][0]
    print(f"  {rows} rows (l, s, parity); all in the span of the two weights: {ok}; base minors {m2e} | {m2o}")
    # control: a perturbed row is not in the span
    bad = [lsum(rule_terms(1, 2, 2 * i)) + (ONE if i == 3 else ZERO) for i in range(I + 1)]
    dt = det3([[bad[0], we[0][0], we[0][1]], [bad[1], we[1][0], we[1][1]], [bad[3], we[3][0], we[3][1]]])
    print("  control (row perturbed at i = 3) detected:", not dt.iszero())
    return oksplit and ok and not dt.iszero()


if __name__ == "__main__":
    t0 = time.time()
    which = sys.argv[1] if len(sys.argv) > 1 else "abcdef"
    r = {}
    if "a" in which: r["a"] = block_a()
    if "b" in which: r["b"] = block_b()
    if "c" in which or "d" in which:
        okc, seqs = block_c()
        r["c"] = okc
        if "d" in which: r["d"] = block_d(seqs)
    if "e" in which: r["e"] = block_e()
    if "f" in which: r["f"] = block_f()
    print("13d.4 results:", r, f"({time.time() - t0:.1f}s)")
