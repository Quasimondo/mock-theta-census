"""Proofreading check of main.tex, Sections 8 and 9 (the second family), Claude Opus 5.5, 23 Dec 2026.

Own code; nothing imported from anc/. Theorem 2.7 itself from the rule (2.11) was checked for k = 1, 2 in
check_sections_1_4_opus.py, test 8; here the chain (8.4) <- Corollary 8.3, Theorem 9.1, Theorem 9.7 is checked piece by piece. The helpers (series with Fraction exponents in Q, Gaussian binomials,
X, V_kappa(r, rho), C, N(rho, sigma), cone sums, Theta, E) are those of my check_section_6_opus.py.

  1  (8.1) Omega(M) = Q^M (Omega(M-2) + 2) for all M, Omega(-r) = -2 - Omega(r-2); the closed form of Omega(r).
  2  Lemma 8.1 (i) for i <= 5, (ii) for two families of monomials c_m.
  3  Lemma 8.2: A_j from (8.2); (i) for |j| <= 8; (ii) A_0 = -sigma*(Q^2), A_{-1} = -sigma(-Q); (iii) for kappa <= 10.
  4  Corollary 8.3: V_j = Q^{-j} A_j / 2 against the V_j of (2.11) (from sigma*, sigma and the relation), |j| <= 10.
  5  Lemma 9.2 (i) from the constant-term definition of x~_m; (ii); the polynomial identities (P1), (P2) exactly at
     random rational points.
  6  Lemma 9.3 (i)-(iii) from the definitions; Theorem 9.1 (V_{-kappa} = -y~_kappa / 2), kappa <= 7.
  7  Lemma 9.4 (i), (ii); Proposition 9.5.
  8  Lemma 9.6 (the folding of the second family) against (2.4) with p = 2k+2, k <= 4, all l, 0 <= j <= k.
  9  Theorem 9.7 from the lattice values V_{-kappa}, k <= 3, all r, l; Corollary 9.8.
"""
from fractions import Fraction as Fr
import importlib.util, os, sys, random
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("c6", os.path.join(here, "check_section_6_opus.py"))
c6 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c6)
tr, add, neg, sc, sh, mul, eq, ONE, mono = c6.tr, c6.add, c6.neg, c6.sc, c6.sh, c6.mul, c6.eq, c6.ONE, c6.mono
gb, poch, ipoch, ipinf, X, V, Nfun, Cmat, zmul, zadd = c6.gb, c6.poch, c6.ipoch, c6.ipinf, c6.X, c6.V, c6.Nfun, c6.Cmat, c6.zmul, c6.zadd
T = c6.T
BIG = 10 ** 6
fails = 0
def report(name, ok, extra=""):
    global fails
    print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
    fails += (not ok)

def gam(n):
    return add(*[mono(b * (n - 1 - b)) for b in range(n)]) if n >= 1 else {}
def Om(r):
    return sh(gam(r), Fr(r)) if r >= 0 else neg(gam(-r))
def poch_b(a, step, n, t=None):   # (Q^a; Q^step)_n, n may be infinite (None): truncated
    t = T + 4 if t is None else t
    r = dict(ONE)
    i = 0
    while (n is None and a + step * i <= t) or (n is not None and i < n):
        r = mul(r, add(ONE, mono(a + step * i, -1)), t)
        i += 1
    return r
def sigma(t):
    r = {}
    for n in range(0, 60):
        if Fr(n * (n + 1), 2) > t:
            break
        d = dict(ONE)
        for i in range(1, n + 1):
            d = mul(d, add(ONE, mono(i)), BIG)
        r = add(r, mul(mono(Fr(n * (n + 1), 2)), c6_inv(d, t), t))
    return tr(r, t)
def c6_inv(a, t):
    # inverse of a power series with constant term 1 (Fraction exponents allowed, integral here)
    a = {int(e): c for e, c in a.items()}
    r = {0: Fr(1)}
    for n in range(1, int(t) + 1):
        s_ = sum(a.get(k, 0) * r.get(n - k, 0) for k in range(1, n + 1))
        if s_:
            r[n] = -s_
    return {Fr(e): c for e, c in r.items()}
def sigma_star(t):
    r = {}
    for n in range(1, 60):
        if n * n > t:
            break
        d = poch_b(1, 2, n, BIG)
        r = add(r, sc(mul(mono(n * n), c6_inv(d, t), t), 2 * (-1) ** n))
    return tr(r, t)
def subst(a, f):
    if f == -1:
        return {e: c * (-1) ** (int(e) % 2) for e, c in a.items()}
    return {e * f: c for e, c in a.items()}

def main():
    # 1
    ok = all(eq(Om(M), mul(mono(M), add(Om(M - 2), mono(0, 2)), BIG), BIG) for M in range(-10, 11))
    ok &= all(eq(Om(-r), add(mono(0, -2), neg(Om(r - 2))), BIG) for r in range(1, 11))
    ok &= all(eq(Om(r), add(*[mono(a * (r + 1 - a)) for a in range(1, r + 1)]), BIG) for r in range(1, 11))
    report("1 (8.1) and the closed form of Omega", ok)

    # 2
    ok2 = True
    for i in range(0, 6):
        lhs = {}
        for N in range(i + 1, T + 3):
            lhs = add(lhs, mul(mono((i + 1) * N), poch_b(N + 1, 1, None), T))
        rhs = {}
        for n in range(i, T + 2):
            rhs = add(rhs, mul(mul(mono(n + 1), poch(n), BIG), gb(n, i), T))
        ok2 &= eq(lhs, sh(rhs, Fr(i * (i + 1))), T)
    for cm in (lambda m: mono(-m * (m - 1)), lambda m: mono(1 - Fr(m * (m + 1), 2), 3)):
        lhs = {}
        for N in range(1, T + 3):
            inner = {}
            for m in range(1, N + 1):
                inner = add(inner, mul(cm(m), mono(m * N), BIG))
            lhs = add(lhs, mul(poch_b(N + 1, 1, None), inner, T))
        rhs = {}
        for n in range(0, T + 2):
            inner = {}
            for i in range(0, n + 1):
                inner = add(inner, mul(mul(cm(i + 1), mono(i * (i + 1)), BIG), gb(n, i), BIG))
            rhs = add(rhs, mul(mul(mono(n + 1), poch(n), BIG), inner, T))
        ok2 &= eq(lhs, rhs, T - 2)
    report("2 Lemma 8.1 (i) i <= 5, (ii) for c_m = Q^{-m(m-1)} and 3Q^{1-m(m+1)/2}", ok2)

    # 3
    TT = T + 4
    def Acal(j):
        r = {}
        for N in range(0, TT + 12):
            if 2 * N + j > TT + 6 and 2 * N + j > 0 and min(Om(2 * N + j), default=0) > TT:
                break
            r = add(r, mul(poch_b(2 * N + 2, 2, None, TT), Om(2 * N + j), TT))
        return tr(r, TT)
    A = {j: Acal(j) for j in range(-12, 11)}
    ok3 = all(eq(A[j - 2], add(mul(add(ONE, mono(-j)), A[j], TT), mono(0, -2)), T - 12) for j in range(-10, 11))
    ss = sigma_star(TT); sg = sigma(TT)
    ok3ii = eq(A[0], neg(subst(ss, 2)), T) and eq(A[-1], neg(subst(sg, -1)), T)
    Dq2 = {}
    for n in range(1, TT + 1):
        for d in range(1, TT // (2 * n) + 1):
            Dq2 = add(Dq2, mono(2 * n * d))
    ok3iii = all(eq(add(A[-k], mono(0, k), sc(Dq2, -2)), {}, k - 1) for k in range(1, 11))
    report("3 Lemma 8.2 (i), |j| <= 10", ok3)
    report("3 Lemma 8.2 (ii) A_0 = -sigma*(Q^2), A_{-1} = -sigma(-Q)", ok3ii)
    report("3 Lemma 8.2 (iii) A_{-kappa} = -kappa + 2D(Q^2) + O(Q^kappa), kappa <= 10", ok3iii)

    # 4 V_j from (2.11)
    Vv = {0: tr(sc(subst(ss, 2), Fr(-1, 2)), TT), -1: tr(sh(sc(subst(sg, -1), Fr(-1, 2)), Fr(1)), TT)}
    for j in range(1, 11):
        Vv[j] = tr(mul(add(ONE, sh(Vv[j - 2], Fr(j - 2))), c6_inv(add(ONE, mono(j)), TT), TT), TT)
    for jj in range(0, -41, -1):
        Vv[jj - 2] = tr(sh(add(mul(add(ONE, mono(jj)), Vv[jj], TT), neg(ONE)), Fr(2 - jj)), TT)
    ok4 = all(eq(Vv[j], sh(sc(A[j], Fr(1, 2)), Fr(-j)), T - 12) for j in range(-10, 11))
    report("4 Corollary 8.3 V_j = Q^{-j} A_j / 2, |j| <= 10", ok4)

    # constant terms: Theta, E, L~
    TT2 = T
    def theta_z():
        th = {0: dict(ONE)}
        for i in range(0, TT2 + 1):
            th = zmul(th, {0: dict(ONE), 2: mono(i, -1)}, TT2)
            th = zmul(th, {0: dict(ONE), -2: mono(i, -1)}, TT2)
            if i >= 1:
                th = zmul(th, {0: add(ONE, mono(i, -1))}, TT2)
        return th
    Th = theta_z()
    E = {}
    for a in range(0, 2 * TT2 + 2):
        for b in range(0, 2 * TT2 + 2 - a):
            if Fr(a + b, 2) <= TT2:
                E = zadd(E, {a - b: mul(mono(Fr(a + b, 2)), mul(ipoch(a, TT2), ipoch(b, TT2), TT2), TT2)})
    def gt(n):
        return add(*[mono(Fr(b * (2 * n - 1 - b), 2)) for b in range(n)]) if n >= 1 else {}
    Lt = {}
    for n in range(1, 2 * TT2 + 3):
        Lt = zadd(Lt, {n: mul(mono(Fr(n, 2)), gt(n), BIG)})
    def H(k): return {k - 2 * m: gb(k, m) for m in range(k + 1)}
    def CT(*fs):
        r = {0: dict(ONE)}
        for f in fs:
            r = zmul(r, f, TT2)
        return r.get(0, {})
    ok_gt = all(eq(gt(n + 1), add(ONE, mul(mono(n), gt(n), BIG)), BIG) for n in range(0, 12))
    ok_Lt = True
    Ltx = {}
    for a in range(0, 12):
        for b in range(0, 12):
            Ltx = zadd(Ltx, {a + b + 1: mono(a * b + Fr(b * (b + 1), 2))})
    ok_Lt = all(eq(Ltx.get(n, {}), gt(n), 10) for n in range(1, 12))
    report("5 gamma~_{n+1} = 1 + Q^n gamma~_n, and the double-sum form of L~", ok_gt and ok_Lt)

    # 5 Lemma 9.2
    xt = {m: sh(CT(Th, H(m), Lt), Fr(m, 2)) for m in range(0, 9)}
    def emj(m, j):
        if j == 0:
            return mono(0, 2) if m == 0 else poch(m)
        return mul(mul(add(ONE, mono(m + 2 * j, -1)), poch(m + j - 1), BIG), c6_inv(poch(j), TT2 + 4), TT2 + 4)
    ok5 = True
    for m in range(0, 7):
        r = {}
        for j in range(0, TT2 + 2):
            r = add(r, sc(mul(mul(mono(Fr(j * (j + 1), 2)), emj(m, j), TT2 + 4), gt(m + 2 * j), TT2 + 4), (-1) ** j))
        ok5 &= eq(xt[m], sh(r, Fr(m)), TT2 - 4)
    def phim(m):
        r = {}
        for j in range(0, TT2 + 2):
            r = add(r, sc(mul(mono(Fr(j * (j + 1), 2)), gb(m + j, j), TT2 + 4), (-1) ** j))
        return tr(r, TT2 + 4)
    ok5ii = all(eq(xt[m + 2], add(mul(mono(m + 2), xt[m], BIG), neg(mul(mono(1), xt[m + 1], BIG)), sc(mul(mul(mono(m + 2), poch(m), BIG), phim(m), TT2 + 4), 2)), TT2 - 4) for m in range(0, 6))
    random.seed(3)
    okP = True
    for _ in range(30):
        th, xi, Q = (Fr(random.randint(-9, 9) or 1, random.randint(1, 7)) for _ in range(3))
        pi = lambda x: 1 + x - th * x * x
        c = (1 - th * xi ** 2) / (th * xi ** 2) - (1 - th * xi) * (1 - Q * th * xi ** 2) / th - Q * xi ** 2 * (1 - th * xi) * (1 - Q * th * xi) * (1 - Q ** 2 * th * xi ** 2)
        d = (1 - th * xi ** 2) / (th * xi ** 2) + (1 - th * xi) * (1 - Q * th * xi) * (1 - Q ** 2 * th * xi ** 2) / th
        okP &= th * xi ** 2 * c == (1 - xi) * pi(xi) + Q ** 2 * th ** 2 * xi ** 5 * (1 - th * xi) * pi(Q * xi)
        okP &= (1 - xi) * pi(xi) - th * xi ** 2 * d + 2 * xi ** 2 * (1 - th * xi) == Q * th * xi ** 3 * (1 - th * xi) * pi(Q * xi)
    report("5 Lemma 9.2 (i) from the constant terms, m <= 6", ok5)
    report("5 Lemma 9.2 (ii), m <= 5", ok5ii)
    report("5 (P1), (P2) exactly at 30 random rational points", okP)

    # 6 Lemma 9.3, Theorem 9.1
    Gt = {}
    for i in range(0, 7):
        r = {}
        for l in range(0, TT2 + 2):
            if i + l in xt:
                r = add(r, mul(xt[i + l], ipoch(l, TT2), TT2))
            else:
                xt[i + l] = sh(CT(Th, H(i + l), Lt), Fr(i + l, 2))
                r = add(r, mul(xt[i + l], ipoch(l, TT2), TT2))
        Gt[i] = tr(r, TT2)
    yt = {k: sh(CT(Th, E, H(k), Lt), Fr(k, 2)) for k in range(0, 8)}
    ok6i = True
    for i in range(0, 6):
        r = {}
        for k in range(0, i + 1):
            r = add(r, sc(mul(mul(gb(i, k), mono(Fr((i - k) * (i - k + 1), 2)), BIG), yt[k], TT2), (-1) ** (i - k)))
        ok6i &= eq(Gt[i], r, TT2 - 6)
    ok6ii = all(eq(add(Gt[i + 2], mul(add(mono(1), mono(i + 2)), Gt[i + 1], TT2), neg(mul(mono(i + 2), Gt[i], TT2))), sc(mul(mono(i + 2), poch(i), BIG), 2), TT2 - 6) for i in range(0, 5))
    ok6iii = all(eq(yt[k + 2], add(mul(add(mono(2), mono(k + 2)), yt[k], TT2), mono(k + 2, 2)), TT2 - 6) for k in range(0, 6))
    ok6T = all(eq(Vv[-k], sc(yt[k], Fr(-1, 2)), TT2 - 6) for k in range(0, 8))
    report("6 Lemma 9.3 (i), i <= 5", ok6i)
    report("6 Lemma 9.3 (ii), i <= 4", ok6ii)
    report("6 Lemma 9.3 (iii), kappa <= 5", ok6iii)
    report("6 Theorem 9.1: V_{-kappa} = -y~_kappa / 2, kappa <= 7", ok6T)

    # 7 Lemma 9.4, Proposition 9.5
    r_ = {}
    for i in range(1, TT2 + 2):
        for t in range(0, TT2 + 2):
            if Fr(i * (i + 1 + 2 * t), 2) <= TT2 + 2:
                r_ = add(r_, mono(Fr(i * (i + 1 + 2 * t), 2)))
    D1 = {}
    for n in range(1, TT2 + 3):
        for d in range(1, TT2 // n + 2):
            if n * d <= TT2 + 2:
                D1 = add(D1, mono(n * d))
    ok7ii = eq(r_, add(D1, neg(Dq2)), TT2)
    EL = zmul(E, Lt, TT2)
    ok7i = True
    for N in range(1, 9):
        ap = mul(mul(poch_inf_sq(TT2), EL.get(N, {}), TT2), mono(Fr(-N, 2)), TT2)
        ok7i &= eq(ap, add(mono(0, N), r_), N - 1)
    for N in range(0, 9):
        am = mul(mul(poch_inf_sq(TT2), EL.get(-N, {}), TT2), mono(Fr(-N, 2)), TT2)
        ok7i &= eq(am, r_, min(N + 1, TT2 - 2))
    ok7P = all(eq(sh(yt[k], Fr(-k)), add(mono(0, k), sc(Dq2, -2)), k - 1) for k in range(1, 8))
    report("7 Lemma 9.4 (i), N <= 8", ok7i)
    report("7 Lemma 9.4 (ii) r = D(Q) - D(Q^2)", ok7ii)
    report("7 Proposition 9.5, kappa <= 7", ok7P)

    # 8 folding of the second family
    ok8 = True
    for k in range(1, 5):
        p, pp = 2 * k + 2, 2 * k + 1
        for l in range(1, k + 1):
            beta = pp - 2 * l
            def bb(m):
                if (m + 1 - l) % pp and (m + 1 + l) % pp:
                    return {}
                e = Fr(m * (m + 2), 2 * pp) + Fr((pp - 2) ** 2 - beta ** 2, 8 * pp)
                return mono(e, (-1) ** ((m // pp) % 2))
            for j in range(0, k + 1):
                alpha = 2 * k - 2 * j
                rhs = {}
                for a in range(0, 3 * T):
                    for b in range(0, 2 * T):
                        n = a + b + 1
                        base = Fr(a * b) + Fr(b * (b + 1), 2) + Fr(n, 2)
                        if base > T + 2:
                            continue
                        rhs = add(rhs, sh(add(bb(n + j), neg(bb(n - j - 2))), base))
                lhs = sh(c6.cone(p, pp, alpha, beta, T + 4), Fr(j, 2))
                ok8 &= eq(lhs, rhs, T)
    report("8 Lemma 9.6 against (2.4) with p = 2k+2, k <= 4, all l, 0 <= j <= k", ok8)

    # 9 Theorem 9.6 and Corollary 9.8
    ok9 = True
    for k in (1, 2, 3):
        K = k + 1; p, pp = 2 * k + 2, 2 * k + 1
        for l in range(1, k + 1):
            for r in range(1, k + 2):
                tot = {}
                for rho in range(1, k + 1):
                    Nr = {}
                    for kap in range(0, 4 * T):
                        v = V(k, kap, r, rho)
                        if not v:
                            continue
                        if min(v) + Fr(kap, 2) > T + 2:
                            continue
                        if -kap not in Vv:
                            continue
                        Nr = add(Nr, mul(mul(sh(v, Fr(-kap, 2)), ipoch(kap), T + 4), Vv[-kap], T + 4))
                    tot = add(tot, mul(Cmat(k, l, rho, T + 4), Nr, T + 4))
                rhs = sc(sh(c6.cone(p, pp, 2 * k + 2 - 2 * r, 2 * k + 1 - 2 * l, T + 4), Fr(r - 1, 2)), Fr(-1, 2))
                ok9 &= eq(tot, rhs, T - 4)
    report("9 Theorem 9.7 from the lattice values V_{-kappa}, k <= 3, all r, l", ok9)
    ok98 = eq(c6.cone(4, 3, 2, 1, T), subst(ss, 2), T) and eq(c6.cone(4, 3, 0, 1, T), subst(sg, -1), T)
    report("9 Corollary 9.8", ok98)
    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    return fails

def poch_inf_sq(t):
    pinf = poch_b(1, 1, None, t)
    return mul(pinf, pinf, t)

if __name__ == "__main__":
    sys.exit(main())
