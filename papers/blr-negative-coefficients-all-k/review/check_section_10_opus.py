"""Proofreading check of main.tex, Section 10 (the rows T_r of the second family, Theorem 2.8; Proposition 2.9),
Claude Opus 5.5, 23 Dec 2026.

Own code; nothing imported from anc/. Series helpers and the cone sums come from my check_sections_1_4_opus.py;
the tuples and the data of the polynomials R_n are copied from there (my reading of Section 4).

  1  The weights: omega_r of Section 2 at q = 1/Q against Lemma 10.1 (i) (exact, r <= 12); (ii) (exact, r <= 11);
     (iii) omega~_r(1) = gamma~_r (r <= 14); the examples omega~_2, omega~_3.
  2  (10.3) (the relation (2.11) as a rule for eta) and Lemma 10.2 (i) on random Laurent polynomials, with the lattice
     values V_j of (2.11).
  3  Lemma 10.2 (ii) for r <= 6 and f = H_kappa (kappa <= 4) and two random symmetric f, with tau, U_r, Gamma~_r
     built from the definitions of Section 7 (exact in the polynomial part, the lattice values as series).
  4  Theorem 2.8 from the definition of the rule (sum over the tuples of Lambda_2[omega_r^vee R_n]) for k = 1, 2, 3,
     all l, 1 <= r <= k + 1, against the cone sums (2.4) with p = 2k + 2.
  5  Remark 10.3 (a), and (c): r = k + 2 (k <= 3), and the differences for k = 1, r = 4, 5.
  6  Proposition 2.9, the arithmetic of the proof: the double sums of [BLR, Prop. 3.2] as quoted against the cone sums
     N^+ for k <= 4; gamma_M on a, a*, b, b*; integrality of B(., (1,1)); a_1 +- a_2 not integral; no lattice point on
     the edges; Q(lambda) != 0; the sign of Q on the two cones.
"""
from fractions import Fraction as Fr
from itertools import product
import importlib.util, os, sys, random
import sympy as sp

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("c14", os.path.join(here, "check_sections_1_4_opus.py"))
c14 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c14)
tr, add, neg, sc, sh, mul, inv, mono, eq, poch, gb, cone = (c14.tr, c14.add, c14.neg, c14.sc, c14.sh, c14.mul,
                                                           c14.inv, c14.mono, c14.eq, c14.poch, c14.gb, c14.cone)
ONE = {0: Fr(1)}
T = 18
BIG = 10 ** 6
fails = 0
def report(name, ok, extra=""):
    global fails
    print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
    fails += (not ok)

Qs, xs, qs, ss, zs = sp.symbols('Q x q s z')

def gtilde(n):
    return sum(Qs ** sp.Rational(b * (2 * n - 1 - b), 2) for b in range(n)) if n >= 1 else sp.Integer(0)
def qpoch(a, base, n):          # (a; base)_n
    r = sp.Integer(1)
    for i in range(n):
        r *= (1 - a * base ** i)
    return r
def qbin(n, k, B):
    if k < 0 or k > n:
        return sp.Integer(0)
    return sp.cancel(qpoch(B, B, n) / (qpoch(B, B, k) * qpoch(B, B, n - k)))
def omega(r):                    # omega_r(x) of Section 2, in q and x
    res = sp.Integer(0)
    for t in range((r - 1) // 2 + 1):
        m = r - 1 - 2 * t
        res += (-1) ** t * qs ** (-t * t - 2 * t * m - sp.Rational(m * (m + 1), 2)) * qpoch(-qs, qs, m) * qbin(r - 1 - t, t, qs ** 2) * xs ** (-m)
    return res
def omt_closed(r):               # Lemma 10.1 (i)
    if r == 0:
        return sp.Integer(0)
    res = sp.Integer(0)
    for t in range((r - 1) // 2 + 1):
        m = r - 1 - 2 * t
        res += (-1) ** t * Qs ** (t * t) * qpoch(-Qs, Qs, m) * qbin(r - 1 - t, t, Qs ** 2) * xs ** (-m)
    return res
def omt(r):                      # omega~_r = omega_r with q -> 1/Q
    return sp.Integer(0) if r == 0 else sp.expand(sp.cancel(omega(r).subs(qs, 1 / Qs)))

def series_of(expr, var=Qs):
    """Laurent polynomial in var (possibly with half-integer powers) -> dict {Fr exponent: Fr coeff}."""
    expr = sp.expand(expr)
    d = {}
    for term in sp.Add.make_args(expr):
        c, e = term.as_coeff_exponent(var)
        if c.has(var) or c.free_symbols:
            raise ValueError(term)
        d[Fr(str(e))] = d.get(Fr(str(e)), 0) + Fr(str(c))
    return {e: c for e, c in d.items() if c}
def xcoeffs(expr):
    """Laurent polynomial in x -> {exponent: coefficient expr}"""
    expr = sp.expand(expr)
    d = {}
    for term in sp.Add.make_args(expr):
        c, e = term.as_coeff_exponent(xs)
        d[int(e)] = d.get(int(e), 0) + c
    return {e: c for e, c in d.items() if sp.expand(c) != 0}

# lattice values V_j of (2.11), integer exponents in Q, j in [-JM, JM]
def sigma(t):
    r = {}
    for n in range(0, 60):
        if n * (n + 1) // 2 > t:
            break
        d = dict(ONE)
        for i in range(1, n + 1):
            d = mul(d, add(ONE, mono(i)), BIG)
        r = add(r, mul(mono(n * (n + 1) // 2), inv(d, t), t))
    return tr(r, t)
def sigma_star(t):
    r = {}
    for n in range(1, 60):
        if n * n > t:
            break
        r = add(r, sc(sh(inv(poch(1, n, 2), t), n * n), 2 * (-1) ** n))
    return tr(r, t)
def subst(a, f):
    if f == -1:
        return {e: c * (-1) ** (e % 2) for e, c in a.items()}
    return {e * f: c for e, c in a.items()}
TV = T + 40
JM = 46
sg, sgs = sigma(TV), sigma_star(TV)
V = {0: tr(sc(subst(sgs, 2), Fr(-1, 2)), TV), -1: tr(sh(sc(subst(sg, -1), Fr(-1, 2)), 1), TV)}
for j in range(1, JM + 1):
    V[j] = tr(mul(add(ONE, sh(V[j - 2], j - 2)), inv(add(ONE, mono(j)), TV), TV), TV)
for jj in range(0, -JM, -1):
    V[jj - 2] = tr(sh(add(mul(add(ONE, mono(jj)), V[jj], TV), neg(ONE)), 2 - jj), TV)
VF = {j: {Fr(e): c for e, c in v.items()} for j, v in V.items()}   # Fraction exponents (for half powers)

def fadd(*args):
    r = {}
    for a in args:
        for e, c in a.items():
            r[e] = r.get(e, 0) + c
    return {e: c for e, c in r.items() if c}
def fmul(a, b, t):
    r = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            if e1 + e2 <= t:
                r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c}
def feq(a, b, t):
    return {e: c for e, c in fadd(a, {e: -c for e, c in b.items()}).items() if e <= t} == {}

def Lam2minus(expr, var, t):
    """Lambda_{2,-}[sum c_e(var) x^e] = sum c_e V_{-e}; var = Qs or ss (s = Q^{1/2})."""
    res = {}
    for e, c in xcoeffs(expr).items():
        cd = series_of(c, var)
        if var == ss:
            cd = {ex / 2: v for ex, v in cd.items()}
        res = fadd(res, fmul(cd, VF[-e], t))
    return res

def main():
    # 1 weights
    ok_i = all(sp.expand(omt(r) - omt_closed(r)) == 0 for r in range(1, 13))
    ok_ii = all(sp.expand(omt(r + 1) - ((xs / Qs + 1 / xs) * omt(r) - (xs / Qs - Qs / xs) * omt(r).subs(xs, xs / Qs) - omt(r - 1) / Qs)) == 0
                for r in range(1, 12))
    ok_iii = all(sp.expand(omt(r).subs(xs, 1) - gtilde(r)) == 0 for r in range(0, 15))
    ok_ex = sp.expand(omt(2) - (1 + Qs) / xs) == 0 and sp.expand(omt(3) - ((1 + Qs) * (1 + Qs ** 2) / xs ** 2 - Qs)) == 0
    ok_vee = sp.expand(omt(2).subs(xs, 1 / xs) - (1 + Qs) * xs) == 0
    report("1 Lemma 10.1 (i): omega_r of Section 2 at q = 1/Q, r <= 12", ok_i)
    report("1 Lemma 10.1 (ii), r <= 11", ok_ii)
    report("1 Lemma 10.1 (iii) omega~_r(1) = gamma~_r, r <= 14", ok_iii)
    report("1 the examples omega~_2, omega~_3, and omega_2^vee = (1 + Q) x", ok_ex and ok_vee)

    # 2 (10.3) and Lemma 10.2 (i)
    random.seed(5)
    def rpoly(lo, hi):
        return sum(random.randint(-3, 3) * Qs ** random.randint(-2, 2) * xs ** e for e in range(lo, hi + 1))
    ok2a = ok2b = True
    for _ in range(6):
        G = rpoly(-4, 4)
        lhs = Lam2minus(G.subs(xs, Qs * xs), Qs, T)
        rhs = fadd(Lam2minus((xs ** 2 / Qs ** 2 - 1) * G, Qs, T), series_of(G.subs(xs, Qs)))
        ok2a &= feq(lhs, rhs, T - 6)
        psi = rpoly(-3, 3); F = rpoly(-3, 3)
        ZF = xs / Qs * F + (F - F.subs(xs, Qs * xs)) / xs        # q^{-1} Z F
        lhs = Lam2minus(sp.expand(psi * ZF), Qs, T)
        rhs = fadd(Lam2minus(sp.expand(((xs / Qs + 1 / xs) * psi - (xs / Qs - Qs / xs) * psi.subs(xs, xs / Qs)) * F), Qs, T),
                   {e: -c for e, c in series_of(psi.subs(xs, 1) * F.subs(xs, Qs)).items()})
        ok2b &= feq(lhs, rhs, T - 8)
    report("2 (10.3) on random Laurent polynomials", ok2a)
    report("2 Lemma 10.2 (i) on random Laurent polynomials", ok2b)

    # 3 Lemma 10.2 (ii); s = Q^{1/2}
    Qv = ss ** 2
    def Hz(k):
        return sum(qbin(k, m, Qv) * zs ** (k - 2 * m) for m in range(k + 1))
    def Uz(c):
        if c >= 0:
            return sum(zs ** (c - 2 * i) for i in range(c + 1))
        if c == -1:
            return sp.Integer(0)
        return -Uz(-c - 2)
    def tau(f):
        f = sp.expand(f)
        res = sp.Integer(0)
        while f != 0:
            poly = sp.Poly(sp.expand(f * zs ** 60), zs)
            d = poly.degree() - 60
            c = poly.LC()
            res += c * ss ** (-d) * xs ** d
            f = sp.expand(f - c * Hz(d))
        return sp.expand(res)
    def Ucal(r): return sp.Integer(0) if r == 0 else ss ** (1 - r) * Uz(r - 1)
    def Gt(r): return sum(gtilde(i).subs(Qs, Qv) * Ucal(r - i) for i in range(1, r))
    ok3 = True
    fs = [Hz(k) for k in range(0, 5)] + [sp.expand(3 * Hz(2) - ss * Hz(3) + (zs + 1 / zs)), sp.expand((1 + ss ** 3) * (zs ** 2 + zs ** -2) - 2)]
    for r in range(0, 7):
        wt = omt(r).subs(Qs, Qv)
        for f in fs:
            D = sp.expand(wt * tau(f) - tau(sp.expand(Ucal(r) * f)))
            const = sp.expand(tau(sp.expand(Gt(r) * f)).subs(xs, Qv))
            lhs = Lam2minus(D, ss, T)
            rhs = {e / 2: c for e, c in series_of(const, ss).items()}
            ok3 &= feq(lhs, rhs, T - 10)
    report("3 Lemma 10.2 (ii) for r <= 6, f = H_kappa (kappa <= 4) and two other f", ok3)

    # 4 Theorem 2.8 from the rule
    def tuples(k, mu_max):
        for tup in product(range(mu_max + 1), repeat=k - 1):
            if all(tup[i] <= tup[i + 1] for i in range(k - 2)):
                yield tup
    def data(k, l, b, tup):
        chi = lambda r: 1 if r < l else 0
        cs = [0]
        for i in range(1, k):
            cs.append(cs[-1] + 2 * tup[i - 1] + chi(i) - b)
        mu = tup[-1] if tup else 0
        c = cs[k - 1] if k > 1 else 0
        P = dict(ONE)
        for i in range(1, k - 1):
            if cs[i] < 0:
                P = {}
                break
            P = mul(P, gb(tup[i] - tup[i - 1] + cs[i], cs[i]), BIG)
        e0 = -sum(x * x + x for x in tup) - sum((tup[i] - tup[i - 1]) * cs[i] for i in range(1, k - 1)) + mu * c
        return mu, c, cs, P, e0
    def omvee(r):   # {i: Q-series} with omega_r^vee(x) = sum a_i x^i
        e = sp.expand(omt(r).subs(xs, 1 / xs))
        return {i: {int(k_): v for k_, v in series_of(c).items()} for i, c in xcoeffs(e).items()}
    def ruleT(k, l, r, t=T):
        w = omvee(r)
        res = {}
        for tup in tuples(k, 14):
            mu, c, cs, P, e0 = data(k, l, 0, tup)
            if not P or c < 0:
                continue
            if Fr(mu * mu - 2 * mu, 2) - 14 > t:
                continue
            for j in range(0, c + 1):
                Eexp = e0 + j * (j - 1) // 2 + (1 - mu) * j
                if Eexp - 14 > t:
                    continue
                coef = sc(mul(P, inv(mul(poch(1, j), poch(1, c - j), BIG), t + 30), t + 30), (-1) ** j)
                for i, a in w.items():
                    res = add(res, sh(mul(mul(coef, a, t + 30), V[j - c + i], t + 30), Eexp))
        return tr(res, t)
    ok4 = True; diffs = {}
    for k in (1, 2, 3):
        p, pp = 2 * k + 2, 2 * k + 1
        tk = T - 4 if k < 3 else 10
        for l in range(1, k + 1):
            beta = 2 * k - 2 * l + 1
            for r in range(1, k + 3 + (2 if k == 1 else 0)):
                lhs = ruleT(k, l, r, tk + 2)
                rhs = add(sc(cone(p, pp, 2 * k + 2 - 2 * r, beta, -1, tk + 2), Fr(-1, 2)),
                          {int(e): v for e, v in series_of(gtilde(r - l)).items()} if r - l >= 1 else {})
                d = tr(add(lhs, neg(rhs)), tk)
                if r <= k + 1:
                    ok4 &= d == {}
                diffs[(k, l, r)] = d
    report("4 Theorem 2.8 from the definition of the rule, k <= 3, all l, r <= k + 1", ok4)
    ok5c = all(diffs[(k, l, k + 2)] == {} for k in (1, 2, 3) for l in range(1, k + 1))
    report("5 Remark 10.3 (c): Theorem 2.8 also at r = k + 2, k <= 3, all l", ok5c)
    report("5 Remark 10.3 (c): k = 1: lhs - rhs = " + str({e: str(c) for e, c in sorted(diffs[(1, 1, 4)].items())}) + " (r = 4), "
           + str({e: str(c) for e, c in sorted(diffs[(1, 1, 5)].items())}) + " (r = 5)",
           {e: abs(c) for e, c in diffs[(1, 1, 4)].items()} == {1: 1} and {e: abs(c) for e, c in diffs[(1, 1, 5)].items()} == {2: 1, 3: 1})
    # (a): Rl(F_4) + 2 Rl(T_{k+1}) = 2 gamma~_{k+1-l}, with Theorem 2.7 (D) for Rl(F_4)
    ok5a = True
    for k in (1, 2):
        p, pp = 2 * k + 2, 2 * k + 1
        for l in range(1, k + 1):
            beta = 2 * k - 2 * l + 1
            s_ = add(cone(p, pp, 0, beta, -1, T), sc(ruleT(k, l, k + 1, T), 2))
            ok5a &= eq(s_, sc({int(e): v for e, v in series_of(gtilde(k + 1 - l)).items()}, 2), T - 4)
    report("5 Remark 10.3 (a) with Theorem 2.7 for F_4, k <= 2", ok5a)

    # 6 Proposition 2.9
    ok6 = True; ok6g = True; ok6e = True
    for k in range(1, 5):
        p, pp = 2 * k + 2, 2 * k + 1
        M = 4 * k + 3
        for l in range(1, k + 1):
            beta = pp - 2 * l
            L1 = {}; L2 = {}
            for n in range(0, 12):
                for nu in range(-n, n + 1):
                    e = (k + 1) * n * n + k * n - Fr(pp * nu * nu + beta * nu, 2)
                    s_ = (-1) ** ((n + nu) % 2)
                    L1 = add(L1, {int(e): Fr(s_)}, {int(e + 2 * n + 1): Fr(-s_)})
                if n >= 1:
                    for nu in range(-n, n):
                        e = (k + 1) * n * n - Fr(pp * nu * nu + beta * nu, 2)
                        L2 = add(L2, {int(e): Fr(2 * (-1) ** ((n + nu) % 2))})
            ok6 &= eq(L1, cone(p, pp, 2 * k, beta, +1, T), T) and eq(L2, cone(p, pp, 0, beta, +1, T), T)
            for alpha in range(0, 2 * k + 1, 2):
                a = (Fr(alpha, 2 * p), Fr(beta, 2 * pp)); b = (Fr(1, 4 * p), Fr(1, 4 * pp))
                st = lambda v: (-v[0], v[1])
                g = lambda v: (M * v[0] + (M - 1) * v[1], (M + 1) * v[0] + M * v[1])
                Bf = lambda u, v: 2 * p * u[0] * v[0] - 2 * pp * u[1] * v[1]
                ok6g &= g(a) == (st(a)[0] + alpha + beta, st(a)[1] + alpha + beta)
                ok6g &= g(st(a)) == (a[0] + beta - alpha, a[1] + beta - alpha)
                ok6g &= g(b) == (st(b)[0] + 1, st(b)[1] + 1) and g(st(b)) == b
                ok6g &= all(Bf(v, (1, 1)).denominator == 1 for v in (a, st(a), (1, 0), (0, 1)))
                ok6g &= (a[0] + a[1]).denominator != 1 and (a[0] - a[1]).denominator != 1
                for n in range(-15, 16):
                    for nu in range(-15, 16):
                        X, Y = 2 * p * n + alpha, 2 * pp * nu + beta
                        lam = (Fr(X, 2 * p), Fr(Y, 2 * pp))
                        Qv_ = p * lam[0] ** 2 - pp * lam[1] ** 2
                        c = Fr(alpha * alpha, 8 * p) - Fr(beta * beta, 8 * pp)
                        ok6e &= Qv_ == 2 * c + 2 * (Fr(X * X, 8 * p) - Fr(Y * Y, 8 * pp) - c)
                        ok6e &= abs(X) != abs(Y) and pp * abs(X) != p * abs(Y) and Qv_ != 0
                        if pp * abs(X) > p * abs(Y):
                            ok6e &= Qv_ >= lam[0] ** 2 > 0
                        if abs(X) < abs(Y):
                            ok6e &= Qv_ < 0
                        ok6e &= ((-1) ** ((n + nu) % 2)) == (1 if ((lam[0] - lam[1]) - (a[0] - a[1])) % 2 == 0 else -1)
    report("6 Proposition 2.9: the quoted double sums of [BLR, Prop. 3.2] are N^+_{(2k,beta)}, N^+_{(0,beta)}, k <= 4", ok6)
    report("6 Proposition 2.9: gamma_M on a, a*, b, b*; B(., (1,1)) integral; a_1 +- a_2 not integral, k <= 4", ok6g)
    report("6 Proposition 2.9: Q(lambda), (-1)^{n+nu} = e^{pi i(lambda_1 - lambda_2)} up to the constant, no point on an edge, "
           "Q > 0 resp. < 0 on the cones, k <= 4", ok6e)
    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    return fails

if __name__ == "__main__":
    sys.exit(main())
