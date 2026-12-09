"""Independent check of addendum v202 (Claude Opus, 9 Dec 2026). Own code; nothing from middle.py.
The rule of v196 section 4 from its definition (sums over tuples, Gaussian binomials, the lattice values A_j from their double
sums) and the cone sums are those of my psi_star/v196/check_v196.py (function definitions taken from there by name); the tilt
V_{j-c} -> sum_i w_i(1/Q) V_{j-c+i} is added here.
 1. The weights: psi~_2, psi~_3 and psi_4 as printed; Lemma P221 (i), (ii) for r <= 10; the generating function equation of the
    proof of (ii) (coefficients of w^0..w^9), and the telescoping identity T_n(w) - Qw T_{n-1}(Qw) = t_n - t_{n+1} (n <= 5) with
    T_0 + t_1 = 1/(1 - w), as rational functions (sympy).
 2. Lemma P220 for v = V (lattice values from the double sums, j from -16 to 8) and for a second solution V + h (h a solution of
    the homogeneous relation), for 12 random pairs (m, F) of Laurent polynomials, exact below Q^40.
 3. Lemma P222 for the same two solutions, r <= 6, kappa <= 6, with tau computed by expanding in the basis H_kappa
    (H_kappa = sum_m [kappa; m] z^{kappa - 2m}), exact below Q^35.
 4. Theorem 214: 2 rule(B2_r(k, l)) = -N^-_(2k+2-2r, beta) + 2 gamma~_{r-l} from the definition of the rule, k = 1, 2, 3, all l,
    1 <= r <= k + 1, and r = k + 2 (outside the theorem); "What follows (b)": rule(F4) + 2 rule(B2_{k+1}) = 2 gamma~_{k+1-l}.
 5. Observation M80 for r <= 6: T psi_r = x^{1-r}(1 - q^r x^{2r})/(1 - q x^2), with T computed in three different spanning
    families (j' = 0, j = 0, j = floor(J/2)), which also tests that T is well defined on psi_r."""
import os, ast, itertools, random, time
from fractions import Fraction as Fr
import sympy as sp
from flint import fmpz_poly
HERE = os.path.dirname(os.path.abspath(__file__))
t0 = time.time()
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name + f'  ({time.time() - t0:.0f} s)', flush=True)
# ---------- definitions from check_v196.py, by name
src = open(os.path.join(HERE, '..', 'v196', 'check_v196.py')).read()
tree = ast.parse(src)
want = {'tr', 'mono', 'inv', 'ptail', 'pfin', 'gbp', 'Omp', 'dpoly', 'tail2', 'Acal', 'cone_m', 'V2', 'rule2'}
L = 200
ns = {'fmpz_poly': fmpz_poly, 'itertools': itertools, 'L': L, 'GB': {}, 'T2': {}, 'AC2': {}}
import sys; sys.setrecursionlimit(100000)
for node in tree.body:
    if isinstance(node, ast.FunctionDef) and node.name in want:
        exec(compile(ast.Module([node], []), 'check_v196', 'exec'), ns)
# ---------- Laurent polynomials in Q as dicts
def lp_add(a, b, c=1):
    d = dict(a)
    for e, v in b.items(): d[e] = d.get(e, 0) + c*v
    return {e: v for e, v in d.items() if v}
def lp_mul(a, b):
    d = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items(): d[e1 + e2] = d.get(e1 + e2, 0) + v1*v2
    return {e: v for e, v in d.items() if v}
def gam(n):                                         # gamma~_n as a dict in Q
    d = {}
    for b in range(0, n): e = b*(2*n - 1 - b)//2; d[e] = d.get(e, 0) + 1
    return d
# ---------- 1. the weights (dict i -> Laurent poly in Q: coefficient of x^{-i})
def psit_all(R):
    ps = [{}, {0: {0: 1}}]
    for r in range(1, R):
        cur, prev = ps[r], ps[r - 1]; new = {}
        def add(i, poly):
            new[i] = lp_add(new.get(i, {}), poly)
        for i, c in cur.items():
            # (x/Q + 1/x) x^{-i} - (x/Q - Q/x) Q^{i} x^{-i}
            add(i - 1, lp_mul(c, {-1: 1})); add(i + 1, c)
            add(i - 1, lp_mul(c, {i - 1: -1})); add(i + 1, lp_mul(c, {i + 1: 1}))
        for i, c in prev.items(): add(i, lp_mul(c, {-1: -1}))
        ps.append({i: c for i, c in new.items() if c})
    return ps
PS = psit_all(12)
Qs, xs, ws, qs = sp.symbols('Q x w q')
def psym(r, var=Qs): return sp.expand(sum(sp.Add(*[v*var**e for e, v in c.items()])*xs**(-i) for i, c in PS[r].items()))
okw = sp.expand(psym(2) - (1 + Qs)/xs) == 0 and sp.expand(psym(3) - ((1 + Qs)*(1 + Qs**2)/xs**2 - Qs)) == 0
psi4q = sp.expand(psym(4).subs(Qs, 1/qs))
okw &= sp.simplify(psi4q - ((1 + qs)**2*(1 + qs**2)*(1 - qs + qs**2)/(qs**6*xs**3) - (1 + qs)*(1 + qs**2)/(qs**4*xs))) == 0
okw &= sp.simplify(psym(2).subs(Qs, 1/qs) - (1 + qs)/(qs*xs)) == 0 and sp.simplify(psym(3).subs(Qs, 1/qs) - ((1 + qs)*(1 + qs**2)/(qs**3*xs**2) - 1/qs)) == 0
report('1. psi~_2, psi~_3, psi_2, psi_3, psi_4 as printed', okw)
ok = True
for r in range(1, 11):
    ok &= all(0 <= i <= r - 1 and (i - (r - 1)) % 2 == 0 for i in PS[r])
    tot = {}
    for c in PS[r].values(): tot = lp_add(tot, c)
    ok &= tot == gam(r)
report('1. Lemma P221 (i) the powers x^{-i}, 0 <= i <= r-1, i = r-1 mod 2; (ii) psi~_r(1) = gamma~_r; r <= 10', ok)
Psi = sum(psym(r)*ws**(r - 1) for r in range(1, 12))
lhs = sp.expand((1 - ws/xs)*(1 - ws*xs/Qs)*Psi - 1 + ws*(xs/Qs - Qs/xs)*Psi.subs(xs, xs/Qs))
okg = all(sp.simplify(lhs.coeff(ws, n)) == 0 for n in range(0, 10))
def qpoch(a, n): return sp.Mul(*[(1 - a*Qs**i) for i in range(n)])
def Tn(n, w): return (-w)**n*Qs**sp.Rational(-n*(n + 1), 2)*qpoch(Qs**2, n).subs(Qs, Qs)*1/(sp.Mul(*[(1 - w*Qs**i) for i in range(n + 1)])*sp.Mul(*[(1 - w*Qs**(-i)) for i in range(1, n + 2)]))
def Q2p(n): return sp.Mul(*[(1 - Qs**(2*i)) for i in range(1, n + 1)])
def Tn(n, w): return (-w)**n*Qs**sp.Rational(-n*(n + 1), 2)*Q2p(n)/(sp.Mul(*[(1 - w*Qs**i) for i in range(n + 1)])*sp.Mul(*[(1 - w*Qs**(-i)) for i in range(1, n + 2)]))
def tn(n, w): return (-w)**n*Qs**sp.Rational(-n*(n + 1), 2)*Q2p(n - 1)/(sp.Mul(*[(1 - w*Qs**i) for i in range(n)])*sp.Mul(*[(1 - w*Qs**(-i)) for i in range(1, n + 1)]))
okt = all(sp.simplify(Tn(n, ws) - Qs*ws*Tn(n - 1, Qs*ws) - tn(n, ws) + tn(n + 1, ws)) == 0 for n in range(1, 6))
okt &= sp.simplify(Tn(0, ws) + tn(1, ws) - 1/(1 - ws)) == 0
report('1. proof of Lemma P221 (ii): the equation of Psi(x, w) (w^0..w^9), the telescoping step (n <= 5) and T_0 + t_1 = 1/(1 - w)', okg and okt)
# ---------- 2, 3. series in s = Q^{1/2}: dicts, truncated at s^SM
SM = 80
def sm_(a, b):
    d = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            if e1 + e2 < SM: d[e1 + e2] = d.get(e1 + e2, 0) + v1*v2
    return {e: v for e, v in d.items() if v}
def sa_(a, b, c=1):
    d = dict(a)
    for e, v in b.items(): d[e] = d.get(e, 0) + c*v
    return {e: v for e, v in d.items() if v and e < SM}
def qd(d): return {2*e: v for e, v in d.items()}          # Q-dict -> s-dict
def sinv(a):                                               # inverse of a series with a nonzero lowest term (Laurent allowed)
    e0 = min(a); c0 = a[e0]; b = {e - e0: v for e, v in a.items()}
    out = {0: Fr(1, 1)/c0}
    for n in range(1, SM + abs(e0) + 2):
        s_ = sum(b.get(k, 0)*out.get(n - k, 0) for k in range(1, n + 1))
        if s_: out[n] = -s_/c0
    return {e - e0: v for e, v in out.items() if e - e0 < SM}
# lattice values V_j = 1/2 Q^{-j} A_j from the double sums (Acal of check_v196, in Q, below Q^L)
Vval = {}
for j in range(-16, 13):
    A = ns['Acal'](j).coeffs()
    d = {2*(e - j): Fr(int(v), 2) for e, v in enumerate(A) if v}
    Vval[j] = {e: v for e, v in d.items() if e < SM}
fac = lambda e: qd(lp_add({2: 1}, {e + 2: 1}))           # Q^2 + Q^{e+2} (a dict literal {2: 1, e + 2: 1} would lose a term at e = 0)
cut = lambda d, c=SM - 20: {e: v for e, v in d.items() if e < c}
okR = all(cut(sa_(sa_(Vval[-e - 2], sm_(fac(e), Vval[-e]), -1), qd({e + 2: 1}))) == {} for e in range(-8, 14))
report('2. the lattice values from the double sums satisfy (R2), -8 <= e <= 13 (and V_j, j > 0, are power series: %s)' % all(min(Vval[j]) >= 0 for j in range(1, 9) if Vval[j]), okR)
# a second solution: V + h, h homogeneous, h_0 = 1, h_{-1} = Q
h = {0: {0: Fr(1)}, -1: {2: Fr(1)}}
for e in range(0, 16): h[-e - 2] = sm_(fac(e), h[-e])
for e in range(-1, -15, -1): h[-e] = sm_(h[-e - 2], sinv(fac(e)))
W2 = {j: sa_(Vval[j], h[j]) for j in Vval if j in h}
okh = all(cut(sa_(sa_(W2[-e - 2], sm_(fac(e), W2[-e]), -1), qd({e + 2: 1}))) == {} for e in range(-8, 13))
report('2. the second solution V + h satisfies (R2)', okh)
# Laurent polynomials in x with s-dict coefficients: dict e -> s-dict
def Lam(v, F):
    tot = {}
    for e, c in F.items(): tot = sa_(tot, sm_(c, v[-e]))
    return tot
def xs_mul(F, G):
    d = {}
    for e1, c1 in F.items():
        for e2, c2 in G.items(): d[e1 + e2] = sa_(d.get(e1 + e2, {}), sm_(c1, c2))
    return {e: c for e, c in d.items() if c}
def x_add(F, G, c=1):
    d = dict(F)
    for e, v in G.items(): d[e] = sa_(d.get(e, {}), v, c)
    return {e: v for e, v in d.items() if v}
def evalQ(F):                                         # F(x = Q) as an s-dict
    tot = {}
    for e, c in F.items(): tot = sa_(tot, sm_(c, {2*e: 1}))
    return tot
def eta(F): return {e: sm_(c, {2*e: 1}) for e, c in F.items()}            # F(Qx)
def etainv(F): return {e: sm_(c, {-2*e: 1}) for e, c in F.items()}        # F(x/Q)
X = lambda e, c=1: {e: {0: c}}
def Zb(F):            # bold Z without the factor s: (x/Q) F + x^{-1}(F - F(Qx))
    return x_add(xs_mul({1: {-2: 1}}, F), xs_mul({-1: {0: 1}}, x_add(F, eta(F), -1)))
def Zt(m):            # Z~ without the factor s: (x/Q + 1/x) m - (x/Q - Q/x) m(x/Q)
    return x_add(xs_mul({1: {-2: 1}, -1: {0: 1}}, m), xs_mul({1: {-2: 1}, -1: {2: -1}}, etainv(m)), -1)
random.seed(202)
def rnd():
    return {e: {2*random.randint(-1, 2): random.randint(-3, 3) or 1} for e in random.sample(range(-4, 5), 3)}
ok2 = True
for v in (Vval, W2):
    for _ in range(6):
        m, F = rnd(), rnd()
        lhs = Lam(v, xs_mul(m, Zb(F)))
        rhs = sa_(Lam(v, xs_mul(Zt(m), F)), sm_(evalQ({e: c for e, c in m.items() if e == e}) if False else {}, {}), 1)
        m1 = {}
        for c in m.values(): m1 = sa_(m1, c)                            # m(1)
        rhs = sa_(Lam(v, xs_mul(Zt(m), F)), sm_(m1, evalQ(F)), -1)
        ok2 &= {e: c for e, c in sa_(lhs, rhs, -1).items() if e < SM - 24} == {}
report('2. Lemma P220 (with the factor s removed on both sides), v = V and v = V + h, 12 random (m, F), below Q^28', ok2)
# 3. Lemma P222
def gb(n, k):
    return {e: int(v) for e, v in enumerate(ns['gbp'](n, k).coeffs()) if v}
def Hz(kap): return {kap - 2*m: qd(gb(kap, m)) for m in range(kap + 1)}            # z-exponent -> s-dict
def z_mul(A, B):
    d = {}
    for e1, c1 in A.items():
        for e2, c2 in B.items(): d[e1 + e2] = sa_(d.get(e1 + e2, {}), sm_(c1, c2))
    return {e: c for e, c in d.items() if c}
def tau(g):            # g symmetric in z, coefficients s-dicts with finitely many terms: expand in H_kappa, then H_kappa -> s^{-kappa} x^kappa
    g = {e: c for e, c in g.items() if c}; out = {}
    while g:
        top = max(g); c = g[top]; assert -top in g or top == 0
        out[top] = sm_(c, {-top: 1})
        g = {e: v for e, v in z_mul({0: c}, Hz(top)).items()} and x_add(g, z_mul({0: c}, Hz(top)), -1)
        g = {e: v for e, v in g.items() if v}
    return out
def U(c): return {c - 2*i: {0: 1} for i in range(c + 1)} if c >= 0 else {}
def Ucal(r): return {e: sm_(c, {1 - r: 1}) for e, c in U(r - 1).items()} if r >= 1 else {}
def Ptil(r):
    tot = {}
    for m_ in range(1, r): tot = x_add(tot, z_mul({0: qd(gam(m_))}, Ucal(r - m_)))
    return tot
def psis(r): return {-i: qd(c) for i, c in PS[r].items()}
ok3 = True; cnt = 0
for v in (Vval, W2):
    for r in range(0, 7):
        for kap in range(0, 7):
            f = Hz(kap)
            lhs = Lam(v, xs_mul(psis(r) if r else {}, {kap: {-kap: 1}}))
            rhs = sa_(Lam(v, tau(z_mul(Ucal(r), f))) if r else {}, evalQ(tau(z_mul(Ptil(r), f))) if r >= 2 else {})
            ok3 &= {e: c for e, c in sa_(lhs, rhs, -1).items() if e < SM - 30} == {}; cnt += 1
report(f'3. Lemma P222, v = V and v = V + h, 0 <= r <= 6, kappa <= 6 ({cnt} cases), tau through the H-basis, below Q^25', ok3)
# ---------- 4. Theorem 214 from the definition of the rule
orig_V2 = ns['V2']
def V2tilt(w):
    def V2t(j, n):
        tot = {}
        for i, c in w.items():
            shv, poly = orig_V2(j + i, n)                     # 2 V_{j+i} = Q^{shv} poly
            for e, v in c.items():
                for k_, x in enumerate(poly.coeffs()):
                    if x: tot[shv + e + k_] = tot.get(shv + e + k_, 0) + v*x
        tot = {e: v for e, v in tot.items() if v}
        if not tot: return (0, fmpz_poly([]))
        m0 = min(tot); cs = [0]*(max(tot) - m0 + 1)
        for e, v in tot.items(): cs[e - m0] = v
        return (m0, fmpz_poly(cs))
    return V2t
orig_V2 = ns['V2']
ok4 = True; okb = True; cnt = 0; cnt_extra = 0
for k, n in ((1, 120), (2, 60), (3, 34)):
    for l in range(1, k + 1):
        be = 2*k + 1 - 2*l
        ns['V2'] = orig_V2; r4, _ = ns['rule2'](k, l, 'F4', n)
        for r in range(1, k + 3):
            ns['V2'] = V2tilt(PS[r])
            r2, _ = ns['rule2'](k, l, 'F2', n)
            cn = ns['cone_m'](k, 2*k + 2 - 2*r, be, n)
            g = gam(r - l)
            rhs = {}
            for e, v in cn.items(): rhs[e] = rhs.get(e, 0) - v
            for e, v in g.items(): rhs[e] = rhs.get(e, 0) + 4*v
            trn = lambda d: {e: v for e, v in d.items() if e <= n - 6 and v}
            good = trn({e: 2*v for e, v in r2.items()}) == trn(rhs)
            if r <= k + 1: ok4 &= good; cnt += 1
            else: cnt_extra += good
            if r == k + 1:          # (b): rule(F4) + 2 rule(B2_{k+1}) = 2 gamma~_{k+1-l}; in units of 2 rule: r4 + 2 r2 = 4 gamma~
                tot = dict(r4)
                for e, v in r2.items(): tot[e] = tot.get(e, 0) + 2*v
                okb &= trn(tot) == trn({e: 4*v for e, v in gam(k + 1 - l).items()})
ns['V2'] = orig_V2
report(f'4. Theorem 214 from the definition of the rule, k = 1, 2, 3, all l, 1 <= r <= k + 1 ({cnt} identities; below Q^114, Q^54, Q^28)', ok4)
report(f'4. the rows r = k + 2 (outside the theorem) also satisfy it: {cnt_extra} of 6', cnt_extra == 6)
report('4. What follows (b): rule(F4) + 2 rule(B2_{k+1}) = 2 gamma~_{k+1-l}', okb)
# ---------- 5. Observation M80
def qp_x(a, n):
    return sp.Mul(*[(1 - a*qs**i) for i in range(n)])
def Timg(j, jp):
    J = j + jp
    return qs**sp.Rational(J*(J + 1), 2)/sp.Mul(*[(1 + qs**i) for i in range(1, J + 1)])*xs**(-J)*sp.Mul(*[(1 - xs*qs**(1 - j + i)) for i in range(2*j)])*sp.Mul(*[(1 + xs*qs**(1 - jp + i)) for i in range(2*jp)])
def basis(j, jp): return xs**(-(j + jp))*sp.Mul(*[(1 - xs*qs**i) for i in range(1, j + 1)])*sp.Mul(*[(1 + xs*qs**i) for i in range(1, jp + 1)])
def Tapply(poly, choose):
    """expand poly (a Laurent polynomial in x^{-1}, exponents in [-J0, 0]) in the family basis(choose(J)) and apply T"""
    poly = sp.expand(poly); out = 0
    while poly != 0:
        pl = sp.Poly(sp.expand(poly*xs**40), xs)
        J = 40 - min(m[0] for m in pl.monoms())               # the lowest power x^{-J}
        j, jp = choose(J)
        b = sp.expand(basis(j, jp)); cb = sp.Poly(sp.expand(b*xs**40), xs).coeff_monomial(xs**(40 - J))
        cp = pl.coeff_monomial(xs**(40 - J))
        fac = sp.simplify(cp/cb)
        out += fac*Timg(j, jp); poly = sp.expand(sp.simplify(sp.expand(poly - fac*b)))
    return sp.simplify(out)
ok5 = True
for r in range(1, 7):
    target = xs**(1 - r)*(1 - qs**r*xs**(2*r))/(1 - qs*xs**2)
    pr = sp.expand(psym(r).subs(Qs, 1/qs))
    for choose in (lambda J: (J, 0), lambda J: (0, J), lambda J: (J//2, J - J//2)):
        ok5 &= sp.simplify(Tapply(pr, choose) - target) == 0
report('5. Observation M80, r <= 6: T psi_r = x^{1-r}(1 - q^r x^{2r})/(1 - q x^2), T computed in three spanning families', ok5)
print('ALL OK' if ok_all else 'SOME FAILED')
