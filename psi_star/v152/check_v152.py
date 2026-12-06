"""Independent check of addendum v152, Claude Opus 5.5, 6 Dec 2026. Own code from the text and from the definitions of v105 §1
(the weights psi_m, phi_alpha as the preimages under T2, T1), v101 §1 (the rule) and v144 (the shift of the lattice values by the
weight); nothing from bfamily.py, and the closed forms of Lemma P104 are not used.
  1. psi_m (m <= 7) and phi_alpha (alpha <= 15) by solving the interpolation problems of v105 with sympy.
  2. Lemma P138 (i): psi~_{r+1} = (1/x + x/Q) psi~_r + (1 - x/Q) psi~_r(x/Q) - psi~_{r-1}/Q, r <= 6; (ii) psi~_r(1) = gamma_r, r <= 7.
  3. Lemma P140 (i): m_j = (1/x' + x') m_{j-1} + (1 - x') m_{j-1}(x'/Q) - m_{j-2}, j <= 5.
  4. Lemma P139 (i) on random Laurent polynomials, and (iii) in the free module: Lambda_v[psi~_r tau H_kappa] - M_v[U_r H_kappa]
     has no component along v_0, v_-1 and equals (tau(P_r H_kappa))(x = Q), r <= 6, kappa <= 8 (with v_j = a_j v_0 + b_j v_-1 + c_j).
  5. Theorem 147 end to end: rule(B_alpha(k, l)) summed from the tuples of v101 with the weight psi_r at 1/Q (u_{j-c} replaced by
     sum_i psi~_{r,i} u_{j-c-i}), against -N^-_{(alpha,beta)} + sum_{i=0}^{e} Q^{i(e-i)}, all components, k = 2, 3, 4.
Controls: 5 without the polynomial; 2 (ii) with gamma_{r+1}.
"""
import sys, itertools, random
from fractions import Fraction as Fr
import sympy as sp
from flint import fmpq_poly, fmpq

B = int(sys.argv[1]) if len(sys.argv) > 1 else 40
KS = [int(v) for v in sys.argv[2].split(',')] if len(sys.argv) > 2 else [2, 3, 4]
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
x, q, Q = sp.symbols('x q Q')

# ---------- 1. the weights from their definitions (v105 §1)
def qpoch(a, m, qq):                                   # (a; qq)_m
    return sp.prod([1 - a*qq**i for i in range(m)]) if m > 0 else sp.Integer(1)
def solve_weights(basis, images, target, J):
    cs = sp.symbols('c0:%d' % (J + 1))
    expr = sp.expand(sp.together(sum(c*img for c, img in zip(cs, images)) - target))
    num = sp.numer(sp.together(expr))
    eqs = sp.Poly(sp.expand(num), x).coeffs()
    sol = sp.solve(eqs, cs, dict=True)
    assert len(sol) == 1
    return sp.simplify(sum(sol[0][c]*b for c, b in zip(cs, basis)))
def psi(m):
    J = m                                               # x^{-j}(qx)_j, j <= m
    basis = [x**(-j)*qpoch(q*x, j, q) for j in range(J + 1)]
    images = [x**(-j)*qpoch(x*q**(1 - j), 2*j, q) for j in range(J + 1)]
    target = x**(1 - m)*(1 - q**m*x**(2*m))/(1 - q*x**2)
    return solve_weights(basis, images, sp.cancel(target), J)
def phi(alpha):
    if alpha == 1: return x
    j0 = (alpha - 3)//2; J = j0 + 1
    basis = [x] + [x**(-j)*qpoch(x, j + 1, q) for j in range(J)]
    images = [x] + [x**(-j)*(1 - x)*qpoch(x*q**(-j), 2*j + 1, q) for j in range(J)]
    target = x**(-j0)*(1 + x**(2*j0 + 3))/(1 + x)
    cs = sp.symbols('c0:%d' % (J + 1))
    expr = sp.together(sum(c*img for c, img in zip(cs, images)) - sp.cancel(target))
    eqs = sp.Poly(sp.expand(sp.numer(expr)), x).coeffs()
    sol = sp.solve(eqs, cs, dict=True); assert len(sol) == 1
    return sp.simplify(sum(sol[0][c]*b for c, b in zip(cs, basis)))
PSI = {m: sp.expand(psi(m)) for m in range(1, 8)}
PHI = {a: sp.expand(phi(a)) for a in (1, 3, 5, 7, 9, 11, 13, 15)}
report('1. weights from v105: psi_1 = 1, psi_2 = 1 + 1/x, phi_3 = 1, phi_5 = 1/x + (1 - x)/q',
       sp.simplify(PSI[1] - 1) == 0 and sp.simplify(PSI[2] - 1 - 1/x) == 0 and sp.simplify(PHI[3] - 1) == 0
       and sp.simplify(PHI[5] - 1/x - (1 - x)/q) == 0)
PT = {m: sp.expand(PSI[m].subs(q, 1/Q)) for m in PSI}; PT[0] = sp.Integer(0)
gam = lambda n: sum(Q**(j*(n - 1 - j)) for j in range(n))
ok = all(sp.simplify(PT[r + 1] - ((1/x + x/Q)*PT[r] + (1 - x/Q)*PT[r].subs(x, x/Q) - PT[r - 1]/Q)) == 0 for r in range(1, 7))
report('2. Lemma P138 (i): the recurrence of psi~_r, r <= 6', ok)
ok = all(sp.simplify(PT[r].subs(x, 1) - gam(r)) == 0 for r in range(1, 8))
okc = all(sp.simplify(PT[r].subs(x, 1) - gam(r + 1)) == 0 for r in range(1, 8))
report('2. Lemma P138 (ii): psi~_r(1) = gamma_r, r <= 7', ok)
report('2 control: against gamma_{r+1} it fails', not okc)
xp = sp.Symbol('xp')
m_ = {-2: sp.Integer(1), -1: sp.Integer(1)}
for j in range(0, 7): m_[j] = sp.expand((PHI[2*j + 3].subs(q, 1/Q)).subs(x, xp)/xp)
ok = all(sp.simplify(m_[j] - ((1/xp + xp)*m_[j - 1] + (1 - xp)*m_[j - 1].subs(xp, xp/Q) - m_[j - 2])) == 0 for j in range(0, 6))
report('3. Lemma P140 (i): the recurrence of m_j = phi~_{2j+3}(x\')/x\', j <= 5 (phi from v105)', ok)

# ---------- 4. Lemma P139 (i), (iii)
s = sp.Symbol('s', positive=True)
def Dop(G): return sp.expand(G + x/Q*(1 - x/Q)*G.subs(x, x/Q))
def Zop(F): return sp.expand(s*((x/Q)*F + (F - F.subs(x, Q*x))/x))
random.seed(5)
ok = True
for _ in range(15):
    ps = sum(random.randint(-3, 3)*x**e for e in range(-3, 4)); Fp = sum(random.randint(-3, 3)*x**e for e in range(-2, 5))
    lhs = ((1/x + x/Q)*ps + (1 - x/Q)*ps.subs(x, x/Q))*Fp
    rhs = ps*Zop(Fp)/s + Dop(ps*Fp.subs(x, Q*x)/x)
    ok &= sp.simplify(sp.expand(lhs - rhs).subs(s, sp.sqrt(Q))) == 0
report('4a. Lemma P139 (i): the operator identity on 15 random pairs of Laurent polynomials', ok)
# free module: v_j = a_j v0 + b_j v_-1 + c_j from v_j + Q^{j-1} v_{j-1} - Q^{j-2} v_{j-2} = 1
v0, vm1 = sp.symbols('v0 vm1')
V = {0: v0, -1: vm1}
for j in range(1, 12): V[j] = sp.expand(1 - Q**(j - 1)*V[j - 1] + Q**(j - 2)*V[j - 2])
for j in range(-2, -30, -1):                          # v_j from v_{j+2} = 1 - Q^{j+1} v_{j+1} + Q^j v_j
    V[j] = sp.expand((V[j + 2] - 1 + Q**(j + 1)*V[j + 1])/Q**j)
def Lam(poly):                                         # Lambda_v on a Laurent polynomial in x
    poly = sp.expand(poly); out = 0
    for term in sp.Add.make_args(poly):
        c, e = term.as_coeff_exponent(x)
        out += c*V[-int(e)]
    return sp.expand(out)
z = sp.Symbol('z')
def Hk(k): return sum(sp.expand(sp.cancel(sp.Mul(*[(1 - Q**(k - i)) for i in range(m)])/sp.Mul(*[(1 - Q**(i + 1)) for i in range(m)])))*z**(k - 2*m) for m in range(k + 1))
def tau(f):                                            # Sym -> V: H_kappa -> s^-kappa x^kappa; peel off the top degree
    f = sp.expand(f); out = 0; N = 40
    for _ in range(60):
        if f == 0: break
        Pz = sp.Poly(sp.expand(f*z**N), z, domain='EX')
        deg = Pz.degree() - N
        c = sp.expand(Pz.coeff_monomial(z**(deg + N)))
        if deg == 0 and not sp.expand(f - c).has(z) and sp.simplify(f - c) == 0:
            out += c; f = 0; break
        out += c*s**(-deg)*x**deg
        f = sp.expand(f - c*Hk(deg))
    assert f == 0
    return out
def Uc(c): return sum(z**(c - 2*i) for i in range(c + 1)) if c >= 0 else 0
def calU(r): return s**(1 - r)*Uc(r - 1) if r >= 1 else 0
def Pr(r): return sum(gam(m)*calU(r - m) for m in range(1, r))
ok = True
for r in range(0, 6):
    for kap in range(0, 7):
        tH = tau(Hk(kap))
        lhs = Lam(sp.expand(PT[r]*tH).subs(s, sp.sqrt(Q)))
        rhs = Lam(sp.expand(tau(sp.expand(calU(r)*Hk(kap)))).subs(s, sp.sqrt(Q))) + sp.expand(tau(sp.expand(Pr(r)*Hk(kap)))).subs(x, Q).subs(s, sp.sqrt(Q))
        ok &= sp.simplify(lhs - rhs) == 0
report('4b. Lemma P139 (iii) in the free module on 1, v0, v-1: r <= 5, kappa <= 6', ok)

# ---------- 5. Theorem 147 end to end (series in Q, fmpq_poly)
def mono(e): return fmpq_poly([0]*e + [1])
def tr(p, n=None):
    n = B if n is None else n; c = p.coeffs()[:n]; return fmpq_poly(c) if c else fmpq_poly(0)
def inv(p):
    c = p.coeffs(); out = [fmpq(0)]*B; out[0] = 1/c[0]
    for m in range(1, B):
        acc = fmpq(0)
        for i in range(1, min(m, len(c) - 1) + 1):
            if c[i] != 0: acc += c[i]*out[m - i]
        out[m] = -acc/c[0]
    return fmpq_poly(out)
def poch(m):
    p = fmpq_poly([1])
    for i in range(1, m + 1):
        if i < B: p = tr(p*(1 - mono(i)))
    return p
IQ = {}
def iq(m):
    if m not in IQ: IQ[m] = inv(poch(m))
    return IQ[m]
GB = {}
def gb(n, k):
    if k < 0 or k > n or n < 0: return fmpq_poly(0)
    if (n, k) not in GB: GB[(n, k)] = fmpq_poly([1]) if k in (0, n) else tr(gb(n - 1, k - 1) + mono(k)*gb(n - 1, k))
    return GB[(n, k)]
def cone(p, pp, al, be, E):
    out = {}
    Ymax = int((4*p*pp*(E + 2))**0.5) + 4*pp + 10
    for nu in range(-Ymax//(2*pp) - 2, Ymax//(2*pp) + 3):
        Y = 2*pp*nu + be
        for n in range(-abs(Y)//(2*p) - 2, abs(Y)//(2*p) + 3):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            num = p*Y*Y - pp*X*X + pp*al*al - p*be*be
            assert num % (8*p*pp) == 0
            e = num//(8*p*pp)
            if e >= E: continue
            out[e] = out.get(e, 0) + (Fr(1, 2) if abs(X) == abs(Y) else Fr(1))*(-1)**((n + nu) % 2)
    c = [fmpq(0)]*E
    for e, v in out.items():
        if v: c[e] += fmpq(v.numerator, v.denominator)
    return fmpq_poly(c)
# lattice values, all indices; positive indices by the relation u_j = 1 - Q^{j-1} u_{j-1} + Q^{j-2} u_{j-2}
u = {0: -cone(5, 3, 3, 1, B), -1: -tr(mono(1)*cone(5, 3, 1, 1, B))}
def U(j):
    if j in u: return u[j]
    if j < 0:
        kap = -j - 2; u[j] = tr(mono(kap + 2)*(U(-kap) - 1) + mono(1)*U(-kap - 1)); return u[j]
    if j == 1:
        c = U(-1).coeffs(); assert c[0] == 0
        u[1] = tr(1 - U(0) + fmpq_poly(c[1:])); return u[1]
    u[j] = tr(1 - mono(j - 1)*U(j - 1) + mono(j - 2)*U(j - 2)); return u[j]
for j in range(-1, -2*B - 10, -1): U(j)
def weight_terms(r):                                   # psi~_r as {i: fmpq_poly in Q}, i the power of x
    D = 12
    P_ = sp.Poly(sp.expand(PT[r]*x**D), x)
    res = {}
    for (deg,), c in P_.terms():
        c = sp.expand(c)
        num, den = sp.fraction(sp.together(c))
        assert sp.Poly(den, Q).is_monomial and den.as_coeff_exponent(Q)[1] == 0, ('negative power of Q in the weight', c)
        pc = sp.Poly(c, Q).all_coeffs()[::-1]
        res[deg - D] = fmpq_poly([fmpq(int(sp.Rational(a).p), int(sp.Rational(a).q)) for a in pc])
    return res
def tuples(k, mmax):
    for ns in itertools.combinations_with_replacement(range(mmax + 1), k - 1): yield ns
def rule_B(k, l, r):
    w = weight_terms(r)
    chi = lambda i: 1 if l > i else 0
    acc = fmpq_poly(0)
    mmax = 0
    while mmax*mmax/2 - mmax < B + 4: mmax += 1
    for ns in tuples(k, mmax):
        c = []; a = 0
        for i in range(1, k): a += 2*ns[i - 1] + chi(i); c.append(a)
        m = ns[-1]; cc = c[-1]
        e0 = -sum(n*n + n for n in ns) - sum((ns[i + 1] - ns[i])*c[i] for i in range(k - 2)) + m*cc
        pre = fmpq_poly([1])
        for i in range(k - 2): pre = tr(pre*gb(ns[i + 1] - ns[i] + c[i], c[i]))
        pre = tr(pre*iq(cc))
        for j in range(0, cc + 1):
            E = e0 + j*(j - 1)//2 + (1 - m)*j
            if E >= B + 2: continue
            lat = fmpq_poly(0)
            for i, wi in w.items(): lat += tr(wi*U(j - cc - i))
            acc += tr(mono(E)*tr(pre*gb(cc, j))*lat)*((-1)**j)
    return tr(acc)
for k in KS:
    p = 2*k + 3; P = 2*k + 1
    ok = True; okc = True; n_id = 0
    for l in range(1, k + 1):
        beta = P - 2*l
        for r in range(1, k + 2):
            al = 2*k + 3 - 2*r; e = (beta - al)//2
            R = rule_B(k, l, r)
            poly = fmpq_poly(0)
            for i in range(0, e + 1): poly += mono(i*(e - i))
            rhs = tr(-cone(p, P, al, beta, B) + poly)
            ok &= tr(R, B - 2) == tr(rhs, B - 2); n_id += 1
            if e >= 0: okc &= tr(R, B - 2) != tr(-cone(p, P, al, beta, B), B - 2)
    report('5. Theorem 147, k = %d: rule(B_alpha(k,l)) from the tuples = -N^- + sum Q^{i(e-i)}, all %d components, below Q^%d' % (k, n_id, B - 2), ok)
    report('5 control, k = %d: without the polynomial it fails where there is one' % k, okc)
print('ALL OK' if ok_all else 'SOME FAILED')
