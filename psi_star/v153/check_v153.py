"""Independent check of addendum v153, Claude Opus 5.5, 6 Dec 2026. Own code from the text and from the definitions of v105 §1
(phi_alpha as the preimage under T1), v101 §1 (the rule for F3), v144 (the shift of the lattice values by the weight) and v151, v152;
nothing from afamily.py, and the closed forms of Lemma P104 are not used.
  1. phi_alpha (alpha <= 15) by solving the interpolation problem of v105 with sympy.
  2. Lemma P144: m_n(x' = 1/Q) = Q^{n+1} gamma_{n+1} - Q^n gamma_n, n <= 6.
  3. Lemma P141 (i): H_kappa(z/s) - H_kappa(sz) = (z - 1/z) s^{-kappa}(1 - Q^kappa) H_{kappa-1}(z), kappa <= 10 (symbolic).
  4. Lemma P143 (i) for k <= 6; (ii), (iii) as series: W(a) = U(a) - Q^{-a-1} U(-a-2) against 2 N^-_{(P-2a,beta)} and
     W(P-a) - W(a) = 2([l >= a+1] + [l >= a]), k <= 5, all l, a; (iv) w_c(0) = 2 s^{-1}[c >= k - l].
  5. Theorem 148 end to end: rule(A_alpha(k, l)) summed from the tuples of v101 (F3 family) with the weight phi~_alpha
     (Q^{j-c-1} u_{j-c-1} replaced by sum_i phi~_{alpha,i} Q^{j-c-i} u_{j-c-i}), against +N^-_{(alpha,beta)} - sum_{i=1}^{d-1} Q^{i(d-i)},
     all components, k = 2..5.
Controls: 5 without the polynomial; 4 (iii) without the constant.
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

# ---------- 1. the weights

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

PT = {a: sp.expand(PHI[a].subs(q, 1/Q)) for a in PHI}
gam = lambda n: sum(Q**(j*(n - 1 - j)) for j in range(n))
xp = sp.Symbol('xp')
ok = True
for n in range(0, 7):
    mn = sp.expand(PT[2*n + 3].subs(x, xp)/xp)
    ok &= sp.simplify(mn.subs(xp, 1/Q) - (Q**(n + 1)*gam(n + 1) - Q**n*gam(n))) == 0
report('2. Lemma P144: m_n(1/Q) = Q^(n+1) gamma_(n+1) - Q^n gamma_n, n <= 6 (phi from v105)', ok)
s = sp.Symbol('s', positive=True); z = sp.Symbol('z')
def Hk(k): return sum(sp.expand(sp.cancel(sp.Mul(*[(1 - Q**(k - i)) for i in range(m)])/sp.Mul(*[(1 - Q**(i + 1)) for i in range(m)])))*z**(k - 2*m) for m in range(k + 1))
ok = True
for kap in range(1, 11):
    lhs = sp.expand((Hk(kap).subs(z, z/s) - Hk(kap).subs(z, s*z)).subs(Q, s**2))
    rhs = sp.expand(((z - 1/z)*s**(-kap)*(1 - Q**kap)*Hk(kap - 1)).subs(Q, s**2))
    ok &= sp.simplify(lhs - rhs) == 0
report('3. Lemma P141 (i): the divided difference of H_kappa, kappa <= 10', ok)
# ---------- series in Q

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
def tuples(k, mmax):
    for ns in itertools.combinations_with_replacement(range(mmax + 1), k - 1): yield ns

# ---------- 4. Lemma P143 (sparse series with Fraction exponents in Q)
def b_beta(P, beta, m):
    l = (P - beta)//2
    if (m + 1) % P not in (l % P, (-l) % P): return None
    return ((-1)**((m//P) % 2), Fr(m*(m + 2), 2*P) + Fr((P - 2)**2 - beta**2, 8*P))
def calU(P, beta, a, E):                               # sum_{n>=1} gamma_n s^{n-a} b_beta(n+a), exponents < E
    out = {}
    for n in range(1, 4*E + 4*P + 20):
        bb = b_beta(P, beta, n + a)
        if bb is None: continue
        base = Fr(n - a, 2) + bb[1]
        if base >= E: continue
        for j in range(n):
            ex = base + j*(n - 1 - j)
            if ex < E: out[ex] = out.get(ex, 0) + bb[0]
    return {e: v for e, v in out.items() if v}
def calW(P, beta, a, E):
    U1 = calU(P, beta, a, E); U2 = calU(P, beta, -a - 2, E + a + 1)
    out = dict(U1)
    for e, v in U2.items():
        ee = e - a - 1
        if ee < E: out[ee] = out.get(ee, 0) - v
    return {e: v for e, v in out.items() if v}
def cone_d(p, pp, al, be, E):
    c = cone(p, pp, al, be, E).coeffs()
    return {Fr(i): Fr(int(v.p), int(v.q)) for i, v in enumerate(c) if v != 0}
E4 = 30
ok1 = True; ok2 = True; ok3 = True; okc = True; ok4 = True
for k in range(2, 6):
    P = 2*k + 1; p = 2*k + 3
    for l in range(1, k + 1):
        beta = P - 2*l
        # (i)
        for m in range(-3*P, 3*P):
            b1, b2 = b_beta(P, beta, -m - 2), b_beta(P, beta, m)
            ok1 &= (b1 is None and b2 is None) or (b1 is not None and b2 is not None and b1[0] == -b2[0] and b1[1] == b2[1])
            b3 = b_beta(P, beta, m + P)
            ok1 &= (b3 is None and b2 is None) or (b3 is not None and b2 is not None and b3[0] == -b2[0] and b3[1] == b2[1] + m + Fr(P, 2) + 1)
        for m in range(0, P - 1):
            bb = b_beta(P, beta, m)
            cval = 0 if bb is None else (bb[0] if bb[1] == Fr(m, 2) else None)
            ok1 &= cval == (1 if m in (l - 1, P - l - 1) else 0)
        Wd = {a: calW(P, beta, a, E4) for a in range(0, P + 1)}
        for a in range(0, k + 1):
            ok2 &= Wd[a] == {e: 2*v for e, v in cone_d(p, P, P - 2*a, beta, E4).items()}
        for a in range(1, k + 1):
            const = 2*((1 if l >= a + 1 else 0) + (1 if l >= a else 0))
            diff = dict(Wd[P - a])
            for e, v in Wd[a].items(): diff[e] = diff.get(e, 0) - v
            diff = {e: v for e, v in diff.items() if v}
            ok3 &= diff == ({Fr(0): const} if const else {})
            if const: okc &= diff != {}
        # (iv), n = 0: w_c(0) = s^{-k-1} sum_i (s^{c-2i} b(k-c+2i) - s^{2i-c} b(-k-2-c+2i)) = 2 s^{-1}[c >= k-l]
        for c_ in range(0, k):
            tot = {}
            for i in range(0, c_ + 1):
                for sg, sh_, mm in ((1, Fr(c_ - 2*i, 2), k - c_ + 2*i), (-1, Fr(2*i - c_, 2), -k - 2 - c_ + 2*i)):
                    bb = b_beta(P, beta, mm)
                    if bb is None: continue
                    ee = -Fr(k + 1, 2) + sh_ + bb[1]
                    tot[ee] = tot.get(ee, 0) + sg*bb[0]
            tot = {e: v for e, v in tot.items() if v}
            ok4 &= tot == ({Fr(-1, 2): 2} if c_ >= k - l else {})
report('4. Lemma P143 (i): the symmetries of b_beta and the values of c(m), k <= 5', ok1)
report('4. Lemma P143 (ii): W(a) = 2 N^-_{(P-2a, beta)}, 0 <= a <= k, k <= 5, below Q^%d' % E4, ok2)
report('4. Lemma P143 (iii): W(P-a) - W(a) = 2([l >= a+1] + [l >= a]), 1 <= a <= k, k <= 5, below Q^%d' % E4, ok3)
report('4 control: the constant is not zero where stated', okc)
report('4. Lemma P143 (iv) at n = 0: w_c(0) = 2 s^-1 [c >= k - l], c < k, k <= 5', ok4)

# ---------- 5. Theorem 148 end to end
def weight_terms_phi(a):
    D = 12
    P_ = sp.Poly(sp.expand(PT[a]*x**D), x)
    res = {}
    for (deg,), c in P_.terms():
        c = sp.expand(c)
        num, den = sp.fraction(sp.together(c))
        assert den.free_symbols == set(), ('negative power of Q in the weight', c)
        pc = sp.Poly(c, Q).all_coeffs()[::-1]
        res[deg - D] = fmpq_poly([fmpq(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in pc])
    return res
def rule_A(k, l, al):
    w = weight_terms_phi(al)
    chi = lambda i: 1 if l > i else 0
    acc = fmpq_poly(0)
    mmax = 0
    while mmax*mmax/2 - mmax < B + 4: mmax += 1
    for ns in tuples(k, mmax):
        c = []; a = 0
        for i in range(1, k): a += 2*ns[i - 1] + chi(i) - 1; c.append(a)
        if min(c) < 0: continue
        m = ns[-1]; cc = c[-1]
        e0 = -sum(n*n for n in ns) - sum((ns[i + 1] - ns[i])*c[i] for i in range(k - 2)) + m*cc
        pre = fmpq_poly([1])
        for i in range(k - 2): pre = tr(pre*gb(ns[i + 1] - ns[i] + c[i], c[i]))
        pre = tr(pre*iq(cc))
        for j in range(0, cc + 1):
            E = e0 + j*(j - 1)//2 + (1 - m)*j
            if E >= B + 2: continue
            lat = fmpq_poly(0)
            for i, wi in w.items():
                idx = j - cc - i                         # Q^{idx} u_{idx}
                term = tr(wi*U(idx))
                if idx >= 0: lat += tr(mono(idx)*term)
                else:
                    cf = term.coeffs()
                    assert all(v == 0 for v in cf[:-idx]), 'order'
                    lat += fmpq_poly(cf[-idx:]) if len(cf) > -idx else fmpq_poly(0)
            acc += -tr(mono(E)*tr(pre*gb(cc, j))*lat)*((-1)**j)
    return tr(acc)
for k in KS:
    p = 2*k + 3; P = 2*k + 1
    ok = True; okc = True; n_id = 0
    for l in range(1, k + 1):
        beta = P - 2*l
        for al in range(1, 2*k + 2, 2):
            d = (al - beta)//2
            R = rule_A(k, l, al)
            poly = fmpq_poly(0)
            for i in range(1, d): poly += mono(i*(d - i))
            rhs = tr(cone(p, P, al, beta, B) - poly)
            CUT = (2*B)//3                               # Q^{-kappa} u_{-kappa} loses the top kappa orders of u_{-kappa}
            ok &= tr(R, CUT) == tr(rhs, CUT); n_id += 1
            if d >= 2: okc &= tr(R, CUT) != tr(cone(p, P, al, beta, B), CUT)
    report('5. Theorem 148, k = %d: rule(A_alpha(k,l)) from the tuples = +N^- - sum Q^{i(d-i)}, all %d components, below Q^%d' % (k, n_id, (2*B)//3), ok)
    report('5 control, k = %d: without the polynomial it fails where there is one' % k, okc)
print('ALL OK' if ok_all else 'SOME FAILED')
