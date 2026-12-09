"""Further check of addendum v105 (Claude Opus, 9 Dec 2026): Corollary 9 for k = 2 and 3, all components, exactly as power series,
and Lemma P85 symbolically. Own code from the text: H_n from (1.1) of the paper as quoted in v101 section 1 (chi_r = 1 if l > r),
phi_alpha and psi_m solved from their definitions in section 1 (sympy), N+ summed over the lattice. Nothing from the scripts of v105.
Corollary 9: A_alpha = -N+ - sum_{i=1}^{d-1} q^{-i(d-i)}, d = (alpha - beta)/2;  B_alpha = N+ + sum_{i=0}^{e} q^{-i(e-i)}, e = (beta - alpha)/2."""
import sympy as sp, time
from fractions import Fraction
t0 = time.time()
x, q = sp.symbols('x q')
NQ = 110
def qpoch_sym(a, n): return sp.prod([1 - a*q**i for i in range(n)]) if n > 0 else sp.Integer(1)
def solve_weight(basis, images, target, unknown_count):
    cs = sp.symbols(f'c0:{unknown_count}')
    eq = sp.expand(sp.together(sum(c*im for c, im in zip(cs, images)) - target))
    num = sp.numer(sp.together(eq))
    sol = sp.solve(sp.Poly(sp.expand(num), x).coeffs(), cs, dict=True)[0]
    return sp.simplify(sum(sol[c]*b for c, b in zip(cs, basis)))
def phi(alpha):                    # T1 phi = x^{-j}(1 + x^alpha)/(1 + x), alpha = 2j + 3; basis x, x^{-i}(x)_{i+1} -> x, x^{-i}(1-x)(x q^{-i})_{2i+1}
    j = (alpha - 3)//2; J = max(j, 0)
    basis = [x] + [x**-i*qpoch_sym(x, i + 1) for i in range(J + 1)]
    images = [x] + [x**-i*(1 - x)*qpoch_sym(x*q**-i, 2*i + 1) for i in range(J + 1)]
    target = sp.cancel(x**-j*(1 + x**alpha)/(1 + x))
    return solve_weight(basis, images, target, J + 2)
def psi(m):                        # T2[x^{-j}(qx)_j] = x^{-j}(x q^{1-j})_{2j};  T2 psi_m = x^{1-m}(1 - q^m x^{2m})/(1 - q x^2)
    basis = [x**-j*qpoch_sym(q*x, j) for j in range(m)]
    images = [x**-j*qpoch_sym(x*q**(1 - j), 2*j) for j in range(m)]
    target = sp.cancel(x**(1 - m)*(1 - q**m*x**(2*m))/(1 - q*x**2))
    return solve_weight(basis, images, target, m)
W = {}
for al in (1, 3, 5, 7): W['phi', al] = sp.expand(phi(al))
for m in (1, 2, 3, 4): W['psi', m] = sp.expand(psi(m))
print('phi_1, phi_3, phi_5 =', W['phi', 1], ',', W['phi', 3], ',', W['phi', 5], ';  psi_1, psi_2 =', W['psi', 1], ',', W['psi', 2])
okp = sp.simplify(W['phi', 5] - (1/x + (1 - x)/q)) == 0 and W['phi', 1] == x and W['phi', 3] == 1 and W['psi', 1] == 1 and sp.simplify(W['psi', 2] - (1 + 1/x)) == 0
print('   the printed phi_1, phi_3, phi_5, psi_1, psi_2 are recovered:', okp, f'({time.time() - t0:.0f} s)')
def terms(expr):                   # expr in x, q -> list of (coef, a, b) for coef q^a x^b
    out = []
    for t in sp.Add.make_args(sp.expand(expr)):
        c, rest = t.as_coeff_Mul()
        d = rest.as_powers_dict()
        a = int(d.get(q, 0)); b = int(d.get(x, 0))
        out.append((int(c), a, b))
    return out
# Laurent series as dicts, truncated above LIM
def add(a, b, s=1):
    r = dict(a)
    for e, v in b.items():
        r[e] = r.get(e, 0) + s*v
        if r[e] == 0: del r[e]
    return r
def mul(a, b, lim):
    r = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            if e1 + e2 <= lim: r[e1 + e2] = r.get(e1 + e2, 0) + v1*v2
    return {e: v for e, v in r.items() if v}
from functools import lru_cache
@lru_cache(None)
def gb(A, B):                      # Gaussian binomial [A; B]_q as a tuple of coefficients
    if B < 0 or B > A: return ()
    num = [1]
    for i in range(B):
        new = [0]*(len(num) + A - i)
        for kk, v in enumerate(num): new[kk] += v; new[kk + A - i] -= v
        num = new
    for i in range(1, B + 1):
        for kk in range(i, len(num)): num[kk] += num[kk - i]
    while num and num[-1] == 0: num.pop()
    return tuple(num)
def gbd(A, B, lim): return {e: v for e, v in enumerate(gb(A, B)) if v and e <= lim}
def poch(n, lim):
    c = {0: 1}
    for i in range(1, n + 1): c = add(c, {e + i: -v for e, v in c.items() if e + i <= lim})
    return c
def H(k, l, b, n, lim):            # (1.1): sum over n = n_k >= ... >= n_1 >= 0
    chi = [None] + [1 if l > r else 0 for r in range(1, k)]
    tot = {}
    def rec(i, ns, cs):
        nonlocal tot
        if i == k:                 # ns = [n_1..n_{k-1}], append n_k = n
            full = ns + [n]; poly = {0: 1}; e = 0
            for ii in range(1, k):
                ni, nn = full[ii - 1], full[ii]
                e += ni*ni + (1 - b)*ni
                c_i = sum(2*full[r - 1] + chi[r] for r in range(1, ii + 1)) - b*ii
                poly = mul(poly, gbd(nn - ni + c_i, nn - ni, lim), lim)
                if not poly: return
            tot = add(tot, {ee + e: v for ee, v in poly.items() if ee + e <= lim})
            return
        lo = ns[-1] if ns else 0
        for ni in range(lo, n + 1): rec(i + 1, ns + [ni], cs)
    rec(1, [], None)
    return tot
ok = okp
for k in (2, 3):
    p, pp = 2*k + 3, 2*k + 1
    for l in range(1, k + 1):
        beta = 2*k - 2*l + 1
        Hc = {}
        for al in range(1, 2*k + 2, 2):
            Qa = Fraction(al*al, 8*p) - Fraction(beta*beta, 8*pp)
            Np = {}
            for n in range(-60, 61):
                X = 2*p*n + al
                for nu in range(-60, 61):
                    Y = 2*pp*nu + beta
                    if pp*abs(X) > p*abs(Y):
                        e = Fraction(X*X, 8*p) - Fraction(Y*Y, 8*pp) - Qa
                        assert e.denominator == 1
                        if e <= NQ: Np = add(Np, {int(e): (-1)**((n + nu) % 2)})
            # A_alpha
            A = {}
            for n in range(1, 40):
                base = mul({n*(n - 1)//2: (-1)**(n % 2)}, poch(n - 1, NQ + 200), NQ + 200)
                if min(base) - 3*n - 5 > NQ: break
                if (k, l, 1, n) not in Hc: Hc[k, l, 1, n] = H(k, l, 1, n, NQ + 4*n + 10)
                wt = {}
                for c, a, b in terms(W['phi', al]): wt = add(wt, {a + b*n: c})
                A = add(A, mul(mul(base, wt, NQ + 4*n + 10), Hc[k, l, 1, n], NQ))
            m = (p - al)//2
            B = {}
            for n in range(0, 40):
                base = mul({n*(n + 1)//2: (-1)**(n % 2)}, poch(n, NQ + 200), NQ + 200)
                if min(base) - 4*n - 5 > NQ: break
                if (k, l, 0, n) not in Hc: Hc[k, l, 0, n] = H(k, l, 0, n, NQ + 4*n + 10)
                wt = {}
                for c, a, b in terms(W['psi', m]): wt = add(wt, {a + b*n: c})
                B = add(B, mul(mul(base, wt, NQ + 4*n + 10), Hc[k, l, 0, n], NQ))
            d, e_ = (al - beta)//2, (beta - al)//2
            LA = {}
            for i in range(1, d): LA = add(LA, {-i*(d - i): 1})
            LB = {}
            for i in range(0, e_ + 1): LB = add(LB, {-i*(e_ - i): 1})
            cut = lambda s: {ee: v for ee, v in s.items() if ee <= NQ - 10}
            rA = cut(add(add(A, Np), LA)); rB = cut(add(add(B, Np, -1), LB, -1))
            good = not rA and not rB; ok &= good
            ctrl = bool(cut(add(A, Np, -1))) and len(cut(A)) > 20 and len(cut(B)) > 20 and (d < 2 or bool(cut(add(A, Np))))
            ok &= ctrl
            print(f'k = {k}, l = {l}, (alpha, beta) = ({al}, {beta}): A_alpha + N+ + L_A = 0: {not rA};  B_alpha - N+ - L_B = 0: {not rB}  '
                  f'control (A + N+ alone when d >= 2, A - N+, both series nonzero): {ctrl} (to q^{NQ - 10}; N+ starts {sorted(Np.items())[:3]})  ({time.time() - t0:.0f} s)', flush=True)
# Lemma P85
M_, Y_, X_ = sp.symbols('M Y X')
Yp = M_ - sp.Rational(3, 2)*(X_ - Y_); Xp = sp.Rational(5, 2)*(X_ - Y_) - M_; S = (7*Y_ - 5*X_)/2
c1 = sp.expand(14*M_**2 + 21*Y_**2 - 15*X_**2 - (6*S**2 + 35*Yp**2 - 21*Xp**2)) == 0
c2 = sp.expand((Y_ - X_) + (Yp + Xp)) == 0
Mt = sp.Matrix([[1, sp.Rational(3, 2), -sp.Rational(3, 2)], [-1, -sp.Rational(5, 2), sp.Rational(5, 2)], [0, sp.Rational(7, 2), -sp.Rational(5, 2)]])   # (Y', X', S) from (M, Y, X)
inv = sp.expand(sp.Matrix([(5*Yp + 3*Xp)/2 - M_, S + 5*(Yp + Xp)/2 - Y_, S + 7*(Yp + Xp)/2 - X_])) == sp.zeros(3, 1)
print('Lemma P85: the two ternary forms agree:', c1, '; Y - X = -(Y\' + X\'):', c2, '; the inverse as printed:', inv, '; determinant', Mt.det())
ok &= c1 and c2 and inv and abs(Mt.det()) == 1
# Lemma P84 against Schur's sums as quoted in v105 (e_kappa, D_kappa), exactly, i <= 20
BIG = 10**6
def gbz(A, B): return gbd(A, B, BIG) if 0 <= B <= A else {}
def shiftd(p, e, s=1): return {k + e: s*v for k, v in p.items()}
def e_s(kap):
    r = {}
    for n in range(-kap - 2, kap + 3): r = add(r, shiftd(gbz(kap - 1, (kap - 1 - 5*n)//2 + 1), n*(5*n - 3)//2, (-1)**(n % 2)))
    return r
def D_s(kap):
    r = {}
    for n in range(-kap - 2, kap + 3): r = add(r, shiftd(gbz(kap - 1, (kap - 1 - 5*n)//2), n*(5*n + 1)//2, (-1)**(n % 2)))
    return r
okP84 = True
for i in range(0, 21):
    R = range(-i - 3, i + 4)
    E1 = {}; E2 = {}; O1 = {}; O2 = {}
    for n in R:
        E1 = add(add(E1, shiftd(gbz(2*i, i - 5*n), 10*n*n - 3*n)), shiftd(gbz(2*i, i - 5*n - 1), 10*n*n + 7*n + 1), -1)
        E2 = add(add(E2, shiftd(gbz(2*i, i - 5*n - 1), 10*n*n + n)), shiftd(gbz(2*i, i - 5*n - 2), 10*n*n + 11*n + 3), -1)
        O1 = add(add(O1, shiftd(gbz(2*i + 1, i - 5*n + 2), 10*n*n - 3*n)), shiftd(gbz(2*i + 1, i - 5*n - 2), 10*n*n + 7*n + 1), -1)
        O2 = add(add(O2, shiftd(gbz(2*i + 1, i - 5*n + 1), 10*n*n + n)), shiftd(gbz(2*i + 1, i - 5*n - 3), 10*n*n + 11*n + 3), -1)
    if i >= 1: okP84 &= (E1 == e_s(2*i)) and (E2 == D_s(2*i))
    okP84 &= (O1 == e_s(2*i + 1)) and (O2 == D_s(2*i + 1))
print('Lemma P84 (E1\', E2\', O1\', O2\') against Schur\'s sums, exactly, i <= 20 (E for i >= 1):', okP84)
ok &= okP84
print('ALL OK' if ok else 'SOME FAILED')
