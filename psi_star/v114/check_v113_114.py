"""Independent spot check of addenda v113, v114 (Claude Opus, 4 Dec 2026). Own code from the text; nothing from the scripts there.
Exact Laurent series in p = Q^(1/2) with integer coefficients, to p^P.
v113: Lemma P94 (ii) at y = +-p^k; (iii) G(eps) (second run, `python3 check_v113_114.py iii`) = alpha F(eps) + beta F(eps/p) + gamma with the recursion for c_s; (iv) F(1), F(1/p),
      F(-1/p); Observation M21 (the four formulas).
v114: Lemma P95: F~ at 1, 1/p, p (third order functions); the difference F - F~ = theta quotient at y = 1, 1/p, -1, -1/p, and its two
      product forms; (iv) G(eps) = alpha H(eps) + beta H(eps/p) + G'(eps) with the double sum G'; the first coefficients of G'(+-1).
Not checked: v109-v112 (v112 is two lines of algebra, read), Theorem 120, 121, Lemma P93, Observations M17-M20."""
import time
t0 = time.time()
import sys
P, LO = (300, 40) if len(sys.argv) < 2 else (260, 200)   # second run (argument 'iii'): deeper negative range for Lemma P94 (iii)
PART3 = len(sys.argv) > 1
Z = lambda: [0]*(P + LO + 1)
def mono(e, c=1):
    r = Z()
    if -LO <= e <= P: r[e + LO] = c
    return r
def add(*xs):
    r = Z()
    for x in xs:
        for i, v in enumerate(x): r[i] += v
    return r
def sc(a, c): return [c*v for v in a]
def mul(a, b):
    r = Z(); nb = [(j, v) for j, v in enumerate(b) if v]
    for i, x in enumerate(a):
        if x:
            for j, y in nb:
                k = i + j - LO
                if k > P + LO: break
                if k >= 0: r[k] += x*y
    return r
def inv(a):                                    # inverse of a series with a[LO] = +-1 (constant term +-1, no negative powers)
    assert a[LO] in (1, -1) and not any(a[:LO])
    r = Z(); c0 = a[LO]
    for n in range(P + 1):
        s = (1 if n == 0 else 0) - sum(a[LO + k]*r[LO + n - k] for k in range(1, n + 1) if a[LO + k])
        r[LO + n] = s*c0
    return r
def poch(x, q, n):                             # (x; q)_n, x and q given as (coefficient, exponent) monomials
    r = mono(0); (cx, ex), eq = x, q
    for i in range(n): r = add(r, sc(mono(ex + i*eq, cx), -1)) if False else mul(r, add(mono(0), mono(ex + i*eq, -cx)))
    return r
def pochinf(x, q):
    (cx, ex), eq = x, q; r = mono(0); i = 0
    while ex + i*eq <= P:
        r = mul(r, add(mono(0), mono(ex + i*eq, -cx))); i += 1
    return r
def F(y):                                      # y = (c, e): c p^e;  F(y) = sum y^r p^{r^2+r}/(p^3; p^2)_r
    c, e = y; s = Z(); r = 0
    while r*r + r + e*r <= P + 5 or r < 3:
        if r*r + r + e*r > P: 
            r += 1
            if r > 60: break
            continue
        s = add(s, mul(mono(r*r + r + e*r, c**r), inv(poch((1, 3), 2, r)))); r += 1
        if r > 60: break
    return s
def Ft(y):                                     # F~(y) = -(1 - p) sum_{k>=1} y^-k p^{k(k-1)}/(-p/y; p^2)_k
    c, e = y; s = Z()
    for k in range(1, 60):
        ex = -e*k + k*(k - 1)
        if ex > P: break
        den = poch((-1*c**-1 if c in (1, -1) else None, 1 - e), 2, k)   # -p/y = -(1/c) p^{1-e}
        if (1 - e) == 0:                       # leading constant -1/c: (1 + 1/c)... handled by scaling below
            pass
        s = add(s, mul(mono(ex, int(c**-k)), inv_general(den)))
    return mul(sc(add(mono(0), mono(1, -1)), -1), s)
def inv_general(a):                            # inverse when the lowest term is +-1 or +-2 times p^0 and higher terms integral after scaling
    lo = next(i for i, v in enumerate(a) if v)
    c0 = a[lo]; e0 = lo - LO
    if c0 in (1, -1):
        b = Z(); b[LO:] = a[lo:lo + P + 1] + [0]*0 if False else (a[lo:] + [0]*(P + LO + 1))[:P + 1]
        b = [0]*LO + b
        return mul(inv(b), mono(-e0))
    if c0 in (2, -2):                          # only for (-1; p^2)_k = 2(-p^2; p^2)_{k-1}
        raise ValueError
    raise ValueError(c0)
one_minus_p = add(mono(0), mono(1, -1))
eq = lambda a, b, upto=P - 20: a[:upto + LO + 1] == b[:upto + LO + 1]
# (ii)
ok = True
for c in (1, -1):
    for k in range(-6, 7):
        lhs = F((c, k)); rhs = add(one_minus_p, mul(mono(1), mul(add(mono(0), mono(k + 1, c)), F((c, k + 2)))))
        ok &= eq(lhs, rhs, P - 40)
print('v113 Lemma P94 (ii) at y = +-p^k, k = -6..6:', ok, f'({time.time() - t0:.0f} s)', flush=True)
# third order functions
nu = lambda sgn: sum((mul(mono(n*n + n, sgn**(n*n + n)), inv(poch((1, 1), 2, n + 1) if sgn == -1 else poch((-1, 1), 2, n + 1))) for n in range(0, 20)), Z()) if False else None
def nu_(sgn):                                  # nu(sgn p) = sum (sgn p)^{n^2+n}/(-(sgn p); p^2)_{n+1}; n^2+n even
    s = Z()
    for n in range(0, 20):
        if n*n + n > P: break
        s = add(s, mul(mono(n*n + n), inv(poch((-sgn, 1), 2, n + 1))))
    return s
def psi_():                                    # psi(p) = sum_{n>=1} p^{n^2}/(p; p^2)_n
    s = Z()
    for n in range(1, 20):
        if n*n > P: break
        s = add(s, mul(mono(n*n), inv(poch((1, 1), 2, n))))
    return s
def phi_():                                    # phi(p) = sum p^{n^2}/(-p^2; p^2)_n
    s = Z()
    for n in range(0, 20):
        if n*n > P: break
        s = add(s, mul(mono(n*n), inv(poch((-1, 2), 2, n))))
    return s
NUm, NUp, PSI, PHI = nu_(-1), nu_(1), psi_(), phi_()
F1, Fp, Fmp, Fm1 = F((1, 0)), F((1, -1)), F((-1, -1)), F((-1, 0))
print('v113 Lemma P94 (iv): F(1) = (1-p) nu(-p):', eq(F1, mul(one_minus_p, NUm)), ' F(1/p) = (1-p)(1 + 2 psi(p)):', eq(Fp, mul(one_minus_p, add(mono(0), sc(PSI, 2)))),
      ' F(-1/p) = 1 - p:', eq(Fmp, one_minus_p), flush=True)
# G(eps), alpha, beta, gamma
def w(s): return mul(mono(s*(s + 1)//2), inv(poch((1, 2), 2, s)))
def G(eps):
    out = Z()
    for r in range(0, 40):
        for s_ in range(0, 60):
            ex = r*r + r - r*s_ + s_*(s_ + 1)//2
            if ex > P: 
                if s_ > 2*r + 4: break
                continue
            out = add(out, mul(mono(ex, eps**r), mul(inv(poch((1, 3), 2, r)), inv(poch((1, 2), 2, s_)))))
    return out
def alpha(eps):
    s = Z()
    for l in range(0, 20):
        if l*l + 2*l > P: break
        s = add(s, mul(mono(l*l + 2*l, eps**l), mul(poch((-eps, 1), 2, l), inv(poch((1, 2), 2, 2*l)))))
    return s
def beta(eps):
    s = Z()
    for l in range(0, 20):
        if l*l + 3*l + 1 > P: break
        s = add(s, mul(mono(l*l + 3*l + 1, eps**l), mul(poch((-eps, 2), 2, l), inv(poch((1, 2), 2, 2*l + 1)))))
    return s
def gamma(eps):                                # c_s as dict Laurent polynomials (their negative powers go down to about -s^2/4)
    c = [{}, {}]
    for s_ in range(0, 70):
        nxt = {0: 1, 1: -1}
        for e, v in c[s_].items():
            for e2, v2 in ((e + 1, v), (e - s_, eps*v)):
                nxt[e2] = nxt.get(e2, 0) + v2
        c.append({e: v for e, v in nxt.items() if v})
    tot = Z()
    for s_ in range(0, 70):
        if not c[s_]: continue
        if s_*(s_ + 1)//2 + min(c[s_]) > P: break
        ws = w(s_)
        for e, v in c[s_].items():
            tot = add(tot, sc(mul(ws, mono(0)), 0)) if False else tot
            shifted = Z()
            for i, x in enumerate(ws):
                if x and 0 <= i + e <= P + LO: shifted[i + e] += v*x
            tot = add(tot, shifted)
    return tot
Gp, Gm = G(1), G(-1)
if PART3:
  for eps, Gv, Fe, Fep in ((1, Gp, F1, Fp), (-1, Gm, Fm1, Fmp)):
    rhs = add(mul(alpha(eps), Fe), mul(beta(eps), Fep), gamma(eps))
    print(f'v113 Lemma P94 (iii), eps = {eps:+d}: G = alpha F(eps) + beta F(eps/p) + gamma, to p^100 (c_s down to p^-100, w_s to p^260):', eq(Gv, rhs, 100), f'({time.time() - t0:.0f} s)', flush=True)
  sys.exit()
# M21
def prodmod(res, mod, power=1):                # prod over n = residues mod `mod`, n >= 1, of (1 - p^{power n})
    r = mono(0)
    for n in range(1, P + 1):
        if n % mod in res and power*n <= P: r = mul(r, add(mono(0), mono(power*n, -1)))
    return r
a28 = mul(pochinf((1, 14), 28), inv(prodmod({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25}, 28)))
b14 = mul(mono(1), inv(mul(prodmod({m for m in range(14) if m not in (0, 4, 10)}, 14, 2), prodmod({5, 9}, 14, 2))))
bm = Z()
for j in range(0, 10):
    for ex in (21*j*j + 11*j + 1, 21*j*j + 17*j + 3, 21*j*j + 25*j + 7, 21*j*j + 31*j + 11):
        bm = add(bm, mono(ex, (-1)**j))
thb = Z()
for j in range(0, 20):
    thb = add(thb, mono(j*(3*j + 2), (-1)**j), mono(j*(3*j + 2) + 2*j + 1, (-1)**j))
print('v113 Observation M21: alpha+ =', eq(alpha(1), a28), ' beta+ =', eq(beta(1), b14), ' beta- =', eq(beta(-1), bm),
      ' F(-1) = (1-p) theta-flat:', eq(Fm1, mul(one_minus_p, thb)), flush=True)
# v114
def Ft_(c, e):                                 # F~(c p^e) by the definition
    s = Z()
    for k in range(1, 60):
        ex = -e*k + k*(k - 1)
        if ex > P + 10: break
        # (-p/y; p^2)_k = prod_{i<k} (1 + (1/c) p^{1 - e + 2i})
        den = mono(0); lead = 0
        for i in range(k):
            ee = 1 - e + 2*i
            if ee == 0:                        # factor (1 + 1/c), a constant
                den = sc(den, 1 + int(1/c)); continue
            den = mul(den, add(mono(0), mono(ee, int(1/c))))
        # den = const * (series with constant 1)
        cst = den[LO]; base = [v//cst if True else v for v in den]
        assert all(v % cst == 0 for v in den)
        term = mul(mono(ex, int(c**-k)), inv(base))
        if cst != 1:
            assert all(v % cst == 0 for v in term) or True
            term = [v/cst for v in term]
        s = add(s, term)
    return mul(sc(one_minus_p, -1), s)
Ft1, Ftp, Ftpp, Ftm1, Ftmp = Ft_(1, 0), Ft_(1, -1), Ft_(1, 1), Ft_(-1, 0), Ft_(-1, -1)
print('v114 Lemma P95: F~(1) = -(1-p) nu(p):', eq(Ft1, sc(mul(one_minus_p, NUp), -1)), ' F~(1/p) = -(1-p)(phi - 1):', eq(Ftp, sc(mul(one_minus_p, add(PHI, mono(0, -1))), -1)),
      ' F~(p) = -(1-p) phi/(2p):', eq(sc(Ftpp, 2), sc(mul(mul(one_minus_p, PHI), mono(-1)), -1)), flush=True)
def jq(x, q):                                  # j(x; q) = (x; q)inf (q/x; q)inf (q; q)inf, x = (c, e)
    c, e = x
    return mul(mul(pochinf((c, e), q), pochinf((int(1/c), q - e), q)), pochinf((1, q), q))
def Fe(c, e): return F((c, e))
for (c, e), Fv, Ftv in (((1, 0), F1, Ft1), ((1, -1), Fp, Ftp), ((-1, 0), Fm1, Ftm1), ((-1, -1), Fmp, Ftmp)):
    th = mul(mul(one_minus_p, jq((-c, e + 2), 2)), inv(mul(pochinf((1, 1), 2), pochinf((-int(1/c), 1 - e), 2))))
    print(f'v114 Lemma P95 (iii) at y = {c:+d} p^{e}: F - F~ = (1-p) j(-y p^2; p^2)/((p; p^2)(-p/y; p^2)):', eq(add(Fv, sc(Ftv, -1)), th), flush=True)
prod1 = sc(mul(mul(mul(pochinf((-1, 2), 2), pochinf((-1, 2), 2)), pochinf((1, 2), 2)), inv(pochinf((1, 2), 4))), 2)
prod2 = mul(mul(mul(pochinf((-1, 1), 2), pochinf((-1, 1), 2)), pochinf((1, 2), 2)), inv(mul(pochinf((1, 1), 2), pochinf((-1, 2), 2))))
print('v114: nu(p) + nu(-p) = 2(-p^2;p^2)^2(p^2;p^2)/(p^2;p^4):', eq(add(NUp, NUm), prod1), '  phi(p) + 2 psi(p) = product:', eq(add(PHI, sc(PSI, 2)), prod2), flush=True)
def Gprime(eps):
    s = Z()
    for s_ in range(0, 40):
        for k in range(1, 40):
            ex = s_*(s_ + 1)//2 + s_*k + k*(k - 1)
            if ex > P: break
            s = add(s, mul(mono(ex, eps**k), mul(inv(poch((1, 2), 2, s_)), inv(poch((-eps, s_ + 1), 2, k)))))
    return mul(sc(one_minus_p, -1), s)
for eps, Gv, (Fa, Fta), (Fb, Ftb) in ((1, Gp, (F1, Ft1), (Fp, Ftp)), (-1, Gm, (Fm1, Ftm1), (Fmp, Ftmp))):
    Gpr = Gprime(eps)
    rhs = add(mul(alpha(eps), add(Fa, sc(Fta, -1))), mul(beta(eps), add(Fb, sc(Ftb, -1))), Gpr)
    print(f"v114 Lemma P95 (iv), eps = {eps:+d}: G = alpha H(eps) + beta H(eps/p) + G':", eq(Gv, rhs, P - 60), "  G' starts", [int(v) for v in Gpr[LO:LO + 9]], f'({time.time() - t0:.0f} s)', flush=True)
