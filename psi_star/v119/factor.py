"""Addendum v119, later remark: the operator L of order four (Lemma P98) has no factor of order one, on either side (sympy).

   L = sum_k a_k(T) sigma^k,  sigma h(T) = h(pT);  a_0 = 1 - p^2 T^2, a_1 = -p^2 T, a_2 = p^3 (1+p^2) T^2, a_3 = p^3 T, a_4 = -p^6 T^2.
   A right factor of order one over rational functions of T is a solution h with h(pT)/h(T) = r(T) rational (a q-hypergeometric solution).
   A left factor of L is a right factor of Lhat = sigma^3 L^dagger sigma = sum_k a_k(p^(3-k) T) sigma^(4-k).
 1. the statements of the note by another model for polynomial factors: the coefficients of the Riccati identity for r = A/T + B + C T
 2. the search for all rational r (the algorithm of Abramov, Paule and Petkovsek for q-hypergeometric solutions):
    r = z (a(T)/b(T)) c(pT)/c(T), a a factor of a_0(T), b a factor of a_4(p^(-3) T), c a polynomial with c(0) != 0; a power of T in r is
    covered by the factors T, T^2 among the candidates (the Newton polygons allow only T^(-1) for L and T^(+1) for Lhat).
    For each pair (a, b): the lowest coefficient gives z, the highest gives p^D for D = deg c.

python3 factor.py        (seconds)
"""
import itertools
import sympy as sp
p, T, z, w = sp.symbols('p T z w')
A_, B_, C_ = sp.symbols('A B C')
L = [1 - p**2*T**2, -p**2*T, p**3*(1 + p**2)*T**2, p**3*T, -p**6*T**2]
Lhat = [sp.expand(L[4 - k].subs(T, p**(k - 1)*T)) for k in range(5)]          # coefficient of sigma^k
ok = True
print("1. the note's Riccati identity for r = A/T + B + C T (right factors of L with polynomial coefficients)")
r = A_/T + B_ + C_*T
rs = [r.subs(T, p**j*T) for j in range(4)]
E = L[0] + L[1]*rs[0] + L[2]*rs[0]*rs[1] + L[3]*rs[0]*rs[1]*rs[2] + L[4]*rs[0]*rs[1]*rs[2]*rs[3]
num = sp.Poly(sp.expand(sp.together(E*T**2*p**6)), T)                         # cleared of denominators
c8, c0, c1 = num.coeff_monomial(T**8), num.coeff_monomial(1), num.coeff_monomial(T)
g8 = sp.factor(c8); g0 = sp.factor(c0); g1 = sp.factor(c1)
print("   [T^8] =", g8, "  [T^0] =", g0, "  [T^1] =", g1)
c2 = sp.factor(num.coeff_monomial(T**2).subs({C_: 0, A_: 1, B_: 0}))
print("   with C = 0, A = 1, B = 0:  [T^2] =", c2)
ok = ok and sp.simplify(c8/C_**4).free_symbols <= {p} and sp.simplify(c0/(A_**3*(A_ - 1))).free_symbols <= {p} and c2 != 0
print("   Lhat =", " + ".join("(%s) s^%d" % (sp.factor(Lhat[k]), k) for k in range(5)))
note = [-p**4*T**2, p**3*T, p**5*(1 + p**2)*T**2, -p**4*T, 1 - p**8*T**2]
ok = ok and all(sp.expand(Lhat[k] - note[k]) == 0 for k in range(5))
print("2. all rational r")
def sh(f, k): return sp.expand(f.subs(T, p**k*T))
def cands(poly):
    fl = sp.factor_list(sp.expand(poly), T)[1]
    out = []
    for es in itertools.product(*[range(e + 1) for f, e in fl]):
        g = sp.Integer(1)
        for (f, e), k in zip(fl, es): g *= f**k
        out.append(sp.expand(g))
    return out
def qhyper(Aop, name, Dmax=12):
    global ok
    d = len(Aop) - 1; found = []
    ca = cands(Aop[0]); cb = cands(sp.expand(Aop[d].subs(T, p**(-(d - 1))*T)))
    print("   %s: candidates a: %s;  b: %s" % (name, ca, cb))
    for a in ca:
        for b in cb:
            P = []
            for k in range(d + 1):
                f = Aop[k]
                for j in range(k): f *= sh(a, j)
                for j in range(k, d): f *= sh(b, j)
                P.append(sp.Poly(sp.expand(f), T))
            m = min(min(mon[0] for mon in Pk.monoms()) for Pk in P)
            M = max(Pk.degree() for Pk in P)
            low = sp.factor(sum(Pk.coeff_monomial(T**m)*z**k for k, Pk in enumerate(P)))
            zs = [x for x in sp.roots(sp.Poly(sp.numer(sp.together(low)), z)).keys() if x != 0]
            line = "      a = %s, b = %s: lowest coefficient %s" % (a, b, low)
            if not zs: print(line + ": no z"); continue
            for z0 in zs:
                top = sp.factor(sum(Pk.coeff_monomial(T**M)*z0**k*w**k for k, Pk in enumerate(P)))
                Ds = [D for D in range(0, Dmax + 1) if sp.simplify(top.subs(w, p**D)) == 0]
                print(line + "; z = %s; highest coefficient with w = p^D: %s; admissible D: %s" % (z0, top, Ds or "none"))
                for D in Ds:
                    cs = sp.symbols('c0:%d' % (D + 1)); c = sum(cs[i]*T**i for i in range(D + 1))
                    eqn = sp.expand(sum(z0**k*P[k].as_expr()*c.subs(T, p**k*T) for k in range(d + 1)))
                    sol = sp.solve([sp.simplify(e) for e in sp.Poly(eqn, T).all_coeffs()], cs, dict=True)
                    if any(any(sp.simplify(s.get(ci, ci)) != 0 for ci in cs) for s in sol): found.append((a, b, z0, D))
    print("   %s: factors of order one found: %s" % (name, found or "none"))
    ok = ok and not found
qhyper(L, "L (right factors)")
qhyper(Lhat, "Lhat (left factors of L)")
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
