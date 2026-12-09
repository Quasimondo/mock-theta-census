"""Further check of addenda v137, v138, v141 (Claude Opus, 9 Dec 2026): Lemma P110 (v137), Corollary 16 (v138), Lemma P113 (v141).
Exact, Laurent polynomials in Q as dicts. Helpers and the rule (the tuples of v101, k = 4) copied from my check_v137_140.py;
P^(eps,delta) written new from v137 section 4; nothing from the scripts of v136-v141.
  P110: (C1), (C2), (C3) for eps in {0,1}, -3 <= delta <= 3, kappa in -3..8, M <= 9 where the sums are defined; (C4) for i <= 8.
  Corollary 16: (Q)_{2i+1}(Q)_{2m+1} T_1[2m+1, 2i+1] from the rule = -Q^{m^2+m+i^2}(A_m U_i + B_m V_i), m, i <= 6, which is the
  corollary with the weights v_i, v'_i of v136 and A°, B° inserted.
  P113: (b) the degree bounds for K(0,m), K(1,m), K°(0,m), K°(1,m), m <= 14, and the order bounds of Q^{i^2-i}K(i,0), Q^{i^2-i}K(i,1),
  Q^{i^2}U_i, Q^{i^2}V_i, i <= 14; (a) Q^g alpha, Q^g beta solved from the rule at i = 0, 1 (two equations each), confirmed at
  i = 2, 3, and their orders against s^2/4 - s - 5, for l = 1..4, s <= 12."""
from fractions import Fraction as Fr
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def add(a, b, c=1):
    out = dict(a)
    for e, v in b.items():
        out[e] = out.get(e, 0) + c*v
        if out[e] == 0: del out[e]
    return out
def mul(a, b):
    out = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            out[e1 + e2] = out.get(e1 + e2, 0) + v1*v2
    return {e: v for e, v in out.items() if v}
def mono(e, c=1): return {e: c}
def sc(a, c): return {e: c*v for e, v in a.items()} if c else {}
def sh(a, e): return {k + e: v for k, v in a.items()}
def inv_Q(a): return {-e: v for e, v in a.items()}             # Q -> 1/Q
GB = {}
def gb(n, k):
    if k < 0 or k > n or n < 0: return {}
    if (n, k) not in GB:
        GB[(n, k)] = {0: 1} if k in (0, n) else add(gb(n - 1, k - 1), sh(gb(n - 1, k), k))
    return GB[(n, k)]
def poch(m):                                                     # (Q;Q)_m
    p = {0: 1}
    for i in range(1, m + 1): p = mul(p, {0: 1, i: -1})
    return p
ONE = {0: 1}

# ---------- P^(l) of Theorem 135 and the (a, d) form of v137
def chis(l): return (1 if l > 1 else 0, 1 if l > 2 else 0, 1 if l > 3 else 0)
def P_l(c1, c2, M, kap):
    out = {}
    if M < 0: return out
    for n1 in range(0, M + 1):
        for n2 in range(n1, M + 1):
            if n1 + 2*n2 > M: break
            H = 2*n1*n1 + 2*n1*n2 + 2*n2*n2 + (2*c1 + c2 - kap)*n1 + (c1 + 2*c2 - kap)*n2
            out = add(out, sh(mul(gb(n1 + n2 + c1, n2 - n1), gb(M + n1 + c1 + c2, M - n1 - 2*n2)), H))
    return out
def P_ad(M, kap, top=0):                                        # sum_{a,d} Q^{2(a^2-ad+d^2)-kap d} [d+top; 2a][M+a; 2d]
    out = {}
    for d in range(0, M + 3):
        for a in range(0, d + 2):
            b1 = gb(d + top, 2*a); b2 = gb(M + a, 2*d)
            if not b1 or not b2: continue
            out = add(out, sh(mul(b1, b2), 2*(a*a - a*d + d*d) - kap*d))
    return out

# ---------- 1. Theorem 135 against the rule
def T_rule(l, s, kap, bump=0):                                  # (Q)_kap (Q)_s T_l[s, kap] from the tuples of v101, k = 4
    c1x, c2x, c3x = chis(l)
    out = {}
    for m in range(0, 30):
        for n2 in range(0, m + 1):
            for n1 in range(0, n2 + 1):
                c_1 = 2*n1 + c1x; c_2 = c_1 + 2*n2 + c2x; c = c_2 + 2*m + c3x
                j = s
                if c - j != kap: continue
                ns = (n1, n2, m); cs = (c_1, c_2, c)
                e0 = -sum(n*n + n for n in ns) - (n2 - n1)*c_1 - (m - n2)*c_2 + m*c + bump*n1
                E = e0 + j*(j - 1)//2 + (1 - m)*j
                term = mul(gb(n2 - n1 + c_1, c_1), gb(m - n2 + c_2, c_2))   # times [c; j]/(Q)_c * (Q)_kap (Q)_s = 1
                out = add(out, sh(term, E), (-1)**j)
    return out
import sympy as sp
def K(i, m): return P_ad(i + m, 2*i) if i + m >= 0 else {}
def Ko(i, m): return P_ad(i + m + 1, 2*i + 1) if i + m + 1 >= 0 else {}
def Lf(i, m): return P_ad(i + m, 2*i, top=1) if i + m >= 0 else {}
def J(i, m): return add(K(i, m), Lf(i, m), -1)
U = lambda i: Ko(i, 0); V = lambda i: Ko(i, 1)
# ---------- Lemma P110
def gbz(n, k): return gb(n, k) if n >= 0 else ({} if not (n == -1 and k == 0) else {})
def Ped(e, dl, M, kap):
    out = {}
    if M < 0: return out
    for d in range(0, M + 4):
        for a in range(0, d//2 + 1):
            b1 = gb(d + e, 2*a + e); b2 = gb(M + a + e + dl, 2*d + e + dl)
            if not b1 or not b2: continue
            E = 2*(a*a - a*d + d*d) + (e - dl)*a + (e + 2*dl - kap)*d
            out = add(out, sh(mul(b1, b2), E))
    return out
okK = all(Ped(0, 0, i + m, 2*i) == K(i, m) for i in range(6) for m in range(6))
report('P^(0,0)_{i+m,2i} = K(i, m) (the identification of v137 section 4), i, m <= 5', okK)
ok1 = ok2 = ok3 = True; n1 = n2 = n3 = 0
for e in (0, 1):
    for dl in range(-3, 4):
        for kap in range(-3, 9):
            for M in range(0, 10):
                if M >= -e - dl:
                    ok1 &= Ped(e, dl, M + 1, kap) == add(Ped(e, dl, M, kap), sh(Ped(e, dl - 1, M + 1, kap), M + 1)); n1 += 1
                if e == 1:
                    ok2 &= Ped(1, dl, M, kap) == add(Ped(0, dl + 1, M, kap), sh(Ped(1, dl + 2, M - 2, kap), 3 + 2*dl - kap)); n2 += 1
                else:
                    rhs = add(add(sh(Ped(1, dl + 3, M - 3, kap), 6 + 3*dl - 2*kap), sh(Ped(0, dl + 2, M - 2, kap), 2 + 2*dl - kap)), gb(M + dl, dl) if M + dl >= 0 else {})
                    ok3 &= Ped(0, dl, M, kap) == rhs; n3 += 1
report(f'Lemma P110 (C1), M >= -eps - delta: {n1} cases', ok1)
report(f'Lemma P110 (C2): {n2} cases (M = 0 .. 9, all delta, kappa)', ok2)
report(f'Lemma P110 (C3): {n3} cases (M = 0 .. 9, all delta, kappa)', ok3)
vi = lambda i: add(K(i, 1), K(i, 0), -1)
ok4 = all(vi(i) == sh(Ped(0, -1, i + 1, 2*i), i + 1) and vi(i) == sh(Ped(1, 1, i - 1, 2*i), 2 - 2*i) for i in range(0, 9))
report('Lemma P110 (C4): v_i = Q^{i+1} P^(0,-1)_{i+1,2i} = Q^{2-2i} P^(1,1)_{i-1,2i}, i <= 8', ok4)
# ---------- Corollary 16 (A_m, B_m from the recurrence of Theorem 132 (b), as in check_v137_140.py)
co = {0: (ONE, {}, {0: 1, 1: 1, 2: -1}, {0: -1}), 1: ({}, ONE, {0: 1, 1: 1, 4: -1}, {0: -1, 2: -1})}
for m in range(0, 7):
    A0, B0, c0, e0 = co[m]; A1, B1, c1, e1 = co[m + 1]
    def nxt(x0, x1, y0, y1):
        xx = add(add(mul({0: 1, 1: 1}, x1), mul(sh({0: 1, 2*m + 2: -1}, 1), x0), -1), sh(y0, 2*m + 2), -1)
        yy = add(add(mul({0: 1, 1: 1}, y1), mul(sh({0: 1, 2*m + 3: -1}, 1), y0), -1), sh(x1, 2*m + 6), -1)
        return xx, yy
    An, cn = nxt(A0, A1, c0, c1); Bn, en = nxt(B0, B1, e0, e1)
    co[m + 2] = (An, Bn, cn, en)
ok = True
for m in range(0, 7):
    for i in range(0, 7):
        lhs = T_rule(1, 2*m + 1, 2*i + 1)
        rhs = sc(sh(add(mul(co[m][0], U(i)), mul(co[m][1], V(i))), m*m + m + i*i), -1)
        ok &= lhs == rhs
report('Corollary 16: (Q)_{2i+1}(Q)_{2m+1} T_1[2m+1, 2i+1] = -Q^{m^2+m+i^2}(A_m U_i + B_m V_i), m, i <= 6', ok)
okc = all(T_rule(1, 2*m + 1, 2*i + 1) == sc(sh(add(mul(co[m][0], U(i)), mul(co[m][1], V(i))), m*m + m + i*i), 1) for m in range(0, 3) for i in range(0, 3) if T_rule(1, 2*m + 1, 2*i + 1))
report('Corollary 16 control: with the other sign it fails', not okc)
# ---------- Lemma P113
deg = lambda p: max(p) if p else None
ordr = lambda p: min(p) if p else None
okb = True
for m in range(0, 15):
    okb &= deg(K(0, m)) <= Fr(2*m*m, 3) and deg(K(1, m)) <= Fr(2*m*m, 3)
    okb &= deg(Ko(0, m)) <= Fr(2, 3)*(m + Fr(1, 2))**2 and deg(Ko(1, m)) <= Fr(2, 3)*(m + Fr(1, 2))**2
oko = True
for i in range(0, 15):
    oko &= ordr(sh(K(i, 0), i*i - i)) >= Fr(i*i, 3) - i and ordr(sh(K(i, 1), i*i - i)) >= Fr(i*i, 3) - i
    oko &= ordr(sh(U(i), i*i)) >= Fr(i*i, 3) - Fr(2*i, 3) - Fr(1, 6) and ordr(sh(V(i), i*i)) >= Fr(i*i, 3) - Fr(2*i, 3) - Fr(1, 6)
report('Lemma P113 (b): degrees of K(0,m), K(1,m) <= 2m^2/3, of K°(0,m), K°(1,m) <= (2/3)(m+1/2)^2, m <= 14', okb)
report('Lemma P113 (b): the orders of Q^{i^2-i}K(i,0), Q^{i^2-i}K(i,1) >= i^2/3 - i and of Q^{i^2}U_i, Q^{i^2}V_i >= i^2/3 - 2i/3 - 1/6, i <= 14', oko)
q = sp.symbols('q')
def tosym(p): return sum(c*q**e for e, c in p.items()) if p else sp.Integer(0)
def tolp(x):
    x = sp.cancel(sp.together(x)); num, den = sp.fraction(x)
    den = sp.Poly(den, q); assert len(den.terms()) == 1, den   # a monomial denominator: a Laurent polynomial
    ed = den.terms()[0][0][0]; cd = den.terms()[0][1]
    out = {}
    for (e,), c in sp.Poly(sp.expand(num), q).terms():
        assert sp.Rational(c, cd).q == 1; out[e - ed] = int(sp.Rational(c, cd))
    return out
oka = True; okcons = True; worst = []; nskip = []; nsolved = []
for l in (1, 2, 3, 4):
    chi = sum(chis(l))
    for s in range(0, 13):
        for parity in (0, 1):                       # parity of kappa
            if (s + parity - chi) % 2: continue
            if parity == 0: basis = lambda i: (K(i, 0), J(i, 0)); shf = lambda i: i*i - i
            else: basis = lambda i: (U(i), V(i)); shf = lambda i: i*i
            rows = []
            for i in (0, 1):
                t = T_rule(l, s, 2*i + parity)
                rows.append((tosym(sc(sh(t, -shf(i)), (-1)**s)), [tosym(b) for b in basis(i)]))
            Mx = sp.Matrix([[r[1][0], r[1][1]] for r in rows]); rhs = sp.Matrix([r[0] for r in rows])
            if Mx.det() == 0: nskip.append((l, s, parity)); continue
            nsolved.append((l, s))
            sol = Mx.LUsolve(rhs)
            al, be = tolp(sol[0]), tolp(sol[1])
            for i in (2, 3):
                t = T_rule(l, s, 2*i + parity)
                b0, b1 = basis(i)
                okcons &= sc(sh(t, -shf(i)), (-1)**s) == add(mul(al, b0), mul(be, b1))
            bound = Fr(s*s, 4) - s - 5
            for x in (al, be):
                if x: oka &= ordr(x) >= bound; worst.append(ordr(x) - bound)
report('Lemma P113 (a): Q^g alpha, Q^g beta solved from the rule are Laurent polynomials, reproduce T at i = 2, 3', okcons)
report(f'Lemma P113 (a): ord(Q^g alpha), ord(Q^g beta) >= s^2/4 - s - 5 for l = 1..4, s <= 12 (smallest margin {min(worst)}; {len(nsolved)} cases, {len(nskip)} singular)', oka)
print('ALL OK' if ok_all else 'SOME FAILED')
