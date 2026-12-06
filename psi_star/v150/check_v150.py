"""Independent check of addendum v150, Claude Opus 5.5, 6 Dec 2026. Own code from the text of v150 and of
docs/blr-components-theorems-v1.md §0.2 (definitions of the cone sums, Rogers' series, the six single sums, Theorems 111, 114);
nothing from k2.py. Exact arithmetic throughout.
  1. Lemma P131 (i): coefficient of z^d, times Q^{j^2/4}, j <= 5, |d| <= 9, below Q^B1.
  2. Lemma P131 (ii) from Lemma P123 (ii) (theta_N = tau(N) - tau(N-2), checked in my v148 check): both forms, |N| <= 12, j <= 3.
  3. Lemma P132 from the definition of T_eps(m), -15 <= m <= 25.
  4. T1 T2 - Q T3 T4 = (Q)inf^2 and Lemma P133, -15 <= m <= 25.
  5. Theorem 118 as used: (Q)inf z = T.
  6. Lemma P134 as an identity of series: 2 Q^{j/2} N^-_{(alpha,beta)} (cone definition, p = P + 2, p' = P) against the double sum,
     P = 3, 5, 7, 9, 11, all j, beta; every exponent of the double sum checked to be in Z + j/2.
  7. Lemma P131 (iii): (Q)inf times the six single sums (lattice values from u0, u-1 of the k = 1 cone sums and the three-term
     relation) against -1/2 Q^c Gamma_{j,eps} from the definition (gamma_n, s^n, T_eps).
  8. Theorem 145: the six rules by Theorems 111, 114 from the single sums against the cone sums of k = 2; and (star), (star_3),
     (star_1) of Corollary 26 (b) directly.
Controls: 4 with +Q T3 T4; 6 with weight 1 on the edge; 8 with the components (5,3), (5,1) exchanged.
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq

B = int(sys.argv[1]) if len(sys.argv) > 1 else 120
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

# ---------- sparse series with Fraction exponents (dict), truncated at bound E
def sadd(a, b, c=1):
    out = dict(a)
    for e, v in b.items():
        out[e] = out.get(e, 0) + c*v
        if out[e] == 0: del out[e]
    return out
def smul(a, b, E):
    out = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            e = e1 + e2
            if e < E:
                out[e] = out.get(e, 0) + v1*v2
    return {e: v for e, v in out.items() if v != 0}
def sshift(a, s, c=1): return {e + s: c*v for e, v in a.items()}
def strunc(a, E): return {e: v for e, v in a.items() if e < E}
def from_poly(p, scale=1, shift=0):       # fmpq_poly in Q -> sparse dict
    return {Fr(i) + shift: scale*Fr(int(c.p), int(c.q)) if isinstance(c, fmpq) else scale*c for i, c in enumerate(p.coeffs()) if c != 0}

# ---------- integral power series in Q (fmpq_poly truncated below Q^B)
def mono(e): return fmpq_poly([0]*e + [1])
def tr(p, n=None):
    n = B if n is None else n; c = p.coeffs()[:n]; return fmpq_poly(c) if c else fmpq_poly(0)
def inv(p, n=None):
    n = B if n is None else n
    c = p.coeffs(); c0 = c[0]; out = [fmpq(0)]*n; out[0] = 1/c0
    for k in range(1, n):
        s = sum((c[i]*out[k - i] for i in range(1, min(k, len(c) - 1) + 1)), fmpq(0)); out[k] = -s/c0
    return fmpq_poly(out)
def poch(m, start=1):
    p = fmpq_poly([1])
    for i in range(m): p = tr(p*(1 - mono(start + i)))
    return p
qinf = poch(B)
iqp = {}
def iq(m):
    if m not in iqp: iqp[m] = inv(poch(m))
    return iqp[m]
def gauss(n, k):                                    # Gaussian binomial as fmpq_poly (exact)
    if k < 0 or k > n: return fmpq_poly(0)
    num = fmpq_poly([1]); den = fmpq_poly([1])
    for i in range(k):
        num *= (1 - mono(n - i)); den *= (1 - mono(i + 1))
    q, r = divmod(num, den); assert r == 0
    return q

# ---------- 1. Lemma P131 (i)
B1 = 40
ok = True
for j in range(0, 6):
    for d in range(-9, 10):
        # LHS * Q^{j^2/4}: sum_kappa Q^{(kappa-j)^2/4} [kappa; (kappa-d)/2] / (Q)_kappa   (exponents in quarters: use dict)
        lhs = {}
        for kap in range(abs(d), 60):
            if (kap - d) % 2: continue
            e0 = Fr((kap - j)**2, 4)
            if e0 >= B1: continue
            term = tr(gauss(kap, (kap - d)//2)*iq(kap), B1)
            lhs = sadd(lhs, strunc(from_poly(term, shift=e0), B1))
        # RHS * Q^{j^2/4}: sum_i [j; i] Q^{(d - (j - 2i))^2/4} / (Q)inf
        rhs = {}
        for i in range(j + 1):
            e0 = Fr((d - (j - 2*i))**2, 4)
            rhs = sadd(rhs, strunc(from_poly(tr(gauss(j, i)*iq(B1), B1), shift=e0), B1))
        ok &= lhs == rhs
report('1. Lemma P131 (i), j <= 5, |d| <= 9, below Q^%d' % B1, ok)

# ---------- tau, T_eps(m), theta
def tau(N):                                         # (sign, exponent) or None
    if N % 3 == 2: return None
    return ((-1)**((N//3) % 2), Fr(N*(N + 2), 6))
def T_eps(m, eps, E):
    out = {}
    for N in range(m - 200, m + 201):
        if (N - m - eps) % 2: continue
        t = tau(N)
        if t is None: continue
        e = Fr((N - m)**2, 4) + t[1]
        if e < E: out[e] = out.get(e, 0) + t[0]
    return {e: v for e, v in out.items() if v}
def theta_N(N, E):
    out = {}
    for M, c in ((N, 1), (N - 2, -1)):
        t = tau(M)
        if t is not None and t[1] < E: out[t[1]] = out.get(t[1], 0) + c*t[0]
    return {e: v for e, v in out.items() if v}

# ---------- 2. Lemma P131 (ii), from theta_N
E2 = 40
ok = True
for N in range(-12, 13):
    for eps in (0, 1):
        lhs = {}
        for d in range(-60, 61):
            if (d - eps) % 2 or Fr(d*d, 4) - 30 > E2: continue
            lhs = sadd(lhs, sshift(theta_N(N + d, E2 + 60), Fr(d*d, 4)))
        lhs = strunc(lhs, E2)
        ok &= lhs == strunc(sadd(T_eps(N, eps, E2 + 60), T_eps(N - 2, eps, E2 + 60), -1), E2)
        for j in range(4):
            lhs2 = {}
            for i in range(j + 1):                   # U_j = sum z^{j-2i}
                for d in range(-60, 61):
                    if (d - eps) % 2 or Fr(d*d, 4) - 30 > E2: continue
                    lhs2 = sadd(lhs2, sshift(theta_N(N + j - 2*i + d, E2 + 60), Fr(d*d, 4)))
            lhs2 = strunc(lhs2, E2)
            ok &= lhs2 == strunc(sadd(T_eps(N + j, eps, E2 + 60), T_eps(N - j - 2, eps, E2 + 60), -1), E2)
report('2. Lemma P131 (ii), |N| <= 12, j <= 3, below Q^%d (from theta_N of Lemma P123)' % E2, ok)

# ---------- 3. Lemma P132
E3 = 50
def Tth(a, E):                                      # T_1..T_4 as sparse series
    sh = {1: (2, 8, 1), 2: (-1, 11, 2), 3: (-4, 14, 3), 4: (-7, 17, 4)}[a]
    out = {}
    for i in range(-40, 41):
        for e, c in ((15*i*i + sh[0]*i, 1), (15*i*i + sh[1]*i + sh[2], -1)):
            if e < E: out[Fr(e)] = out.get(Fr(e), 0) + c
    return {e: v for e, v in out.items() if v}
T = {a: Tth(a, E3 + 10) for a in (1, 2, 3, 4)}
ok = True
for m in range(-15, 26):
    sg = (-1)**((m//5) % 2); base = Fr(m*(m + 2), 10)
    t0 = T_eps(m, 0, E3); t1 = sshift(T_eps(m, 1, E3 + 1), Fr(1, 4))
    if m % 5 in (0, 3):   r0, r1 = sshift(T[1], base, sg), sshift(T[4], base + 1, sg)
    elif m % 5 in (1, 2): r0, r1 = sshift(T[3], base + Fr(1, 5), sg), sshift(T[2], base + Fr(1, 5), sg)
    else:                 r0, r1 = {}, {}
    ok &= strunc(t0, E3) == strunc(r0, E3) and strunc(t1, E3) == strunc(r1, E3)
report('3. Lemma P132, -15 <= m <= 25, below Q^%d' % E3, ok)

# ---------- 4. determinant and Lemma P133
E4 = 50
qinf2 = from_poly(tr(qinf*qinf, E4 + 20))
det = strunc(sadd(smul(T[1], T[2], E4), sshift(smul(T[3], T[4], E4), 1), -1), E4)
report('4a. T1 T2 - Q T3 T4 = (Q)inf^2 below Q^%d' % E4, det == strunc(qinf2, E4))
detc = strunc(sadd(smul(T[1], T[2], E4), sshift(smul(T[3], T[4], E4), 1), 1), E4)
report('4a control: T1 T2 + Q T3 T4 is not (Q)inf^2', detc != strunc(qinf2, E4))
def b_beta(P, beta, m):                             # (sign, exponent) or None
    r = (m + 1) % P
    if r not in ((P - beta)//2 % P, (-(P - beta)//2) % P): return None
    return ((-1)**((m//P) % 2), Fr(m*(m + 2), 2*P) + Fr((P - 2)**2 - beta**2, 8*P))
ok = True
for m in range(-15, 26):
    t0 = T_eps(m, 0, E4 + 20); t1 = sshift(T_eps(m, 1, E4 + 21), Fr(1, 4))
    l3 = strunc(sadd(smul(T[2], t0, E4), smul(sshift(T[3], 0), t1, E4), -1), E4)
    l1 = strunc(sadd(smul(T[1], t1, E4), sshift(smul(T[4], t0, E4), 1), -1), E4)
    for beta, lhs in ((3, l3), (1, l1)):
        b = b_beta(5, beta, m)
        rhs = {} if b is None else strunc(sshift(qinf2, b[1], b[0]), E4)
        ok &= lhs == rhs
report('4b. Lemma P133, -15 <= m <= 25, below Q^%d' % E4, ok)

# ---------- 5. Theorem 118 as used
z00 = tr(sum((mono(j*j)*iq(2*j) for j in range(int(B**0.5) + 2) if j*j < B), fmpq_poly(0)))
z01 = tr(sum((mono(j*j + j)*iq(2*j + 1) for j in range(int(B**0.5) + 2) if j*j < B), fmpq_poly(0)))
z10 = tr(sum((mono(j*j + j)*iq(2*j) for j in range(int(B**0.5) + 2) if j*j < B), fmpq_poly(0)))
z11 = tr(sum((mono(j*j + 2*j)*iq(2*j + 1) for j in range(int(B**0.5) + 2) if j*j < B), fmpq_poly(0)))
def dict_to_poly(d, E):
    c = [fmpq(0)]*E
    for e, v in d.items():
        assert e.denominator == 1
        if 0 <= e < E: c[int(e)] += fmpq(Fr(v).numerator, Fr(v).denominator)
    return fmpq_poly(c)
TB = {a: dict_to_poly(Tth(a, B), B) for a in (1, 2, 3, 4)}
report('5. Theorem 118: (Q)inf (z10, z00, z01, z11) = (T1, T2, T3, T4) below Q^%d' % B,
       [tr(qinf*z) for z in (z10, z00, z01, z11)] == [TB[a] for a in (1, 2, 3, 4)])

# ---------- cone sums (definition of §0.2, p' = pp)
def cone(p, pp, al, be, E, edge_w=Fr(1, 2)):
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
            w = edge_w if abs(X) == abs(Y) else 1
            out[Fr(e)] = out.get(Fr(e), 0) + w*(-1)**((n + nu) % 2)
    return {e: v for e, v in out.items() if v}

# ---------- 6. Lemma P134
E6 = 60
ok = True; okc = True; cnt = 0
for P in (3, 5, 7, 9, 11):
    p = P + 2
    for j in range(0, (P - 1)//2 + 1):
        al = P - 2*j
        for beta in range(1, P - 1, 2):
            rhs = {}
            for a in range(0, 3*E6):
                for b in range(0, a + 1):
                    if a*b > E6 + 5: break
                    n = a + b + 1; w = 2 if a > b else 1
                    for m, c in ((n + j, 1), (n - j - 2, -1)):
                        bb = b_beta(P, beta, m)
                        if bb is None: continue
                        e = a*b + Fr(n, 2) + bb[1]
                        ok &= (e - Fr(j, 2)).denominator == 1
                        if e < E6 + Fr(j, 2):
                            rhs[e] = rhs.get(e, 0) + w*c*bb[0]
            rhs = {e: v for e, v in rhs.items() if v}
            lhs = sshift(cone(p, P, al, beta, E6), Fr(j, 2), 2)
            ok &= lhs == strunc(rhs, E6 + Fr(j, 2)); cnt += 1
            okc &= sshift(cone(p, P, al, beta, E6, edge_w=1), Fr(j, 2), 2) != strunc(rhs, E6 + Fr(j, 2))
report('6. Lemma P134, P = 3..11, %d components, below Q^%d' % (cnt, E6), ok)
report('6 control: weight 1 on the edge fails for every component', okc)

# ---------- lattice values of k = 1
half = fmpq(1, 2)
def cone_poly(p, pp, al, be, E=None, edge_w=Fr(1, 2)):
    E = B if E is None else E
    return dict_to_poly(cone(p, pp, al, be, E, edge_w), E)
u = {0: -cone_poly(5, 3, 3, 1), -1: -tr(mono(1)*cone_poly(5, 3, 1, 1))}
KMAX = 2*int(B**0.5) + 6
for kap in range(0, KMAX):
    u[-kap - 2] = tr(mono(kap + 2)*(u[-kap] - 1) + mono(1)*u[-kap - 1])
# check the closed form of (F2): u0 = 1/2 (Q)inf sum_{a,b>=1} Q^{ab}/(Q)_{a+b-1}
s0 = fmpq_poly(0)
for a in range(1, B):
    for b in range(1, B):
        if a*b >= B: break
        s0 += mono(a*b)*iq(a + b - 1)
report('7a. u0 from the cone sum = 1/2 (Q)inf sum Q^ab/(Q)_{a+b-1} (F2) below Q^%d' % B, u[0] == tr(half*qinf*tr(s0)))
def S(f):  return tr(sum((f(i) for i in range(0, KMAX//2)), fmpq_poly(0)))
def w_(e, k, m): return tr(mono(e)*u[k]*iq(m)) if e < B else fmpq_poly(0)
uP = S(lambda i: w_(i*i - i, -2*i, 2*i))
uM = S(lambda i: w_(i*i, -2*i - 1, 2*i + 1))
# wP has exponent i^2 - 2i (negative at i = 1): multiply through by Q
wPQ = S(lambda i: w_(i*i - 2*i + 1, -2*i, 2*i))            # Q * w+
wM = S(lambda i: w_(i*i - i, -2*i - 1, 2*i + 1))
vP = S(lambda i: w_((i - 1)*(i - 2), -2*i, 2*i - 1) if i >= 1 else fmpq_poly(0))
vM = S(lambda i: w_((i - 1)**2, -2*i - 1, 2*i))

# ---------- 7. Lemma P131 (iii)
E7 = 45
gam = lambda n: {Fr(j*(n - 1 - j)): 1 for j in range(n)} if n >= 1 else {}
def gsum(f):                                         # sum over j of dicts
    out = {}
    for d in f: out = sadd(out, d)
    return out
def Gamma(j, eps, E):
    out = {}
    for n in range(1, 2*E + 10):
        g = {}
        for e in range(n):                            # gamma_n = sum_j Q^{j(n-1-j)}, collect
            ee = Fr(e*(n - 1 - e)); g[ee] = g.get(ee, 0) + 1
        diff = sadd(T_eps(n + j, eps, E + 30), T_eps(n - j - 2, eps, E + 30), -1)
        out = sadd(out, strunc(smul(sshift(g, Fr(n, 2)), diff, E + 5), E + 5))
    return out
qi = lambda p: from_poly(tr(qinf*p, E7 + 5))
pairs = [('u+', qi(uP), Fr(0), (0, 0)), ('u-', qi(uM), Fr(1, 4), (0, 1)), ('Q w+', qi(wPQ), Fr(3, 4), (1, 1)),
         ('w-', qi(wM), Fr(1, 2), (1, 0)), ('v+', qi(vP), Fr(1), (2, 0)), ('v-', qi(vM), Fr(5, 4), (2, 1))]
ok = True
for name, lhs, c, (j, eps) in pairs:
    rhs = strunc(sshift(Gamma(j, eps, E7 + 2), c, Fr(-1, 2)), E7)
    good = strunc(lhs, E7) == rhs
    ok &= good
    if not good: print('   mismatch in', name)
report('7b. Lemma P131 (iii): (Q)inf (u+, u-, w+, w-, v+, v-) = -1/2 (G00, Q^1/4 G01, Q^-1/4 G11, Q^1/2 G10, Q G20, Q^5/4 G21) below Q^%d' % E7, ok)

# ---------- 8. Theorem 145 and (star)
N = lambda al, be, **kw: cone_poly(7, 5, al, be, **kw)
Qm = lambda e, p: tr(mono(e)*p)
rules = {
    'F1(2,1)': (tr(z00*uP - z01*uM), -N(5, 3)),
    'F1(2,2)': (tr(z10*uM - Qm(1, z11*uP)), -N(5, 1)),
    # Q * rule(A3(2,1)) = z01 (Q w+) - z00 w-  ;  Q * rule(A3(2,2)) = -z10 (Q w+) + Q z11 w-
    'Q A3(2,1)': (tr(z01*wPQ - z00*wM), Qm(1, N(3, 3))),
    'Q A3(2,2)': (tr(-z10*wPQ + Qm(1, z11*wM)), Qm(1, N(3, 1))),
    # Q^2 * rule(F3(2,1)) = -(z00 v+ - z01 v-) ; Q^2 * rule(F3(2,2)) = Q z11 v+ - z10 v-
    'Q2 F3(2,1)': (tr(-(z00*vP - z01*vM)), Qm(2, N(1, 3))),
    'Q2 F3(2,2)': (tr(Qm(1, z11*vP) - z10*vM), Qm(2, N(1, 1))),
}
for k, (lhs, rhs) in rules.items():
    report('8a. Theorem 145: %s by Theorems 111, 114 = cone sum, below Q^%d' % (k, B - 3), tr(lhs, B - 3) == tr(rhs, B - 3))
report('8a control: F1(2,1) against -N(5,1) fails', tr(rules['F1(2,1)'][0], B - 3) != tr(N(5, 1), B - 3)*(-1))
st = [('(star) u+', uP, -(z10*N(5, 3) + z01*N(5, 1))), ('(star) u-', uM, -(Qm(1, z11*N(5, 3)) + z00*N(5, 1)))]
for k, lhs, rhs in st: report('8b. Corollary 26 (b): %s below Q^%d' % (k, B - 3), tr(lhs, B - 3) == tr(rhs, B - 3))
print('ALL OK' if ok_all else 'SOME FAILED')
