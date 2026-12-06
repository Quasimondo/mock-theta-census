"""Independent check of addenda v144 and v145 (and so of the chain under Corollary 27 of v151), Claude Opus 5.5, 6 Dec 2026.
Own code from the texts of v101 (the rules R, R^(3) as printed in §1), v105 (A_alpha), v143 (X_L), v144, v145; nothing from
middle.py or answers.py. Exact; series in s = Q^(1/2) where half-integer powers occur, else in Q.
  1. Lemma P118 of v144 as polynomial identities: X_L(k+1, s) = -Q^(s-k-1)(1 - Q^L) X_(L-1)(1, k+1-s), k <= 6, L <= 24.
  2. Lemma P119 (b) of v145: X_L(r, s) in Z[Q] for 1 <= r, s <= k, and deg X_L(r, s) <= (L^2 - (r-s)^2)/4 for all integer r, -2..k+3.
  3. Theorem 141 (a): e0 and e0' from their definitions against the closed form, and E >= 0, on all tuples with m <= 6, k <= 5.
  4. The rules themselves, summed from the tuples of v101 (F1, F3) and, for A3 (phi_3 = 1), with the lattice value tilted as
     derived from the definition of A_alpha in v105 (Q^{j-c} u_{j-c} in place of Q^{j-c-1} u_{j-c-1}); against
       (i) Corollary 21 (b) of v144: sum_rho C N_{1,rho}, -Q^{(1-k)/2} sum_rho C N_{k,rho}, -Q^{-k/2} sum_rho C N_{k+1,rho};
       (ii) Corollary 27 of v151: -N^-_{(2k+1,beta)}, +N^-_{(3,beta)}, +N^-_{(1,beta)};
     k = 2, 3, 4 (all l), below Q^B.
  5. Theorem 142 (a), (b) of v145 (k = 3) and Corollary 22 (a) (k = 2).
Controls: 4 (ii) with F3 against -N^-; 3 with e0 missing the term m*c.
"""
import sys, itertools
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq

B = int(sys.argv[1]) if len(sys.argv) > 1 else 40         # order in Q
KS = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else [2, 3, 4]
SB = 2*B
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

def dadd(a, b, c=1):
    out = dict(a)
    for e, v in b.items():
        out[e] = out.get(e, 0) + c*v
        if out[e] == 0: del out[e]
    return out
GB = {}
def gb(n, m):
    if m < 0 or m > n or n < 0: return {}
    if (n, m) not in GB:
        if m == 0 or m == n: GB[(n, m)] = {0: 1}
        else: GB[(n, m)] = dadd(gb(n - 1, m - 1), {e + m: v for e, v in gb(n - 1, m).items()})
    return GB[(n, m)]
def gbm(n, m2): return {} if m2 % 2 else gb(n, m2//2)
def X(k, L, r, s):
    out = {}
    J = L//(k + 1) + 3
    for j in range(-J, J + 1):
        out = dadd(out, {e + j*(k*(k + 1)*j + (k + 1)*r - k*s): v for e, v in gbm(L, L - r + s - 2*(k + 1)*j).items()})
        out = dadd(out, {e + (k*j + r)*((k + 1)*j + s): v for e, v in gbm(L, L - r - s - 2*(k + 1)*j).items()}, -1)
    return out
def Nk(k, rho, sig, E):
    out = {}
    for n in range(-60, 61):
        for e, c in ((n*((k + 1)*(2*k + 1)*n + (2*k + 1)*rho - (k + 1)*sig), 1), (((k + 1)*n + rho)*((2*k + 1)*n + sig), -1)):
            if e < E: out[e] = out.get(e, 0) + c
    return {e: v for e, v in out.items() if v}

# ---------- 1. Lemma P118
ok = True
for k in range(1, 7):
    for s in range(1, k + 1):
        for L in range(1, 25):
            if (L - (k + 1 - s)) % 2: continue
            lhs = X(k, L, k + 1, s)
            x1 = X(k, L - 1, 1, k + 1 - s)
            rhs = dadd({e + s - k - 1: -v for e, v in x1.items()}, {e + s - k - 1 + L: v for e, v in x1.items()})
            ok &= lhs == rhs
report('1. Lemma P118 (v144): X_L(k+1,s) = -Q^(s-k-1)(1-Q^L)X_(L-1)(1,k+1-s), k <= 6, L <= 24', ok)

# ---------- 2. Lemma P119 (b)
ok = True; cnt = 0
for k in range(2, 7):
    for L in range(0, 22):
        for r in range(-2, k + 4):
            for s in range(1, k + 1):
                x = X(k, L, r, s)
                if not x: continue
                cnt += 1
                ok &= max(x) <= Fr(L*L - (r - s)**2, 4)
                if 1 <= r <= k: ok &= min(x) >= 0
report('2. Lemma P119 (b) (v145): X_L(r,s) in Z[Q] for 1 <= r,s <= k and the degree bound, %d polynomials' % cnt, ok)

# ---------- tuples and exponents
def tuples(k, mmax):
    for ns in itertools.combinations_with_replacement(range(mmax + 1), k - 1):
        yield ns                                          # n_1 <= ... <= n_{k-1}
def cis(k, l, ns, b):
    c = []; acc = 0
    for i in range(1, k):
        acc += 2*ns[i - 1] + (1 if l > i else 0) - b
        c.append(acc)
    return c                                              # c_1 .. c_{k-1}
def e0_def(k, l, ns, b):
    c = cis(k, l, ns, b); m = ns[-1]; cc = c[-1]
    if b == 0: base = -sum(n*n + n for n in ns)
    else: base = -sum(n*n for n in ns)
    return base - sum((ns[i + 1] - ns[i])*c[i] for i in range(k - 2)) + m*cc
def e0_closed(k, l, ns):
    m = ns[-1]; chi = lambda i: 1 if l > i else 0
    return sum(ns[i - 1]**2 - ns[i - 1] + chi(i)*ns[i - 1] for i in range(1, k - 1)) + m*m + m*(chi(k - 1) - 1)

# ---------- 3. Theorem 141 (a)
ok = True; okc = True; cnt = 0
for k in range(2, 6):
    for l in range(1, k + 1):
        for ns in tuples(k, 6):
            for b in (0, 1):
                c = cis(k, l, ns, b)
                if min(c) < 0: continue
                cnt += 1
                ok &= e0_def(k, l, ns, b) == e0_closed(k, l, ns)
                okc &= e0_def(k, l, ns, b) - ns[-1]*c[-1] == e0_closed(k, l, ns)
                m = ns[-1]
                for j in range(0, c[-1] + 1):
                    E = e0_closed(k, l, ns) + j*(j - 1)//2 + (1 - m)*j
                    chi = lambda i: 1 if l > i else 0
                    Ec = sum(ns[i - 1]**2 - ns[i - 1] for i in range(1, k - 1)) + Fr(m*m, 2) - m + Fr((j - m)**2, 2) + Fr(j, 2) + sum(chi(i)*ns[i - 1] for i in range(1, k))
                    ok &= E == Ec and E >= 0
report('3. Theorem 141 (a) (v145): e0 = e0\' = closed form, E as stated and >= 0, %d tuples (k <= 5, m <= 6)' % cnt, ok)
report('3 control: without m*c it fails', not okc)

# ---------- series in s
def smono(e): return fmpq_poly([0]*e + [1])
def tr(p, n=None):
    n = SB if n is None else n; c = p.coeffs()[:n]; return fmpq_poly(c) if c else fmpq_poly(0)
def inv(p, n=None):
    n = SB if n is None else n
    c = p.coeffs(); c0 = c[0]; out = [fmpq(0)]*n; out[0] = 1/c0
    for mm in range(1, n):
        acc = fmpq(0)
        for i in range(1, min(mm, len(c) - 1) + 1):
            if c[i] != 0: acc += c[i]*out[mm - i]
        out[mm] = -acc/c0
    return fmpq_poly(out)
def dQ(d, lim=None):
    lim = SB if lim is None else lim
    c = {}
    for e, v in d.items():
        e2 = int(2*Fr(e)); assert e2 >= 0, e
        if e2 < lim: c[e2] = c.get(e2, 0) + v
    return fmpq_poly([fmpq(Fr(c.get(i, 0)).numerator, Fr(c.get(i, 0)).denominator) for i in range(max(c) + 1)]) if c else fmpq_poly(0)
def Qp(m, lim=None):
    lim = SB if lim is None else lim
    p = fmpq_poly([1])
    for i in range(1, m + 1):
        if 2*i < lim: p = tr(p*(1 - smono(2*i)), lim)
    return p
IQ = {}
def iq(m, lim=None):
    lim = SB if lim is None else lim
    if (m, lim) not in IQ: IQ[(m, lim)] = inv(Qp(m, lim), lim)
    return IQ[(m, lim)]
def cone(p, pp, al, be, E):
    out = {}
    Ymax = int((4*p*pp*(E + 2))**0.5) + 4*pp + 10
    for nu in range(-Ymax//(2*pp) - 2, Ymax//(2*pp) + 3):
        Y = 2*pp*nu + be
        for n in range(-abs(Y)//(2*p) - 2, abs(Y)//(2*p) + 3):
            X_ = 2*p*n + al
            if abs(X_) > abs(Y): continue
            num = p*Y*Y - pp*X_*X_ + pp*al*al - p*be*be
            assert num % (8*p*pp) == 0
            e = num//(8*p*pp)
            if e >= E: continue
            w = Fr(1, 2) if abs(X_) == abs(Y) else 1
            out[e] = out.get(e, 0) + w*(-1)**((n + nu) % 2)
    return {e: v for e, v in out.items() if v}
S2 = 2*SB + 8
u = {0: -dQ(cone(5, 3, 3, 1, S2//2 + 2), S2), -1: -tr(smono(2)*dQ(cone(5, 3, 1, 1, S2//2 + 2), S2), S2)}
KAP = SB + 6
for kap in range(0, KAP):
    u[-kap - 2] = tr(smono(2*(kap + 2))*(u[-kap] - 1) + smono(2)*u[-kap - 1], S2)
def frak_N(k, r, rho):
    acc = fmpq_poly(0)
    for kap in range(0, KAP):
        if (kap - rho - r) % 2: continue
        x = X(k, kap, r, rho)
        if not x: continue
        d = {}
        for e, v in x.items():
            e2 = Fr(kap*kap - 2*kap - (rho - r)**2, 4) - e
            d[e2] = d.get(e2, 0) + v
        d = {e: v for e, v in d.items() if v}
        sh = int(-2*min(d)) if min(d) < 0 else 0
        if 2*kap - sh >= SB + 10: continue
        p = dQ({e + Fr(sh, 2): v for e, v in d.items()}, SB + sh)
        term = tr(tr(p*u[-kap], SB + sh)*iq(kap, SB + sh), SB + sh)
        c = term.coeffs()
        assert all(c[i] == 0 for i in range(min(sh, len(c))))
        acc += fmpq_poly(c[sh:]) if len(c) > sh else fmpq_poly(0)
    return tr(acc)
def gbpoly(n, m, lim):                                   # Gaussian binomial in s
    return dQ({Fr(e): v for e, v in gb(n, m).items()}, lim)

# ---------- 4. the rules from the tuples
def U(idx):                                              # lattice value u_idx (idx <= 0), extended on demand
    while idx not in u:
        kap = -min(u) - 1                                # next: u_{-kap-2} from u_{-kap}, u_{-kap-1}
        u[-kap - 2] = tr(smono(2*(kap + 2))*(u[-kap] - 1) + smono(2)*u[-kap - 1], S2)
    return u[idx]
def rule(k, l, kind):                                    # kind: 'F1', 'F3', 'A3'
    b = 0 if kind == 'F1' else 1
    acc = fmpq_poly(0)
    mmax = 0
    while 2*(Fr(mmax*mmax, 2) - mmax) < SB + 4: mmax += 1
    for ns in tuples(k, mmax):
        c = cis(k, l, ns, b)
        if min(c) < 0: continue
        m = ns[-1]; cc = c[-1]
        e0 = e0_def(k, l, ns, b)
        pre = fmpq_poly([1])
        for i in range(k - 2):
            pre = tr(pre*gbpoly(ns[i + 1] - ns[i] + c[i], c[i], SB + 60), SB + 60)
        for j in range(0, cc + 1):
            E = e0 + j*(j - 1)//2 + (1 - m)*j                  # exponent of Q before the lattice value
            if b == 0:
                lat = U(j - cc); extra = 0                    # u_{j-c}
            elif kind == 'F3':
                lat = U(j - cc - 1); extra = j - cc - 1       # Q^{j-c-1} u_{j-c-1}
            else:
                lat = U(j - cc); extra = j - cc               # A3: Q^{j-c} u_{j-c}
            tot = E + extra                                   # may be negative; lat has order >= -extra
            if 2*E >= SB + 4 and E >= 0: continue
            sgn = (-1)**j*(1 if b == 0 else -1)
            g = gbpoly(cc, j, SB + 60)
            body = tr(tr(pre*g, SB + 60)*iq(cc, SB + 60), SB + 60)
            full = tr(body*lat, SB + 60)
            # multiply by Q^tot (tot may be negative: lat has enough order)
            cf = full.coeffs(); sh = 2*tot
            if sh >= 0: term = tr(smono(sh)*full)
            else:
                assert all(cf[i] == 0 for i in range(min(-sh, len(cf)))), 'negative order'
                term = tr(fmpq_poly(cf[-sh:]) if len(cf) > -sh else fmpq_poly(0))
            acc += sgn*term
    return tr(acc)
for k in KS:
    P = 2*k + 1; p = 2*k + 3
    FN = {(r, rho): frak_N(k, r, rho) for r in (1, k, k + 1) for rho in range(1, k + 1)}
    for l in range(1, k + 1):
        beta = P - 2*l
        Cl = {rho: tr(dQ({e + Fr((l - rho)**2 + l - 1, 2): (-1)**((l - rho) % 2)*v for e, v in Nk(k, rho, 2*l, B + 5).items()})*iq(SB))
              for rho in range(1, k + 1)}
        row = lambda r: tr(sum((tr(Cl[rho]*FN[(r, rho)]) for rho in range(1, k + 1)), fmpq_poly(0)))
        RF1, RF3, RA3 = rule(k, l, 'F1'), rule(k, l, 'F3'), rule(k, l, 'A3')
        # (i) Corollary 21 (b): rule(A3) = -Q^{(1-k)/2} row_k  ->  Q^{(k-1)/2} rule(A3) = -row_k ; rule(F3): Q^{k/2} rule = -row_{k+1}
        cut = SB - k - 2
        i1 = tr(RF1, cut) == tr(row(1), cut)
        i2 = tr(smono(k - 1)*RA3, cut) == tr(-row(k), cut)
        i3 = tr(smono(k)*RF3, cut) == tr(-row(k + 1), cut)
        report('4 (i) k=%d l=%d: Corollary 21 (b) for F1, A3, F3 (rules from the tuples against the row sums), below s^%d' % (k, l, cut), i1 and i2 and i3)
        c1 = tr(RF1, cut) == tr(-dQ(cone(p, P, 2*k + 1, beta, B + 2)), cut)
        c2 = tr(RA3, cut) == tr(dQ(cone(p, P, 3, beta, B + 2)), cut)
        c3 = tr(RF3, cut) == tr(dQ(cone(p, P, 1, beta, B + 2)), cut)
        report('4 (ii) k=%d l=%d: Corollary 27: rule(F1) = -N^-(2k+1), rule(A3) = +N^-(3), rule(F3) = +N^-(1), below s^%d' % (k, l, cut), c1 and c2 and c3)
        if k == KS[0] and l == 1:
            report('4 control: rule(F3) against -N^-(1) fails', tr(RF3, cut) != tr(-dQ(cone(p, P, 1, beta, B + 2)), cut))

# ---------- 5. Theorem 142 (a), (b) (k = 3) and Corollary 22 (a) (k = 2)
def poch_r(i, half):                                     # (-r;Q)_i with r = Q^{1/2} (half=True) or (-Q;Q)_i, as dict in Fraction
    out = {Fr(0): 1}
    for t in range(i):
        a = Fr(1, 2) + t if half else Fr(1) + t
        out = dadd(out, {e + a: v for e, v in out.items()})
    return out
def fr(d): return {Fr(e): v for e, v in d.items()}
ok = True
k = 3
for i in range(0, 12):
    ok &= dadd(fr(X(3, 2*i, 1, 1)), {Fr(e) + Fr(1, 2): v for e, v in X(3, 2*i, 1, 3).items()}) == poch_r(i, True)
    ok &= fr(X(3, 2*i + 1, 1, 2)) == poch_r(i, False) and fr(X(3, 2*i, 2, 2)) == poch_r(i, False)
    ok &= dadd(fr(X(3, 2*i + 1, 2, 3)), {Fr(e) + Fr(1, 2): v for e, v in X(3, 2*i + 1, 2, 1).items()}) == poch_r(i + 1, True)
    ok &= dadd({Fr(e) - i: v for e, v in X(3, 2*i, 3, 3).items()}, {Fr(e) + Fr(1, 2) + 1 - i: v for e, v in X(3, 2*i, 3, 1).items()}) == poch_r(i, True)
    ok &= fr(X(3, 2*i + 1, 3, 2)) == {e + i: v for e, v in poch_r(i, False).items()}
report('5a. Theorem 142 (a) (v145), the five product formulas, i < 12', ok)
# (b): Z_1 = sum_t Q^{t^2}(-r;Q)_t/(Q)_{2t} etc. (definitions of v125 as restated in the proof of Theorem 142 (b))
qinf = Qp(SB)
def ser(f):                                              # sum over t of dict * 1/(Q)_m
    acc = fmpq_poly(0)
    for t in range(0, 40):
        d, m = f(t)
        if d is None: continue
        if min(d) * 2 >= SB: continue
        acc += tr(dQ(d)*iq(m))
    return tr(acc)
N3 = lambda rho, sig, sh=0: dQ({e + sh: v for e, v in Nk(3, rho, sig, B + 5).items()})
Z1 = ser(lambda t: ({e + t*t: v for e, v in poch_r(t, True).items()}, 2*t))
Z2 = ser(lambda t: ({e + t*t - t + Fr(1, 2): v for e, v in poch_r(t, True).items()}, 2*t - 1) if t >= 1 else (None, 0))
Z3 = ser(lambda t: ({e + t*t + t + Fr(1, 2): v for e, v in poch_r(t, True).items()}, 2*t))
ok = (tr(qinf*Z1) == tr(N3(1, 2) + N3(3, 2, Fr(3, 2))) and tr(qinf*Z2) == tr(N3(3, 4, Fr(1, 2)) + N3(1, 4, 1))
      and tr(qinf*Z3) == tr(N3(3, 6, Fr(1, 2)) + N3(1, 6, 3)))
report('5b. Theorem 142 (b) (v145): (Q)inf Z_1, Z_2, Z_3 as characters of M(4,7), below s^%d' % SB, ok)
z1 = ser(lambda a: ({e + a*a + a: v for e, v in poch_r(a, False).items()}, 2*a + 1))
z2 = ser(lambda a: ({e + a*a: v for e, v in poch_r(a, False).items()}, 2*a))
z3 = ser(lambda a: ({e + a*a + 2*a + 1: v for e, v in poch_r(a, False).items()}, 2*a + 1))
ok = tr(qinf*z1) == tr(N3(2, 2)) and tr(qinf*z2) == tr(N3(2, 4)) and tr(qinf*z3) == tr(N3(2, 6, 1))
report('5b. Theorem 142 (b) (v145): (Q)inf zeta_1, zeta_2, zeta_3 = N(2,2), N(2,4), Q N(2,6), below s^%d' % SB, ok)
N2 = lambda rho, sig: dQ(Nk(2, rho, sig, B + 5))
zz = [ser(lambda t, a=a, bb=bb, c=c: ({Fr(t*t + a*t): 1}, 2*t + bb)) for a, bb, c in ((0, 0, 0), (1, 1, 0), (1, 0, 0), (2, 1, 0))]
ok = [tr(qinf*z) for z in zz] == [tr(N2(1, 2)), tr(N2(2, 2)), tr(N2(2, 4)), tr(N2(1, 4))]
report('5c. Corollary 22 (a) (v145): (Q)inf (z00, z01, z10, z11) = N(1,2), N(2,2), N(2,4), N(1,4), below s^%d' % SB, ok)
print('ALL OK' if ok_all else 'SOME FAILED')
