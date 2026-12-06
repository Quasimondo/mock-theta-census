"""Independent check of addenda v157 and v158, Claude Opus 5.5, 6 Dec 2026. Own code from the texts; nothing from homog.py
or closed.py. The helpers (Gaussian binomials, Y_kappa, series in s) are those of my check of v151.
v157: Lemma P151 as polynomials; Lemma P152 against the kernel from its definition (exactly, k <= 4) and against the Laurent
coefficients of N/Theta'' by quadrature (k <= 7); Theorem 151 (i) from the definition of the row sums (k <= 3), (ii) against (i)
(k <= 7); Observation M38 (a), (b).
v158: Lemma P153 (i), (ii) and Jacobi's series; Lemma P154 (i) exactly at three rational Q, (ii)-(iii) as series (sigma_i from its
definition); Theorem 152 against the kernel from its definition (k = 2, 3), and the three products against the Rocha-Caridi
characters of M(3,4). Lemma P154 (iv) is v154 §6 Remark 4, checked pointwise in my check of v154.
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq, fmpz_poly
SB = 60
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def qcoeffs_s(p): return [abs(int(c)) if c.denominator == 1 else 10**9 for c in p.coeffs()]
def dadd(a, b, c=1):
    out = dict(a)
    for e, v in b.items():
        out[e] = out.get(e, 0) + c*v
        if out[e] == 0: del out[e]
    return out
GB = {}
def gb(n, m):                                         # Gaussian binomial as dict
    if m < 0 or m > n or n < 0: return {}
    if (n, m) not in GB:
        if m == 0 or m == n: GB[(n, m)] = {0: 1}
        else:
            a = gb(n - 1, m - 1); b = {e + m: v for e, v in gb(n - 1, m).items()}
            GB[(n, m)] = dadd(a, b)
    return GB[(n, m)]
def gbm(n, m2):                                       # [n; m2/2], m2 may be odd -> 0
    if m2 % 2: return {}
    return gb(n, m2//2)
def X(k, L, r, s):                                    # finitized character, v143/v151 formula; dict with Fraction-free int exps
    out = {}
    J = L//(k + 1) + 3
    for j in range(-J, J + 1):
        e1 = j*(k*(k + 1)*j + (k + 1)*r - k*s)
        out = dadd(out, {e + e1: v for e, v in gbm(L, L - r + s - 2*(k + 1)*j).items()})
        e2 = (k*j + r)*((k + 1)*j + s)
        out = dadd(out, {e + e2: v for e, v in gbm(L, L - r - s - 2*(k + 1)*j).items()}, -1)
    return out
def Ypoly(k, kap, r, rho):
    out = {}
    J = kap//(k + 1) + 3
    for j in range(-J, J + 1):
        out = dadd(out, {e + (k + 1)*j*j - rho*j: v for e, v in gbm(kap, kap - r + rho - 2*(k + 1)*j).items()})
        out = dadd(out, {e + (k + 1)*j*j + rho*j: v for e, v in gbm(kap, kap - r - rho - 2*(k + 1)*j).items()}, -1)
    return out
def Nk(k, rho, sig, E):                               # numerator of M(k+1, 2k+1), dict, exponents < E
    out = {}
    for n in range(-60, 61):
        for e, c in ((n*((k + 1)*(2*k + 1)*n + (2*k + 1)*rho - (k + 1)*sig), 1), (((k + 1)*n + rho)*((2*k + 1)*n + sig), -1)):
            if e < E: out[e] = out.get(e, 0) + c
    return {e: v for e, v in out.items() if v}

# ---------- series in s
def smono(e): return fmpq_poly([0]*e + [1])
def tr(p, n=None):
    n = SB if n is None else n; c = p.coeffs()[:n]; return fmpq_poly(c) if c else fmpq_poly(0)
def inv(p, n=None):
    n = SB if n is None else n
    c = p.coeffs(); c0 = c[0]; out = [fmpq(0)]*n; out[0] = 1/c0
    for m in range(1, n):
        acc = fmpq(0)
        for i in range(1, min(m, len(c) - 1) + 1):
            if c[i] != 0: acc += c[i]*out[m - i]
        out[m] = -acc/c0
    return fmpq_poly(out)
def dQ(d, shift2=0, lim=None):                                   # dict in Q (half-integer allowed via Fraction) -> poly in s, times s^shift2
    c = {}
    for e, v in d.items():
        e2 = int(2*Fr(e)) + shift2
        assert e2 >= 0, (e, shift2)
        if e2 < (SB if lim is None else lim): c[e2] = c.get(e2, 0) + v
    return fmpq_poly([fmpq(Fr(c.get(i, 0)).numerator, Fr(c.get(i, 0)).denominator) for i in range(max(c) + 1)]) if c else fmpq_poly(0)
def Qp(m, lim=None):                                  # (Q;Q)_m in s, below s^lim
    lim = SB if lim is None else lim
    p = fmpq_poly([1])
    for i in range(1, m + 1):
        if 2*i < lim: p = tr(p*(1 - smono(2*i)), lim)
    return p
qinf = Qp(SB)
IQ = {}
def iq(m):
    if m not in IQ: IQ[m] = inv(Qp(m))
    return IQ[m]


def b_beta(P, beta, m):
    l = (P - beta)//2
    if (m + 1) % P not in (l % P, (-l) % P): return None
    return ((-1)**((m//P) % 2), Fr(m*(m + 2), 2*P) + Fr((P - 2)**2 - beta**2, 8*P))
E4 = 40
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

# ================================================================= v157, v158
from mpmath import mp, mpf, exp, pi as mpi
mp.dps = 40
def poly_from(d, E):                                   # dict Q-exponent (int) -> coefficient, as fmpz_poly below Q^E
    c = [0]*E
    for e, v in d.items():
        if 0 <= e < E: c[e] += v
        else: assert e >= E, ('negative exponent', e)
    return fmpz_poly(c)
def qinfZ(E):
    p = fmpz_poly([1])
    for i in range(1, E): p = fmpz_poly((p*fmpz_poly([1] + [0]*(i - 1) + [-1])).coeffs()[:E])
    return p
def trZ(p, E): c = p.coeffs()[:E]; return fmpz_poly(c) if c else fmpz_poly(0)
def hser(m, E):                                         # h(m) of v157, dict
    out = {}
    if m >= 0:
        n = 0
        while n*(n + 1)//2 + n*m < E: out[n*(n + 1)//2 + n*m] = out.get(n*(n + 1)//2 + n*m, 0) + (-1)**n; n += 1
    else:
        n = 1
        while n*(n - 1)//2 + n*(-m) < E: out[n*(n - 1)//2 + n*(-m)] = out.get(n*(n - 1)//2 + n*(-m), 0) - (-1)**n; n += 1
    return out
def xi_hecke(k, rho, d, E):                             # (Q)inf^3 xi_d by Lemma P152, as fmpz_poly below Q^E
    if (d - rho + 1) % 2: return fmpz_poly(0)
    out = {}
    for j in range(-40, 41):
        e0 = (k + 1)*j*j - rho*j
        if e0 >= E: continue
        for e_, sg in ((rho - 1 - 2*(k + 1)*j, 1), (-rho - 1 + 2*(k + 1)*j, -1)):
            for e, v in hser((e_ - d)//2, E - e0).items(): out[e0 + e] = out.get(e0 + e, 0) + sg*v
    return poly_from(out, E)

# ---------- v157 Lemma P151
KA = 60
a = [{0: 1}, {}]; b = [{}, {0: 1}]
for kap in range(KA):
    for x in (a, b): x.append(dadd({e + kap + 2: v for e, v in x[kap].items()}, {e + 1: v for e, v in x[kap + 1].items()}))
def alpha_terms():                                      # list of (d, s-exponent, sign) with alpha(d) = sign s^e
    out = []
    for j in range(-12, 13):
        out += [(10*j, 2*(10*j*j + 2*j), 1), (10*j + 2, 2*(10*j*j + 2*j), -1), (10*j + 3, 2*(10*j*j + 8*j) + 3, 1), (10*j + 5, 2*(10*j*j + 8*j) + 3, -1)]
    return out
def beta_terms():
    out = []
    for j in range(-12, 13):
        out += [(10*j + 2, 2*(10*j*j + 6*j), 1), (10*j + 4, 2*(10*j*j + 6*j), -1), (10*j + 1, 2*(10*j*j + 4*j) - 1, 1), (10*j + 3, 2*(10*j*j + 4*j) - 1, -1)]
    return out
AT, BT = alpha_terms(), beta_terms()
ok = True
for kap in range(KA + 1):
    for x, T in ((a, AT), (b, BT)):
        ct = {}                                         # s^kap CT[A H_kap] in s-exponents: CT[z^-d H] = [kap; (kap-d)/2]
        for d, e2, sg in T:
            if (kap - d) % 2: continue
            for e, v in gb(kap, (kap - d)//2).items():
                ct[kap + e2 + 2*e] = ct.get(kap + e2 + 2*e, 0) + sg*v
        ct = {e: v for e, v in ct.items() if v}
        ok &= ct == {2*e: v for e, v in x[kap].items() if v}
report(f'v157 Lemma P151: a_kappa = s^kappa CT[A H_kappa], b_kappa = s^kappa CT[B H_kappa] as polynomials, kappa <= {KA}', ok)

# ---------- xi from the definition (v156 check), and Lemma P152 against it
def xi_def(k, rho, d, E):                               # coefficient of z^d in X_(1,rho) from sum_kappa Y H/(Q)_kappa; s-poly below s^(2E)
    acc = fmpq_poly(0); SBl = 2*E
    for kap in range(abs(d), 2*E + 5*k + 6):
        if (kap - d) % 2: continue
        y = Ypoly(k, kap, 1, rho)
        if not y: continue
        mn = min(y); sh = -2*mn if mn < 0 else 0
        p = tr(tr(dQ({e - mn: v for e, v in y.items()}, lim=SBl + sh + 2)*dQ(gb(kap, (kap - d)//2), lim=SBl + sh + 2), SBl + sh + 2)*inv(Qp(kap, SBl + sh + 2), SBl + sh + 2), SBl + sh + 2)
        for i_, v in enumerate(p.coeffs()):
            if v and 0 <= i_ + 2*mn < SBl: acc += fmpq_poly([0]*(i_ + 2*mn) + [v])
            elif v: assert i_ + 2*mn >= SBl
    return tr(acc, SBl)
def z2s(p):                                             # fmpz_poly in Q -> fmpq_poly in s
    c = p.coeffs(); out = [0]*(2*len(c))
    for i, v in enumerate(c): out[2*i] = v
    return fmpq_poly(out) if c else fmpq_poly(0)
ED = 16
q3 = z2s(qinfZ(ED)**3)
ok = True; cnt = 0; XID = {}
for k in range(1, 5):
    for rho in range(1, k + 1):
        for d in range(-2*k - 2, 2*k + 3):
            if (d - rho + 1) % 2: continue
            XID[(k, rho, d)] = xi_def(k, rho, d, ED)
            ok &= tr(q3*XID[(k, rho, d)], 2*ED) == tr(z2s(xi_hecke(k, rho, d, ED)), 2*ED); cnt += 1
report(f'v157 Lemma P152: (Q)inf^3 xi_d by the Hecke-type formula = from the definition, k <= 4, |d| <= 2k+2 ({cnt} cases), below Q^{ED}', ok)
# numerically for k <= 7: Laurent coefficients of N/Theta'' by quadrature against the formula, Q = 0.3
MN = 200
Qn = mpf('0.3')
def evalp(p, x): return sum(int(v)*x**i for i, v in enumerate(p.coeffs()))
qi3 = mp.one
for i in range(1, 400): qi3 *= 1 - Qn**i
qi3 = qi3**3
ok = True; cnt = 0
for k in range(2, 8):
    for rho in range(1, k + 1):
        zs = [exp(2j*mpi*(m + mpf(1)/2)/MN) for m in range(MN)]
        vals = [sum(Qn**((k + 1)*j*j - rho*j)*(z**(rho - 1 - 2*(k + 1)*j) - z**(-rho - 1 + 2*(k + 1)*j)) for j in range(-12, 13))
                / sum((-1)**c*Qn**(c*(c + 1)//2)*z**(2*c) for c in range(-30, 31)) for z in zs]
        for d in range(0, k):
            num = sum(v*z**(-d) for v, z in zip(vals, zs))/MN
            ok &= abs(num*qi3 - evalp(xi_hecke(k, rho, d, 200), Qn)) < mpf(10)**-25; cnt += 1
report(f'v157 Lemma P152 numerically: the Laurent coefficients of N/Theta\'\' (quadrature, Q = 0.3) times (Q)inf^3 = the formula, 2 <= k <= 7, 0 <= d < k ({cnt} cases)', ok)

# ---------- v157 Theorem 151 from the definition of the row sums
OFF2 = 40
def rowsum_def(k, r, rho, seq, E):                     # sum_kappa Q^(-kappa/2) Y_kappa(r,rho) x_kappa/(Q)_kappa, seq[kappa] dict in Q; s-poly below s^(2E)
    acc = fmpq_poly(0); SBl = 2*E
    for kap in range(0, min(len(seq), 2*E + r + 5*k + 6)):
        y = Ypoly(k, kap, r, rho)
        if not y or not seq[kap]: continue
        d = {Fr(e) - Fr(kap, 2): v for e, v in y.items()}
        d2 = {}
        for e1, v1 in d.items():
            for e2_, v2 in seq[kap].items(): d2[e1 + e2_] = d2.get(e1 + e2_, 0) + v1*v2
        d2 = {e: v for e, v in d2.items() if v}
        if not d2: continue
        assert 2*min(d2) >= -OFF2
        p = tr(dQ({e + Fr(OFF2, 2): v for e, v in d2.items()}, lim=SBl + OFF2)*inv(Qp(kap, SBl + OFF2), SBl + OFF2), SBl + OFF2)
        acc += p                                         # Laurent: acc = s^-OFF2 * (power series); single terms may have negative order
    return tr(acc, SBl + OFF2)                           # s^-OFF2 times a power series: N[b] starts at s^-1 (B has terms in s^-1)
def ct_with(T, xi_of, r, E):                            # sum_d xi^(r)_d alpha(d); xi_of(d) s-poly
    acc = fmpq_poly(0)
    for d, e2, sg in T:
        if e2 >= 2*E + 10: continue
        for i in range(r):
            dd = d - (r - 1) + 2*i
            x = xi_of(dd)
            if x is None: continue
            acc += tr(sg*smono(e2 + OFF2)*x, 2*E + OFF2)   # same offset as rowsum_def
    return tr(acc, 2*E + OFF2)
E1 = 12; seqa = a; seqb = b
ok = True; cnt = 0
for k in range(1, 4):
    for rho in range(1, k + 1):
        xc = {}
        def xi_of(dd, k=k, rho=rho):
            if (dd - rho + 1) % 2: return None
            if (k, rho, dd) not in xc: xc[(k, rho, dd)] = xi_def(k, rho, dd, E1 + 3)
            return xc[(k, rho, dd)]
        for r in range(1, k + 2):
            for seq, T in ((seqa, AT), (seqb, BT)):
                ok &= rowsum_def(k, r, rho, seq, E1) == ct_with([t for t in T if abs(t[0]) <= 2*E1 + 8], xi_of, r, E1); cnt += 1
report(f'v157 Theorem 151 (i): N_(r,rho)[a], [b] from the definition (Y_kappa, a_kappa, b_kappa) = sum_d xi^(r)_d alpha(d), beta(d), k <= 3 ({cnt} cases), below Q^{E1}', ok)

# ---------- v157 Theorem 151 (ii) with Corollary 30, and Observation M38 (xi from Lemma P152, checked above)
EM = 80
qz = qinfZ(EM + 10)
def inv_z(p, E):
    c = p.coeffs(); out = [0]*E; out[0] = 1
    for n in range(1, E): out[n] = -sum(c[i]*out[n - i] for i in range(1, min(n, len(c) - 1) + 1))
    return fmpz_poly(out)
iq3 = inv_z(trZ(qz**3, EM + 10), EM + 10)
def xi_series(k, rho, d, E):                            # xi_d as fmpz_poly in Q? (exponents of xi_d may be half-integers only via s: never, see P152)
    return trZ(xi_hecke(k, rho, d, E)*iq3, E)
ok_a = True; mx3 = 0; ok01 = True; grow = {}
for k in range(2, 8):
    for rho in range(1, k + 1):
        for d0 in range(0, k):
            x3 = xi_hecke(k, rho, d0, EM); mx3 = max(mx3, max((abs(int(v)) for v in x3.coeffs()), default=0))
            x2 = trZ(trZ(x3*inv_z(trZ(qz, EM), EM), EM), EM)
            m2 = max((abs(int(v)) for v in x2.coeffs()), default=0)
            if k <= 5: ok01 &= m2 <= 1
            else: grow[k] = max(grow.get(k, 0), m2)
report(f'v157 Observation M38 (a): (Q)inf^3 xi_d0 has coefficients <= 4 for 2 <= k <= 7, every rho, d0 < k, below Q^{EM} (max {mx3})', mx3 <= 4)
report(f'   (Q)inf^2 xi_d0 has only 0, +-1 for k <= 5; for k = 6, 7 it grows (max below Q^{EM}: {grow})', ok01 and all(v > 4 for v in grow.values()))
# (b) and Theorem 151 (ii): the row sums from (i) with xi from P152, and (ii) with Corollary 30
E2 = 50
def xs(k, rho, d):                                      # xi_d as s-poly below s^(2 E2 + 20)
    return tr(z2s(xi_series(k, rho, d, E2 + 10)), 2*E2 + 20)
ok_ii = True; mxb = 0; cnt = 0
q2s = z2s(trZ(qz**2, E2 + 5))
for k in range(2, 8):
    for rho in range(1, k + 1):
        XC = {}
        def xi_of(dd, k=k, rho=rho):
            if (dd - rho + 1) % 2: return None
            if dd not in XC: XC[dd] = xs(k, rho, dd)
            return XC[dd]
        for r in range(1, k + 2):
            for T in (AT, BT):
                lhs = ct_with([t for t in T if abs(t[0]) <= 2*E2 + 12], xi_of, r, E2)
                # (ii): sum_{d0} xi_d0 * sum_n Q^((k-1)n^2 + d0 n) sum_i alpha(d0 + 2(k-1)n + r - 1 - 2i)
                rhs = fmpq_poly(0)
                Td = {t[0]: (t[1], t[2]) for t in T}
                for d0 in range(0, 2*k - 2):
                    if (d0 - rho + 1) % 2: continue
                    part = fmpq_poly(0)
                    for n in range(-12, 13):
                        en = 2*((k - 1)*n*n + d0*n)
                        for i in range(r):
                            dd = d0 + 2*(k - 1)*n + r - 1 - 2*i
                            if dd in Td:
                                e2, sg = Td[dd]
                                if en + e2 < 2*E2 + 4: part += sg*smono(en + e2 + OFF2)
                    rhs += tr(xi_of(d0)*part, 2*E2 + OFF2)
                rhs = tr(rhs, 2*E2 + OFF2)
                ok_ii &= lhs == rhs; cnt += 1
                cc = qcoeffs_s(tr(lhs*q2s, 2*E2 + OFF2)); mxb = max(mxb, max((abs(v) for v in cc), default=0))
report(f'v157 Theorem 151 (ii) = (i), 2 <= k <= 7, every rho, r <= k+1, a and b ({cnt} cases), below Q^{E2}', ok_ii)
report(f'v157 Observation M38 (b): (Q)inf^2 N_(r,rho)[a], [b] have coefficients <= 3, same cases (max {mxb})', mxb <= 3)

# ---------- v158 Lemma P153
EP = 120
def r_m(m, E):                                          # r_{-m} = h(m) (m >= 0), r_m = h(-m) (m >= 1)
    return hser(-m, E)
ok = True
for m in range(-30, 31):
    lhs = dadd({e + m: v for e, v in r_m(m, EP).items()}, {e + 1: v for e, v in r_m(m - 1, EP).items()}) if m >= 0 else None
    if m < 0:   # multiply by Q^-m to stay polynomial: r_m + Q^(1-m) r_(m-1) = 1
        lhs = dadd(r_m(m, EP), {e + 1 - m: v for e, v in r_m(m - 1, EP).items()}); target = {0: 1}
    else: target = {m: 1}
    ok &= {e: v for e, v in lhs.items() if e < EP - 2 and v} == target
report('v158 Lemma P153 (i): Q^m r_m + Q r_(m-1) = Q^m, |m| <= 30, below Q^118', ok)
ok = True
J3 = poly_from({M*(M + 1)//2: (-1)**M*(2*M + 1) for M in range(0, 20)}, EP)
q3E = trZ(qinfZ(EP)**3, EP)
ok &= J3 == q3E
for N in range(-12, 13):
    acc = {}
    for c in range(-20, 21):
        e0 = c*(c + 1)//2
        if e0 >= EP: continue
        for e, v in r_m(N - c, EP - e0).items(): acc[e0 + e] = acc.get(e0 + e, 0) + (-1)**(c % 2)*v
    acc = poly_from({e: v for e, v in acc.items() if e < EP}, EP)
    ok &= acc == (q3E if N == 0 else fmpz_poly(0))
report(f'v158 Lemma P153 (ii): Theta\'\' R = (Q)inf^3 coefficient by coefficient, |N| <= 12, below Q^{EP}; Jacobi\'s series', ok)

# ---------- v158 Lemma P154 (i) at rational points, (ii), (iii) as series
from fractions import Fraction as F
def qpf(n, Q):
    out = F(1)
    for i in range(1, n + 1): out *= 1 - Q**i
    return out
ok = True
for Q in (F(1, 3), F(2, 7), F(-3, 5)):
    for i in range(0, 7):
        for n in range(i, i + 12):
            t = lambda ii, nn: qpf(nn, Q)*Q**(nn + 1)/(qpf(nn - ii, Q)*qpf(nn + ii + 1, Q)) if nn >= ii else F(0)
            G = lambda nn: qpf(nn, Q)*Q**(i + 1)*(1 + Q**(i + 1))/(qpf(nn - i - 1, Q)*qpf(nn + i + 1, Q)) if nn >= i + 1 else F(0)
            ok &= t(i, n) + Q**(3*i + 3)*t(i + 1, n) == G(n + 1) - G(n)
report('v158 Lemma P154 (i) exactly at Q = 1/3, 2/7, -3/5, i <= 6, i <= n < i + 12', ok)
ES = 120
qzS = qinfZ(ES); iqS = inv_z(qzS, ES)
QPZ = [fmpz_poly([1])]
for i in range(1, ES + 30): QPZ.append(trZ(QPZ[-1]*fmpz_poly([1] + [0]*(i - 1) + [-1]), ES + 30))
ok = True
for i in range(0, 8):
    sig = fmpz_poly(0)
    for n in range(i, ES):
        if n + 1 >= ES: break
        sig += trZ(trZ(QPZ[n]*fmpz_poly([0]*(n + 1) + [1]), ES)*trZ(inv_z(QPZ[n - i], ES)*inv_z(QPZ[n + i + 1], ES), ES), ES)
    sig = trZ(sig, ES)
    Pi_ = poly_from({m*(3*m - 1)//2: (-1)**(m % 2) for m in range(-i, i + 1)}, ES)
    # sigma_i = (-1)^i Q^(-3i(i+1)/2) (P_i/(Q)inf - 1)  <=>  (-1)^i Q^(3i(i+1)/2) sigma_i = P_i/(Q)inf - 1
    lhs = trZ((-1)**i*fmpz_poly([0]*(3*i*(i + 1)//2) + [1])*sig, ES - 3*i*(i + 1)//2)
    rhs = trZ(trZ(Pi_*iqS, ES) - 1, ES - 3*i*(i + 1)//2)
    ok &= lhs == rhs
report(f'v158 Lemma P154 (ii)-(iii): sigma_i from its definition = (-1)^i Q^(-3i(i+1)/2)(P_i/(Q)inf - 1), i <= 7, below Q^{ES} (shifted)', ok)

# ---------- v158 Theorem 152: closed forms against the definition and Theta'' X = N
EK = 14
def ser_s_prod(sign_s, E2s):                            # (sign*s; Q)inf as s-poly below s^E2s
    p = fmpq_poly([1])
    for n in range(0, E2s):
        if 2*n + 1 >= E2s: break
        p = tr(p*(1 - sign_s*smono(2*n + 1)), E2s)
    return p
SE = 2*EK + 4
Pm, Pp = ser_s_prod(1, SE), ser_s_prod(-1, SE)          # (s;Q)inf, (-s;Q)inf
iqs = inv(Qp(SE, SE), SE)
mQ = fmpq_poly([1])
for n in range(1, SE): mQ = tr(mQ*(1 + smono(2*n)), SE)  # (-Q;Q)inf
def closed(k, rho, d):                                   # s-poly, or None if 0
    if k == 2:
        if (d - rho + 1) % 2: return None
        n = (d - rho + 1)//2; e = 2*(n*n + (rho - 1)*n)
        return tr(smono(e)*iqs, SE) if e < SE else fmpq_poly(0)
    if rho == 2:
        if d % 2 == 0: return None
        m = (d - 1)//2; e = m*(m + 1)
        return tr(smono(e)*mQ*iqs, SE) if e < SE else fmpq_poly(0)
    if d % 2: return None
    m = d//2; e = m*m                                    # Q^{m^2/2} = s^{m^2}
    if e >= SE: return fmpq_poly(0)
    if rho == 1: num = Pp + (-1)**(m % 2)*Pm             # ((-s)inf theta+ + (s)inf theta-)/2
    else: num = Pp - (-1)**(m % 2)*Pm                     # ((-s)inf theta+ - (s)inf theta-)/(2s)
    p = tr(fmpq(1, 2)*smono(e)*num*iqs, SE + 2)
    if rho == 3:
        c = p.coeffs(); assert c[0] == 0 if c else True
        p = fmpq_poly(c[1:]) if len(c) > 1 else fmpq_poly(0)
    return tr(p, SE)
ok = True; cnt = 0
for k in (2, 3):
    for rho in range(1, k + 1):
        for d in range(-8, 9):
            cf = closed(k, rho, d)
            if cf is None: continue
            ok &= tr(cf, 2*EK) == tr(xi_def(k, rho, d, EK), 2*EK); cnt += 1
report(f'v158 Theorem 152: the closed forms = the kernel from its definition, k = 2, 3, every rho, |d| <= 8 ({cnt} cases), below Q^{EK}', ok)
# Ising: chi_+, chi_-, (-Q;Q)inf against the characters of M(3,4) (Rocha-Caridi numerators / (Q)inf, normalised)
chip = tr(fmpq(1, 2)*(Pp + Pm), SE); chim_s = tr(fmpq(1, 2)*(Pp - Pm), SE)
cm = chim_s.coeffs(); chim = fmpq_poly(cm[1:])
def rc(r_, s_, E):                                       # Rocha-Caridi, M(3,4): sum_n q^{n(12n + 3r - 4s)} - q^{(4n+r)(3n+s)}, 1 <= r <= 3, 1 <= s <= 2
    out = {}
    for n in range(-20, 21):
        for e, c in ((n*(12*n + 3*r_ - 4*s_), 1), ((4*n + r_)*(3*n + s_), -1)):
            if e < E: out[e] = out.get(e, 0) + c
    return {e: v for e, v in out.items() if v}
chars = []
for r_ in (1, 2, 3):
    for s_ in (1, 2):
        d = rc(r_, s_, 200); mn = min(d)
        assert d[mn] == 1
        chars.append(tr(dQ({e - mn: v for e, v in d.items()})*iqs, SE))
targets = [chip, chim, mQ]
ok = all(any(tr(t, SE - 2) == tr(c, SE - 2) for c in chars) for t in targets)
report(f'v158 Theorem 152: chi_+, chi_-, (-Q;Q)inf are characters of M(3,4) (Rocha-Caridi), below Q^{(SE - 2)//2}', ok)
print('ALL OK' if ok_all else 'SOME FAILED')
