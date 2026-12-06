"""Independent check of addendum v155, Claude Opus 5.5, 6 Dec 2026. Own code from the text of v155 (and v151, v154);
nothing from rows.py. The helpers (Gaussian binomials, the finitized characters X and Y_kappa, the numerators N^(k),
b_beta, the cone sums, series in s = Q^(1/2)) are copied from my check of v151 (check_v151.py).
  0. b[M] = b_beta(M - 1) has the closed form of v155 §0; the coefficients of S from the simple fractions of v154 §6 Remark 4
     (checked there) against the double sum of v155 §1.
  1. <L(sz) + L(s/z)>_r = 4 N^-_(2k+3-2r, beta), the bracket from its definition s^(1-r) sum_M b[M](f_(M-r) - f_(M+r)), k <= KMAX.
  2. k = 1: <F>_r, r <= 7, the polynomials listed in Observation M37 (a).
  3. Observation M37 (a) for 2 <= k <= KMAX: positivity from Q^60 on, nonzero up to the top; the table for k = 2; the sizes quoted.
  4. Lemma P148 from the left side for f = F, k = 2 (C_(l,rho) from N^(k), Y_kappa, pi_kappa from their recurrence).
  5. Observation M37 (b): the partner weights (k = 1: the weights of S; -s Bhat/2 = (Q)inf); signs and sizes for k >= 2.
  6. Numerically (30 digits, Q = 0.3): Theta E = (z - 1/z) z^-1 B_1 (section 3); the quasi-periodicity of E^(k)_beta; Remark 2.
Usage: python3 check_v155.py [SB] [KMAX], SB the order in s (results below Q^(SB/2)).
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq, fmpz_poly

SB = int(sys.argv[1]) if len(sys.argv) > 1 else 120
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)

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

# ================================================================= v155
QB = SB//2                                            # results below Q^QB
OFF = 60                                              # Laurent offset in s for the brackets
SBX = SB + 30                                         # internal precision of the coefficient series (the bracket divides by s^(r-1))
qinfX = Qp(SBX, SBX)
def bterms(k, l):                                     # list of (M, sign, s-exponent of b[M]) with b[M] = b_beta(M - 1)
    P = 2*k + 1; beta = P - 2*l; out = []
    for M in range(-200, 201):
        bb = b_beta(P, beta, M - 1)
        if bb is None: continue
        e2 = 2*bb[1]; assert e2.denominator == 1; e2 = int(e2)
        if e2 < 4*SBX + 400: out.append((M, bb[0], e2))     # generous: T_i needs e2 up to SBX + 2i(i+1)
    return out
# direct form of b[M] (v155 §0): eps (-1)^t Q^((M^2 - l^2)/(2P) + (l-1)/2) for M = Pt + eps l
ok = True
for k in range(1, 6):
    P = 2*k + 1
    for l in range(1, k + 1):
        for (M, sg, e2) in bterms(k, l):
            t, eps = next(((t, e) for t in range(-60, 61) for e in (1, -1) if P*t + e*l == M))
            ok &= sg == eps*(-1)**(t % 2) and Fr(e2, 2) == Fr(M*M - l*l, 2*P) + Fr(l - 1, 2)
        bd = {M: (sg, e2) for M, sg, e2 in bterms(k, l)}
        ok &= all((-M in bd) and bd[-M][0] == -sg and bd[-M][1] == e2 for M, (sg, e2) in bd.items() if abs(M) < 150)
report('b[M] = b_beta(M-1) has the closed form of v155 §0 and b[-M] = -b[M], k <= 5', ok)

def sp(e, c=1):                                       # c s^e with offset
    return fmpq_poly([0]*(e + OFF) + [c])
def bracket(k, l, r, fN):                             # <f>_r = s^(1-r) sum_M b[M] (f_(M-r) - f_(M+r)); fN(N) = s-poly of f_N, N >= 0
    acc = fmpq_poly(0); lim = SB + OFF + r
    for (M, sg, e2) in bterms(k, l):
        for N, c in ((M - r, 1), (M + r, -1)):
            if e2 + abs(N) >= SBX: continue   # f_N = s^|N| * (power series), and the s^(1-r)
            acc += tr(sp(e2)*fN(abs(N))*c*sg, SBX + OFF)
    co = acc.coeffs()
    sh = OFF + r - 1                                    # divide by s^(r-1) and remove the offset
    assert all(c == 0 for c in co[:sh]), ('negative powers', k, l, r)
    return tr(fmpq_poly(co[sh:]) if len(co) > sh else fmpq_poly(0))

# coefficients of S: [z^N] S = s^|N| frak_s_N. Two ways.
def Qser(dct):                                        # dict Q-exponent -> coefficient, as s-poly
    return dQ(dct)
pent = lambda m: m*(3*m - 1)//2
def wS(i):                                            # w_i = Q^(-i(i+1)) (P_i/(Q)inf - 1) = -Q^(-i(i+1)) (sum_{|m|>i} (-1)^m Q^pent(m)) / (Q)inf
    tail = {}
    for m in list(range(i + 1, 60)) + list(range(-59, -i)):
        e = pent(m) - i*(i + 1)
        if 2*e < SBX: tail[e] = tail.get(e, 0) + (-1)**(m % 2)
    return tr(-dQ(tail, lim=SBX)*inv(qinfX, SBX), SBX)
WS = []
i = 0
while True:
    if (i + 1)*(i + 4) >= SBX: break
    WS.append(wS(i)); i += 1
SCO = {}
def sS(N):                                            # frak_s_N = sum_i w_i Q^(iN), times s^N
    if N not in SCO:
        SCO[N] = tr(sum((tr(WS[i]*smono(2*i*N), SBX) for i in range(len(WS)) if 2*i*N < SBX), fmpq_poly(0))*smono(N), SBX)
    return SCO[N]
# direct: frak_s_N = sum_n (Q)_n Q^(n+1) sum_j [n+N+j; n][n+j; n] Q^j, below Q^30
QD = 30
def direct_s(N):
    out = {}
    for n in range(QD):
        qn = {}
        for i_ in range(1, n + 1):
            qn = dadd(qn, {e + i_: -v for e, v in qn.items()}) if qn else {0: 1, i_: -1}
        qn = qn or {0: 1}
        for j_ in range(QD):
            if n + 1 + j_ >= QD: break
            g = gb(n + N + j_, n); h = gb(n + j_, n)
            prod = {}
            for e1, v1 in g.items():
                if e1 + n + 1 + j_ >= QD: continue
                for e2_, v2 in h.items():
                    if e1 + e2_ + n + 1 + j_ < QD: prod[e1 + e2_] = prod.get(e1 + e2_, 0) + v1*v2
            for e1, v1 in prod.items():
                for e3, v3 in qn.items():
                    ee = e1 + e3 + n + 1 + j_
                    if ee < QD: out[ee] = out.get(ee, 0) + v1*v3
    return {e: v for e, v in out.items() if v}
ok = all(tr(sS(N), 2*QD + N) == tr(smono(N)*dQ(direct_s(N)), 2*QD + N) for N in range(0, 6))
report('coefficients of S: the simple fractions of v154 against the double sum of v155 §1, N <= 5, below Q^30', ok)

gam = lambda n: {j*(n - 1 - j): 1 for j in range(n)} if n >= 1 else {}
def gam_poly(n):
    d = {}
    for j in range(n): d[j*(n - 1 - j)] = d.get(j*(n - 1 - j), 0) + 1
    return dQ({e: v for e, v in d.items() if 2*e < SBX}, lim=SBX)
LCO = {}
def sL(N):                                            # [z^N](L(sz) + L(s/z)) = gamma_|N| s^|N|, 0 at N = 0
    if N not in LCO: LCO[N] = tr(gam_poly(N)*smono(N), SBX) if N >= 1 else fmpq_poly(0)
    return LCO[N]
sF = lambda N: sS(N) + sL(N)

def qcoeffs(p):                                       # s-poly -> list of Q-coefficients; asserts only even s-powers
    c = p.coeffs(); assert all(c[i] == 0 for i in range(1, len(c), 2)), 'odd powers of s'
    return [c[i] for i in range(0, len(c), 2)]

# 1. <L(sz) + L(s/z)>_r = 4 N^-_(2k+3-2r, beta)
ok = True; cnt = 0
for k in range(1, KMAX + 1):
    P = 2*k + 1; p = 2*k + 3
    for l in range(1, k + 1):
        for r in range(1, k + 2):
            ok &= bracket(k, l, r, sL) == tr(4*dQ(cone(p, P, p - 2*r, P - 2*l, QB + 2))); cnt += 1
report(f'1. <L(sz)+L(s/z)>_r = 4 N^-_(2k+3-2r,beta) (Lemma P137/Theorem 146 in bracket form): {cnt} cases, k <= {KMAX}, below Q^{QB}', ok)

# 2. k = 1: <F>_r polynomials
expect = {1: {}, 2: {0: 2}, 3: {0: 6}, 4: {0: 8, 1: 2}, 5: {0: 8, 2: 4}, 6: {0: 8, 1: -4, 2: 2, 3: 4, 4: 2},
          7: {0: 8, 1: -4, 2: -6, 3: 4, 4: 6, 6: 4}}
got = {r: bracket(1, 1, r, sF) for r in range(1, 8)}
for r in range(1, 8):
    if got[r] != dQ(expect[r]): print('   r =', r, qcoeffs(got[r])[:12])
ok = all(got[r] == dQ(expect[r]) for r in range(1, 8))
report(f'2. k = 1: <F>_r are the polynomials of Observation M37 (a), r <= 7, below Q^{QB}', ok)

# 3. Observation M37 (a) for 2 <= k <= KMAX
qq2 = fmpq_poly([1])
for i_ in range(1, SB//4 + 1): qq2 = tr(qq2*(1 - smono(4*i_)))
okpos = True; okgrow = True; nnz = []; cnt = 0; top = {}
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        for r in range(1, k + 2):
            Fb = bracket(k, l, r, sF); c = qcoeffs(Fb) + [0]*QB; c = c[:QB]; cnt += 1
            okpos &= all(x > 0 for x in c[60:QB])
            okgrow &= any(x != 0 for x in c[QB - 20:QB])
            for m in (qinf, qq2):
                cc = (qcoeffs(tr(Fb*m)) + [0]*QB)[:QB]; nnz.append(sum(1 for x in cc if x != 0))
            if k == 2: top[(l, r)] = c
report(f'3. M37 (a): k = 2..{KMAX}, all l, r <= k+1 ({cnt} cases): all coefficients from Q^60 to Q^{QB-1} positive', okpos)
report(f'   nonzero coefficients in the top 20 orders in every case (not a polynomial below Q^{QB})', okgrow)
print(f'   nonzero coefficients of <F>_r (Q)inf and <F>_r (Q^2;Q^2)inf below Q^{QB}: min {min(nnz)}, max {max(nnz)} of {QB}')
first = {(1, 1): [0, -2, 2, 4, 2, 0, 2, 0, 4, 0, 6, 2], (1, 2): [2, -2, 4, 4, 2, 2, 6, 4, 6], (1, 3): [4, 0, 4, 2, 2, 4, 10, 10, 12],
         (2, 1): [0, 2, 2, -2, 4, 0, 6, 4, 4, 8], (2, 2): [0, 4, 2, 2, 4, 6, 8, 4, 12], (2, 3): [2, 4, 4, 4, 10, 6, 10, 10, 12]}
report('   k = 2: the first terms in the table of Observation M37 (a)', all(top[key][:len(v)] == v for key, v in first.items()))
c59 = [top[key][59] for key in top]
print(f'   k = 2, coefficient of Q^59: min {min(c59)}, max {max(c59)}; l = r = 1, Q^119: {top[(1, 1)][119] if QB > 119 else "n/a"}')
report('   k = 2: between 1640 and 8112 at Q^59' + (', 182482 at Q^119 for l = r = 1' if QB > 119 else ''),
       min(c59) == 1640 and max(c59) == 8112 and (QB <= 119 or top[(1, 1)][119] == 182482))

# 4. Lemma P148 from the left, k = 2, x = pi_k: sum_rho C_(l,rho) sum_kappa Q^(-kappa/2) Y_kappa(r,rho) pi_kappa/(Q)_kappa = 1/2 s^(r-1) <F>_r
PI = [fmpq_poly(0), smono(2)]
KPI = 70                                              # the row sums of part 4 need kappa < QL + 3k + 6 only
for kap in range(0, KPI):
    h = fmpq_poly(0)
    for m in range(kap + 1):
        if 2*m < SB: h += tr(dQ(gb(kap, m))*smono(2*m))
    PI.append(tr(smono(2*(kap + 2))*PI[kap] + smono(2)*PI[kap + 1] + smono(2*(kap + 2))*(1 + h)))
ordpi = [min([i for i, x in enumerate(p.coeffs()) if x] or [10**9]) for p in PI]
report(f'4a. ord pi_kappa >= kappa (in Q), kappa < {KPI}', all(ordpi[k_] >= 2*k_ for k_ in range(KPI)))
QL = 36; SL = 2*QL
def rowsum(k, l, r, seq):
    tot = fmpq_poly(0)
    for rho in range(1, k + 1):
        C = tr(dQ({e + Fr((l - rho)**2 + l - 1, 2): (-1)**((l - rho) % 2)*v for e, v in Nk(k, rho, 2*l, QL + 5).items()})*inv(qinf, SL), SL)
        inner = fmpq_poly(0)
        for kap in range(0, QL + 3*k + 6):           # ord of the term >= kappa - (r + 5k + 2)/2 (ord pi >= kappa, Lemma P135 (iv))
            y = Ypoly(k, kap, r, rho)
            if not y: continue
            d = {Fr(e) - Fr(kap, 2): v for e, v in y.items()}
            mn = min(d); sh = int(-2*mn) if mn < 0 else 0
            if ordpi[kap] - sh >= SL + 4 if kap < len(ordpi) else True: continue
            term = tr(tr(dQ({e + Fr(sh, 2): v for e, v in d.items()}, lim=SL + sh)*tr(seq[kap], SL + sh), SL + sh)*inv(Qp(kap, SL + sh), SL + sh), SL + sh)
            c = term.coeffs(); assert all(c[i] == 0 for i in range(min(sh, len(c))))
            inner += fmpq_poly(c[sh:]) if len(c) > sh else fmpq_poly(0)
        tot += tr(C*tr(inner, SL), SL)
    return tr(tot, SL)
ok = True; okc = True
for l in (1, 2):
    for r in (1, 2, 3):
        lhs = rowsum(2, l, r, PI)
        rhs = tr(fmpq(1, 2)*smono(r - 1)*bracket(2, l, r, sF), SL)
        ok &= lhs == rhs
        okc &= lhs == tr(fmpq(1, 2)*smono(r - 1)*bracket(2, l, r, sS), SL)
report(f'4. Lemma P148 for f = F from the left side (C, Y, pi_kappa), k = 2, l = 1, 2, r = 1, 2, 3, below Q^{QL}', ok)
report('   control: against <S>_r instead of <F>_r it fails', not okc)

# 5. Observation M37 (b): the partner
def partner_weights(k, l):
    bt = bterms(k, l)
    A = fmpq_poly(0)                                  # A = -s Bhat(s)/2
    for (M, sg, e2) in bt:
        e = e2 + M + 1; assert e >= 0
        if e < SBX: A += fmpq(-sg, 2)*smono(e)
    W = []; i = 0
    while True:
        T = fmpq_poly(0); low = None
        for (M, sg, e2) in bt:
            if M > (2*k + 1)*i:
                e = e2 + M + 1 - 2*i*(i + 1); assert e >= 0, (k, l, i, M)
                low = e if low is None else min(low, e)
                if e < SBX: T += sg*smono(e)
        if low is None or low >= SBX: break
        W.append(tr(T*inv(A, SBX), SBX)); i += 1
    return A, W
A1, W1 = partner_weights(1, 1)
report('5a. k = 1: -s Bhat(s)/2 = (Q)inf, and the partner weights -2Q^(-i(i+1)) T_i/Bhat are the weights of S',
       tr(A1) == qinf and len(W1) >= 10 and all(W1[i] == WS[i] for i in range(min(len(W1), len(WS)))))
okA = True; okmix = True; nnzp = []
for k in range(2, KMAX + 1):
    for l in range(1, k + 1):
        A, W = partner_weights(k, l)
        okA &= A.coeffs()[0] == 1
        PC = {}
        def sP(N, W=W):
            if N not in PC: PC[N] = tr(sum((tr(W[i]*smono(2*i*N), SBX) for i in range(len(W)) if 2*i*N < SBX), fmpq_poly(0))*smono(N), SBX)
            return PC[N]
        for r in range(1, k + 2):
            Fb = bracket(k, l, r, lambda N: sP(N) + sL(N)); c = (qcoeffs(Fb) + [0]*QB)[:QB]
            okmix &= any(x > 0 for x in c[QB - 30:]) and any(x < 0 for x in c[QB - 30:])
            nnzp.append(sum(1 for x in (qcoeffs(tr(Fb*A)) + [0]*QB)[:QB] if x))
            if (k, l, r) == (2, 1, 1): p211 = c
report('5b. -s Bhat(s)/2 has constant term 1 for k = 2..%d, all l' % KMAX, okA)
report(f'5c. M37 (b): <F^(k)_beta>_r has coefficients of both signs in the top 30 orders, every case k = 2..{KMAX}', okmix)
print(f'   nonzero coefficients of <F^(k)>_r * (-s Bhat/2) below Q^{QB}: min {min(nnzp)}, max {max(nnzp)} of {QB}')
mx60 = max(abs(x) for x in p211[:60]); mx = max(abs(x) for x in p211)
print(f'   k = 2, l = r = 1: first terms {p211[:9]}, max |coefficient| below Q^60: {mx60}, below Q^{QB}: {mx}')
report('   k = 2, l = r = 1: -2Q + 4Q^3 + 2Q^4 - 4Q^6 - 2Q^7 + 2Q^8, max 130 below Q^60' + (', 2738 below Q^120' if QB >= 120 else ''),
       p211[:9] == [0, -2, 0, 4, 2, 0, -4, -2, 2] and mx60 == 130 and (QB < 120 or mx == 2738))

# 6. numerics: section 3 and section 4 Remark 2 (mpmath, Q = 0.3)
from mpmath import mp, mpf, mpc, nprod, nsum
mp.dps = 30
Qn = mpf('0.3'); sn = mp.sqrt(Qn)
def bval(k, l, z):                                   # B_beta(z) = sum_M b[M] z^-(M-1)
    return sum(sg*sn**e2*z**(-(M - 1)) for (M, sg, e2) in bterms(k, l) if e2 < 300)
def Th(z):
    out = mp.one
    for i in range(1, 200): out *= 1 - Qn**i
    for i in range(0, 200): out *= (1 - z**2*Qn**i)*(1 - z**-2*Qn**i)
    return out
def Ez(z):
    out = mp.one
    for i in range(0, 200): out /= (1 - sn*z*Qn**i)*(1 - sn/z*Qn**i)
    return out
z0 = mpc('0.7', '0.45')
report('6a. k = 1: Theta E = (z - 1/z) z^-1 B_1(z) at a point', abs(Th(z0)*Ez(z0) - (z0 - 1/z0)/z0*bval(1, 1, z0)) < mpf(10)**-25)
ok = True
for k in (1, 2, 3):
    P = 2*k + 1
    for l in range(1, k + 1):
        Ek = lambda z: (z - 1/z)/z*bval(k, l, z)/Th(z)
        ok &= abs(Ek(Qn*z0) + Qn**(2 - mpf(P)/2)*z0**(4 - P)*Ek(z0)) < mpf(10)**-20*abs(Ek(Qn*z0))
report('6b. E^(k)_beta(Qz) = -Q^(2-P/2) z^(4-P) E^(k)_beta(z), k <= 3, all l, at a point', ok)
ok = True
for k in (1, 2, 3):
    P = 2*k + 1
    for l in range(1, k + 1):
        for i in range(0, 4):
            lhs = sum(sg*sn**e2*(sn*Qn**i)**M for (M, sg, e2) in bterms(k, l) if M >= 1)
            T = sum(sg*sn**e2*sn**M for (M, sg, e2) in bterms(k, l) if M > P*i)
            ok &= abs(lhs - (-1)**i*Qn**(-mpf(P*i*(i + 1))/2)*T) < mpf(10)**-20
report('6c. Remark 2: the partial theta function at c = sQ^i is (-1)^i Q^(-Pi(i+1)/2) T_i, k <= 3, i <= 3', ok)
print('ALL OK' if ok_all else 'SOME FAILED')
