"""Independent check of addendum v198 (Claude Opus, 9 Dec 2026). Own code from the text; X_L, the numerators N^(k), the Gaussian
binomials and the s-series helpers are those of my psi_star/v145/check_v144_145.py (exec'd from its definitions only); the
lattice sums A'_j (v195), A_j (v196) and everything else written here. Nothing from second.py or rows.py. Exact.
  1. Lemma P210 for -12 <= j <= 2 (first form, integer series in Q).
  2. Lemma P211 for k <= 4, all l, 0 <= j <= k: the cone sums of (2k+2, 2k+1) against the double sums with b_beta.
  3. Observation M79 for 0 <= kappa <= 12: V_{-kappa} from the definition against -1/2 Q^{kappa/2} CT[Theta E H_kappa L~(sz)].
  4. Corollary 59: (R) for the constant terms y~_kappa, kappa <= 10; (H) for (p, P) = (4, 3).
  5. Theorem 208 for k <= 4, all l and all rows r, with V_{-kappa} from the definition (not from M79), the row sums of v144
     with V in place of u, against -1/2 Q^{(r-1)/2} N^-_{(2k+2-2r, beta)}.  Series in s = Q^{1/2} below s^SB."""
import os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
B = 30
sys.argv = ['x', str(B)]
src = open(os.path.join(HERE, '..', 'v145', 'check_v144_145.py')).read()
exec(src.split('# ---------- 1. Lemma P118')[0])
exec('# ---------- series in s' + src.split('# ---------- series in s')[1].split('def cone(')[0])
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
SB = 2*B
# ---------- integer series in Q (lists), the lattice sums
LQ = 130
def lq_add(a, b, c=1): return [x + c*y for x, y in zip(a, b)]
def lq_mul(a, b):
    out = [0]*LQ
    for i, x in enumerate(a):
        if x:
            for j in range(LQ - i):
                if b[j]: out[i + j] += x*b[j]
    return out
def lq_tail(start, step=1):
    p = [1] + [0]*(LQ - 1); e = start
    while e < LQ:
        p = [p[i] - (p[i - e] if i >= e else 0) for i in range(LQ)]; e += step
    return p
def lq_inv_poch(n):
    c = [1] + [0]*(LQ - 1)
    for i in range(1, n + 1):
        for k in range(i, LQ): c[k] += c[k - i]
    return c
def Omp(M):
    d = {}
    rng, sg = (range(1, M + 1), 1) if M >= 0 else (range(M + 1, 1), -1)
    for a in rng: d[a*(M + 1 - a)] = d.get(a*(M + 1 - a), 0) + sg
    return {e: v for e, v in d.items() if v}
def lsum(terms_fn, j, step):                      # sum_N tail(N) Omega'(step*N + j)
    s = [0]*LQ
    for N in range(0, LQ + abs(j) + 2):
        o = Omp(step*N + j)
        if not o: continue
        if min(o) >= LQ: break
        t = terms_fn(N)
        for e, v in o.items():
            if e < LQ:
                for i in range(LQ - e): s[i + e] += v*t[i]
    return s
T1 = {}; T2 = {}
def tail1(N):
    if N not in T1: T1[N] = lq_tail(N + 1)
    return T1[N]
def tail2(N):
    if N not in T2: T2[N] = lq_tail(2*N + 2, 2)
    return T2[N]
Ap = {}; Ac = {}
def A1(j):                                         # A'_j (v195)
    if j not in Ap: Ap[j] = lsum(tail1, j, 1)
    return Ap[j]
def A2(j):                                         # A_j (v196)
    if j not in Ac: Ac[j] = lsum(tail2, j, 2)
    return Ac[j]
# ---------- 1. Lemma P210
mQ = lq_tail(1); mQ = None
mQinf = [1] + [0]*(LQ - 1); e = 1
while e < LQ:
    mQinf = [mQinf[i] + (mQinf[i - e] if i >= e else 0) for i in range(LQ)]; e += 1
ok = True
for j in range(-12, 3):
    s = [0]*LQ
    for i in range(0, LQ):
        if j + i >= 1 and j + i > LQ: break
        s = lq_add(s, lq_mul(A1(j + i), lq_inv_poch(i)), (-1)**i)
    ok &= lq_mul(mQinf, s)[:LQ - 30] == A2(j)[:LQ - 30]
report(f'1. Lemma P210: A_j = (-Q)_inf sum_i (-1)^i A\'_(j+i)/(Q)_i, -12 <= j <= 2, below Q^{LQ - 30}', ok)
# ---------- helpers in s
def from_q_list(lst, shift_q=0, lim=None):          # integer Q-series list times Q^shift_q, as an s-series
    lim = SB if lim is None else lim
    c = [0]*lim
    for i, v in enumerate(lst):
        e = 2*(i + shift_q)
        if 0 <= e < lim: c[e] += v
        elif e < 0 and v: raise ValueError('negative order')
    return fmpq_poly(c)
def V_s(kap, lim=None):                            # V_{-kap} = 1/2 Q^{kap} A_{-kap}, as an s-series
    return from_q_list(A2(-kap), kap, lim)*fmpq(1, 2)
def frac_s(d, lim=None):                           # dict Q-exponent (Fraction, multiple of 1/2) -> coef, as an s-series
    lim = SB if lim is None else lim
    c = {}
    for e, v in d.items():
        e2 = 2*Fr(e); assert e2.denominator == 1 and e2 >= 0, e
        if e2 < lim: c[int(e2)] = c.get(int(e2), 0) + v
    return fmpq_poly([fmpq(Fr(c.get(i, 0)).numerator, Fr(c.get(i, 0)).denominator) for i in range(max(c) + 1)]) if c else fmpq_poly(0)
def cone2(p, P, al, be, E):                         # N^-_{(al,be)} for (p, P), exponents as Fractions, weight 1/2 on |X| = |Y|
    out = {}
    Ymax = int((4*p*P*(E + 2))**0.5) + 4*P + 10
    for nu in range(-Ymax//(2*P) - 2, Ymax//(2*P) + 3):
        Y = 2*P*nu + be
        for n in range(-abs(Y)//(2*p) - 2, abs(Y)//(2*p) + 3):
            X_ = 2*p*n + al
            if abs(X_) > abs(Y): continue
            e = Fr(p*Y*Y - P*X_*X_ + P*al*al - p*be*be, 8*p*P)
            if e >= E: continue
            out[e] = out.get(e, 0) + (Fr(1, 2) if abs(X_) == abs(Y) else 1)*(-1)**((n + nu) % 2)
    return {e: v for e, v in out.items() if v}
def bbeta(P, be, m):                               # b_beta(m) as (Fraction exponent, sign) or None
    if (m + 1 - (P - be)//2) % P and (m + 1 + (P - be)//2) % P: return None
    return (Fr(m*(m + 2), 2*P) + Fr((P - 2)**2 - be*be, 8*P), (-1)**(m//P))
# ---------- 2. Lemma P211
ok = True; cnt = 0
for k in range(1, 5):
    P = 2*k + 1; p = P + 1
    for l in range(1, k + 1):
        be = 2*k + 1 - 2*l
        for j in range(0, k + 1):
            al = P - 1 - 2*j
            lhs = {e + Fr(j, 2): v for e, v in cone2(p, P, al, be, B + 2).items()}
            rhs = {}
            for a in range(0, 4*B + 10):
                for b in range(0, 2*B + 10):
                    n = a + b + 1; base = Fr(a*b + b*(b + 1)//2) + Fr(n, 2)
                    if base > B + 5: break
                    for m, sg in ((n + j, 1), (n - j - 2, -1)):
                        bb = bbeta(P, be, m)
                        if bb is None: continue
                        e = base + bb[0]
                        if e < B: rhs[e] = rhs.get(e, 0) + sg*bb[1]
            rhs = {e: v for e, v in rhs.items() if v}
            lt = {e: v for e, v in lhs.items() if e < B}
            ok &= lt == rhs; cnt += 1
report(f'2. Lemma P211: Q^(j/2) N^-_(alpha,beta) = the double sum with b_beta, k <= 4, all l, 0 <= j <= k ({cnt} cases), below Q^{B}', ok)
# ---------- 3. Observation M79: CT[Theta E H_kappa L~(sz)] in s, as dicts z-exponent -> s-series
S3 = 2*30                                          # below Q^30 = s^60
def zadd(A, Bd, c=1):
    out = dict(A)
    for k_, v in Bd.items(): out[k_] = out.get(k_, fmpq_poly(0)) + c*v
    return out
def zmul(A, Bd, lim=S3):
    out = {}
    for i, a in A.items():
        for j, b in Bd.items():
            t = tr(a*b, lim)
            if t != 0: out[i + j] = out.get(i + j, fmpq_poly(0)) + t
    return out
# Theta(z) = (1 - z^-2) sum_k (-1)^k Q^{k(k-1)/2} z^{2k}  (Jacobi, with (Q)_inf (x)_inf (Q/x)_inf, x = z^2)
Th = {}
for kk in range(-12, 13):
    e = kk*(kk - 1)                                 # s-exponent of Q^{k(k-1)/2}
    if e < S3:
        for dz, sg in ((2*kk, 1), (2*kk - 2, -1)):
            Th[dz] = Th.get(dz, fmpq_poly(0)) + sg*(-1)**(kk % 2)*smono(e)
# E(z) = 1/((sz)_inf (s/z)_inf) = sum_{i,j} s^{i+j} z^{i-j}/((Q)_i (Q)_j)
Ez = {}
for i in range(0, S3):
    for j in range(0, S3 - i):
        Ez[i - j] = Ez.get(i - j, fmpq_poly(0)) + tr(smono(i + j)*tr(iq(i, S3)*iq(j, S3), S3), S3)
ThE = zmul(Th, Ez)
gt = lambda n: sum((smono(b*(2*n - 1 - b)) for b in range(n)), fmpq_poly(0))      # gamma~_n in s (Q^{b(2n-1-b)/2})
Lt = {n: tr(gt(n)*smono(n), S3) for n in range(1, S3)}                              # L~(sz): coefficient of z^n
def Hk(kap): return {kap - 2*m: dQ(gb(kap, m), S3) for m in range(kap + 1)}
def ytilde(kap):                                   # Q^{kap/2} CT[Theta E H_kap L~(sz)]
    HL = zmul(Hk(kap), Lt)
    tot = fmpq_poly(0)
    for e, v in HL.items():
        if -e in ThE: tot += tr(ThE[-e]*v, S3)
    return tr(smono(kap)*tot, S3)
yt = {}
ok = True
for kap in range(0, 13):
    yt[kap] = ytilde(kap)
    ok &= tr(V_s(kap, S3) + yt[kap]*fmpq(1, 2), S3 - 4) == 0
report(f'3. Observation M79: V_(-kappa) = -1/2 y~_kappa, 0 <= kappa <= 12, below s^{S3 - 4}', ok)
okR = all(tr(yt[k_ + 2] - (smono(4) + smono(2*k_ + 4))*yt[k_] - 2*smono(2*k_ + 4), S3 - 4) == 0 for k_ in range(0, 11))
report('4. Corollary 59 (R): y~_(k+2) = (Q^2 + Q^(k+2)) y~_k + 2 Q^(k+2), k <= 10', okR)
# (H): N^-_(2,1) = sigma*(Q^2), N^-_(0,1) = sigma(-Q) for (p, P) = (4, 3)
sig_star2 = [0]*LQ                                 # sigma*(Q^2) = -2 sum Q^{2n+2} (Q^4;Q^4)_n
for n in range(0, LQ):
    if 2*n + 2 >= LQ: break
    t = [1] + [0]*(LQ - 1)
    for i in range(n):
        e = 4 + 4*i
        t = [t[x] - (t[x - e] if x >= e else 0) for x in range(LQ)]
    for x in range(LQ - 2*n - 2): sig_star2[x + 2*n + 2] -= 2*t[x]
sig = [1] + [0]*(LQ - 1)                           # sigma(Q) = 1 + sum (-1)^n Q^{n+1}(Q)_n
for n in range(0, LQ - 1):
    t = [1] + [0]*(LQ - 1)
    for i in range(1, n + 1): t = [t[x] - (t[x - i] if x >= i else 0) for x in range(LQ)]
    for x in range(LQ - n - 1): sig[x + n + 1] += (-1)**n*t[x]
sigm = [(-1)**i*c for i, c in enumerate(sig)]
c21 = cone2(4, 3, 2, 1, 100); c01 = cone2(4, 3, 0, 1, 100)
okH = all(c21.get(Fr(i), 0) == sig_star2[i] for i in range(100)) and all(c01.get(Fr(i), 0) == sigm[i] for i in range(100))
report('4. Corollary 59 (H): N^-_(2,1) = sigma*(Q^2), N^-_(0,1) = sigma(-Q) for (4, 3), below Q^100', okH)
# ---------- 5. Theorem 208 from the definitions
KAP = SB + 6
Vs = {kap: V_s(kap) for kap in range(0, KAP)}
def frakN_V(k, r, rho):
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
        pp_ = frac_s({e + Fr(sh, 2): v for e, v in d.items()}, SB + sh)
        term = tr(tr(pp_*Vs[kap], SB + sh)*iq(kap, SB + sh), SB + sh)
        c = term.coeffs()
        assert all(c[i] == 0 for i in range(min(sh, len(c))))
        acc += fmpq_poly(c[sh:]) if len(c) > sh else fmpq_poly(0)
    return tr(acc)
ok = True; cnt = 0
for k in range(1, 5):
    P = 2*k + 1; p = P + 1
    FN = {(r, rho): frakN_V(k, r, rho) for r in range(1, k + 2) for rho in range(1, k + 1)}
    for l in range(1, k + 1):
        be = P - 2*l
        Cl = {rho: tr(frac_s({Fr(e) + Fr((l - rho)**2 + l - 1, 2): (-1)**((l - rho) % 2)*v for e, v in Nk(k, rho, 2*l, B + 5).items()})*iq(SB)) for rho in range(1, k + 1)}
        for r in range(1, k + 2):
            lhs = tr(sum((tr(Cl[rho]*FN[(r, rho)]) for rho in range(1, k + 1)), fmpq_poly(0)))
            cn = cone2(p, P, 2*k + 2 - 2*r, be, B + 2)
            rhs = tr(frac_s({e + Fr(r - 1, 2): -Fr(1, 2)*v for e, v in cn.items()}))
            cut = SB - k - 4
            ok &= tr(lhs - rhs, cut) == 0; cnt += 1
report(f'5. Theorem 208: sum_rho C N_(r,rho)[V] = -1/2 Q^((r-1)/2) N^-_(2k+2-2r, beta), k <= 4, all l, r ({cnt} identities), V from the definition, below about Q^{B - 4}', ok)
print('ALL OK' if ok_all else 'SOME FAILED')
