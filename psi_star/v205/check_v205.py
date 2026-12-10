"""Independent check of addendum v205 (Claude Opus, 10 Dec 2026). Own code; nothing from hom.py. The constant terms h_kappa from their
definition are those of my psi_star/v203/check_v203.py (its part 5, exec'd); the row sums use X_L, the numerators N^(k), C_{l,rho}
and b_beta of my psi_star/v198/check_v198.py (exec'd segments, in a namespace of their own). Exact series in s = Q^{1/2}.
 1. Lemma P226: coefficients of t^N z^e, N <= 8, at ten rational beta (so as polynomials in beta), below Q^37, the left side
    through the q-binomial theorem.
 2. Lebesgue's identity for a = -Q^kappa (kappa <= 12) and a = 2, -3, 5, 1/7.
 3. (O): CT[Theta H_kappa H_lambda] = 2 (Q)_kappa delta, kappa, lambda <= 6.
 4. Theorem 215: h_kappa from the definition against the closed form, kappa <= 8; the special forms of h_0, h_1, h_2m, h_2m+1
    (m <= 10) from the closed form; the recurrence.
 5. Corollary 68 for k <= 3, every l and r = -1 ... k + 2, with h from the closed form (checked in 4 for kappa <= 8)."""
import os
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, '..', 'v203', 'check_v203.py')).read()
part5 = src.split('# ---------- 5. the constant terms h_kappa, series in s')[1].split('cut = S - 12')[0]
from flint import fmpq_poly, fmpq
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
exec(part5)
cut = S - 12
def pinfs(c, e, base):                                  # prod_{i>=0} (1 - c Q^{e + base i}) in s
    r = fmpq_poly([1]); i = 0
    while 2*(e + base*i) < S:
        r = tr(r*(fmpq_poly([1]) - smono(2*(e + base*i), c))); i += 1
    return r
def pochs(c, e, base, n):
    r = fmpq_poly([1])
    for i in range(n): r = tr(r*(fmpq_poly([1]) - (smono(2*(e + base*i), 1)*c if 2*(e + base*i) < S else fmpq_poly(0))))
    return r
# 1. Lemma P226
def as_poly(c): return fmpq_poly([fmpq(c.numerator, c.denominator)]) if isinstance(c, Fr) else fmpq_poly([c])
ok1 = True
for be in [Fr(-1), Fr(2), Fr(3, 5), Fr(-7, 2), Fr(1, 3), Fr(5), Fr(-2, 9), Fr(11, 4), Fr(-3), Fr(7, 6)]:
    bpoch = [fmpq_poly([1])]
    for i in range(12): bpoch.append(tr(bpoch[-1]*(fmpq_poly([1]) - as_poly(be)*smono(2*i))))
    for N in range(0, 9):
        lhs = {}
        for n in range(N + 1):
            m = N - n
            lhs[n - m] = tr(lhs.get(n - m, fmpq_poly(0)) + tr(tr(bpoch[n]*bpoch[m])*tr(iQp[n]*iQp[m])))
        rhs = {}
        for k in range(0, N//2 + 1):
            kap = N - 2*k
            coef = tr(tr(as_poly((-be)**k)*smono(k*(k - 1)))*tr(bpoch[kap + k]*tr(iQp[k]*iQp[kap])))
            for m in range(kap + 1):
                e = kap - 2*m
                rhs[e] = tr(rhs.get(e, fmpq_poly(0)) + tr(coef*gbs(kap, m)))
        ok1 &= all(tr(lhs.get(e, fmpq_poly(0)) - rhs.get(e, fmpq_poly(0))) == 0 for e in set(lhs) | set(rhs))
report('1. Lemma P226, N <= 8, all powers of z, ten values of beta (a polynomial identity in beta of degree <= 8), below Q^37', ok1)
# 2. Lebesgue
def leb(apoly):
    lhs = fmpq_poly(0); ap = fmpq_poly([1])
    for k in range(0, 14):
        if k*(k + 1) >= S: break
        lhs += tr(tr(smono(k*(k + 1))*ap)*iQp[k]); ap = tr(ap*(fmpq_poly([1]) - tr(apoly*smono(2*k))))
    rhs = fmpq_poly([1]); i = 0
    while 2*(1 + 2*i) < S: rhs = tr(rhs*(fmpq_poly([1]) - tr(apoly*smono(2*(1 + 2*i))))); i += 1
    return tr(lhs) == tr(rhs*pinfs(-1, 1, 1))
ok2 = all(leb(smono(2*kap, -1)) for kap in range(0, 13)) and all(leb(as_poly(Fr(a))) for a in (2, -3, 5, Fr(1, 7)))
report('2. Lebesgue: sum Q^{k(k+1)/2} (a)_k/(Q)_k = (aQ;Q^2)_inf (-Q)_inf, a = -Q^kappa (kappa <= 12), 2, -3, 5, 1/7', ok2)
# 3. (O)
def CT(A):
    return A.get(0, fmpq_poly(0))
ok3 = True
for kk in range(7):
    for ll in range(7):
        Hk = {kk - 2*m: gbs(kk, m) for m in range(kk + 1)}; Hl = {ll - 2*m: gbs(ll, m) for m in range(ll + 1)}
        v = tr(CT(zmul(zmul(TH, Hk), Hl)))
        ok3 &= v == (tr(2*Qp(kk)) if kk == ll else fmpq_poly(0))
report('3. (O): CT[Theta H_kappa H_lambda] = 2 (Q)_kappa delta_{kappa lambda}, kappa, lambda <= 6', ok3)
# 4. Theorem 215
def closed(kap): return tr(tr(tr(2*pinfs(1, 2, 2)*smono(2*kap))*pochs(-1, 0, 1, kap))*pinfs(-1, kap + 1, 2))
hs = [h(kap, vartheta) for kap in range(0, 9)]
ok4 = all(tr(hs[k], cut) == tr(closed(k), cut) for k in range(9))
report(f'4. Theorem 215 for kappa <= 8: h from the definition = 2 (Q^2;Q^2) Q^kappa (-1;Q)_kappa (-Q^(kappa+1);Q^2), below Q^{cut//2}', ok4)
mQ = lambda e, base: None
def pinf_negQ():                                        # (-Q; -Q)_inf = prod (1 - (-Q)^i)
    r = fmpq_poly([1])
    for i in range(1, S//2 + 1): r = tr(r*(fmpq_poly([1]) - smono(2*i, (-1)**i)))
    return r
nQ = pinf_negQ(); Q4 = pinfs(1, 4, 4)
ok = closed(0) == tr(2*nQ) and closed(1) == tr(4*smono(2)*Q4)
for m_ in range(1, 11):
    ok &= closed(2*m_) == tr(4*tr(tr(smono(4*m_)*pochs(-1, 2, 2, m_ - 1))*nQ))
    ok &= closed(2*m_ + 1) == tr(4*tr(tr(smono(4*m_ + 2)*pochs(-1, 1, 2, m_))*Q4))
ok &= all(closed(k + 2) == tr((smono(4) + smono(2*k + 4))*closed(k)) for k in range(0, 30))
report('4. the special forms h0 = 2(-Q;-Q), h1 = 4Q(Q^4;Q^4), h_2m, h_2m+1 (m <= 10), and the recurrence (kappa < 30), from the closed form', ok)
# 5. Corollary 68
ns = {'__file__': os.path.join(HERE, '..', 'v198', 'check_v198.py')}
SRC198 = open(os.path.join(HERE, '..', 'v198', 'check_v198.py')).read()
import sys
cwd_argv = sys.argv
exec('import os, sys' + SRC198.split('import os, sys')[1].split('# ---------- 1. Lemma P210')[0].replace("B = 30", "B = 24"), ns)
exec('# ---------- helpers in s' + SRC198.split('# ---------- helpers in s')[1].split('# ---------- 2. Lemma P211')[0], ns)
exec('def cone2' + SRC198.split('def cone2')[1].split('# ---------- 2. Lemma P211')[0], ns)
sys.argv = cwd_argv
SB = ns['SB']
assert SB <= S
H5 = {kap: closed(kap) for kap in range(0, SB + 8)}
def frakN_h(k, r, rho):
    X_, frac_s, iq, trn = ns['X'], ns['frac_s'], ns['iq'], ns['tr']
    acc = fmpq_poly(0)
    for kap in range(0, SB + 6):
        if (kap - rho - r) % 2: continue
        xx = X_(k, kap, r, rho)
        if not xx: continue
        d = {}
        for e, v in xx.items():
            e2 = Fr(kap*kap - 2*kap - (rho - r)**2, 4) - e
            d[e2] = d.get(e2, 0) + v
        d = {e: v for e, v in d.items() if v}
        if not d: continue
        sh = int(-2*min(d)) if min(d) < 0 else 0
        if 2*kap - sh >= SB + 10: continue
        pp_ = frac_s({e + Fr(sh, 2): v for e, v in d.items()}, SB + sh)
        hk = fmpq_poly(H5[kap].coeffs()[:SB + sh])
        term = trn(trn(pp_*hk, SB + sh)*iq(kap, SB + sh), SB + sh)
        c = term.coeffs()
        assert all(c[i] == 0 for i in range(min(sh, len(c))))
        acc += fmpq_poly(c[sh:]) if len(c) > sh else fmpq_poly(0)
    return trn(acc)
ok5 = True; cnt = 0; nonzero = 0
for k in range(1, 4):
    P = 2*k + 1
    for l in range(1, k + 1):
        be = P - 2*l
        Cl = {rho: ns['tr'](ns['frac_s']({Fr(e) + Fr((l - rho)**2 + l - 1, 2): (-1)**((l - rho) % 2)*v for e, v in ns['Nk'](k, rho, 2*l, ns['B'] + 5).items()})*ns['iq'](SB)) for rho in range(1, k + 1)}
        for r in range(-1, k + 3):
            lhs = ns['tr'](sum((ns['tr'](Cl[rho]*frakN_h(k, r, rho)) for rho in range(1, k + 1)), fmpq_poly(0)))
            rhs = {}
            for n in range(-30, 31):
                for m, sg in ((n + r - 1, 1), (n - r - 1, -1)):
                    bb = ns['bbeta'](P, be, m)
                    if bb is None: continue
                    e = Fr(n*n, 2) + bb[0]
                    if e < SB: rhs[e] = rhs.get(e, 0) + sg*bb[1]
            rp = ns['frac_s']({e: v for e, v in rhs.items() if v}) if any(rhs.values()) else fmpq_poly(0)
            cutr = SB - k - 4
            ok5 &= ns['tr'](lhs - rp, cutr) == 0; cnt += 1; nonzero += ns['tr'](lhs, cutr) != 0
report(f'5. Corollary 68: sum_rho C N_(r,rho)[h] = sum_n Q^(n^2/2)(b_beta(n+r-1) - b_beta(n-r-1)), k <= 3, all l, r = -1 ... k+2 ({cnt} identities, {nonzero} not 0 = 0), below about Q^{(SB - 7)//2}', ok5)
print('ALL OK' if ok_all else 'SOME FAILED')
