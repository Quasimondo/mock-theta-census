"""Independent check of addendum v156, Claude Opus 5.5, 6 Dec 2026. Own code from the text; nothing from theta.py.
The helpers (Gaussian binomials, Y_kappa, series in s) are those of my check of v151.
  A. The Laurent coefficients xi_d of N/Theta'' as a function (trapezoid rule on |z| = 1, nodes off +-1, 40 digits) against
     the formal series of the definition, sum_kappa Y_kappa(1, rho) H_kappa / (Q)_kappa (kappa < 70), at Q = 0.3, 0.15:
     this is the identification that v151 left open and that v156 replaces by the formal argument.
  B. Theorem 150 (relation, symmetry, parity) on the coefficients of A; k = 1. Control: a wrong power.
  C. Exactly: Lemma P149 (ii) (N(+-s^m) = 0), (R N), (R Theta); Theorem 150 from the definition at low order;
     Corollary 30 (d) for the polynomials Y_kappa(r, rho) from their definition, C from the exact xi_d0.
Not checked by a script: Lemma P149 (i), (iii) and Lemma P150 (the divisions), which were read; their content enters through A.
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq, fmpz_poly
SB = 60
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

# ================================================================= v156
from mpmath import mp, mpf, mpc, exp, pi as mpi
mp.dps = 40
def Neval(k, rho, z, Q, J=25):
    return sum(Q**((k + 1)*j*j - rho*j)*(z**(rho - 1 - 2*(k + 1)*j) - z**(-rho - 1 + 2*(k + 1)*j)) for j in range(-J, J + 1))
def Th2eval(z, Q, J=40):
    return sum((-1)**c*Q**(c*(c + 1)//2)*z**(2*c) for c in range(-J, J + 1))
def gbnum(n, m, Q):
    if m < 0 or m > n: return mpf(0)
    out = mpf(1)
    for i in range(m): out *= (1 - Q**(n - i))/(1 - Q**(i + 1))
    return out
def qpn(n, Q):
    out = mpf(1)
    for i in range(1, n + 1): out *= 1 - Q**i
    return out
def Yeval(k, kap, r, rho, Q):
    return sum(v*Q**e for e, v in Ypoly(k, kap, r, rho).items())

# A. Laurent coefficients of N/Theta'' by the trapezoid rule on |z| = 1, nodes off z = +-1
MN = 160
def xi_fft(k, rho, Q, dmax):
    zs = [exp(2j*mpi*(m + mpf(1)/2)/MN) for m in range(MN)]
    vals = [Neval(k, rho, z, Q)/Th2eval(z, Q) for z in zs]
    return {d: sum(v*z**(-d) for v, z in zip(vals, zs))/MN for d in range(-dmax, dmax + 1)}
# B. from the definition: xi_d = sum_kappa Y_kappa(1, rho) [kappa; (kappa - d)/2] / (Q)_kappa
KAPN = 70
def xi_def(k, rho, Q, dmax):
    Ys = {kap: Yeval(k, kap, 1, rho, Q) for kap in range(KAPN)}
    out = {}
    for d in range(-dmax, dmax + 1):
        out[d] = sum(Ys[kap]*gbnum(kap, (kap - d)//2, Q)/qpn(kap, Q) for kap in range(abs(d), KAPN) if (kap - d) % 2 == 0)
    return out
ok_id = True; ok_rel = True; ok_sym = True; ok_par = True; cnt = 0; worst = mpf(0)
for Qn in (mpf('0.3'), mpf('0.15')):
    for k in range(1, 6):
        for rho in range(1, k + 1):
            dm = 3*(k - 1) + 4
            A = xi_fft(k, rho, Qn, max(dm + 2*(k - 1), 6))
            B = xi_def(k, rho, Qn, 6)
            for d in range(-6, 7):
                err = abs(A[d] - B[d]); worst = max(worst, err); ok_id &= err < mpf(10)**-12
            for d in range(-dm, dm + 1):
                ok_rel &= abs(A[d + 2*(k - 1)] - Qn**(d + k - 1)*A[d]) < mpf(10)**-30; cnt += 1
                ok_sym &= abs(A[d] - A[-d]) < mpf(10)**-30
                if (d - rho + 1) % 2: ok_par &= abs(A[d]) < mpf(10)**-30
report(f'A = B: the formal series of the definition (kappa < {KAPN}) equals the Laurent expansion of N/Theta\'\' (quadrature, {MN} nodes), k <= 5, |d| <= 6, Q = 0.3, 0.15 (max diff {mp.nstr(worst, 3)})', ok_id)
report(f'Theorem 150: xi_(d+2(k-1)) = Q^(d+k-1) xi_d from the quadrature, k <= 5, all rho, |d| <= 3(k-1)+4: {cnt} cases, to 1e-30', ok_rel)
report('Theorem 150: xi_-d = xi_d, and xi_d = 0 unless d = rho - 1 mod 2', ok_sym and ok_par)
# k = 1: X = 1
A = xi_fft(1, 1, mpf('0.3'), 4)
report('k = 1: X_(1,1) = 1', abs(A[0] - 1) < mpf(10)**-30 and all(abs(A[d]) < mpf(10)**-30 for d in A if d))
# control: the relation with Q^(d+k) instead fails
A = xi_fft(3, 1, mpf('0.3'), 8)
report('  control: with Q^(d+k) in place of Q^(d+k-1) it fails', abs(A[4] - mpf('0.3')**(0 + 3)*A[0]) > mpf(10)**-6)

# C. exact (series in s): Lemma P149 (ii), (R Theta), (R N), Theorem 150 from the definition at low order, Corollary 30 (d)
QX = 14                                                   # exact orders below Q^QX
def Nexact_at(k, rho, m, sign, E):                        # N(sign * s^m) as dict in s-exponent (2*Q-exponent)
    out = {}
    for j in range(-40, 41):
        for e_z, c in ((rho - 1 - 2*(k + 1)*j, 1), (-rho - 1 + 2*(k + 1)*j, -1)):
            e2 = 2*((k + 1)*j*j - rho*j) + m*e_z
            if e2 < E: out[e2] = out.get(e2, 0) + c*(sign**(e_z % 2))
    return {e: v for e, v in out.items() if v}
ok = all(not Nexact_at(k, rho, m, sg, 400) for k in range(1, 13) for rho in range(1, k + 1) for m in range(-4, 5) for sg in (1, -1))
report('Lemma P149 (ii): N(+-s^m) = 0 exactly below Q^200, k <= 12, every rho, |m| <= 4', ok)
def Ncoef(k, rho, d):                                     # coefficient of z^d in N, dict in Q
    out = {}
    for j in range(-60, 61):
        if rho - 1 - 2*(k + 1)*j == d: e = (k + 1)*j*j - rho*j; out[e] = out.get(e, 0) + 1
        if -rho - 1 + 2*(k + 1)*j == d: e = (k + 1)*j*j - rho*j; out[e] = out.get(e, 0) - 1
    return {e: v for e, v in out.items() if v}
ok = all({e + d + k + 2: v for e, v in Ncoef(k, rho, d).items()} == Ncoef(k, rho, d + 2*(k + 1)) for k in range(1, 13) for rho in range(1, k + 1) for d in range(-40, 41))
ok &= all((c*(c + 1)//2 + c) == ((c + 2)*(c + 3)//2 - (c + 2) - 1) for c in range(-50, 51))
report('(R N): N_(d+2(k+1)) = Q^(d+k+2) N_d, k <= 12, |d| <= 40; (R Theta) for |c| <= 50', ok)

def xi_exact(k, rho, d, E):                                # coefficient of z^d of X_(1,rho), dict in Q, below Q^E; kappa up to where ord Y > E
    acc = fmpq_poly(0); SBl = 2*E
    for kap in range(abs(d), 2*E + 5*k + 6):
        if (kap - d) % 2: continue
        y = Ypoly(k, kap, 1, rho)
        if not y: continue
        mn = min(y); sh = -2*mn if mn < 0 else 0
        g = gb(kap, (kap - d)//2)
        p = tr(tr(dQ({e - mn: v for e, v in y.items()}, lim=SBl + sh + 2)*dQ(g, lim=SBl + sh + 2), SBl + sh + 2)*inv(Qp(kap, SBl + sh + 2), SBl + sh + 2), SBl + sh + 2)
        c = p.coeffs()
        # multiply back Q^mn: shift by 2*mn in s
        full = {}
        for i_, v in enumerate(c):
            if v and i_ + 2*mn < SBl: full[i_ + 2*mn] = full.get(i_ + 2*mn, 0) + v
        for e, v in full.items():
            assert e >= 0 or v == 0
            acc += fmpq_poly([0]*e + [v]) if e >= 0 else 0
    return tr(acc, SBl)
ok = True; cnt = 0
for k in range(2, 5):
    for rho in range(1, k + 1):
        for d in range(-2, 3):
            hi = xi_exact(k, rho, d + 2*(k - 1), QX); lo = xi_exact(k, rho, d, QX); e = d + k - 1
            if e >= 0: ok &= tr(hi, 2*QX) == tr(smono(2*e)*lo, 2*QX)
            else: ok &= tr(lo, 2*QX) == tr(smono(-2*e)*hi, 2*QX)          # Q^(-e) xi_(d+2(k-1)) = xi_d
            cnt += 1
report(f'Theorem 150 exactly from the definition below Q^{QX}: k = 2..4, every rho, |d| <= 2 ({cnt} cases)', ok)
# Corollary 30 (d)
ok = True; cnt = 0; eq = 0
for k in range(2, 6):
    for rho in range(1, k + 1):
        C = None
        for d0 in range(0, 2*k - 2):
            x = xi_exact(k, rho, d0, QX)
            if x != 0:
                o = Fr(min(i for i, v in enumerate(x.coeffs()) if v), 2)
                c = Fr(d0*d0, 4*(k - 1)) - o; C = c if C is None else max(C, c)
        for r in range(1, k + 2):
            for kap in range(r - 1, 41):
                y = Ypoly(k, kap, r, rho)
                if not y: continue
                bound = Fr((kap - r + 1)**2, 4*(k - 1)) - C
                ok &= min(y) >= bound; cnt += 1; eq += min(y) == bound
report(f'Corollary 30 (d): ord Y_kappa(r, rho) >= (kappa - r + 1)^2/(4(k-1)) - C, 2 <= k <= 5, r <= k+1, kappa <= 40 ({cnt} polynomials, equality in {eq})', ok)
print('ALL OK' if ok_all else 'SOME FAILED')
