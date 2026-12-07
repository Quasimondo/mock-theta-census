"""Independent check of addendum v169, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from schur_c.py.
  1. det M = -1 and trace M = -1 exactly in Q(zeta_N) (zeta = x^h modulo the cyclotomic polynomial) for the 173 primitive roots
     of even order N <= 40; numerically M v = v/phi for v = (Lambda_0, Lambda_2), v from its definition.
  2. Observation M46 and Schur's theorem (1917; statement as quoted by Bowman and Mc Laughlin, arXiv:math/0107043, (1.1)):
     for 5 \\nmid N, K(zeta) = lam zeta^((1 - lam sigma N)/5) K(lam), lam = (N/5), sigma = N mod 5, K(1) = phi, K(-1) = 1/phi;
     checked: rho(zeta) = Lambda_2/Lambda_0 = -1/K(zeta), with K(zeta) both from Schur's formula and from the continued fraction
     evaluated directly (depth 4000); hence |rho| = phi^(-(N/5)) and rho phi^((N/5)) an N-th root of unity. Theorem 162 (iii)
     numerically: the eigenvector of M(conj zeta) for -phi has ratio -1/rho. For 5 | N: M triangular, Lambda_2 = 0 for
     h = +-1 mod 5, Lambda_0 = 0 for h = +-2 mod 5.
  3. Corollary 36: the identity F_C(d, e) = sum_m q^(m(m+d)/2) (-q)_m Phi(e + 2m) as series; at zeta = -1 the table of §3 from
     the double sums (F_C/E, t = 0.004, 0.002, 0.001) and the limits Lambda_0, Lambda_2, Lambda_4; at zeta = i the constant for
     d262 from the double sum (mpmath).
  4. Theorem 163: the table of §4 at q = e^{-t} from the double sums (all terms positive, double precision), the limit 2 phi/sqrt 5;
     Li2(-1/phi) = -pi^2/15 + log^2(phi)/2; the maximum of k at log phi is pi^2/60.
"""
import math, cmath, json
import numpy as np
from flint import fmpq_poly, fmpz_poly
from mpmath import mp, mpf, mpc, polylog, log as mlog, sqrt as msqrt, pi as mpi, exp as mexp
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
def legendre5(n): return {1: 1, 4: 1, 2: -1, 3: -1}[n % 5]
roots = [(h, N) for N in range(2, 41, 2) for h in range(1, N) if math.gcd(h, N) == 1]
def Lam(z, N, e):
    x = PHI**(-1/N); s = 0; den = 1
    for c in range(N):
        if c: den *= 1 + z*x*z**(c - 1)
        s += z**(c*c + e*c//2)*x**(2*c + e/2)/den
    return s
def Mnum(z, N):
    M = np.eye(2, dtype=complex)
    for k in range(N): M = np.array([[0, 1], [z**(-(k + 1)), z**(-(k + 1))]])@M
    return M
# 1. exact det and trace
ok = len(roots) == 173
for h, N in roots:
    cyc = fmpq_poly(fmpz_poly.cyclotomic(N).coeffs())
    def red(p): return p % cyc
    z = red(fmpq_poly([0]*h + [1])); zinv = red(fmpq_poly([0]*((N - h) % N) + [1]))
    A = [[fmpq_poly([1]), fmpq_poly(0)], [fmpq_poly(0), fmpq_poly([1])]]
    zp = fmpq_poly([1])
    for k in range(N):
        zp = red(zp*zinv)                                  # zeta^{-(k+1)}
        A = [[A[1][0], A[1][1]], [red(zp*(A[0][0] + A[1][0])), red(zp*(A[0][1] + A[1][1]))]]
    det = red(A[0][0]*A[1][1] - A[0][1]*A[1][0]); trc = red(A[0][0] + A[1][1])
    ok &= det == fmpq_poly([-1]) and trc == fmpq_poly([-1])
okv = True
for h, N in roots:
    z = cmath.exp(2j*math.pi*h/N); v = np.array([Lam(z, N, 0), Lam(z, N, 2)])
    okv &= np.linalg.norm(Mnum(z, N)@v - v/PHI) < 1e-9*np.linalg.norm(v) and np.linalg.norm(v) > 0.1
report(f'1. Lemma P163: det M = -1, trace M = -1 exactly in Q(zeta_N) for all {len(roots)} roots; M v = v/phi numerically', ok and okv)
# 2. Schur
def K_cf(z, depth=4000):
    u = 1.0 + 0j
    for k in range(depth, 0, -1): u = 1 + z**k/u
    return u
ok = True; okcf = True; ok3 = True; ok5 = True; cnt = 0
for h, N in roots:
    z = cmath.exp(2j*math.pi*h/N); L0, L2 = Lam(z, N, 0), Lam(z, N, 2)
    if N % 5:
        lam = legendre5(N); sig = N % 5; ex = (1 - lam*sig*N)
        assert ex % 5 == 0
        Ks = lam*z**(ex//5)*(PHI if lam == 1 else 1/PHI)
        rho = L2/L0
        ok &= abs(rho + 1/Ks) < 1e-9 and abs(abs(rho) - PHI**(-lam)) < 1e-9 and abs((rho*PHI**lam)**N - 1) < 1e-8
        okcf &= abs(K_cf(z) - Ks) < 1e-9
        w, V = np.linalg.eig(Mnum(z.conjugate(), N)); j = int(np.argmin(abs(w + PHI)))
        ok3 &= abs(w[j] + PHI) < 1e-9 and abs(V[1, j]/V[0, j] + 1/rho) < 1e-8
        cnt += 1
    else:
        M = Mnum(z, N); hm = h % 5
        tri = abs(M[1, 0]) < 1e-9 if hm in (1, 4) else abs(M[0, 1]) < 1e-9
        zero = abs(L2) < 1e-9 and abs(L0) > 1e-3 if hm in (1, 4) else abs(L0) < 1e-9 and abs(L2) > 1e-3
        ok5 &= tri and zero
report(f'2. Schur: rho(zeta) = -1/K(zeta) with K from Schur\'s formula at all {cnt} roots with 5 not dividing N; so |rho| = phi^(-(N/5)) and rho phi^((N/5)) is an N-th root of unity (Observation M46 (a))', ok)
report('   the continued fraction K(zeta) evaluated directly (depth 4000) equals Schur\'s value at the same roots', okcf)
report('   Theorem 162 (iii) numerically: the eigenvector of M(conj zeta) for -phi has the ratio -1/rho', ok3)
report(f'   M46 (b), {len(roots) - cnt} roots with 5 | N: M triangular, Lambda_2 = 0 for h = +-1 mod 5, Lambda_0 = 0 for h = +-2 mod 5', ok5 and len(roots) - cnt == 36)
# 3. Corollary 36
P = 160; OFF = 0
def tr(p, n=P): c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
def mono(e): return fmpz_poly([0]*e + [1]) if e < P else fmpz_poly(0)
def inv(p):
    c = p.coeffs(); out = [0]*P; out[0] = 1
    for k in range(1, P): out[k] = -sum(c[i]*out[k - i] for i in range(1, min(k, len(c) - 1) + 1))
    return fmpz_poly(out)
MM = 40
mq = [fmpz_poly([1])]
for m in range(1, MM + 1): mq.append(tr(mq[-1]*(1 + mono(m))))
imq = [inv(p) for p in mq]
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
ok = True
for i, d, e in ((262, 1, 0), (290, 1, 2), (319, 1, 4), (349, 3, 0), (379, 3, 2), (407, 3, 4)):
    x = C[i]; ok &= (x['a'], x['b'], x['c'], x['s1'], x['s2'], x['f1'], x['f2'], x['cp'], x['d'], x['e']) == (1, 1, 2, 1, 1, '(-q)', '1/(-q)', '', d, e)
    F = sum((tr(mono((m*m + 2*m*n + 2*n*n + d*m + e*n)//2)*tr(mq[m]*imq[n])) for m in range(MM) for n in range(MM) if (m*m + 2*m*n + 2*n*n + d*m + e*n)//2 < P), fmpz_poly(0))
    Phi = lambda ee: sum((tr(mono(n*n + ee*n//2)*imq[n]) for n in range(MM) if n*n + ee*n//2 < P), fmpz_poly(0))
    S = sum((tr(mono(m*(m + d)//2)*tr(mq[m]*Phi(e + 2*m))) for m in range(MM) if m*(m + d)//2 < P), fmpz_poly(0))
    ok &= F == S
report(f'3. Corollary 36: F_C(d, e) = sum_m q^(m(m+d)/2) (-q)_m Phi(e + 2m) below q^{P} for the six census members (ids checked)', ok)
mp.dps = 50
def FC_over_E(t, d, e, zq):                                  # zq = -1 or 1j; q = zq e^{-t}; mpmath
    N = 2 if zq == -1 else 4
    qp = lambda k: (zq**(k % N))*mexp(-mpf(t)*k)
    MX = int(math.sqrt(2*120/t)) + 20
    mq_ = [mpc(1)]
    for j in range(1, MX + 1): mq_.append(mq_[-1]*(1 + qp(j)))
    s = mpc(0)
    for m in range(MX):
        for n in range(MX):
            E2 = m*m + 2*m*n + 2*n*n + d*m + e*n
            if t*E2/2 > 120: break
            s += qp(E2//2)*mq_[m]/mq_[n]
    Ev = sum((qp(n*n)/mq_[n] for n in range(0, MX, N)), mpc(0))
    return complex(s/Ev)
tab = {(1, 0): (-1.8926, -1.8913, -1.8907), (1, 2): (3.0499, 3.0540, 3.0561), (1, 4): (-1.1768, -1.1725, -1.1703),
       (3, 0): (-1.8687, -1.8792, -1.8846), (3, 2): (3.0409, 3.0494, 3.0537), (3, 4): (-1.1620, -1.1650, -1.1665)}
ok = True; worst = 0
for (d, e), vals in tab.items():
    got = [FC_over_E(t, d, e, -1).real for t in (0.004, 0.002, 0.001)]
    ok &= all(abs(a - b) < 1.5e-4 for a, b in zip(got, vals))
    ex = got[2] + (got[2] - got[1]) + ((got[2] - got[1]) - (got[1] - got[0]))/3   # two Richardson steps (linear, then quadratic)
    v1 = [2*got[1] - got[0], 2*got[2] - got[1]]; ex = (4*v1[1] - v1[0])/3
    worst = max(worst, abs(ex - Lam(-1, 2, e))/abs(Lam(-1, 2, e)))
report(f'   at zeta = -1: the table of §3 to the printed digits (t = 0.004, 0.002, 0.001), extrapolated to Lambda_e(-1) within {worst:.1e}; the limits / Lambda_0 are 1, -phi, 1/phi',
       ok and worst < 2e-4 and abs(Lam(-1, 2, 2)/Lam(-1, 2, 0) + PHI) < 1e-12 and abs(Lam(-1, 2, 4)/Lam(-1, 2, 0) - 1/PHI) < 1e-12)
z = 1j; Mh = 2
const = sum(z**(m*(m + 1)//2)*np.prod([1 + z**k for k in range(1, m + 1)])*Lam(z, 4, 0 + 2*m) for m in range(Mh))
vals = [FC_over_E(t, 1, 0, 1j) for t in (0.004, 0.002, 0.001)]
v1 = [2*vals[1] - vals[0], 2*vals[2] - vals[1]]; ex = (4*v1[1] - v1[0])/3
report(f'   at zeta = i: d262 = F_C(1, 0) over E extrapolated {ex:.5f} against the constant of Corollary 36 {const:.5f}', abs(ex - const)/abs(const) < 1e-3)
# 4. Theorem 163
mpv = abs(polylog(2, -1/((1 + msqrt(5))/2)) - (-mpi**2/15 + mlog((1 + msqrt(5))/2)**2/2))
kmax = max((lambda u: -u*u/2 + polylog(2, -mp.e**(-u)) + mpi**2/12)(mpf(j)/4000) for j in range(1, 8000))
tab4 = {0.02: (0.2119, 0.2026, 1.44659, 1.43403, 1.42192, 1.45593, 1.44303, 1.43060), 0.01: (0.1916, 0.1869, 1.44691, 1.44053, 1.43428, 1.45159, 1.44513, 1.43878),
        0.005: (0.1798, 0.1774, 1.44706, 1.44385, 1.44067, 1.44940, 1.44617, 1.44297), 0.0025: (0.1730, 0.1718, 1.44714, 1.44553, 1.44392, 1.44831, 1.44669, 1.44508)}
ok = mpv < 1e-30 and abs(kmax - mpi**2/60) < 1e-7
rat = {}
for t, row in tab4.items():
    q = math.exp(-t); MX = int(3/t) + 50                          # (-q)_m grows like e^{pi^2/(12t)}: the terms die off only past mt = 1.3
    lmq = np.concatenate([[0.0], np.cumsum(np.log1p(q**np.arange(1, MX + 1))) ])           # log (-q)_m
    m = np.arange(MX)[:, None]; n = np.arange(MX)[None, :]
    psi = {d: math.fsum(np.exp(-t*(np.arange(MX)*(np.arange(MX) + d))/2 + lmq[:MX])) for d in (1, 3)}
    got = [t*math.log(psi[1]), t*math.log(psi[3])]
    for d in (1, 3):
        for e in (0, 2, 4):
            Ex = (m*m + 2*m*n + 2*n*n + d*m + e*n)/2
            F = np.exp(-t*Ex + lmq[:MX][:, None] - lmq[:MX][None, :]).sum()
            got.append(F/psi[d]); rat.setdefault((d, e), []).append(F/psi[d])
    ok &= all(abs(a - b) < 6e-5 for a, b in zip(got, row))
lim = 2*PHI/5**0.5; worst = 0
for k_, v in rat.items():
    v1 = [2*v[j + 1] - v[j] for j in range(3)]; v2 = [(4*v1[j + 1] - v1[j])/3 for j in range(2)]; v3 = (8*v2[1] - v2[0])/7
    worst = max(worst, abs(v3 - lim))
report(f'4. Theorem 163: the table of §4 from the double sums at q = e^(-t); the six ratios extrapolate to 2 phi/sqrt 5 = {lim:.5f} within {worst:.1e}; Li2(-1/phi) = -pi^2/15 + log^2(phi)/2; max k = pi^2/60', ok and worst < 3e-5)
print('ALL OK' if ok_all else 'SOME FAILED')
