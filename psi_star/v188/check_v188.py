"""Independent check of docs/addendum-v188.md (second instance, Claude Opus 5.5, 8 Dec 2026).

Own code; nothing from Fable's fastphi.py, data.py or growth.py, and the values are computed here
(values_d3711_large.json is only compared with them).  Uses my own psi_star/v184/check_v184.py for the
direct double sums and the saddle formulas.

Parts
  1. Own DFT evaluation of phi(e(-1/N)) for d3711 (odd and even form) against the direct double sum;
     the 242 values N = 1200, 1201, 1230, ..., 4801 at 200 digits; comparison with the file.
  2. The joint fit (70 c_k with 56 or 32 d_j) by normal equations in ball arithmetic at 8000 bits:
     residuals, c0 = 2G, c1/c0, d0, d1/d0.
  3. Observation M75: c_{k+1}A/c_k - k, the amplitude 2 pi i X/(2 G_sigma) and u1 (3 and 4 corrections).
  4. Observation M76: the quotients 2 pi i d_j / sum_{i<I} c_i Gamma(j+1/2-i)/A_E^(j+1/2-i).
  5. Observation M77: the constants of the four terms in closed form (saddles at -1/phi and phi, the
     real root of the Weeks cubic, the saddles of volume 0), and the nine-term fits of T3 in six windows.
"""
import sys, math, time, json, collections
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/v184' if '/' in __file__ else '../v184')
import check_v184 as B
from check_v184 import mp, mpf, mpc, mpm, PI, report, CHECKS, functions, phi_exact, G_two, lam_two, two_var_saddles, Hmat, sqrt_eigs
from flint import arb, acb, acb_mat, ctx

T0 = time.time()
HERE = __file__.rsplit('/', 1)[0] if '/' in __file__ else '.'
F = functions(); c3711 = [c for c in F if c['id'] == 3711][0]
a_, b_, c_, d_, e_, s1, s2 = (c3711[k] for k in ('a', 'b', 'c', 'd', 'e', 's1', 's2'))

def tomp(z, n):
    return mpc(mpf(z.real.mid().str(n, radius=False).replace('e', 'E')), mpf(z.imag.mid().str(n, radius=False).replace('e', 'E')))

def phi_dft(N, digits):
    """phi(e(-1/N)) for d3711 by one DFT of length N (own code)."""
    prec = int(0.5*N + 3.4*digits) + 200
    while True:
        ctx.prec = prec
        zs = [acb(1)] + [acb(0, -2*arb.pi()*k/N).exp() for k in range(1, N)]
        z = lambda E: zs[E % N]
        if N % 2:
            P = [acb(1)]
            for k in range(1, N): P.append(P[-1]*(1 + z(k)))
            u = [s1**r*z((a_*r*r + d_*r)//2)/P[r] for r in range(N)]
            w = [s2**s*z((c_*s*s + e_*s)//2)/P[s] for s in range(N)]
            Wd = acb.dft(w)                     # Wd[k] = sum_s w_s e(-ks/N) = sum_s w_s zeta^{ks}
            tot = sum((u[r]*Wd[(b_*r) % N] for r in range(N)), acb(0))
            val = tot/((1 - arb(s1)/2)*(1 - arb(s2)/2))
        else:
            M = N//2
            P = [acb(1)]
            for k in range(1, M): P.append(P[-1]*(1 + z(k)))
            u = [s1**j*z(((a_ - 1)*j*j - (d_ - 1)*j)//2)*P[j - 1] for j in range(1, M + 1)]
            W = [acb(0)]*N
            for j in range(1, M + 1): W[j] = s2**j*z(((c_ - 1)*j*j - (e_ - 1)*j)//2)*P[j - 1]
            Wd = acb.dft(W)
            tot = sum((u[j - 1]*Wd[(b_*j) % N] for j in range(1, M + 1)), acb(0))
            val = 4*tot
        if max(val.real.rad(), val.imag.rad()) < arb(10)**(-digits - 2)*abs(val):
            return tomp(val, digits + 8)
        prec = int(prec*1.4)

print("Part 1. Values")
mp.dps = 80
worst = 0
for N in (5, 6, 41, 42, 301, 300, 601, 600):
    worst = max(worst, abs(phi_dft(N, 60)/phi_exact(c3711, 1, N, digits=60) - 1))
print("     DFT against the direct double sum, N = 5, 6, 41, 42, 300, 301, 600, 601:", mpm.nstr(worst, 2))
report("own DFT evaluation = direct double sum (both forms) to 1e-55", worst < 1e-55)
Ns = sorted([n for k in range(1200, 4801, 30) for n in (k, k + 1)])
print("     N:", len(Ns), "values from", Ns[0], "to", Ns[-1])
mp.dps = 220
vals = {}
t1 = time.time()
for N in Ns: vals[N] = phi_dft(N, 200)
print(f"     242 values with 200 digits in {time.time() - t1:.0f} s")
J = json.load(open(HERE + '/values_d3711_large.json'))
dmax = max(abs(vals[N]/mpc(mpf(J[str(N)][0]), mpf(J[str(N)][1])) - 1) for N in Ns) if isinstance(J[str(Ns[0])], list) else None
if dmax is None:
    k0 = J[str(Ns[0])]; print("     file format:", str(k0)[:80])
else:
    print("     values_d3711_large.json against the own values: largest relative difference", mpm.nstr(dmax, 2))
report("Ns = 1200, 1201, 1230, ..., 4800, 4801 (242 values); the file agrees with the own values to 1e-190",
       len(Ns) == 242 and dmax is not None and dmax < 1e-190)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 2. The joint fit")
mp.dps = 260
B.TWOPI_I = 2j*mp.pi      # check_v184 binds 2 pi i at import (60 digits): rebind at the working precision
sad = [s for s in two_var_saddles(a_, b_, c_, s1, s2) if not s['line']]
for s in sad: s['lam'] = lam_two(a_, b_, c_, s)
lead = [s for s in sad if s['lam'].real > 0.2]
zero = [s for s in sad if abs(s['lam'].real) < mpf(10)**(-200)]
lam = lead[0]['lam']
G = G_two(a_, b_, c_, d_, e_, lead[0])
Gs = [G_two(a_, b_, c_, d_, e_, s) for s in lead]
print("     leading saddles:", len(lead), " lam =", mpm.nstr(lam, 12), " G's equal:", mpm.nstr(abs(Gs[0] - Gs[1]), 2))
# edge: s2 y^3 = 1 + y in the second variable (first bounded) and the same in the first
best = None
for y0 in mpm.polyroots([1, 0, -1, -1], maxsteps=500, extraprec=1000):
    if abs(mpm.im(y0)) < 1e-50: continue
    y = mpm.findroot(lambda t: t**3 - t - 1, y0)
    l = mpm.log(y)
    if mpm.im(l) > 0: l -= 2j*PI
    n = (3*l - mpm.log(1 + y))/(2j*PI)
    lm = 1j/(2*PI)*(3*l**2/2 + mpm.polylog(2, -y) + PI**2/12 - 2j*PI*n*l)
    if best is None or lm.real > best.real: best = lm
lam2 = best
print("     lam2 =", mpm.nstr(lam2, 12))
def fit(J_, prec_bits=8000):
    ctx.prec = prec_bits
    K = 70
    rows = []; rhs = []
    lamA = acb(arb(mpm.nstr(lam.real, 250)), arb(mpm.nstr(lam.imag, 250)))
    dl = lam2 - lam
    dA = acb(arb(mpm.nstr(dl.real, 250)), arb(mpm.nstr(dl.imag, 250)))
    for N in Ns:
        v = acb(arb(mpm.nstr(vals[N].real, 210)), arb(mpm.nstr(vals[N].imag, 210)))
        rhs.append(v/(N*(lamA*N).exp()))
        x = arb(1200)/N
        ee = (dA*N).exp()/arb(N).sqrt()
        rows.append([acb(x**k) for k in range(K)] + [ee*x**j for j in range(J_)])
    # column scaling
    ncol = K + J_
    scale = [arb(max(float(abs(r[j]).mid()) for r in rows)) for j in range(ncol)]
    A = acb_mat([[r[j]/scale[j] for j in range(ncol)] for r in rows])
    bvec = acb_mat([[v] for v in rhs])
    AH = A.conjugate().transpose()
    x = (AH*A).solve(AH*bvec)
    res = A*x - bvec
    resid = max(abs(tomp(res[i, 0], 30)) for i in range(res.nrows()))
    sol = [tomp(x[j, 0]/scale[j], 120) for j in range(ncol)]
    cs = [sol[k]*mpf(1200)**k for k in range(K)]
    ds = [sol[K + j]*mpf(1200)**j for j in range(J_)]
    ctx.prec = 53
    return cs, ds, resid
t1 = time.time()
cs, ds56, r56 = fit(56)
_, ds, r32 = fit(32)
print(f"     residuals: J = 56: {mpm.nstr(r56, 2)}, J = 32: {mpm.nstr(r32, 2)}  [{time.time() - t1:.0f} s]")
mp.dps = 60
d0 = None
D = B.class_data((a_, b_, c_, s1, s2))
tt = B.terms(c3711, 3001, 1, window=1.0)
d0v = sum(v for r, v, k in tt if k[0] == 'edge')/(mpm.sqrt(3001)*mpm.exp(lam2*3001))
print("     c0 =", mpm.nstr(cs[0], 17), " 2G =", mpm.nstr(2*G, 17), " |c0 - 2G| =", mpm.nstr(abs(cs[0] - 2*G), 2))
print("     c1/c0 =", mpm.nstr(cs[1]/cs[0], 13), "  d0 =", mpm.nstr(ds[0], 17), " |d0 - edge constant of v184| =", mpm.nstr(abs(ds[0] - d0v), 2),
      "  d1/d0 =", mpm.nstr(ds[1]/ds[0], 12))
report("residuals 9.5e-157 (J = 56) and 6e-143 (J = 32): both below 1e-140", r56 < 1e-150 and r32 < 1e-140)
report("c0 = 2G to 25 digits, c1/c0 = -0.6011050308030 + 0.0320175851716i",
       abs(cs[0] - 2*G) < 1e-25 and abs(cs[1]/cs[0] - mpc('-0.6011050308030', '0.0320175851716')) < 1e-12)
report("d0 = the constant of the edge term of v184 to 15 digits, d1/d0 = 1.53309887386 - 1.08742610511i",
       abs(ds[0] - d0v) < 1e-15 and abs(ds[1]/ds[0] - mpc('1.53309887386', '-1.08742610511')) < 1e-10)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 3. Observation M75")
mp.dps = 60
lam_s = zero[0]['lam']
Gsig = [G_two(a_, b_, c_, d_, e_, s) for s in zero]
twoGs = sum(Gsig)
A = lam - lam_s - 1j*PI
A = mpc(A.real, (A.imag + PI) % (2*PI) - PI)
print("     volume-0 saddles:", len(zero), " exponents", [mpm.nstr(s['lam'], 10) for s in zero], " 2G_sigma =", mpm.nstr(twoGs, 11), " A =", mpm.nstr(A, 8), "|A| =", mpm.nstr(abs(A), 5))
report("two saddles of volume 0 with one exponent; 2G_sigma = 1.1504903370i; A = 0.2250548 - 0.3292584i, |A| = 0.39882",
       len(zero) == 2 and abs(zero[0]['lam'] - zero[1]['lam']) < 1e-40 and abs(twoGs - mpc(0, '1.1504903370')) < 1e-10
       and abs(A - mpc('0.2250548', '-0.3292584')) < 1e-7 and abs(abs(A) - mpf('0.39882')) < 1e-5)
q = {k: cs[k + 1]*A/cs[k] - k for k in (12, 20, 28, 36, 44, 50)}
want = {12: mpc(-0.0137, -0.0095), 20: mpc(-0.0083, -0.0063), 28: mpc(-0.0057, -0.0043), 36: mpc(-0.0044, -0.0032), 44: mpc(-0.0035, -0.0026), 50: mpc(-0.0032, -0.0023)}
print("     c_{k+1}A/c_k - k:", ", ".join(f"{k}: {mpm.nstr(v, 3)}" for k, v in q.items()))
report("c_{k+1}A/c_k - k as in the table (1e-4)", all(abs(q[k] - want[k]) < 1e-4 for k in q))
for ncorr, ks, wX, wu in ((3, range(20, 50), mpc('1.0000024', '-0.0000028'), mpc('-0.0011', '0.4453')),
                          (4, range(24, 50), mpc('1.0000015', '-0.0000006'), mpc('-0.0004', '0.4452'))):
    # c_k A^k / Gamma(k) = X (1 + u1 A/(k-1) + u2 A^2/((k-1)(k-2)) + ...): linear in X, X u1, X u2, ...
    rows, rhs = [], []
    for k in ks:
        row = [mpc(1)]; fac = mpc(1)
        for j in range(1, ncorr + 1):
            fac = fac*A/(k - j); row.append(fac)
        rows.append(row); rhs.append(cs[k]*A**k/mpm.gamma(k))
    sol, _ = mpm.qr_solve(mpm.matrix(rows), mpm.matrix(rhs))
    X = sol[0]; u1 = sol[1]/sol[0]
    res = max(abs(sum(rows[i][j]*sol[j] for j in range(ncorr + 1)) - rhs[i]) for i in range(len(rows)))/abs(X)
    print(f"     {ncorr} corrections, k = {ks.start} ... {ks.stop - 1}: 2 pi i X/(2G_sigma) = {mpm.nstr(2j*PI*X/twoGs, 8)}, u1 = {mpm.nstr(u1, 4)}, residual {mpm.nstr(res, 2)}")
    report(f"  {ncorr} corrections: 2 pi i X/(2G_sigma) = {mpm.nstr(wX, 8)} (3e-7), u1 = {mpm.nstr(wu, 4)} (2e-4)",
           abs(2j*PI*X/twoGs - wX) < 3e-7 and abs(u1 - wu) < 2e-4)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 4. Observation M76")
AE = lam2 - lam + 1j*PI
AE = mpc(AE.real, (AE.imag + PI) % (2*PI) - PI)
print("     A_E =", mpm.nstr(AE, 8), " |A_E| =", mpm.nstr(abs(AE), 5))
report("A_E = -0.0750183 - 0.2097778i, |A_E| = 0.22279", abs(AE - mpc('-0.0750183', '-0.2097778')) < 1e-7 and abs(abs(AE) - mpf('0.22279')) < 1e-5)
qd = {j: ds[j + 1]*AE/ds[j] - j for j in (12, 16, 18, 20)}
print("     d_{j+1}A_E/d_j - j:", ", ".join(f"{j}: {mpm.nstr(v, 2)}" for j, v in qd.items()))
report("d_{j+1}A_E/d_j - j = 0.55, 0.51 - 0.03i, 0.50, 0.49 - 0.01i (0.01)",
       all(abs(qd[j] - w_) < 0.01 for j, w_ in zip((12, 16, 18, 20), (mpc(0.55, 0), mpc(0.51, -0.03), mpc(0.50, 0), mpc(0.49, -0.01)))))
tab = {1: [mpc(-1.0108, -0.0160), mpc(-1.0051, -0.0120), mpc(-1.0032, -0.0090), mpc(-1.0025, -0.0071), mpc(-1.0023, -0.0058)],
       2: [mpc(-1.0054, -0.0029), mpc(-1.0010, -0.0021), mpc(-0.9998, -0.0010), mpc(-0.9997, -0.0004), mpc(-0.99990, -0.00007)],
       4: [mpc(-1.0059, -0.0025), mpc(-1.0013, -0.0019), mpc(-1.00005, -0.00086), mpc(-0.99985, -0.00029), mpc(-1.000012, -0.000008)],
       8: [mpc(-1.0059, -0.0025), mpc(-1.0013, -0.0019), mpc(-1.00004, -0.00086), mpc(-0.99985, -0.00029), mpc(-1.000011, -0.000008)]}
ok = True
for I, wl in tab.items():
    got = []
    for j in (10, 13, 16, 19, 22):
        sm = sum(cs[i]*mpm.gamma(j + mpf(1)/2 - i)/(AE**(j - i)*mpm.sqrt(AE)) for i in range(I))
        got.append(2j*PI*ds[j]/sm)
    print(f"     I = {I}:", ", ".join(mpm.nstr(x, 6) for x in got))
    ok &= all(abs(x - y) < 2e-4 for x, y in zip(got, wl))
report("the table of section 3 (2e-4); with I = 4 the quotient at j = 22 is -1 to 2e-5", ok)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 5. Observation M77")
mp.dps = 60
phi_ = (1 + mpm.sqrt(5))/2
def G_at(x, l, d, e):
    H = Hmat(a_, b_, c_, x, x)
    sq, _ = sqrt_eigs(H)
    return mpm.exp(d*l/2 + e*l/2)*2/(mpm.sqrt(1 + x)**2*sq)
def lam_at(x, l, m):
    Phi = a_*l**2/2 + b_*l*l + c_*l**2/2 + 2*mpm.polylog(2, -x) + PI**2/6 - 2j*PI*(m*l + m*l)
    return 1j*Phi/(2*PI)
x1, l1 = -1/phi_, -mpm.log(phi_) - 1j*PI
x2, l2 = phi_, mpm.log(phi_)
ok = abs(2*l1 - mpm.log(1 + x1) - 2j*PI*(-1)) < 1e-50 and abs(2*l2 - mpm.log(1 + x2)) < 1e-50
ok &= abs(s1*x1**a_*x1**b_ - (1 + x1)) < 1e-50 and abs(s1*x2**a_*x2**b_ - (1 + x2)) < 1e-50
L1, L2 = lam_at(x1, l1, -1), lam_at(x2, l2, 0)
print("     lam(-1/phi) =", mpm.nstr(L1/(1j*PI), 15), "* pi i;  lam(phi) =", mpm.nstr(L2/(1j*PI), 15), "* pi i")
ok &= abs(L1 - 71j*PI/60) < 1e-45 and abs(L2 + 1j*PI/60) < 1e-45
ok &= abs(mpm.polylog(2, 1/phi_) - (PI**2/10 - mpm.log(phi_)**2)) < 1e-50 and abs(mpm.polylog(2, -phi_) - (-PI**2/10 - mpm.log(phi_)**2)) < 1e-50
report("(a), (b): x = -1/phi (m = n = -1) and x = phi (m = n = 0) are saddles with exponents 71 pi i/60 and -i pi/60 exactly; the two Li2 values", ok)
Ga, Gb = G_at(x1, l1, d_, e_), G_at(x2, l2, d_, e_)
sgold = 1/phi_**2
Ga_c = 2j*phi_**3/mpm.sqrt((phi_**2 + 1)*(phi_**2 + 3)); Gb_c = -2j/(phi_**3*mpm.sqrt((1 + sgold)*(3 + sgold)))
H2 = Hmat(a_, b_, c_, x2, x2); ev = sqrt_eigs(H2)[1]
print("     G(-1/phi) =", mpm.nstr(Ga, 10), " G(phi) =", mpm.nstr(Gb, 10), " eigenvalues of iH at phi / i:", mpm.nstr(ev[0]/1j, 8), mpm.nstr(ev[1]/1j, 8))
report("G(-1/phi) = 2i phi^3/sqrt((phi^2+1)(phi^2+3)) = 1.879163i, G(phi) = -2i/(phi^3 sqrt((1+s)(3+s))) = -0.218391i (s = 1/phi^2)",
       abs(Ga - Ga_c) < 1e-40 and abs(Gb - Gb_c) < 1e-40 and abs(Ga - mpc(0, '1.879163')) < 1e-6 and abs(Gb - mpc(0, '-0.218391')) < 1e-6)
C = PI*phi_/mpm.sqrt((1 + sgold)*(3 + sgold))
report("C = pi phi/sqrt((1+s)(3+s)) = 2.351279258, 2 pi i G(phi) = 4C/phi^4 = 1.372188082, phi^-2 + 2 phi^-3 + phi^-4 = 1",
       abs(C - mpf('2.351279258')) < 1e-9 and abs(2j*PI*Gb - 4*C/phi_**4) < 1e-40 and abs(4*C/phi_**4 - mpf('1.372188082')) < 1e-9
       and abs(phi_**-2 + 2*phi_**-3 + phi_**-4 - 1) < 1e-50)
yr = mpm.findroot(lambda t: t**3 - t - 1, 1.3)
lr = mpm.log(yr)
theta = (3*lr**2/2 + mpm.polylog(2, -yr) + PI**2/12)/(2*PI)
H1 = 3 - yr/(1 + yr)
Dv = 2*yr**(-mpf(1)/2)*mpm.sqrt(2)/(mpm.sqrt(1 + yr)*mpm.sqrt(1j*H1)*(1 - 1/(2*yr)))
print("     y =", mpm.nstr(yr, 11), " theta =", mpm.nstr(theta, 10), " D =", mpm.nstr(Dv, 8), "=", mpm.nstr(abs(Dv), 6), "e^(i", mpm.nstr(mpm.arg(Dv)/PI, 6), "pi)")
report("y = 1.3247179572, theta = -0.0154373673, D = 1.6607 e^(-i pi/4)",
       abs(yr - mpf('1.3247179572')) < 1e-10 and abs(theta - mpf('-0.0154373673')) < 1e-10 and abs(Dv - mpf('1.6607')*mpm.expjpi(-0.25)) < 1e-4)
# T3 from exact values with 80 digits, both series cut at their smallest term
mp.dps = 100
def cut(coefs, N, kmax):
    tm = [abs(coefs[k]*mpf(N)**(-k)) for k in range(kmax)]
    ks = min(range(kmax), key=lambda k: tm[k])
    return sum(coefs[k]*mpf(N)**(-k) for k in range(ks)), tm[ks]
T3 = {}; smallest = [0, 0]
for N in range(90, 231):
    v = phi_dft(N, 80)
    sl, tl = cut(cs, N, 50); se, te = cut(ds, N, 21)
    T3[N] = v - N*mpm.exp(lam*N)*sl - mpm.sqrt(N)*mpm.exp(lam2*N)*se
    smallest[0] = max(smallest[0], tl); smallest[1] = max(smallest[1], te)
mx = max(abs(T3[N])/N for N in T3); mn = min(abs(T3[N])/N for N in T3)
print(f"     |T3|/N from {mpm.nstr(mn, 3)} to {mpm.nstr(mx, 3)}; smallest terms at most {mpm.nstr(smallest[0], 2)} (leading series, relative) and {mpm.nstr(smallest[1], 2)} (edge)")
report("|T3|/N between 0.31 and 4.5; smallest terms below 1e-6 and 0.28", mn > 0.3 and mx < 4.6 and smallest[0] < 1e-6 and smallest[1] < 0.28)
mp.dps = 50
cols = [lambda N: N*mpm.expjpi(71*mpf(N)/60), lambda N: mpm.expjpi(71*mpf(N)/60),
        lambda N: N*mpm.expjpi(-mpf(N)/60), lambda N: mpm.expjpi(-mpf(N)/60),
        lambda N: N*mpm.exp(lam_s*N), lambda N: mpm.exp(lam_s*N),
        lambda N: mpm.sqrt(N)*mpm.expj(theta*N), lambda N: mpm.expj(theta*N)/mpm.sqrt(N), lambda N: mpc(1)]
fits = {}
for lab, lo, hi in (('even', 90, 200), ('even', 100, 220), ('even', 120, 230), ('odd', 91, 199), ('odd', 101, 219), ('odd', 121, 229)):
    Nw = list(range(lo, hi + 1, 2))
    Am = mpm.matrix([[f(N) for f in cols] for N in Nw]); bm = mpm.matrix([T3[N] for N in Nw])
    AH = Am.H
    sol = mpm.lu_solve(AH*Am, AH*bm)          # normal equations (9 unknowns)
    res = max(abs(sum(Am[i, j]*sol[j] for j in range(9)) - bm[i]) for i in range(len(Nw)))
    fits[(lab, lo)] = (sol, res)
    print(f"     {lab} {lo} ... {hi}: {mpm.nstr(sol[0], 5)}, {mpm.nstr(sol[2], 4)}, {mpm.nstr(sol[4], 5)}, {mpm.nstr(sol[5], 3)}, {mpm.nstr(sol[6], 4)}; residual {mpm.nstr(res, 2)}")
ok = True
for (lab, lo), (sol, res) in fits.items():
    ok &= abs(sol[0] - Ga) < 3e-4 and abs(sol[2] - Gb) < 4e-3 and res < 0.25
    ok &= abs(sol[4] - (2*twoGs if lab == 'odd' else 0)) < 5e-4
    ok &= abs(sol[6] - (-1 if lab == 'even' else 1)*Dv) < 0.25
report("six windows: G(-1/phi) (3e-4), G(phi) (4e-3), 4G_sigma at odd and 0 at even N (5e-4), -(-1)^N D (0.25), residual below 0.25", ok)
qs = [fits[('odd', lo)][0][5]/fits[('odd', lo)][0][4] for lo in (91, 101, 121)]
print("     odd N: quotient of the columns e^{lam_sigma N} and N e^{lam_sigma N}:", ", ".join(mpm.nstr(x, 3) for x in qs))
report("this quotient is -0.026 + 0.449i, -0.029 + 0.445i, -0.025 + 0.432i (0.005), close to u1 = 0.445i",
       all(abs(x - y) < 0.005 for x, y in zip(qs, (mpc(-0.026, 0.449), mpc(-0.029, 0.445), mpc(-0.025, 0.432)))))
print(f"all checks passed: {all(CHECKS)}   ({len(CHECKS)} checks, {time.time()-T0:.0f} s)")
