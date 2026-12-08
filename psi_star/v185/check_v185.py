"""Independent check of docs/addendum-v185.md (second instance, Claude Opus 5.5, 8 Dec 2026).

Own code; nothing from Fable's onefunction.py or partner.py.  Uses the own module
psi_star/v184/check_v184.py (saddles, finite sums, terms of M63/M64).

Parts
  1. Lemma P179 (a)-(d) for all saddles of both forms of the 12 classes (all volumes).
  2. Lemma P180 (a) term by term at a point of the disc for every saddle; (b) at roots of odd order:
     N_sigma(eta) from the continued products against (-1)^(rho1+rho2) eta^K Omega_flat(eta), and
     the term of v184 for p even against X e^{lam X} G N_sigma(eta).
  3. Observation M67: F_sigma(eta e^{-t}) for the saddle (-2, -1) of d3711 (ball arithmetic) at
     eta = 1, e(1/3), -1, i, e(1/6); the saddle (-3, -3) of d4201 at eta = 1.
  4. Observation M68: psi_sigma(e(-1/N)) at N = 160, 320, 640 and 161, 321, 641; three-point fits.
  5. Lemma P181 (a), (b) as power series; the exponent i pi/3 of the saddle x = -1/2;
     Observation M69 for d437 and d457 (own smooth fit, own remainders); the zero-volume saddles of
     the class (1, -1, 3; -, +) and their exponents 11 pi i/24, 35 pi i/24.
"""
import sys, math, cmath, time, collections
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/v184' if '/' in __file__ else '../v184')
import check_v184 as B
from check_v184 import mp, mpf, mpc, mpm, PI, report, CHECKS, functions, cls, class_data, G_two, terms, phi_exact
from flint import arb, acb, acb_poly, ctx, fmpz_poly

T0 = time.time()
F = functions(); byid = {c['id']: c for c in F}
fams = collections.defaultdict(list)
for c in F: fams[cls(c)].append(c)
classes = sorted(fams)

def qpow(q, y): return mpm.exp(y*mpm.log(q))
def poch_qq(q, k):          # (q; q^2)_k, continued to k < 0 as 1/(q;q^2)_k = (-1)^|k| q^{-k^2} (q;q^2)_|k|
    r = mpc(1)
    for j in range(abs(k)): r *= 1 - q**(2*j+1)
    if k >= 0: return r
    return 1/((-1)**(-k)*q**(-k*k)*r)

def T_sig(c, s, t1, t2, q):
    a, b, cc, d, e = c['a'], c['b'], c['c'], c['d'], c['e']
    m, n = s['m'].real, s['n'].real; r1, r2 = s['rho']
    E = a*t1*t1 + 2*b*t1*t2 + cc*t2*t2 - 2*m*t1 - 2*n*t2
    return (-1)**((d*t1 + e*t2) % 2)*qpow(q, E)/(poch_qq(q, t1 + r1)*poch_qq(q, t2 + r2))

def Tflat(c, sf, n1, n2, q):
    a, b, cc = c['a'], c['b'], c['c']
    m, n = sf['m'].real, sf['n'].real; r1, r2 = sf['rho']
    E = (a-1)*n1*n1 + 2*b*n1*n2 + (cc-1)*n2*n2 - 2*m*n1 - 2*n*n2
    return qpow(q, E)*poch_qq(q, n1 + r1)*poch_qq(q, n2 + r2)

print("Part 1. Lemma P179 for all saddles")
ok_a = ok_b = ok_c = ok_d = True; cnt = 0
for k in classes:
    a, b, cc, s1, s2 = k
    D = class_data(k)
    for i, j in D['map'].items():
        s, t = D['odd'][i], D['even'][j]; cnt += 1
        rb = (1 - s['rho'][0], 1 - s['rho'][1])
        ok_a &= t['rho'] == rb
        mp_ = -s['m'] - (a*s['rho'][0] + b*s['rho'][1]) - ((a-1)*rb[0] + b*rb[1])
        np_ = -s['n'] - (b*s['rho'][0] + cc*s['rho'][1]) - (b*rb[0] + (cc-1)*rb[1])
        ok_b &= abs(mp_ - t['m']) < 1e-40 and abs(np_ - t['n']) < 1e-40
        K = a + 2*b + cc + 2*s['m'].real + 2*s['n'].real - rb[0] - rb[1]
        ok_c &= abs(s['lam'] - t['lam'] + 1j*PI*K) < 1e-40 and abs(K - round(float(K))) < 1e-40
        for f in fams[k]:
            ok_d &= abs(G_two(a, b, cc, f['d'], f['e'], s) - 4*(-1)**(s['rho'][0]+s['rho'][1])*G_two(a, b, cc, f['d'], f['e'], t, flat=True)) < 1e-40
print(f"     {cnt} saddles (all volumes), every (d, e) of each class")
report("48 saddles", cnt == 48)
report("(a) rho' = 1 - rho", ok_a)
report("(b) (m', n') = -(m, n) - A rho - (A - 1) rho_bar", ok_b)
report("(c) lam - lam_flat = -pi i K, K = a + 2b + c + 2m + 2n - rho_bar1 - rho_bar2 an integer", ok_c)
report("(d) G = 4 (-1)^(rho1+rho2) G_flat", ok_d)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 2. Lemma P180")
q0 = mpc('0.37', '0.21')
ok = True; nterm = 0
for k in classes:
    D = class_data(k); f = fams[k][0]
    for i, j in D['map'].items():
        s, sf = D['odd'][i], D['even'][j]
        a, b, cc = k[:3]
        K = a + 2*b + cc + 2*s['m'].real + 2*s['n'].real - (1 - s['rho'][0]) - (1 - s['rho'][1])
        for n1 in range(6):
            for n2 in range(6):
                lhs = T_sig(f, s, -1 - n1, -1 - n2, q0)
                rhs = (-1)**(s['rho'][0] + s['rho'][1])*qpow(q0, K)*Tflat(f, sf, n1, n2, q0)
                ok &= abs(lhs - rhs) < 1e-40*(1 + abs(lhs)); nterm += 1
report(f"(a) T_sigma(-1-n1, -1-n2) = (-1)^(rho1+rho2) q^K (summand of Omega_flat) at q = 0.37 + 0.21i ({nterm} terms, all 48 saddles)", ok)
# at roots of odd order; eta^y = e(p y/(2h)), p even, h odd
def epw(p, h, y): return mpm.expjpi(mpf(p)*y/h)
def eqq(p, h, k):
    r = mpc(1)
    for j in range(abs(k)): r *= 1 - epw(p, h, 2*j + 1)
    if k >= 0: return r
    return None if abs(r) < 1e-45 else 1/((-1)**(-k)*epw(p, h, -k*k)*r)
def N_sig_root(c, s, p, h):
    a, b, cc, d, e = c['a'], c['b'], c['c'], c['d'], c['e']
    m, n = s['m'].real, s['n'].real; r1, r2 = s['rho']
    tot = mpc(0)
    for n1 in range(h + 2):
        for n2 in range(h + 2):
            t1, t2 = -1 - n1, -1 - n2
            # 1/(q;q^2)_{-k} = (-1)^k q^{-k^2} (q;q^2)_k : multiply directly to avoid 1/0
            k1, k2 = -(t1 + r1), -(t2 + r2)
            fac = mpc(1)
            for kk in (k1, k2):
                pr = mpc(1)
                for jj in range(kk): pr *= 1 - epw(p, h, 2*jj + 1)
                fac *= (-1)**kk*epw(p, h, -kk*kk)*pr
            E = a*t1*t1 + 2*b*t1*t2 + cc*t2*t2 - 2*m*t1 - 2*n*t2
            tot += (-1)**((d*t1 + e*t2) % 2)*epw(p, h, E)*fac
    return tot
ok1 = ok2 = True; ncase = 0
sample = [3711, 4201, 429, 694, 681, 437, 4526, 3722]
for fid in sample:
    c = byid[fid]; k = cls(c); D = class_data(k)
    for i, j in D['map'].items():
        s, sf = D['odd'][i], D['even'][j]
        if s['lam'].real < -1e-30: continue
        a, b, cc = k[:3]
        K = a + 2*b + cc + 2*s['m'].real + 2*s['n'].real - (1 - s['rho'][0]) - (1 - s['rho'][1])
        for h, p in ((1, 2), (3, 2), (3, 4), (5, 2), (5, 6), (7, 4), (9, 2)):
            Nv = N_sig_root(c, s, p, h)
            Of = B.Omega_flat(c, sf, p, h)
            ok1 &= abs(Nv - (-1)**(s['rho'][0] + s['rho'][1])*epw(p, h, K)*Of) < 1e-30*(1 + abs(Nv))
            X = mpf(p + 2*h*40)/h     # a p even with the same eta: p + 2h*40
            pp = p + 2*h*40
            lhs = 4*X*mpm.exp(sf['lam']*X)*G_two(a, b, cc, c['d'], c['e'], sf, flat=True)*B.Omega_flat(c, sf, pp, h)
            rhs = X*mpm.exp(s['lam']*X)*G_two(a, b, cc, c['d'], c['e'], s)*N_sig_root(c, s, pp, h)
            ok2 &= abs(lhs - rhs) < 1e-30*(1 + abs(rhs)); ncase += 1
report(f"N_sigma(eta) from the continued products = (-1)^(rho1+rho2) eta^K Omega_flat(eta) ({ncase} cases: 8 functions, saddles of volume >= 0, h <= 9)", ok1)
report("(b) 4 X e^{lam_flat X} G_flat Omega_flat(eta) = X e^{lam X} G N_sigma(eta)", ok2)
s3711 = [s for s in class_data(cls(byid[3711]))['odd'] if abs(s['m'] + 2) < 1e-30 and abs(s['n'] + 1) < 1e-30][0]
Kd = 3 - 2 + 3 + 2*(-2) + 2*(-1) - 0 - 0
N1 = N_sig_root(byid[3711], s3711, 2, 1); N3 = N_sig_root(byid[3711], s3711, 2, 3)
print("     d3711, saddle (-2, -1): K =", Kd, " N(1) =", mpm.nstr(N1, 10), " N(e(1/3)) =", mpm.nstr(N3, 10))
report("d3711: K = -2, N(1) = 1, N(e(1/3)) = (-7 - sqrt(-3))/2", Kd == -2 and abs(N1 - 1) < 1e-40 and abs(N3 - mpc(-7, -mpm.sqrt(3))/2) < 1e-40)
print(f"   [{time.time()-T0:.0f} s]")

# ---------------------------------------------------------------- ball arithmetic for F_sigma in the disc
def F_disc(c, s, eta_frac, t, digits=12):
    """F_sigma(q) with q = e(eta_frac) e^{-t}; integer exponents (m, n integers)."""
    a, b, cc, d, e = c['a'], c['b'], c['c'], c['d'], c['e']
    m, n = int(round(float(s['m'].real))), int(round(float(s['n'].real))); r1, r2 = s['rho']
    # float estimate of the size of the factors and of the truncation
    qf = cmath.exp(2j*math.pi*eta_frac - t)
    lg, best = 0.0, 0.0; Ls = [0.0]
    for j in range(200000):
        lg -= math.log(abs(1 - qf**(2*j + 1)))
        Ls.append(lg); best = max(best, lg)
        if j > 50 and t*min(a, cc)*j*j > 2*best + 80 + 4*(abs(m) + abs(n))*t*j: break
    T = len(Ls) - 2
    prec = int((2*best + 60)/math.log(2)) + 200
    while True:
        ctx.prec = prec
        tt = arb(t)                              # t created at the working precision (v185 lesson)
        frac = arb(eta_frac)
        lq = acb(-tt, 2*arb.pi()*frac)
        q = lq.exp()
        Q = [acb(1)]
        for j in range(T + 2): Q.append(Q[-1]*(1 - (lq*(2*j + 1)).exp()))
        u = [(-1)**((d*t1) % 2)*(lq*(a*t1*t1 - 2*m*t1)).exp()/Q[t1 + r1] for t1 in range(T)]
        w = [(-1)**((e*t2) % 2)*(lq*(cc*t2*t2 - 2*n*t2)).exp()/Q[t2 + r2] for t2 in range(T)]
        Wp = acb_poly(w)
        tot = acb(0)
        for t1 in range(T):
            tot += u[t1]*Wp((lq*(2*b*t1)).exp())
        rad = max(tot.real.rad(), tot.imag.rad())
        if rad < arb(10)**(-digits)*(1 + abs(tot)):
            out = mpc(mpf(tot.real.mid().str(25, radius=False).replace('e', 'E')), mpf(tot.imag.mid().str(25, radius=False).replace('e', 'E')))
            ctx.prec = 53
            return out, T, prec
        prec *= 2

print("Part 3. Observation M67 (F_sigma in the disc)")
c = byid[3711]; s = s3711
rows = []
ok = True
want1 = {0.04: 0.1997, 0.02: 0.0825, 0.01: 0.0406, 0.005: 0.0202}
for t, wv in want1.items():
    v, T, pr = F_disc(c, s, 0, t)
    rows.append(f"t = {t}: {mpm.nstr(v - 1, 4)}")
    ok &= abs(v - 1 - wv) < 6e-5
print("     eta = 1: F - 1:", "; ".join(rows))
report("eta = 1: F(e^{-t}) - N(1) = 0.1997, 0.0825, 0.0406, 0.0202 at t = 0.04 ... 0.005 (halving)", ok)
w3 = {0.0025: mpc(-0.1330, -0.0463), 0.00125: mpc(-0.0637, -0.0228), 0.000625: mpc(-0.0320, -0.0114)}
psi3 = mpc(-7, -mpm.sqrt(3))/2
ok = True; vals = {}
for t, wv in w3.items():
    v, T, pr = F_disc(c, s, mpf(1)/3, t)
    vals[t] = v - psi3
    print(f"     eta = e(1/3), t = {t}: F - N = {mpm.nstr(v - psi3, 4)}  ({T} terms per variable, {pr} bits)")
    ok &= abs(v - psi3 - wv) < 1.2e-4
ext = 2*vals[0.000625] - vals[0.00125]
print("     linear extrapolation from the last two:", mpm.nstr(abs(ext), 3))
report("eta = e(1/3): F - N = -0.1330 - 0.0463i, -0.0637 - 0.0228i, -0.0320 - 0.0114i; extrapolated to 4e-4", ok and abs(ext) < 5e-4)
ok = True
tl = (0.01, 0.0025, 0.000625, 0.00015625, 0.0000390625)
want_m1 = (-0.123, -0.0370, -0.0098, -0.0025, -0.00062)
for den, Fv, last in ((2, mpc(1), mpc(-0.00062)), (4, mpc(-1, 2), mpc(0.0033, -0.0048)), (6, mpm.expjpi(-mpf(2)/3), mpc(0.0029, 0.0087))):
    p, h = 1, den//2             # eta = e(1/den) = e(p/(2h))
    Fe = B.W_odd(c, s, p, h)/((1 - mpf(c['s1'])/2)*(1 - mpf(c['s2'])/2))
    ds = [F_disc(c, s, mpf(1)/den, t)[0] - Fe for t in tl]
    print(f"     eta = e(1/{den}): F(eta) = {mpm.nstr(Fe, 10)}; F(eta e^-t) - F(eta), t = 0.01 ... 0.0000390625:", ", ".join(mpm.nstr(x, 3) for x in ds))
    ok &= abs(Fe - Fv) < 1e-40 and abs(ds[-1] - last) < 6e-5 and abs(ds[-1]/ds[-2] - 0.25) < 0.01
    if den == 2: ok &= all(abs(x - y) < 6e-4 for x, y in zip(ds, want_m1))
    if den == 4: ok &= abs(ds[0] - mpc(0.431, -0.621)) < 6e-4
    if den == 6: ok &= abs(ds[0] - mpc(0.255, 0.740)) < 6e-4
report("even order: F(-1) = 1, F(i) = -1 + 2i, F(e(1/6)) = e(-1/3); the differences of the text at t = 0.01 and 0.0000390625; linear in t at the end (quotient 1/4)", ok)
c2 = byid[4201]
s2 = [x for x in class_data(cls(c2))['odd'] if abs(x['m'] + 3) < 1e-30 and abs(x['n'] + 3) < 1e-30][0]
N2 = N_sig_root(c2, s2, 2, 1)
rows = []; ok = abs(N2 - 1) < 1e-40
for t, wv in ((0.04, 0.174), (0.02, 0.125), (0.01, 0.061), (0.005, 0.030)):
    v, T, pr = F_disc(c2, s2, 0, t)
    rows.append(f"{mpm.nstr((v - 1).real, 4)}"); ok &= abs(v - 1 - wv) < 6e-4
print("     d4201, saddle (-3, -3), rho =", s2['rho'], ": N(1) =", mpm.nstr(N2, 6), "; F(e^-t) - 1 at t = 0.04 ... 0.005:", ", ".join(rows))
report("d4201: N(1) = 1, F(e^{-t}) - 1 = 0.174, 0.125, 0.061, 0.030", ok)
print(f"   [{time.time()-T0:.0f} s]")

print("Part 4. Observation M68 (the partner at e(-1/N))")
def psi_root(c, s, N):
    """psi_sigma(e(-1/N)): F_sigma(eta) (N even: one period, times g) or N_sigma(eta) (N odd), ball arithmetic."""
    a, b, cc, d, e, s1, s2 = c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']
    m, n = int(round(float(s['m'].real))), int(round(float(s['n'].real))); r1, r2 = s['rho']
    prec = 128 + 2*N
    while True:
        ctx.prec = prec
        zs = [acb(1)] + [acb(0, -2*arb.pi()*k/N).exp() for k in range(1, N)]
        z = lambda E: zs[E % N]
        Q = [acb(1)]
        for j in range(N + 3): Q.append(Q[-1]*(1 - z(2*j + 1)))
        if N % 2 == 0:
            h = N//2
            u = [(-1)**((d*t) % 2)*z(a*t*t - 2*m*t)/Q[t + r1] for t in range(h)]
            w = [(-1)**((e*t) % 2)*z(cc*t*t - 2*n*t)/Q[t + r2] for t in range(h)]
            Wp = acb_poly(w)
            tot = sum((u[t]*Wp(z(2*b*t)) for t in range(h)), acb(0))
            tot = tot/((1 - arb(s1)/2)*(1 - arb(s2)/2))
        else:
            # continued terms t = -1 - n_i; 1/(q;q^2)_{-k} = (-1)^k q^{-k^2} (q;q^2)_k, zero for k > (N-1)/2
            M = (N + 1)//2 + 1
            def fac(tt, r):
                kk = -(tt + r)
                return (-1)**(kk % 2)*z(-kk*kk)*Q[kk]
            u = [(-1)**((d*(-1 - n1)) % 2)*z(a*(1 + n1)**2 + 2*m*(1 + n1))*fac(-1 - n1, r1) for n1 in range(M)]
            w = [(-1)**((e*(-1 - n2)) % 2)*z(cc*(1 + n2)**2 + 2*n*(1 + n2))*fac(-1 - n2, r2) for n2 in range(M)]
            # cross term 2b t1 t2 = 2b (1 + n1)(1 + n2)
            Wp = acb_poly(w)
            tot = sum((u[n1]*z(2*b*(1 + n1))*Wp(z(2*b*(1 + n1))) for n1 in range(M)), acb(0))
        if max(tot.real.rad(), tot.imag.rad()) < arb(10)**(-20)*abs(tot):
            v = abs(tot); out = mpf(v.mid().str(30, radius=False).replace('e', 'E'))
            ctx.prec = 53
            return out
        prec *= 2
fitres = {}
for par, Ns in ((0, (160, 320, 640)), (1, (161, 321, 641))):
    L = [mpm.log(psi_root(c, s, N)) for N in Ns]
    A = mpm.matrix([[N, mpm.log(N), 1] for N in Ns])
    sol = mpm.lu_solve(A, mpm.matrix(L))
    fitres[par] = (2*PI*sol[0], sol[1])
    print(f"     N = {Ns}: 2 pi c = {mpm.nstr(2*PI*sol[0], 7)}, beta = {mpm.nstr(sol[1], 5)}")
vol_tet = mpf('1.0149416064096536250')
report("2 pi c = 1.015019 / 1.015018 and beta = 0.99156 / 0.9916 (even / odd N)",
       abs(fitres[0][0] - mpf('1.015019')) < 2e-6 and abs(fitres[1][0] - mpf('1.015018')) < 2e-6
       and abs(fitres[0][1] - mpf('0.99156')) < 2e-4 and abs(fitres[1][1] - mpf('0.9916')) < 2e-4)
report("the rate is within 8e-5 of the volume 1.0149416 of the regular ideal tetrahedron",
       all(abs(fitres[k][0] - vol_tet) < 8e-5 for k in (0, 1)))
# psi at the check: direct evaluation of N_sigma with the continued terms against the Lemma, N = 161
print(f"   [{time.time()-T0:.0f} s]")

print("Part 5. Lemma P181, the exponent i pi/3, Observation M69")
P = 101
def ser_mul(A, Bv, P=P):
    out = [0]*P
    for i, x in enumerate(A):
        if x == 0: continue
        for j, y in enumerate(Bv[:P - i]): out[i + j] += x*y
    return out
def inv_poch_plus(m, P=P):     # 1/(-q;q)_m as a power series
    r = [1] + [0]*(P - 1)
    for k in range(1, m + 1):   # 1/(1+q^k) = sum (-1)^i q^{ki}
        g = [0]*P
        for i in range(0, P, k): g[i] = (-1)**(i//k)
        r = ser_mul(r, g)
    return r
# (a): coefficients in z: A(z) = sum_m (-z)^m q^{m(m+1)/2}/(-q)_m ; right side 1 - z sum_j (-1)^j q^{j+1} prod_{k=1..j}(1 + z q^k)
from collections import defaultdict
lhs = defaultdict(lambda: [0]*P)
for m in range(0, 15):
    e0 = m*(m + 1)//2
    if e0 >= P: break
    ip = inv_poch_plus(m)
    for i in range(P - e0): lhs[m][e0 + i] += (-1)**m*ip[i]
rhs = defaultdict(lambda: [0]*P)
rhs[0][0] += 1
for j in range(0, P):
    if j + 1 >= P: break
    poly = {0: {0: 1}}        # polynomial in z with q-polynomial coefficients: prod_{k<=j}(1 + z q^k)
    poly = defaultdict(lambda: defaultdict(int)); poly[0][0] = 1
    for k in range(1, j + 1):
        new = defaultdict(lambda: defaultdict(int))
        for zp, qd in poly.items():
            for qe, v in qd.items():
                new[zp][qe] += v
                if qe + k < P: new[zp + 1][qe + k] += v
        poly = new
    for zp, qd in poly.items():
        for qe, v in qd.items():
            if qe + j + 1 < P: rhs[zp + 1][qe + j + 1] -= (-1)**j*v
okA = all(lhs[zp] == rhs[zp] for zp in set(lhs) | set(rhs) if zp < 13)
report("Lemma P181 (a) as a power series in q (to q^100) with polynomial coefficients in z (z^0 ... z^12)", okA)
# (b): d437 = E - U V0 to q^100
def d437(P=P):
    out = [0]*P
    for m in range(0, 30):
        for n in range(0, 30):
            E = (m*m + m)//2 - m*n + (3*n*n - n)//2
            if E >= P or E < 0: continue
            pr = ser_mul(inv_poch_plus(m), inv_poch_plus(n))
            for i in range(P - E): out[E + i] += (-1)**m*pr[i]
    return out
def laurent_mul(A, Bv):      # dicts exp -> coeff
    out = defaultdict(int)
    for i, x in A.items():
        for j, y in Bv.items(): out[i + j] += x*y
    return {k: v for k, v in out.items() if v}
Eser = [0]*P
for n in range(0, 15):
    base = (3*n*n - n)//2
    if base >= P + 200: break
    inner = {0: 1}
    for j in range(n):
        prod = {0: 1}
        for k in range(1, j + 1): prod = laurent_mul(prod, {0: 1, k - n: 1})
        for ex, v in laurent_mul(prod, {j + 1 - n: 1}).items(): inner[ex] = inner.get(ex, 0) - (-1)**j*v
    inner = {ex + base: v for ex, v in inner.items() if v}
    ip = inv_poch_plus(n)
    for ex, v in inner.items():
        assert ex >= 0, (n, ex)
        for i in range(max(0, P - ex)): Eser[ex + i] += v*ip[i]
U = [0]*P
for j in range(P):
    if j + 1 >= P: break
    prod = [1] + [0]*(P - 1)
    for k in range(1, j + 1):
        g = [0]*P; g[0] = 1
        if k < P: g[k] = 1
        prod = ser_mul(prod, g)
    for i in range(P - j - 1): U[j + 1 + i] += (-1)**j*prod[i]
V0 = [0]*P; V0[0] = 1
for n in range(1, 11):
    for i in range(0, P):
        ex = n*n + n*i
        if ex >= P: break
        V0[ex] += 2*(-1)**n*(-1)**i
lhsb = d437(); rhsb = [x - y for x, y in zip(Eser, ser_mul(U, V0))]
report("Lemma P181 (b): d437 = E - U V0 to q^100", lhsb == rhsb)
ell = -mpm.log(2) - 1j*PI
lam_half = 1j/(2*PI)*(ell**2/2 + mpm.polylog(2, mpf(1)/2) + PI**2/12 + 1j*PI*ell)
report("the saddle x = -1/2 (l = -log 2 - i pi, m = -1/2) has the exponent i pi/3 exactly (50 digits)", abs(lam_half - 1j*PI/3) < 1e-50)
k437 = cls(byid[437]); D = class_data(k437)
zero = [s for s in D['odd'] if abs(s['lam'].real) < 1e-30]
print("     zero-volume saddles of the class (1, -1, 3; -, +):",
      [(mpm.nstr(s['x'][0], 6), mpm.nstr(s['x'][1], 6), mpm.nstr(s['lam']/(1j*PI), 8)) for s in zero])
report("remark 1: the zero-volume saddles of the class are ((-1 +- i)/2, -+i) with exponents 11 pi i/24 and 35 pi i/24",
       len(zero) == 2 and sorted(round(float((s['lam']/(1j*PI)).real)*24) for s in zero) == [11, 35]
       and all(abs(s['x'][0] - mpc(-0.5, -0.5 if s['x'][1].imag > 0 else 0.5)) < 1e-40 and abs(abs(s['x'][1]) - 1) < 1e-40 and abs(s['x'][1].real) < 1e-40 for s in zero)
       and all(abs((s['lam']/(1j*PI)).real*24 - round(float((s['lam']/(1j*PI)).real*24))) < 1e-35 for s in zero))
allzero = [s for s in B.two_var_saddles(*k437) ]
print("     all saddles of the odd form of this class (x1, x2, on a real line?):",
      [(mpm.nstr(s['x'][0], 5), mpm.nstr(s['x'][1], 5), s['line']) for s in allzero])
# M69: smooth fit and remainders
def remainders(fid, K=6):
    cf = byid[fid]
    def lead(N): return sum(t[1] for t in terms(cf, N, 1))
    mp.dps = 50
    rows, rhs = [], []
    for N in range(240, 441):
        r = phi_exact(cf, 1, N, digits=30)/lead(N)
        rows.append([mpf(N)**(-k) for k in range(1, K + 1)]); rhs.append(r - 1)
    sol, _ = mpm.qr_solve(mpm.matrix(rows), mpm.matrix(rhs))
    smooth = lambda N: 1 + sum(sol[k]*mpf(N)**(-k - 1) for k in range(K))
    out = {}
    for N in range(40, 114):
        T = phi_exact(cf, 1, N, digits=30) - lead(N)*smooth(N)
        out[N] = (T, T*mpm.expjpi(-mpf(N)/3)/mpf(N)**1.5, abs(T/lead(N))*mpm.exp(mpf('0.150037')*N)/N)
    mp.dps = 60
    return sol, out
sol437, R437 = remainders(437)
print("     d437 smooth part: c1 =", mpm.nstr(sol437[0], 6), " c2 =", mpm.nstr(sol437[1], 5))
report("d437: smooth part 1 + (1.9755 - 1.8451i)/N + (-8.60 - 18.94i)/N^2 + ... (c2 to 0.05: the fit gives -18.97i)",
       abs(sol437[0] - mpc(1.9755, -1.8451)) < 1e-4 and abs(sol437[1] - mpc(-8.60, -18.94)) < 0.05)
tabZ = {40: mpc(-1.538, -1.329), 48: mpc(-1.305, -1.529), 56: mpc(-1.497, -1.331), 64: mpc(-1.345, -1.507),
        72: mpc(-1.498, -1.353), 80: mpc(-1.310, -1.513), 88: mpc(-1.488, -1.306), 96: mpc(-1.404, -1.488),
        41: mpc(0.571, 0.556), 49: mpc(0.372, 0.398), 57: mpc(0.536, 0.534), 65: mpc(0.416, 0.405),
        73: mpc(0.532, 0.544), 81: mpc(0.379, 0.422), 89: mpc(0.535, 0.479), 97: mpc(0.477, 0.433)}
worstZ = max(abs(R437[N][1] - z) for N, z in tabZ.items())
for par, Ns in ((0, range(40, 97, 8)), (1, range(41, 98, 8))):
    print(f"     d437 N {'even' if par == 0 else 'odd'}:", "; ".join(f"{N}: {mpm.nstr(R437[N][1], 4)} ({mpm.nstr(R437[N][2], 4)})" for N in Ns))
me = sum(R437[N][1] for N in range(40, 97, 8))/8; mo = sum(R437[N][1] for N in range(41, 98, 8))/8
print("     means:", mpm.nstr(me, 4), mpm.nstr(mo, 4), " largest difference from the table:", mpm.nstr(worstZ, 2))
report("d437: Z as in the table within 0.1 (the single values depend on the smooth fit at that level), "
       "means within 0.01 of -1.423 - 1.420i and 0.477 + 0.471i",
       worstZ < 0.1 and abs(me - mpc(-1.423, -1.420)) < 0.01 and abs(mo - mpc(0.477, 0.471)) < 0.01)
report("d437: means within 0.012 of -2 e^{i pi/4} and (2/3) e^{i pi/4}; single values within 0.16 and 0.13",
       abs(me + 2*mpm.expjpi(0.25)) < 0.012 and abs(mo - 2*mpm.expjpi(0.25)/3) < 0.012
       and max(abs(R437[N][1] + 2*mpm.expjpi(0.25)) for N in range(40, 97, 8)) < 0.16
       and max(abs(R437[N][1] - 2*mpm.expjpi(0.25)/3) for N in range(41, 98, 8)) < 0.13)
for KK in (7, 8):
    _, RR = remainders(437, KK)
    print(f"     with {KK} fitted coefficients in place of 6: Z(40) = {mpm.nstr(RR[40][1], 4)}, Z(41) = {mpm.nstr(RR[41][1], 4)}, means",
          mpm.nstr(sum(RR[N][1] for N in range(40, 97, 8))/8, 4), mpm.nstr(sum(RR[N][1] for N in range(41, 98, 8))/8, 4))
    report(f"  the means with {KK} coefficients stay within 0.02 of -2 e^(i pi/4), (2/3) e^(i pi/4) (single values move by up to 0.1)",
           abs(sum(RR[N][1] for N in range(40, 97, 8))/8 + 2*mpm.expjpi(0.25)) < 0.02 and abs(sum(RR[N][1] for N in range(41, 98, 8))/8 - 2*mpm.expjpi(0.25)/3) < 0.02)
report("d437: Z at even N is about -3 times Z at odd N (means; 0.05)", abs(me/mo + 3) < 0.05)
sol457, R457 = remainders(457)
me7 = sum(R457[N][1] for N in range(40, 97, 8))/8; mo7 = sum(R457[N][1] for N in range(41, 98, 8))/8
sc = [mpm.nstr(R457[N][2], 3) for N in range(40, 97, 8)] + [mpm.nstr(R457[N][2], 3) for N in range(41, 98, 8)]
print("     d457 scaled remainders:", ", ".join(sc), " means of Z:", mpm.nstr(me7, 4), mpm.nstr(mo7, 4))
want457 = [1.32, 1.56, 1.34, 1.54, 1.38, 1.51, 1.35, 1.57, 0.43, 0.55, 0.42, 0.54, 0.45, 0.51, 0.43, 0.58]
got457 = [R457[N][2] for N in range(40, 97, 8)] + [R457[N][2] for N in range(41, 98, 8)]
print("     largest difference from the listed scaled remainders:", mpm.nstr(max(abs(x - y) for x, y in zip(got457, want457)), 2))
report("d457: scaled remainders as listed within 0.06 (fit-dependent), means of Z within 0.01 of 1.406 + 1.410i and -0.475 - 0.475i",
       max(abs(x - y) for x, y in zip(got457, want457)) < 0.06 and abs(me7 - mpc(1.406, 1.410)) < 0.01 and abs(mo7 - mpc(-0.475, -0.475)) < 0.01)
print(f"   [{time.time()-T0:.0f} s]")
print(f"all checks passed: {all(CHECKS)}   ({len(CHECKS)} checks, {time.time()-T0:.0f} s)")
