"""Independent check of addendum v177, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from oddroots.py.
  0. The two families (194 + 194, 25 triples (a, b, d) each); the census cells of the first at odd order: all exponent 0.
  1. Lemma P171: P_r(k) = (-q)_{Nk+r} at integers; (b) on a grid; (c) (P_r(k)/((-zeta;zeta)_r 2^k) - 1)/t stays bounded as t falls.
     (complex128, log P_r from sums of logarithms with q^j = zeta^{j mod N} e^{-tj}.)
  2. Theorem 178: the two samples at e(1/3), N^2 t = 0.1 (I_n in ball arithmetic, L_n by the trapezoidal rule), the limit
     expression A_n(v)/(1 + 2e^{-bNv}), and I_5 - limit -> 0 for (2, -1, 0) at N^2 t = 0.02, 0.005.
  3. Theorem 179: f(zeta e^{-t}) at N^2 t = 0.02, 0.01, 0.005 against f°(zeta) (194 functions at e(1/3), e(1/5); 36 at e(2/5), e(1/7)).
  4. Theorem 180: f/E_beta against Omega^-(zeta) (194 at e(1/3); 35 at e(2/5)); N^2 t log|E_beta|; Omega^- != 0 for N <= 15.
  How the inner sums are computed (my own method, chosen against the wrapping of complex balls): with m = Nk + r,
     I_n = sum_r zeta^{bnr} rho^r P_r(rho^N),  rho = e^{-tbn} real,  P_r(X) = sum_k c_{Nk+r} X^k,
     c_m = (-1)^m zeta^{E1(m) mod N} exp(-t E1(m) + sum_{j<=m} log(1 + q^j)); the polynomials are evaluated at a real point, so the
     complex balls are only multiplied by real ones.
"""
import math, cmath, json, collections, time
import numpy as np
from flint import arb, acb, acb_poly, ctx
from scipy.special import spence
from scipy.optimize import brentq, minimize_scalar
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
Li2 = lambda x: spence(1 - x)
B = lambda u: float(Li2(-math.exp(-u))) + math.pi**2/12
def Mv(a, b, V):
    r = minimize_scalar(lambda u: -(-a*u*u/2 - b*V*u + B(u)), bounds=(0, 20), method='bounded', options=dict(xatol=1e-12))
    return max(0.0, -r.fun)
def yc(c): return brentq(lambda y: y**c*(1 + y) - 1, 0, 1)
def kc(c): v = -math.log(yc(c)); return -c*v*v/2 + B(v)
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
F = [i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)')]
famA = sorted(i for i in F if (C[i]['f1'], C[i]['f2'], C[i]['s1'], C[i]['s2']) == ('(-q)', '1/(-q)', -1, 1))     # Theorem 179
famB = sorted(i for i in F if (C[i]['f1'], C[i]['f2'], C[i]['s1'], C[i]['s2']) == ('(-q)', '(-q)', -1, 1))       # Theorem 180
cells = collections.defaultdict(dict)
for st in 'ABCD':
    for l in open(f'../../census2/results/stage{st}.jsonl'):
        try: r_ = json.loads(l)
        except json.JSONDecodeError: continue
        cells[int(r_['name'][1:])][(r_['h'], r_['m'])] = r_
odd = [(i, k, r_['kappa']) for i in famA for k, r_ in cells[i].items() if k[1] % 2 == 1]
orders = sorted({k[1] for _, k, _ in odd})
report(f'0. 194 + 194 functions, {len({(C[i]["a"], C[i]["b"], C[i]["d"]) for i in famA})} and {len({(C[i]["a"], C[i]["b"], C[i]["d"]) for i in famB})} triples (a, b, d); {len(odd)} cells of the first family at odd orders {orders}, largest |kappa| {max(abs(x) for _, _, x in odd):.1e}',
       len(famA) == 194 and len(famB) == 194 and len(odd) == 1115 and orders == [1, 3, 5, 7, 9, 11, 13] and max(abs(x) for _, _, x in odd) < 1e-4)
# ---------------- 1. Lemma P171 (complex128)
def zpow(h, N, k): return np.exp(2j*np.pi*((h*np.asarray(k)) % N)/N)
def logPr(h, N, t, r, kk, J=None):
    """log P_r(k) for an array of complex k: sum_{j>=1} log(1 + q^j) - sum_{i>r} log(1 + e^{-Ntk} q^i)."""
    J = J or int(60/t)
    j = np.arange(1, J + 1); qj = zpow(h, N, j)*np.exp(-t*j)
    A = np.log(1 + qj).sum()
    i = np.arange(r + 1, J + 1)[:, None]; kk = np.atleast_1d(kk)[None, :]
    return A - np.log(1 + np.exp(-N*t*kk)*(zpow(h, N, i)*np.exp(-t*i))).sum(axis=0)
ok = True
for (h, N) in ((1, 3), (2, 5)):
    t = 0.01/N**2
    j = np.arange(1, 200); qj = zpow(h, N, j)*np.exp(-t*j); poch = np.concatenate([[1], np.cumprod(1 + qj)])
    for r in range(N):
        ks = np.arange(0, 6)
        ok &= np.allclose(np.exp(logPr(h, N, t, r, ks.astype(complex))), poch[N*ks + r], rtol=1e-9)
worst = -1e9; Th1 = 2*math.pi/3
for (h, N) in ((1, 3), (2, 5)):
    t = 0.01/N**2
    for r in range(N):
        for kap in np.linspace(-0.5, 3/(N*N*t), 25):
            tau = np.linspace(-Th1/(N*N*t), Th1/(N*N*t), 81)
            lp = logPr(h, N, t, r, kap + 1j*tau).real
            U = max(N*N*t*kap, 0.0)
            worst = max(worst, (lp - (B(U) + (N*N*t*tau)**2/4)/(N*N*t)).max())
okb = worst < 3
devs = []
for (h, N) in ((1, 3), (2, 5)):
    z = cmath.exp(2j*math.pi*h/N); pz = [1]
    for c in range(1, N): pz.append(pz[-1]*(1 + z**c))
    for t in (0.04/N**2, 0.01/N**2, 0.0025/N**2):
        d = 0
        for r in range(N):
            ks = np.array([0, 1, -0.5 + 1j, 2 - 2j])
            d = max(d, np.abs(np.exp(logPr(h, N, t, r, ks))/(pz[r]*2.0**ks) - 1).max())
        devs.append(d/t)
okc = max(devs) < 4*min(devs)
print(f'    (b): largest log|P_r| - (B(U+) + Theta^2/4)/(N^2 t) = {worst:.2f}; (c): |P_r/((-zeta;zeta)_r 2^k) - 1|/t = {[round(x, 1) for x in devs]}')
report('1. Lemma P171: P_r(k) = (-q)_{Nk+r} at integers k; (b) the bound on a grid (e(1/3), e(2/5), Theta <= 2 pi/3) up to a constant; (c) the error is O(t)', ok and okb and okc)
# ---------------- ball arithmetic for the double sums
def setup(h, N, t, mmax, prec):
    ctx.prec = prec
    zs = [acb(arb(1)) if N == 1 else acb(0, 2*arb.pi()*((h*k) % N)/N).exp() for k in range(N)]      # zeta^k
    lg = [acb(0)]; s = acb(0)
    for j in range(1, mmax + 1):
        s += (zs[j % N]*(arb(-t)*j).exp() + 1).log(); lg.append(s)                            # log (-q)_j as a sum of logs (zs[k] is already zeta^k)
    return zs, lg
def coeffs(h, N, t, a, d, zs, lg, mmax):
    c = []
    for m in range(mmax):
        E1 = (a*m*m + d*m)//2
        c.append((-1)**m*zs[E1 % N]*(lg[m] - arb(t)*E1).exp())
    polys = [acb_poly([c[k*N + r] for k in range((mmax - r + N - 1)//N)]) for r in range(N)]
    return polys
def In(h, N, t, b, n, polys, zs):
    rho = (arb(-t)*(b*n)).exp(); X = acb(rho**N); s = acb(0)
    for r in range(N): s += zs[(b*n*r) % N]*acb(rho**r)*polys[r](X)
    return s
def ranges(a, b, N, t, Vmax):
    Mm = max(Mv(a, b, V) for V in np.linspace(0, Vmax, 25))
    A1 = abs(b)*Vmax + math.log(2) + 0.1
    Umax = (A1 + math.sqrt(A1*A1 + 2*a*(Mm + 1)))/a + 0.3
    return int(Umax/(N*t)) + 3*N, int((Mm + 1)/(N*N*t)/math.log(2)) + 150
# ---------------- 2. Theorem 178
def A_expr(h, N, a, b, d, n, v):
    z = cmath.exp(2j*math.pi*h/N); s = 0; p = 1
    for r in range(N):
        if r: p *= 1 + z**r
        s += (-1)**r*z**(((a*r*r + d*r)//2 + b*r*n) % N)*math.exp(-b*v*r)*p
    return s/(1 + 2*math.exp(-b*N*v))
def L_quad(h, N, t, a, b, d, n, hstep=0.02):
    Th0 = math.pi/(a + 0.5); tau0 = Th0/(N*N*t); tau = np.arange(-tau0, tau0 + hstep/2, hstep); k = -0.5 + 1j*tau; tot = 0
    for r in range(N):
        mu = N*k + r
        lg = -t*((a*mu*mu + d*mu)/2 + b*mu*n) + logPr(h, N, t, r, k)
        ph = (-1)**r*cmath.exp(2j*math.pi*(((a*r*r + d*r)//2 + b*r*n) % N)/N)
        # g_{n,r}(k) = (-1)^r zeta^{E1(r)+brn} e^{-t(E1(Nk+r)+b(Nk+r)n)} P_r(k)
        w = np.ones_like(tau); w[0] = w[-1] = 0.5
        tot += ph*0.5*hstep*(w*np.exp(lg)/np.cosh(np.pi*tau)).sum()
    return tot
tab = [((2, -1, 0), 4, -0.035338 - 0.578606j, -0.021065 - 0.563704j), ((1, 1, 1), 7, 0.038252 + 0.021026j, 0.042359 + 0.023205j)]
ok = True; h, N = 1, 3; t = 0.1/9
for (a, b, d), n, It, At in tab:
    mmax, prec = ranges(a, b, N, t, N*n*t + 0.1); zs, lg = setup(h, N, t, mmax, prec)
    I = complex(In(h, N, t, b, n, coeffs(h, N, t, a, d, zs, lg, mmax), zs).mid())
    L = L_quad(h, N, t, a, b, d, n); Ae = A_expr(h, N, a, b, d, n, n*t)
    bnd = math.exp((Mv(a, b, N*n*t) - math.pi**2/(2*a + 1))/(N*N*t))/t
    print(f'    (a, b, d) = {(a, b, d)}, n = {n}: I_n = {I:.6f}, A_n(v)/(1 + 2e^(-bNv)) = {Ae:.6f}, |I_n - L_n| = {abs(I - L):.1e}, bound {bnd:.1e}')
    ok &= abs(I - It) < 1.5e-6 and abs(Ae - At) < 1.5e-6 and abs(I - L) < max(5*bnd, 1e-12)
dl = []
for nt2 in (0.02, 0.005):
    t = nt2/9; a, b, d, n = 2, -1, 0, 5
    mmax, prec = ranges(a, b, N, t, N*n*t + 0.1); zs, lg = setup(h, N, t, mmax, prec)
    dl.append(abs(complex(In(h, N, t, b, n, coeffs(h, N, t, a, d, zs, lg, mmax), zs).mid()) - A_expr(h, N, a, b, d, n, n*t)))
print(f'    I_5 - limit for (2, -1, 0): {dl[0]:.1e} at N^2 t = 0.02, {dl[1]:.1e} at 0.005')
report('2. Theorem 178: the two samples (I_n, the limit expression to the printed digits; |I_n - L_n| within 5 times the bound for T_n or 1e-12); I_5 - limit = 7.2e-4, 1.8e-4', ok and abs(dl[0] - 7.2e-4) < 0.1e-4 and abs(dl[1] - 1.8e-4) < 0.1e-4)
# ---------------- 3., 4.
def froot(h, N, c_, s2=1):
    z = cmath.exp(2j*math.pi*h/N); pz = [1]
    for c in range(1, N): pz.append(pz[-1]*(1 + z**c))
    a, b, cc, d, e = c_['a'], c_['b'], c_['c'], c_['d'], c_['e']
    s = sum((-1)**r*s2**ss*z**(((a*r*r + 2*b*r*ss + cc*ss*ss + d*r + e*ss)//2) % N)*pz[r]/pz[ss] for r in range(N) for ss in range(N))
    return s/3/(1 - s2/2)
def Omega_minus(h, N, c_):
    z = cmath.exp(2j*math.pi*h/N); a, b, cc, d, e = c_['a'], c_['b'], c_['c'], c_['d'], c_['e']; y = yc(cc); x = y**(1/N)
    pz = [1]; px = [1]
    for c in range(1, N): pz.append(pz[-1]*(1 + z**c)); px.append(px[-1]*(1 + z**c*x))
    tot = 0
    for ss in range(N):
        inner = sum((-1)**r*z**(((a*r*r + d*r)//2 + b*r*ss) % N)*x**(b*r)*pz[r] for r in range(N))
        tot += z**(((cc*ss*ss + e*ss)//2) % N)*x**(cc*ss)*px[ss]*inner
    return tot/(1 + 2*y**b)
def rich(v): v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; return (4*v1[1] - v1[0])/3
def run(h, N, ids, kind):
    """kind 'A': f(zeta e^{-t}) for the factors ((-q)_m, 1/(-q)_n); 'B': f/E_beta for ((-q)_m, (-q)_n)."""
    out = {i: [] for i in ids}; elog = {}
    groups = collections.defaultdict(list)
    for i in ids: groups[(C[i]['a'], C[i]['b'], C[i]['d'])].append(i)
    for N2t in (0.02, 0.01, 0.005):
        t = N2t/N**2
        for (a, b, d), mem in groups.items():
            if kind == 'A': nmax = int(N*50/math.log(2)) + 2*N
            else: nmax = int((0.75 + math.sqrt(120*N2t))/(N*t)) + 2*N
            mmax, prec = ranges(a, b, N, t, N*nmax*t + 0.05)
            zs, lg = setup(h, N, t, max(mmax, nmax), prec)
            polys = coeffs(h, N, t, a, d, zs, lg, mmax)
            I = [In(h, N, t, b, n, polys, zs) for n in range(nmax)]
            for i in mem:
                cc, e = C[i]['c'], C[i]['e']; f = acb(0); Eb = acb(0)
                for n in range(nmax):
                    E2 = (cc*n*n + e*n)//2
                    w = zs[E2 % N]*((lg[n] if kind == 'B' else -lg[n]) - arb(t)*E2).exp()
                    f += w*I[n]
                    if kind == 'B' and n % N == 0: Eb += w
                out[i].append(complex(f.mid()) if kind == 'A' else complex((f/Eb).mid()))
                if kind == 'B': elog.setdefault(i, []).append(N2t*float(abs(Eb).log().mid()))
    return out, elog
t0 = time.time(); okA = True; msgs = []
sub36 = [i for i in famA if (C[i]['a'], C[i]['b'], C[i]['c']) in {(2, -1, 1), (1, 1, 2), (3, 2, 3), (1, -1, 3)}]
tabA = {(1, 3): (1.4e-3, 4.1e-2, 3 + 0.57735j), (1, 5): (1.8e-3, 5.4e-2, 4.74536 - 0.84088j), (2, 5): (1.3e-3, 3.5e-2, 3.25464 + 5.61383j), (1, 7): (2.2e-3, 6.3e-2, 2.99454 - 0.80698j)}
for (h, N), ids in (((1, 3), famA), ((1, 5), famA), ((2, 5), sub36), ((1, 7), sub36)):
    res, _ = run(h, N, ids, 'A')
    e_ex = max(abs(rich(res[i]) - froot(h, N, C[i]))/max(1, abs(froot(h, N, C[i]))) for i in ids)
    e_raw = max(abs(res[i][2] - froot(h, N, C[i]))/max(1, abs(froot(h, N, C[i]))) for i in ids)
    f900 = froot(h, N, C[900])
    msgs.append(f'e({h}/{N}): {len(ids)} functions, extrapolated {e_ex:.1e}, at N^2 t = 0.005 {e_raw:.1e}; d900: f° = {f900:.5f}, extrapolated {rich(res[900]):.5f} [{time.time() - t0:.0f} s]')
    eT, rT, fT = tabA[(h, N)]
    okA &= e_ex <= 1.5*eT and abs(e_raw - rT) < 0.15*rT and abs(f900 - fT) < 1e-5 and abs(rich(res[900]) - f900) < 2e-4
for m_ in msgs: print('    ' + m_)
z3 = cmath.exp(2j*math.pi/3)
report('3. Theorem 179: f(zeta e^{-t}) -> f°(zeta) at e(1/3), e(1/5) (194 functions) and e(2/5), e(1/7) (36): extrapolated errors within 1.5 times those of the table, the raw errors at N^2 t = 0.005 as stated (+-15 %), f° of d900 (3 + i/sqrt 3 at e(1/3))',
       okA and len(sub36) == 36 and abs(froot(1, 3, C[900]) - (3 + 1j/3**0.5)) < 1e-12)
t0 = time.time(); okB = True; msgs = []
sub35 = [i for i in famB if (C[i]['a'], C[i]['b'], C[i]['c']) in {(2, -1, 2), (1, 1, 3), (3, 2, 2), (2, 1, 1)}]
for (h, N), ids, tolB, (dref, lref) in (((1, 3), famB, 1.5e-3, (69, (0.1451, 0.1245, 0.1125))), ((2, 5), sub35, 1.0e-3, (702, (0.1142, 0.0951, 0.0838)))):
    res, elog = run(h, N, ids, 'B')
    err = max(abs(rich(res[i]) - Omega_minus(h, N, C[i]))/abs(Omega_minus(h, N, C[i])) for i in ids)
    msgs.append(f'e({h}/{N}): {len(ids)} functions, largest relative error {err:.1e}; N^2 t log|E_beta| for d{dref}: {[round(x, 4) for x in elog[dref]]} (k_c(v_c) = {kc(C[dref]["c"]):.4f}) [{time.time() - t0:.0f} s]')
    okB &= err <= 1.5*tolB and all(abs(x - y) < 2e-4 for x, y in zip(elog[dref], lref))
for m_ in msgs: print('    ' + m_)
mn = min((abs(Omega_minus(h, N, C[i])), i, h, N) for i in famB for N in range(1, 16, 2) for h in (range(N) if N > 1 else [0]) if N == 1 or math.gcd(h, N) == 1)
print(f'    smallest |Omega^-| over the 194 functions and the primitive roots of odd order N <= 15: {mn[0]:.4f} (d{mn[1]} at e({mn[2]}/{mn[3]}))')
report('4. Theorem 180: f/E_beta -> Omega^-(zeta) at e(1/3) (194) and e(2/5) (35) within 1.5 times the errors of the table; N^2 t log|E_beta| as stated; Omega^- != 0 for N <= 15, smallest 0.145 (d4219 at e(2/7))',
       okB and len(sub35) == 35 and abs(mn[0] - 0.145) < 5e-4 and (mn[1], mn[2], mn[3]) in ((4219, 2, 7), (4219, 5, 7)))
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
