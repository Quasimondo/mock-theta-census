"""Independent check of addendum v178, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from alternating.py.
  0. The 15 classes (144 functions) with two factors 1/(-q), one quadratic coefficient odd and the other 2; their census cells at
     roots of even order (all 1/60).
  1. Lemma P172: (a) Phi^-(eps)/E -> phi^{1/2} lambda_{eps+N} at -1 and i; (b) D_r(k) at integers (both signs of Nk + r);
     (d) the left-side bound on the line kappa = -J - 1/2 (numerically, complex128).
  2. Theorem 181 / Observation M54 (a): |I_g + sum_{j<=NJ} c_j(g)| for the four samples, J = 1, 2, 3 (ball arithmetic).
  3. Theorem 182: f/f0 at q = -e^{-t} (N^2 t = 0.04, 0.02, 0.01) for all 144 functions from the double sums (real ball arithmetic,
     the inner sum over the odd variable as an arb_poly evaluated at a real point), two Richardson steps, against C_f(-1)/Lambda_0(-1);
     the set of values per class; the six functions at i; S on a grid (alpha = 3) and the bound S <= -pi^2/6 (alpha = 1);
     M54 (c): the smallest |C_f| for N <= 20.
  The inner variable, its signs and coefficients are read off the census entry; C_f uses the mapping of the notation of §0.
"""
import math, cmath, json, collections, time
import numpy as np
from flint import arb, acb, acb_poly, ctx
from mpmath import mp, polylog as mpolylog, mpf, mpc
from scipy.special import spence
from scipy.optimize import minimize
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
Li2r = lambda x: spence(1 - x)
Afun = lambda u: np.pi**2/6 - Li2r(np.exp(-u))
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
fam = sorted(i for i, c in C.items() if c['cp'] == '' and c['f1'] == '1/(-q)' and c['f2'] == '1/(-q)'
             and ((c['a'] % 2 == 1 and c['c'] == 2) or (c['c'] % 2 == 1 and c['a'] == 2)))
classes = collections.defaultdict(list)
for i in fam: classes[(C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'])].append(i)
cells = collections.defaultdict(dict)
for st in 'ABCD':
    for l in open(f'../../census2/results/stage{st}.jsonl'):
        try: r_ = json.loads(l)
        except json.JSONDecodeError: continue
        cells[int(r_['name'][1:])][(r_['h'], r_['m'])] = r_
ev = [(i, k, r_['kappa_rat'], r_['kappa']) for i in fam for k, r_ in cells[i].items() if k[1] % 2 == 0]
report(f'0. 15 classes, 144 functions; {len(ev)} census cells at roots of even order, all with kappa 1/60',
       len(classes) == 15 and len(fam) == 144 and len(ev) == 186 and all(abs(x - 1/60) < 1e-6 for *_, x in ev))
def roles(c):
    """(alpha, delta, sigma, eps, sigma', inner) with inner = 'm' or 'n' the alternating variable."""
    if c['a'] % 2 == 1 and c['c'] == 2: return c['a'], c['d'], c['s1'], c['e'], c['s2'], 'm'
    return c['c'], c['e'], c['s2'], c['d'], c['s1'], 'n'
# ---------------- constants
def Lam(h, N, e):
    x = PHI**(-1/N); z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N); s = 0; den = 1
    for c in range(N):
        if c: den *= 1 + z(c)*x
        s += z(c*c + e*c//2)*x**(2*c + e/2)/den
    return s
def lam(h, N, e):
    if e >= 0: return Lam(h, N, e)
    return cmath.exp(2j*math.pi*h*((1 + e//2) % N)/N)*lam(h, N, e + 4) - lam(h, N, e + 2)
def lam_s(h, N, e, s): return lam(h, N, e) if s == 1 else PHI**0.5*lam(h, N, e + N)
def Cf(h, N, c):
    al, de, si, ep, sp, _ = roles(c); b = c['b']; M = N//2; z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N); s = 0; poch = 1
    for j in range(1, M + 1):
        if j > 1: poch *= 1 + z(j - 1)
        s += si**j*z(((al - 1)*j*j - (de - 1)*j)//2)*poch*lam_s(h, N, ep - 2*b*j, sp)
    return -2*s
# ---------------- ball arithmetic at q = zeta e^{-t}
def zetas(h, N): return [acb(1) if (h*k) % N == 0 else acb(0, 2*arb.pi()*((h*k) % N)/N).exp() for k in range(N)]
def logpoch(zs, N, t, M):
    lg = [acb(0)]; s = acb(0)
    for j in range(1, M + 1): s += (zs[j % N]*(arb(-t)*j).exp() + 1).log(); lg.append(s)
    return lg
def qpow(zs, N, t, E): return zs[E % N]*(arb(-t)*E).exp()
def inner_polys(zs, N, t, al, de, si, lg, hmax):
    c = []
    for h in range(hmax):
        E = (al*h*h + de*h)//2
        c.append(si**h*zs[E % N]*((arb(-t)*E) - lg[h]).exp())
    return [acb_poly([c[k*N + r] for k in range((hmax - r + N - 1)//N)]) for r in range(N)]
def eval_inner(polys, zs, N, t, b, g):
    rho = (arb(-t)*(b*g)).exp(); X = acb(rho**N); s = acb(0)
    for r in range(N): s += zs[(b*g*r) % N]*acb(rho**r)*polys[r](X)
    return s
# ---------------- 1. Lemma P172
ok = True
for (h, N) in ((1, 2), (1, 4)):
    for e in (-4, -2, 0, 2, 4):
        vals = []
        for N2t in (0.04, 0.02, 0.01):
            t = N2t/N**2; ctx.prec = 200; zs = zetas(h, N); G = int(3/(N*t)); lg = logpoch(zs, N, t, G)
            Pm = acb(0); E = acb(0)
            for g in range(G):
                T = qpow(zs, N, t, g*g + e*g//2)*(-lg[g]).exp()
                Pm += (-1)**g*T
            for bb in range(0, G, N):
                E += qpow(zs, N, t, bb*bb)*(-lg[bb]).exp()
            vals.append(complex((Pm/E).mid()))
        ex = (4*(2*vals[2] - vals[1]) - (2*vals[1] - vals[0]))/3
        ok &= abs(ex - PHI**0.5*lam(h, N, e + N)) < 2e-3*abs(lam(h, N, e + N))
okb = True
for (h, N) in ((1, 2), (1, 4)):
    t = 0.05; z = cmath.exp(2j*math.pi*h/N); qq = lambda i: z**(i % N)*math.exp(-t*i)       # (-q)_inf ~ e^{-pi^2/(6N^2 t)} must not underflow
    for r in range(N):
        for k in range(-3, 4):
            m = N*k + r
            num = np.prod([1 + math.exp(-N*t*k)*qq(i) for i in range(r + 1, 2000)]); den = np.prod([1 + qq(i) for i in range(1, 2000)])
            D = num/den
            if m >= 0: ref = 1/np.prod([1 + qq(i) for i in range(1, m + 1)])
            else:
                j = -m; ref = 2*qq(0)**0*np.prod([1 + qq(i) for i in range(1, j)])*(z**((-(j*(j - 1)//2)) % N)*math.exp(t*j*(j - 1)/2))
            okb &= abs(D - ref) < 1e-9*abs(ref)
report('1. Lemma P172 (a): Phi^-(eps)/E -> phi^{1/2} lambda_{eps+N} at -1 and i for eps = -4..4 (extrapolated, 2e-3); (b) D_r(k) = 1/(-q)_{Nk+r}, and 2 q^{-j(j-1)/2}(-q)_{j-1} at Nk + r = -j', ok and okb)
# (d): left side
worst = -1e9
for (h, N) in ((1, 2), (1, 4)):
    for J in (1, 2, 3):
        for N2t in (0.04, 0.01):
            t = N2t/N**2; z = cmath.exp(2j*math.pi*h/N)
            i = np.arange(1, int(60/t)); qi = z**(i % N)*np.exp(-t*i); lden = np.log(1 + qi).sum()
            for tau in (0.0, 0.5, 2.0, 5.0):
                k = -J - 0.5 + 1j*tau
                for r in range(N):
                    ii = np.arange(r + 1, int(60/t)); qq_ = z**(ii % N)*np.exp(-t*ii)
                    lD = np.log(1 + np.exp(-N*t*k)*qq_).sum() - lden
                    Th = N*N*t*tau
                    bound = (J - 1)*math.log(t) + J*math.log(1 + tau) + (math.pi*Th/2 - Th*Th/4)/(N*N*t)
                    worst = max(worst, lD.real - bound)
print(f'    Lemma P172 (d): largest log|D_r| minus log of t^(J-1)(1+|tau|)^J e^((pi Theta/2 - Theta^2/4)/(N^2 t)): {worst:.2f} (a constant)')
report('   Lemma P172 (d) on the line kappa = -J - 1/2 (J = 1, 2, 3; N = 2, 4; two t; four tau): bounded by a constant', worst < 6)
# ---------------- 2. M54 (a)
samples = [((1, 2), (1, 1, 1, 1), 3, ((4.5e-2, 2.8e-3, 2.9e-4), (2.1e-2, 6.5e-4, 3.3e-5), (1.0e-2, 1.6e-4, 3.9e-6))),
           ((1, 2), (3, 1, -1, -1), 2, ((3.6e-2, 1.5e-3, 2.2e-4), (1.9e-2, 5.3e-4, 2.3e-5), (9.8e-3, 1.4e-4, 3.3e-6))),
           ((1, 4), (1, 3, -1, -1), 5, ((3.8e-2, 2.2e-3, 2.0e-4), (2.0e-2, 5.7e-4, 2.8e-5), (9.9e-3, 1.5e-4, 3.6e-6))),
           ((1, 4), (3, -1, 1, 2), 1, ((3.9e-2, 1.8e-3, 8.1e-5), (2.0e-2, 5.5e-4, 2.4e-5), (9.9e-3, 1.4e-4, 3.4e-6)))]
ok = True; rows = []
for (h, N), (al, de, si, b), g, tabv in samples:
    row = []
    for N2t, tv in zip((0.04, 0.02, 0.01), tabv):
        t = N2t/N**2; hmax = int(6/(N*t)) + 4*N; ctx.prec = int(1.0/(N2t)/math.log(2)) + 200
        zs = zetas(h, N); lg = logpoch(zs, N, t, hmax + 4*N)
        I = eval_inner(inner_polys(zs, N, t, al, de, si, lg, hmax), zs, N, t, b, g)
        vals = []
        for J in (1, 2, 3):
            cs = acb(0)
            for j in range(1, N*J + 1):
                E = ((al - 1)*j*j - (de - 1)*j)//2 - b*j*g
                cs += 2*si**j*qpow(zs, N, t, E)*lg[j - 1].exp() if E >= 0 else 2*si**j*zs[E % N]*((arb(-t)*E).exp())*lg[j - 1].exp()
            vals.append(float(abs(I + cs).mid()))
        row.append(vals); ok &= all(abs(v - w) < 0.06*w for v, w in zip(vals, tv))
    rows.append(row)
for (z_, p_, g_, _), rw in zip(samples, rows): print(f'    zeta = e({z_[0]}/{z_[1]}), (alpha, delta, sigma, b) = {p_}, g = {g_}: ' + '; '.join(', '.join(f'{x:.1e}' for x in v) for v in rw))
report('2. Theorem 181 / M54 (a): |I_g + sum_{j<=NJ} c_j(g)| for the four samples and J = 1, 2, 3 as in the table (within 6 %); halving t divides it by about 2^J', ok)
# ---------------- 3. Theorem 182
def f_over_f0(h, N, ids, N2t):
    t = N2t/N**2; zs0 = None; out = {}
    groups = collections.defaultdict(list)
    for i in ids: groups[roles(C[i])[:3] + (C[i]['b'], roles(C[i])[5])].append(i)
    Vmax = 2.4; Gmax = int(Vmax/(N*t)) + 2*N
    for (al, de, si, b, inner), mem in groups.items():
        Umax = (abs(b)*Vmax + math.sqrt(b*b*Vmax*Vmax + 2*al*(math.pi**2/6 + 2)))/al + 0.5
        hmax = int(Umax/(N*t)) + 4*N
        peak = max(max(-al*U*U/2 - b*V*U + float(Afun(max(U, 1e-12))) for U in np.linspace(0, Umax, 200)) for V in np.linspace(0, Vmax, 25))
        ctx.prec = int((peak + 1)/N2t/math.log(2)) + 150
        zs = zetas(h, N); lg = logpoch(zs, N, t, max(hmax, Gmax) + 4)
        polys = inner_polys(zs, N, t, al, de, si, lg, hmax)
        I = [eval_inner(polys, zs, N, t, b, g) for g in range(Gmax)]
        f0 = sum((qpow(zs, N, t, g*g)*(-lg[g]).exp() for g in range(Gmax)), acb(0))
        for i in mem:
            _, _, _, ep, sp, _ = roles(C[i]); f = acb(0)
            for g in range(Gmax): f += sp**g*qpow(zs, N, t, g*g + ep*g//2)*(-lg[g]).exp()*I[g]
            out[i] = complex((f/f0).mid())
    return out
def rich(v): v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; return (4*v1[1] - v1[0])/3
t0 = time.time()
res = [f_over_f0(1, 2, fam, x) for x in (0.04, 0.02, 0.01)]
L0 = Lam(1, 2, 0); errc = {}; okv = True
sets = {(1, -1, 2, -1, 1): (-1, 0, 1), (1, -1, 2, 1, 1): (-1, 0, 1), (1, 1, 2, -1, 1): (0, 1, 2), (1, 1, 2, 1, 1): (0, 1, 2),
        (3, -1, 2, -1, 1): (-1, 0, 1), (3, 1, 2, -1, 1): (0, 1, 2), (3, 2, 2, -1, 1): (0, 1, 2), (2, -1, 1, -1, 1): (-1.5, -0.5, 0.5),
        (2, 1, 1, -1, 1): (-0.5, 0.5, 1.5), (2, -1, 3, -1, 1): (-1.5, -0.5, 0.5), (2, -1, 3, 1, 1): (-1, 0, 1), (2, 1, 3, -1, 1): (-0.5, 0.5, 1.5),
        (2, 1, 3, 1, 1): (0, 1, 2), (2, 2, 3, -1, 1): (0.5, 1.5, 2.5), (2, 2, 3, 1, 1): (0, 1, 2)}
tab_err = {(1, -1, 2, -1, 1): 1.2e-5, (1, -1, 2, 1, 1): 2.2e-5, (1, 1, 2, -1, 1): 1.4e-4, (1, 1, 2, 1, 1): 2.0e-4, (3, -1, 2, -1, 1): 1.3e-4,
           (3, 1, 2, -1, 1): 5.9e-5, (3, 2, 2, -1, 1): 4.4e-4, (2, -1, 1, -1, 1): 2.8e-5, (2, 1, 1, -1, 1): 2.1e-4, (2, -1, 3, -1, 1): 1.1e-4,
           (2, -1, 3, 1, 1): 9.9e-5, (2, 1, 3, -1, 1): 5.1e-5, (2, 1, 3, 1, 1): 4.6e-5, (2, 2, 3, -1, 1): 3.9e-4, (2, 2, 3, 1, 1): 3.2e-4}
for k, ids in classes.items():
    e_ = 0; exps = set()
    for i in ids:
        lim = Cf(1, 2, C[i])/L0
        e_ = max(e_, abs(rich([r_[i] for r_ in res]) - lim)/abs(lim))
        x = abs(lim.real)/2; ex = math.log(x)/math.log(PHI); exps.add(round(ex*2)/2)
        okv &= abs(lim.imag) < 1e-12 and abs(ex - round(ex*2)/2) < 1e-9
    errc[k] = e_; okv &= sorted(exps) == sorted(sets[k])
print('    largest relative error by class at q = -1:', {k: f'{v:.1e}' for k, v in errc.items()}, f'[{time.time() - t0:.0f} s]')
report('3. Theorem 182 at q = -e^{-t}: f/f0 -> C_f(-1)/Lambda_0(-1) for all 144 functions, each class within 1.5 times its error in the table (largest 4.4e-4); the values in each class are +-2 phi^k with the exponents of the table',
       all(errc[k] <= 1.5*tab_err[k] for k in errc) and okv)
six = [259, 53, 2973, 3511, 1660, 1054]
resi = [f_over_f0(1, 4, six, x) for x in (0.04, 0.02, 0.01)]
Li0 = Lam(1, 4, 0); ei = max(abs(rich([r_[i] for r_ in resi]) - Cf(1, 4, C[i])/Li0)/abs(Cf(1, 4, C[i])/Li0) for i in six)
report(f'   at zeta = i: the six functions within {ei:.1e} (the addendum: 1.6e-4)', ei < 2.4e-4)
# S
mp.dps = 20
def Sval(al, b):
    Th0 = math.pi/(2*al - 1)
    Us = np.linspace(0, 4, 401); ReL = np.array([float(mpolylog(2, mp.exp(mpc(-u, -Th0))).real) for u in Us])
    Vs = np.linspace(0, 3, 301)[None, :]; U = Us[:, None]
    with np.errstate(divide='ignore', invalid='ignore'):
        H = -al*U*U/2 - b*U*Vs - Vs*Vs + np.nan_to_num(Afun(np.maximum(Vs, 1e-300))) + np.pi**2/6 - ReL[:, None]
    return H.max() + al*Th0**2/2 - math.pi*Th0, (Us[np.unravel_index(H.argmax(), H.shape)[0]], Vs[0, np.unravel_index(H.argmax(), H.shape)[1]])
Sv = {(al, b): Sval(al, b) for (al, b) in ((1, -1), (1, 1), (3, -1), (3, 1), (3, 2))}
print('    S on a 401 x 301 grid:', {k: round(v[0], 3) for k, v in Sv.items()}, f'(pi^2/15 = {math.pi**2/15:.3f}, -pi^2/6 = {-math.pi**2/6:.3f})')
alph = {(roles(C[ids[0]])[0], k[1]) for k, ids in classes.items()}
report('   S < pi^2/15 for every (alpha, b) of the 15 classes: 0.35 (alpha = 3, b = -1), 0.16 (b = 1, 2); S <= -pi^2/6 for alpha = 1, |b| = 1',
       alph <= set(Sv) and abs(Sv[(3, -1)][0] - 0.35) < 0.01 and abs(Sv[(3, 1)][0] - 0.16) < 0.01 and abs(Sv[(3, 2)][0] - 0.16) < 0.01
       and Sv[(1, -1)][0] <= -math.pi**2/6 + 1e-9 and Sv[(1, 1)][0] <= -math.pi**2/6 + 1e-9)
# M54 (c)
mn = min((abs(Cf(h, N, C[i])), i, h, N) for i in fam for N in range(2, 21, 2) for h in range(1, N) if math.gcd(h, N) == 1)
report(f'4. M54 (c): smallest |C_f(zeta)| over the 144 functions and the primitive roots of even order N <= 20: {mn[0]:.4f} (d{mn[1]} at e({mn[2]}/{mn[3]})) = 2 phi^(-3/2) |Lambda_0(-1)|',
       abs(mn[0] - 1.837) < 1e-3 and mn[1] == 966 and mn[3] == 2 and abs(mn[0] - 2*PHI**-1.5*abs(L0)) < 1e-12)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
