"""Independent check of addendum v180, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from truncating.py.
  0. The 62 classes (616 functions) with a factor (-q): cases A (272), B (200), C (144 = 78 + 66); the census cells at even order.
  1. Lemma P174: (a) max_g of log|(-q)_g| + A(Ntg)/(N^2 t) - (1/2) log(1/t) stays bounded as t falls (N = 2, 4, 6), and without the
     t^{-1/2} it grows; (b) (-zeta; zeta)_g = 0 exactly for g >= M; (c) the sum divided by t^{G/N - 1/2} does not grow.
     Lemma P175: S_F by my own cells (h = 0.004 on [0, 4]^2) for the twelve forms of case A; the b >= 0 and alpha = 1 statements.
  2. Theorems 185, 186 / M56 (a): f at zeta e^{-t} (ball arithmetic; the 1/(-q) variable as polynomials in the block index at a real
     point) against the truncated sums for the nine samples; M56 (b): all 272 (A) and 200 (B) at q = -e^{-t}, t = 0.005; the seven
     functions at other roots.
  3. Theorem 187 and case C: f/f0 at q = -e^{-t} for all 144 functions (N^2 t = 0.04, 0.02, 0.01, two Richardson steps) against the
     constants; the values -phi^{3/2}, phi^{-1/2}, -phi^{1/2}; four functions at i.
  4. M56 (c): the smallest moduli of the limits and constants for N <= 20.
"""
import math, cmath, json, collections, time
import numpy as np
from flint import arb, acb, acb_poly, ctx
from mpmath import mp, polylog as mpolylog, mpc
from scipy.special import spence
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
Afun = lambda u: np.pi**2/6 - spence(1 - np.exp(-u))
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
fam = sorted(i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)') and '(-q)' in (c['f1'], c['f2']))
def case(c):
    if c['f1'] == '(-q)' and c['f2'] == '(-q)': return 'B'
    other = c['c'] if c['f1'] == '(-q)' else c['a']
    return 'A' if other % 2 else 'C'
def roles(c):
    """(a_g, d_g, s_g; alpha, delta, sigma) with g the variable with (-q), h the one with 1/(-q)."""
    if c['f1'] == '(-q)': return c['a'], c['d'], c['s1'], c['c'], c['e'], c['s2']
    return c['c'], c['e'], c['s2'], c['a'], c['d'], c['s1']
cnt = collections.Counter(case(C[i]) for i in fam)
cC_sign = sum(1 for i in fam if case(C[i]) == 'C' and roles(C[i])[5] == -1)
cells = collections.defaultdict(dict)
for st in 'ABCD':
    for l in open(f'../../census2/results/stage{st}.jsonl'):
        try: r_ = json.loads(l)
        except json.JSONDecodeError: continue
        cells[int(r_['name'][1:])][(r_['h'], r_['m'])] = r_
evA = [r_['kappa'] for i in fam if case(C[i]) == 'A' for k, r_ in cells[i].items() if k[1] % 2 == 0]
nA = len({i for i in fam if case(C[i]) == 'A' for k in cells[i] if k[1] % 2 == 0})
evC = [r_['kappa'] for i in fam if case(C[i]) == 'C' for k, r_ in cells[i].items() if k[1] % 2 == 0]
nC = len({i for i in fam if case(C[i]) == 'C' for k in cells[i] if k[1] % 2 == 0})
evB = sum(1 for i in fam if case(C[i]) == 'B' for k in cells[i] if k[1] % 2 == 0)
print(f'    cases {dict(cnt)}; case C with a sign on the growing variable: {cC_sign}; probed at even order: A {nA} functions / {len(evA)} cells, C {nC} / {len(evC)}, B {evB} cells')
report('0. 616 functions in 62 classes: A 272, B 200, C 144 (66 with a sign on the growing variable); census at even order: A 128 functions, 1,536 cells, all 0; C 66 functions, 126 cells, all 1/60; B not probed',
       len(fam) == 616 and len({(C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'], C[i]['f1'], C[i]['f2']) for i in fam}) == 62 and cnt == {'A': 272, 'B': 200, 'C': 144}
       and cC_sign == 66 and nA == 128 and len(evA) == 1536 and max(map(abs, evA)) < 1e-4 and nC == 66 and len(evC) == 126 and all(abs(x - 1/60) < 1e-6 for x in evC) and evB == 0)
# ---------------- 1. Lemma P174
ok = True; grow = []
for N in (2, 4, 6):
    M = N//2; z = cmath.exp(2j*math.pi/N); qs = []; qs0 = []
    for t in (1e-2/N**2, 2.5e-3/N**2, 6.25e-4/N**2):
        g = np.arange(1, int(6/(N*t))); lp = np.concatenate([[0], np.cumsum(np.log(np.abs(1 + z**(g % N)*np.exp(-t*g))))])
        gg = np.arange(len(lp)); V = N*t*gg
        AV = np.concatenate([[0], Afun(V[1:])])
        qs.append((lp + AV/(N*N*t) - 0.5*math.log(1/t)).max()); qs0.append((lp + AV/(N*N*t)).max())
    ok &= max(qs) < 3 and qs[-1] <= qs[0] + 0.1          # bounded above (for N = 2 it even falls, the t^(-1/2) is not needed there)
    grow.append(qs0[-1] - qs0[0])
p = [1]
okb = True
for N in range(2, 21, 2):
    for hh in range(1, N):
        if math.gcd(hh, N) != 1: continue
        z = cmath.exp(2j*math.pi*hh/N); pr = 1
        for g in range(0, 2*N):
            if g: pr *= 1 + z**g
            okb &= (abs(pr) < 1e-9) == (g >= N//2)
okc = True; quots = []
for N in (2, 4):
    z = cmath.exp(2j*math.pi/N)
    for G in (N, 2*N, 3*N):
        qv = []
        for t in (1e-3, 2.5e-4, 6.25e-5):
            g = np.arange(1, int(8/(N*t))); lp = np.concatenate([[0], np.cumsum(np.log(np.abs(1 + z**(g % N)*np.exp(-t*g))))])
            gg = np.arange(len(lp)); terms = np.exp(-1.0*t*gg**2/2 + 1.0*t*gg + lp)
            qv.append(terms[G:].sum()/t**(G/N - 0.5))
        quots.append(qv); okc &= qv[2] <= qv[0]*1.01
print(f'    (a): growth of the maximum without t^(-1/2) over a factor 16 in t: {[round(x, 2) for x in grow]} (N = 2, 4, 6); (c) quotients: {[[f"{x:.2g}" for x in q] for q in quots]}')
report('1. Lemma P174: (a) bounded with the factor t^{-1/2} (N = 2, 4, 6), growing without it for N = 4, 6; (b) (-zeta;zeta)_g = 0 exactly for g >= M (N <= 20); (c) the quotients do not grow as t falls', ok and okb and okc and grow[0] < 0.1 and grow[1] > 0.3 and grow[2] > 0.3)
# Lemma P175
mp.dps = 30; h = 0.004; G_ = np.round(np.arange(0, 4 + h/2, h), 10)
R5 = np.array([float(mp.pi**2/6 - mpolylog(2, mp.exp(mpc(-u, -mp.pi/5))).real) for u in G_])
AG = np.concatenate([[0], Afun(G_[1:])])
forms = sorted({(roles(C[i])[0], C[i]['b'], roles(C[i])[3]) for i in fam if case(C[i]) == 'A'})
Th = math.pi/5; okf = True; vals = {}
for (ag, b, al) in forms:
    if b >= 0 or al == 1:
        okf &= (b >= 0) or (al == 1 and ag >= b*b)
        continue
    u = G_[:-1][:, None]; v = G_[:-1][None, :]
    cellb = (-3*u*u/2 - ag*v*v/2 + (u + h)*(v + h) - AG[:-1][None, :] + R5[1:][:, None]).max() + 1.5*Th**2 - math.pi*Th + 1e-9
    grid = (-3*G_[:, None]**2/2 - ag*G_[None, :]**2/2 + G_[:, None]*G_[None, :] - AG[None, :] + R5[:, None]).max() + 1.5*Th**2 - math.pi*Th
    lam = min(np.linalg.eigvalsh([[1.5, 0.5], [0.5, ag/2]]))
    outside = -lam*16 + max(R5.max(), math.pi**2/6) + 1.5*Th**2 - math.pi*Th
    vals[ag] = (cellb, grid, outside)
print(f'    case A forms (a_g, b, alpha): {forms}; S_F for alpha = 3, b = -1: { {k: tuple(round(x, 4) for x in v) for k, v in vals.items()} }')
report('   Lemma P175: twelve forms; b >= 0 or alpha = 1 (with a_g >= b^2) for all but (a_g, -1, 3), a_g = 1, 2, 3; there my cell bound is -0.4470 and the grid value -0.4498, outside the square below -1.5',
       len(forms) == 12 and okf and set(vals) == {1, 2, 3} and all(abs(v[0] + 0.4470) < 2e-4 and abs(v[1] + 0.4498) < 2e-4 and v[2] < -1.5 for v in vals.values()))
# ---------------- ball arithmetic
def zetas(hh, N): return [acb(1) if (hh*k) % N == 0 else acb(0, 2*arb.pi()*((hh*k) % N)/N).exp() for k in range(N)]
def logpoch(zs, N, t, M):
    lg = [acb(0)]; s = acb(0)
    for j in range(1, M + 1): s += (zs[j % N]*(arb(-t)*j).exp() + 1).log(); lg.append(s)
    return lg
def qp(zs, N, t, E): return zs[E % N]*(arb(-t)*E).exp()
def inner_polys(zs, N, t, al, de, si, lg, hmax):
    c = [si**m*qp(zs, N, t, (al*m*m + de*m)//2)*(-lg[m]).exp() for m in range(hmax)]
    return [acb_poly([c[k*N + r] for k in range((hmax - r + N - 1)//N)]) for r in range(N)]
def eval_inner(polys, zs, N, t, b, n):
    rho = (arb(-t)*(b*n)).exp(); X = acb(rho**N); s = acb(0)
    for r in range(N): s += zs[(b*n*r) % N]*acb(rho**r)*polys[r](X)
    return s
def peakG(al, b, Vmax):
    U = np.linspace(1e-9, 12, 600)
    return max((-al*U*U/2 - b*V*U + Afun(U)).max() for V in np.linspace(0, Vmax, 30))
def fval(hh, N, t, c_, with_f0=False):
    N2t = N*N*t
    if case(c_) == 'B':
        a, b, cc, d, e, s1, s2 = c_['a'], c_['b'], c_['c'], c_['d'], c_['e'], c_['s1'], c_['s2']
        lam = min(np.linalg.eigvalsh([[a/2, b/2], [b/2, cc/2]])); K = int(math.sqrt(60/(lam*t))) + 4*N
        ctx.prec = 200; zs = zetas(hh, N); lg = logpoch(zs, N, t, K)
        w = [lg[m].exp() for m in range(K)]
        f = acb(0)
        for m in range(K):
            for n in range(K):
                E = (a*m*m + 2*b*m*n + cc*n*n + d*m + e*n)//2
                if t*E > 80: continue
                f += s1**m*s2**n*qp(zs, N, t, E)*w[m]*w[n]
        return f, zs, lg
    ag, dg, sg, al, de, si = roles(c_); b = c_['b']
    Vmax = math.sqrt(120*N2t/ag) + 0.4 if case(c_) == 'A' else 2.4
    Gmax = int(Vmax/(N*t)) + 4*N
    Umax = (abs(b)*Vmax + math.sqrt(b*b*Vmax*Vmax + 2*al*(math.pi**2/6 + 2)))/al + 0.5
    hmax = int(Umax/(N*t)) + 4*N
    ctx.prec = int((max(peakG(al, b, Vmax), 0) + 1)/N2t/math.log(2)) + 200
    zs = zetas(hh, N); lg = logpoch(zs, N, t, max(hmax, Gmax) + 4*N)
    polys = inner_polys(zs, N, t, al, de, si, lg, hmax)
    f = acb(0)
    for g in range(Gmax):
        T = sg**g*qp(zs, N, t, (ag*g*g + dg*g)//2)*lg[g].exp()
        f += T*eval_inner(polys, zs, N, t, b, g)
    if with_f0:
        f0 = sum((qp(zs, N, t, n*n)*(-lg[n]).exp() for n in range(hmax)), acb(0))
        return f, f0
    return f, zs, lg
def truncA(zs, N, t, lg, c_, JN):
    ag, dg, sg, al, de, si = roles(c_); b = c_['b']; s = acb(0)
    for g in range(JN):
        T = sg**g*qp(zs, N, t, (ag*g*g + dg*g)//2)*lg[g].exp()
        for j in range(1, JN + 1):
            s += T*2*si**j*qp(zs, N, t, ((al - 1)*j*j - (de - 1)*j)//2 - b*j*g)*lg[j - 1].exp()
    return -s
def truncB(zs, N, t, lg, c_, JN):
    a, b, cc, d, e, s1, s2 = c_['a'], c_['b'], c_['c'], c_['d'], c_['e'], c_['s1'], c_['s2']
    return sum((s1**m*s2**n*qp(zs, N, t, (a*m*m + 2*b*m*n + cc*n*n + d*m + e*n)//2)*(lg[m] + lg[n]).exp() for m in range(JN) for n in range(JN)), acb(0))
def mk(a, d, s1, c, e, s2, b, f1, f2): return dict(a=a, d=d, s1=s1, c=c, e=e, s2=s2, b=b, f1=f1, f2=f2)
QQ, IQ = '(-q)', '1/(-q)'
samples = [((1, 2), mk(2, 0, -1, 3, 1, 1, 1, QQ, IQ), ((7.6e-2, 3.9e-2, 2.0e-2), (3.8e-3, 1.1e-3, 2.9e-4), (1.2e-4, 4.8e-5, 6.7e-6))),
           ((1, 2), mk(2, 2, -1, 1, 1, 1, -1, QQ, IQ), ((8.4e-2, 4.1e-2, 2.0e-2), (4.8e-3, 1.2e-3, 3.0e-4), (4.4e-4, 5.7e-5, 7.3e-6))),
           ((1, 2), mk(3, 1, -1, 3, -1, 1, -1, IQ, QQ), ((2.5e-3, 7.8e-4, 2.1e-4), (3.5e-3, 1.1e-3, 2.8e-4), (1.8e-4, 3.2e-6, 2.5e-7))),
           ((1, 4), mk(1, 1, 1, 3, 1, 1, -1, QQ, IQ), ((6.0e-3, 2.1e-3, 5.7e-4), (1.4e-2, 4.3e-3, 1.2e-3), (8.9e-4, 1.7e-6, 6.5e-8))),
           ((1, 4), mk(2, 0, -1, 3, 3, 1, 2, QQ, IQ), ((2.4e-1, 1.2e-1, 6.0e-2), (1.2e-2, 3.4e-3, 8.8e-4), (6.5e-4, 1.5e-4, 2.1e-5))),
           ((1, 6), mk(3, -1, -1, 1, 3, 1, 1, IQ, QQ), ((3.4e-3, 7.2e-4, 2.0e-4), (1.5e-2, 4.6e-3, 1.2e-3), (1.2e-3, 9.8e-6, 6.2e-7))),
           ((1, 2), mk(2, 1, -1, 3, 1, 1, -1, QQ, QQ), ((3.6e-2, 1.9e-2, 9.7e-3), (1.8e-3, 5.1e-4, 1.4e-4), (1.3e-4, 2.2e-5, 3.2e-6))),
           ((1, 4), mk(3, 1, -1, 3, -1, 1, 2, QQ, QQ), ((1.2e-1, 6.6e-2, 3.5e-2), (5.6e-3, 1.7e-3, 4.8e-4), (3.8e-4, 7.0e-5, 1.1e-5))),
           ((1, 6), mk(1, 1, -1, 2, 0, 1, 1, QQ, QQ), ((5.9e-3, 1.7e-3, 4.8e-4), (1.2e-2, 3.5e-3, 9.3e-4), (2.8e-5, 1.1e-6, 3.6e-8)))]
t0 = time.time(); ok = True; ords = []
for (hh, N), c_, tab in samples:
    out = {J: [] for J in (1, 2, 3)}
    for N2t in (0.04, 0.02, 0.01):
        t = N2t/N**2; f, zs, lg = fval(hh, N, t, c_)
        for J in (1, 2, 3):
            tr = truncB(zs, N, t, lg, c_, N*J) if case(c_) == 'B' else truncA(zs, N, t, lg, c_, N*J)
            out[J].append(float(abs(f - tr).mid()))
    for J in (1, 2, 3):
        ords.append(math.log(out[J][1]/out[J][2])/math.log(2)); ok &= all(abs(x - y) < 0.06*y for x, y in zip(out[J], tab[J - 1])) and ords[-1] > J - 0.35
    print(f'    e({hh}/{N}) case {case(c_)} ' + '; '.join(', '.join(f'{x:.1e}' for x in out[J]) for J in (1, 2, 3)) + f' [{time.time() - t0:.0f} s]')
report(f'2. Theorems 185, 186 / M56 (a): the nine samples as in the table (within 6 %); orders between the last two steps at least J - 0.35 (smallest for J = 3: {min(ords[2::3]):.2f})', ok)
# all of A and B at q = -1
t = 0.005; wA = 0; wB = 0; plusA = 0; limA = 0
for i in fam:
    c_ = C[i]
    if case(c_) == 'C': continue
    f, zs, lg = fval(1, 2, t, c_)
    if case(c_) == 'A':
        tr = truncA(zs, 2, t, lg, c_, 6); wA = max(wA, float(abs(f - tr).mid()))
        ag, dg, sg, al, de, si = roles(c_); lim = -2*si*(-1)**(((al - de)//2) % 2); plusA += lim > 0
    else:
        tr = truncB(zs, 2, t, lg, c_, 6); wB = max(wB, float(abs(f - tr).mid()))
print(f'    q = -e^(-0.005): A within {wA:.2e} of g < 6, j <= 6 (limit +2 for {plusA}); B within {wB:.2e} of m, n < 6  [{time.time() - t0:.0f} s]')
report('   M56 (b): all 272 of case A within 6.1e-5 of the truncated sum (limit +2 for 136, -2 for 136); all 200 of case B within 2.6e-5', wA < 6.15e-5 and plusA == 136 and wB < 2.65e-5)
def fnat(hh, N, c_):
    z = lambda k: cmath.exp(2j*math.pi*hh*(k % N)/N); M = N//2
    p = [1]
    for g in range(1, N): p.append(p[-1]*(1 + z(g)))
    if case(c_) == 'B':
        a, b, cc, d, e, s1, s2 = c_['a'], c_['b'], c_['c'], c_['d'], c_['e'], c_['s1'], c_['s2']
        return sum(s1**m*s2**n*z((a*m*m + 2*b*m*n + cc*n*n + d*m + e*n)//2)*p[m]*p[n] for m in range(M) for n in range(M))
    ag, dg, sg, al, de, si = roles(c_); b = c_['b']
    return -2*sum(sg**g*si**j*z((ag*g*g + dg*g)//2 + ((al - 1)*j*j - (de - 1)*j)//2 - b*j*g)*p[g]*p[j - 1] for g in range(M) for j in range(1, M + 1))
others = [(2190, 1, 4, -2, -2.066 + 0.005j), (3902, 1, 6, 7 - 3**0.5*1j, 7.003 - 1.711j), (4699, 3, 8, -3.515 - 1.029j, -3.506 - 1.016j),
          (126, 1, 10, 56.867 - 17.119j, 57.643 - 17.546j), (788, 1, 4, 2 + 8j, 1.975 + 7.932j), (4705, 1, 6, 4 - 2*3**0.5*1j, 3.927 - 3.398j), (1244, 3, 8, -4.314 - 6.243j, -4.354 - 6.375j)]
ok = True
for i, hh, N, lim, fv in others:
    f, zs, lg = fval(hh, N, 0.02/N**2, C[i])
    ok &= abs(fnat(hh, N, C[i]) - lim) < 2e-3 and abs(complex(f.mid()) - fv) < 2e-3
report('   the seven functions at other roots (N^2 t = 0.02): limits f^natural(zeta), f(zeta) and the values of f as in the table', ok)
# ---------------- 3. case C
def Lam(hh, N, e):
    x = PHI**(-1/N); z = lambda k: cmath.exp(2j*math.pi*hh*(k % N)/N); s = 0; den = 1
    for c in range(N):
        if c: den *= 1 + z(c)*x
        s += z(c*c + e*c//2)*x**(2*c + e/2)/den
    return s
def lam(hh, N, e):
    if e >= 0: return Lam(hh, N, e)
    return cmath.exp(2j*math.pi*hh*((1 + e//2) % N)/N)*lam(hh, N, e + 4) - lam(hh, N, e + 2)
def lam_s(hh, N, e, s): return lam(hh, N, e) if s == 1 else PHI**0.5*lam(hh, N, e + N)
def constC(hh, N, c_):
    ag, dg, sg, al, ep, sp = roles(c_); b = c_['b']; z = lambda k: cmath.exp(2j*math.pi*hh*(k % N)/N); s = 0; p = 1
    for g in range(N//2):
        if g: p *= 1 + z(g)
        s += sg**g*z((ag*g*g + dg*g)//2)*p*lam_s(hh, N, ep + 2*b*g, sp)
    return s
def rich(v): v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; return (4*v1[1] - v1[0])/3
L0 = Lam(1, 2, 0)
vs = sorted({round((lam_s(1, 2, e, -1)/L0).real, 5) for e in (0, 2, 4)})
ok = vs == sorted([round(-PHI**1.5, 5), round(PHI**-0.5, 5), round(-PHI**0.5, 5)])
famC = [i for i in fam if case(C[i]) == 'C']; worst = {1: 0, -1: 0}
for i in famC:
    v = []
    for N2t in (0.04, 0.02, 0.01):
        f, f0 = fval(1, 2, N2t/4, C[i], with_f0=True); v.append(complex((f/f0).mid()))
    cst = constC(1, 2, C[i])/L0; sp = roles(C[i])[5]
    worst[sp] = max(worst[sp], abs(rich(v) - cst)/abs(cst))
print(f'    case C at q = -1: largest relative error {worst[1]:.1e} (no sign, 78), {worst[-1]:.1e} (sign, 66) [{time.time() - t0:.0f} s]')
oki = True; wi = 0
for i in [i for i in famC if roles(C[i])[5] == -1][:2] + [i for i in famC if roles(C[i])[5] == 1][:2]:
    v = []
    for N2t in (0.04, 0.02, 0.01):
        f, f0 = fval(1, 4, N2t/16, C[i], with_f0=True); v.append(complex((f/f0).mid()))
    cst = constC(1, 4, C[i])/Lam(1, 4, 0); wi = max(wi, abs(rich(v) - cst)/abs(cst))
report(f'3. Theorem 187 and case C: at q = -1 the 144 functions extrapolate to the constants within {max(worst.values()):.1e} (the addendum: 2.2e-4 for 78); the values -phi^(3/2), phi^(-1/2), -phi^(1/2); four functions at i within {wi:.1e} (6.8e-5)',
       ok and max(worst.values()) < 3.3e-4 and wi < 1e-4)
# ---------------- 4. M56 (c)
roots = [(hh, N) for N in range(2, 21, 2) for hh in range(1, N) if math.gcd(hh, N) == 1]
mA = min((abs(fnat(hh, N, C[i])), i) for i in fam if case(C[i]) == 'A' for hh, N in roots)
mB = min((abs(fnat(hh, N, C[i])), i) for i in fam if case(C[i]) == 'B' for hh, N in roots)
mC = min((abs(constC(hh, N, C[i])), i, hh, N) for i in famC if roles(C[i])[5] == -1 for hh, N in roots)      # the constants of Theorem 187 (sign on the growing variable)
mC171 = min((abs(constC(hh, N, C[i])), i, hh, N) for i in famC if roles(C[i])[5] == 1 for hh, N in roots)
nAv = sum(1 for i in fam if case(C[i]) == 'A')*len(roots)
print(f'    smallest moduli: A {mA[0]:.3f} ({nAv} values), B {mB[0]:.3f}, Theorem 187 {mC[0]:.3f} (d{mC[1]} at e({mC[2]}/{mC[3]})), Theorem 171 {mC171[0]:.4f} (d{mC171[1]}, = |Lambda_4(-1)|)')
report('4. M56 (c): no limit or constant is 0 for N <= 20; smallest moduli 0.758 (A, 12,240 values), 0.350 (B), 1.335 (C, d1583 at i)',
       nAv == 12240 and abs(mA[0] - 0.758) < 1e-3 and abs(mB[0] - 0.350) < 1e-3 and abs(mC[0] - 1.335) < 1e-3 and mC[1] == 1583 and mC[3] == 4)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
