"""Addendum v177: a sign on a variable with the factor (-q)_m at a root of unity zeta of odd order N, q = zeta e^{-t}
   (Lemma P171, Theorems 178, 179, 180, Observation M53).  The contour of v176 in the block index k, m = N k + r.
python3 oddroots.py     about 8 minutes; python-flint, scipy; reads ../../census2 (cands2.json, results/stage*.jsonl), writes nothing
"""
import cmath, collections, json, math, os, sys, time
from scipy.optimize import brentq
from scipy.special import spence
from flint import arb, acb, ctx
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-116s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
PI2 = math.pi**2; L2 = math.log(2)
Bf = lambda u: float(spence(1 + math.exp(-u))) + PI2/12
yc = lambda c: brentq(lambda y: y**c*(1 + y) - 1, 0, 1)
kc = lambda c: -c*math.log(yc(c))**2/2 + Bf(-math.log(yc(c)))
rich = lambda v: (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
cells = collections.defaultdict(dict)
for st in 'ABCD':
    p = os.path.join(C2, 'results', 'stage%s.jsonl' % st)
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l); cells[int(r['name'][1:])][(r['h'], r['m'])] = r['kappa']
key = lambda x: (x['a'], x['b'], x['c'], x['s1'], x['s2'], x['f1'], x['f2'])
groups = collections.defaultdict(list)
for i, x in cands.items():
    if x['cp'] == '': groups[key(x)].append(i)
GA = {k: v for k, v in groups.items() if (k[5], k[6]) == ('(-q)', '(-q)') and k[3] == -1}
GB = {k: v for k, v in groups.items() if (k[5], k[6]) == ('(-q)', '1/(-q)') and k[3] == -1}
print('Part 0. The two families of v176: %d and %d functions' % (sum(map(len, GA.values())), sum(map(len, GB.values()))))
odd_cells = [(i, hm, km) for v in GB.values() for i in v for hm, km in cells[i].items() if hm[1] % 2 == 1]
check('census: the %d cells at roots of odd order (orders %s) of the 194 functions with ((-q)_m, 1/(-q)_n) all have the exponent 0' % (len(odd_cells), sorted({hm[1] for i, hm, km in odd_cells})),
      all(abs(km) < 1e-4 for i, hm, km in odd_cells) and len(odd_cells) > 194)

def qz(h, N, t): return (acb(0, 2*h)*acb.pi()/N).exp()*arb(-t).exp()
class Q:
    """q = e(h/N) e^{-t}; powers as zeta^{k mod N} * u^k, so that no rotation is iterated (iterated complex balls lose 0.45 bits a step)"""
    def __init__(self, h, N, t):
        self.N = N; self.t = t; self.u = arb(-t).exp(); self.zp = [(acb(0, 2*h*c)*acb.pi()/N).exp() for c in range(N)]; self.q = self.zp[1 % N]*self.u
    def pow(self, k): return self.zp[k % self.N]*self.u**k
def P_r(k, r, q, N, t, J):
    """(-q)_inf/(-e^{-N t k} q^{r+1}; q)_inf, products cut at J"""
    z = (acb(k)*(-N*t)).exp(); lg = acb(0); ui = arb(1)                     # sums of logarithms: no loss of precision in long products
    for i in range(1, J + 1):
        ui = ui*q.u; qi = q.zp[i % N]*ui; lg += (1 + qi).log()
        if i >= r + 1: lg -= (1 + z*qi).log()
    return lg.exp()
print('Part 1. Lemma P171: the factor (-q)_{Nk+r} for complex k')
ctx.prec = 300; worst = -9; wlim = 0; good = True
for (h, N) in ((1, 3), (2, 5)):
    t = 0.05/N**2; q = Q(h, N, t); J = int(60/t)
    for r in (0, N - 1):
        for k in (0, 2):
            ex = acb(1)
            for i in range(1, N*k + r + 1): ex = ex*(1 + q.pow(i))
            good &= abs(complex(P_r(k, r, q, N, t, J)/ex) - 1) < 1e-12
        for kap in (-0.5, 0.0, 3.0, 12.0):
            for Th in (0.5, 1.5, 2.5):
                tau = Th/(N*N*t); U = N*N*t*kap
                worst = max(worst, float(abs(P_r(acb(kap, tau), r, q, N, t, J)).log().mid()) - (Bf(max(U, 0)) + Th*Th/4)/(N*N*t))
    t2 = 0.01/N**2; q2 = Q(h, N, t2); z = cmath.exp(2j*cmath.pi*h/N)
    for r in (0, 1, N - 1):
        Pr = 1
        for i in range(1, r + 1): Pr *= 1 + z**i
        for k in (acb(-0.5, 1.0), acb(1.5, -2.0)):
            val = complex(P_r(k, r, q2, N, t2, int(40/t2))); assert val == val
            wlim = max(wlim, abs(val/(Pr*2**complex(k)) - 1))
check('P_r(k) = (-q)_{Nk+r} at integers k (zeta = e(1/3), e(2/5))', good)
check('|P_r(kappa + i tau)| <= C e^{(B(U+) + Theta^2/4)/(N^2 t)}: largest log of the ratio on a grid: %.2f' % worst, worst < 3)
check('P_r(k) -> (-zeta; zeta)_r 2^k: largest relative difference at N^2 t = 0.01: %.1e' % wlim, 0 < wlim < 0.05)

def inner_all(a, b, d, q, t, N, nmax):
    """I_n = sum_m (-1)^m q^{(a m^2 + d m)/2 + b m n} (-q)_m for n = 0..nmax"""
    te = N*N*t; mmax = int((3.5 + (abs(b)*nmax*t*N if b < 0 else 0))/(te*a**0.5)*N) + 60
    pm = [acb(1)]; um = arb(1); lg = acb(0)
    for m in range(1, mmax + 1): um = um*q.u; lg += (1 + q.zp[m % N]*um).log(); pm.append(lg.exp())
    base = [(pm[m] if m % 2 == 0 else -pm[m])*q.pow((a*m*m + d*m)//2) for m in range(mmax + 1)]
    out = []
    for n in range(nmax + 1):
        s = acb(0); rho = q.u**(b*n); rm = arb(1); last = acb(0); ph = (b*n) % N
        for m in range(mmax + 1):
            last = base[m]*q.zp[(ph*m) % N]*rm; s += last; rm = rm*rho
        assert abs(last) < arb(10)**(-30), (a, b, d, N, n)
        assert s.rad() < 1e-25, ('precision', a, b, d, N, n)
        out.append(s)
    return out
def poch(z, N, x=1.0):
    out = [1]
    for r in range(1, N): out.append(out[-1]*(1 + z**r*x))
    return out
def I_limit(a, b, d, n, v, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); P = poch(z, N)
    return sum((-1)**r*z**(((a*r*r + d*r)//2 + b*r*n) % N)*math.exp(-b*v*r)*P[r] for r in range(N))/(1 + 2*math.exp(-b*N*v))
print('Part 2. Theorem 178: the alternating sum I_n, the contour integral L_n, and the limit')
def L_quad(a, b, d, n, h, N, t, hstep=0.1):
    q = Q(h, N, t); Th0 = math.pi/(a + 0.5); K = int(Th0/(N*N*t)/hstep); J = int(50/t); tot = acb(0); zeta = (acb(0, 2*h)*acb.pi()/N).exp()
    for r in range(N):
        pref = zeta**((a*r*r + d*r)//2 + b*r*n)*(-1)**r
        for kk in range(-K, K + 1):
            k = acb(-0.5, kk*hstep); mu = N*k + r
            g = pref*(-t*((a*mu*mu + d*mu)/2 + b*n*mu)).exp()*P_r(k, r, q, N, t, J)
            tot += (hstep if abs(kk) < K else hstep/2)*g/((acb.pi()*kk*hstep).cosh())
    return tot/2
rows = []
for (a, b, d, n, h, N, te) in ((2, -1, 0, 4, 1, 3, 0.1), (1, 1, 1, 7, 1, 3, 0.1)):
    ctx.prec = 300; t = te/N**2; q = Q(h, N, t); I = inner_all(a, b, d, q, t, N, n)[n]; Lq = L_quad(a, b, d, n, h, N, t); lim = I_limit(a, b, d, n, n*t, h, N)
    V = N*n*t; M = max(-a*u*u/2 - b*V*u + Bf(u) for u in [k*0.001 for k in range(4000)]); bound = math.exp((M - PI2/(2*a + 1))/te)/t
    rows.append((abs(complex(I - Lq)), bound))
    print('      (a, b, d) = (%d, %2d, %d), n = %d, zeta = e(%d/%d), N^2 t = %.2f:  I_n = %.6f%+.6fi;  limit expression %.6f%+.6fi;  |I_n - L_n| = %.1e (bound %.1e)  [%.0f s]' % (
          a, b, d, n, h, N, te, complex(I).real, complex(I).imag, lim.real, lim.imag, rows[-1][0], bound, time.time() - t0), flush=True)
check('I_n = L_n up to the horizontal sides: below 5 times the bound, or below 1e-10 (quadrature)', all(r[0] < max(5*r[1], 1e-10) for r in rows))
conv = []
for te in (0.02, 0.005):
    N = 3; t = te/9; ctx.prec = 300 + int(3/te); q = Q(1, 3, t); n = 5
    conv.append(abs(complex(inner_all(2, -1, 0, q, t, 3, n)[n]) - I_limit(2, -1, 0, n, n*t, 1, 3)))
check('I_5 - limit expression -> 0 for (2, -1, 0) at e(1/3): %.1e at N^2 t = 0.02, %.1e at 0.005' % (conv[0], conv[1]), conv[1] < conv[0]/2.5 and conv[1] < 5e-3)

def fzero(x, h, N):
    """the regularised value of v159 for the factors ((-q)_m, 1/(-q)_n) and the signs (-, +)"""
    z = cmath.exp(2j*cmath.pi*h/N); P = poch(z, N); tot = 0
    for r in range(N):
        for s in range(N):
            tot += (-1)**r*z**(((x['a']*r*r + 2*x['b']*r*s + x['c']*s*s + x['d']*r + x['e']*s)//2) % N)*P[r]/P[s]
    return tot/3*2
def Omega(x, h, N):
    z = cmath.exp(2j*cmath.pi*h/N); y = yc(x['c']); xx = y**(1.0/N); P = poch(z, N); Px = poch(z, N, xx); tot = 0
    for s in range(N):
        Jv = sum((-1)**r*z**(((x['a']*r*r + x['d']*r)//2 + x['b']*r*s) % N)*xx**(x['b']*r)*P[r] for r in range(N))
        tot += z**(((x['c']*s*s + x['e']*s)//2) % N)*xx**(x['c']*s)*Px[s]*Jv
    return tot/(1 + 2*y**x['b'])
need = sorted({(k[0], k[1], cands[i]['d']) for G in (GA, GB) for k, v in G.items() for i in v})
def sweep(h, N, fam, pick=None, TE=(0.04, 0.02, 0.01)):
    """the functions of a family at zeta = e(h/N), N^2 t in TE; returns id -> list of values (f for B, f/E_beta for A)"""
    res = collections.defaultdict(list); logE = {}
    for te in TE:
        t = te/N**2; ctx.prec = 300 + int(3/te); q = Q(h, N, t)
        nmax = 45*N + int(0.3/(N*t)) if fam is GB else int((0.5 + (90*te)**0.5)/(N*t)) + 20
        pn = [acb(1)]; un = arb(1); lgn = acb(0)
        for n in range(1, nmax + 1): un = un*q.u; lgn += (1 + q.zp[n % N]*un).log(); pn.append(lgn.exp())
        for (a, b, d) in need:
            ids = [i for k, v in fam.items() if (k[0], k[1]) == (a, b) for i in v if cands[i]['d'] == d and (pick is None or k[:3] in pick)]
            if not ids: continue
            I = inner_all(a, b, d, q, t, N, nmax)
            for i in ids:
                c, e = cands[i]['c'], cands[i]['e']; f = acb(0); E = acb(0)
                for n in range(nmax + 1):
                    g_ = q.pow((c*n*n + e*n)//2)
                    if fam is GB: f += g_/pn[n]*I[n]
                    else:
                        f += g_*pn[n]*I[n]
                        if n % N == 0: E += g_*pn[n]
                assert f.rad() < 1e-20*max(1.0, float(abs(f).mid())), ('precision', i, h, N, te)
                res[i].append(complex(f) if fam is GB else complex(f/E))
                if fam is GA: logE[(i, TE.index(te))] = te*float(abs(E).log().mid())
    return res, logE
print('Part 3. Theorem 179: the radial limit f°(zeta) for the factors ((-q)_m, 1/(-q)_n), N^2 t = 0.02, 0.01, 0.005, two Richardson steps')
SUB = {(2, -1, 1), (1, 1, 2), (3, 2, 3), (1, -1, 3)}
for (h, N, pick) in ((1, 3, None), (1, 5, None), (2, 5, SUB), (1, 7, SUB)):
    res, _ = sweep(h, N, GB, pick, (0.02, 0.01, 0.005)); worst = 0; wraw = 0; scale = 9e9
    for i, v in res.items():
        f0 = fzero(cands[i], h, N); worst = max(worst, abs(rich(v) - f0)/max(1, abs(f0))); wraw = max(wraw, abs(v[2] - f0)/max(1, abs(f0))); scale = min(scale, abs(f0))
    i0 = 900 if 900 in res else sorted(res)[0]; f0 = fzero(cands[i0], h, N)
    print('      zeta = e(%d/%d): %d functions; largest error, relative to max(1, |f°|): %.1e extrapolated, %.1e at N^2 t = 0.005; smallest |f°| = %.3f;  d%d: f° = %.5f%+.5fi, extrapolated %.5f%+.5fi  [%.0f s]' % (
          h, N, len(res), worst, wraw, scale, i0, f0.real, f0.imag, rich(res[i0]).real, rich(res[i0]).imag, time.time() - t0), flush=True)
    check('      all within 3e-3 of f°(zeta) after extrapolation', worst < 3e-3 and len(res) >= 20)
print('Part 4. Theorem 180: the factors ((-q)_m, (-q)_n) at zeta = e(1/3), e(2/5): f/E_beta against Omega^-(zeta), N^2 t = 0.02, 0.01, 0.005')
for (h, N, pick) in ((1, 3, None), (2, 5, {(2, -1, 2), (1, 1, 3), (3, 2, 2), (2, 1, 1)})):
    res, logE = sweep(h, N, GA, pick, (0.02, 0.01, 0.005)); worst = 0
    for i, v in res.items():
        Om = Omega(cands[i], h, N); worst = max(worst, abs(rich(v) - Om)/abs(Om))
    i0 = sorted(res)[0]; c0 = cands[i0]['c']
    print('      zeta = e(%d/%d): %d functions; largest relative error %.1e;  N^2 t log|E_beta| = %.4f, %.4f, %.4f for d%d (k_c(v_c) = %.4f)  [%.0f s]' % (
          h, N, len(res), worst, logE[(i0, 0)], logE[(i0, 1)], logE[(i0, 2)], i0, kc(c0), time.time() - t0), flush=True)
    check('      all within 2e-3 (relative) of Omega^- after extrapolation', worst < 2e-3 and len(res) >= 20)
sm = min((abs(Omega(cands[i], h, N)), i, h, N) for v in GA.values() for i in v for N in range(1, 16, 2) for h in range(1, max(N, 2)) if math.gcd(h, N) == 1)
check('Omega^-(zeta) is not 0 for the 194 functions at the primitive roots of odd order N <= 15 (smallest modulus %.3f: d%d at e(%d/%d))' % sm, sm[0] > 0.01)
check('N = 1: Omega^- = 1/(1 + 2 y_c^b) (Theorem 176)', all(abs(Omega(cands[i], 1, 1) - 1/(1 + 2*yc(k[2])**k[1])) < 1e-12 for k, v in GA.items() for i in v))
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
