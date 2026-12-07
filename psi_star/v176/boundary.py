"""Addendum v176: a sign on a variable with the factor (-q)_m, at q = e^{-t}: the sum over m is its value at the boundary,
   I_n = sum_m (-1)^m q^{(a m^2+d m)/2 + b m n} (-q)_m  =  1/(1 + 2 e^{-b n t}) + o(1)        (Lemma P170, Theorems 175, 176, 177, Observation M52).
python3 boundary.py     about 1 minute; python-flint, scipy; reads ../../census2 (cands2.json, results/report2.json, results/stage*.jsonl), writes nothing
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
Bf = lambda u: float(spence(1 + math.exp(-u))) + PI2/12          # B(u) = Li2(-e^{-u}) + pi^2/12
yc = lambda c: brentq(lambda y: y**c*(1 + y) - 1, 0, 1)
kc = lambda c: -c*math.log(yc(c))**2/2 + Bf(-math.log(yc(c)))
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
rep = json.load(open(os.path.join(C2, 'results', 'report2.json'))); cls = {e['id']: k for k, v in rep.items() for e in v}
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

print('Part 0. The census classes with the factor (-q)_m and the sign -1 on m')
GA = {k: v for k, v in groups.items() if (k[5], k[6]) == ('(-q)', '(-q)') and k[3] == -1}
GB = {k: v for k, v in groups.items() if (k[5], k[6]) == ('(-q)', '1/(-q)') and k[3] == -1}
check('(-, +; (-q)_m, (-q)_n): %d classes, %d functions;  (-, +; (-q)_m, 1/(-q)_n): %d classes, %d functions; the same 19 forms (a, b, c)' % (len(GA), sum(map(len, GA.values())), len(GB), sum(map(len, GB.values()))),
      len(GA) == 19 and len(GB) == 19 and sum(map(len, GA.values())) == 194 and sum(map(len, GB.values())) == 194 and {k[:3] for k in GA} == {k[:3] for k in GB} and all(k[4] == 1 for k in list(GA) + list(GB)))
hA = max(L2**2*(a + c - 2*b)/(2*(a*c - b*b)) - PI2/(2*a + 1) for (a, b, c) in {k[:3] for k in GA})
hB = max(L2**2*c/(2*(a*c - b*b)) - PI2/(2*a + 1) for (a, b, c) in {k[:3] for k in GB})
check("hypotheses: log^2(2) (a+c-2b)/(2(ac-b^2)) < pi^2/(2a+1) and log^2(2) c/(2(ac-b^2)) < pi^2/(2a+1) for the 19 forms (closest: %.2f, %.2f below)" % (-hA, -hB), hA < 0 and hB < 0)

def Pcont(s, q, t):
    """(-q)_infinity/(-q^{s+1}; q)_infinity for complex s"""
    J = int(140/t) + 10; qs = (acb(s)*acb(q.log())).exp(); out = acb(1); qj = acb(1)
    for j in range(1, J + 1):
        qj = qj*q; out = out*(1 + qj)/(1 + qj*qs)
    return out
print('Part 1. Lemma P170 and Theorem 175: the contour integral against the alternating sum')
ctx.prec = 300
check('P(s) = (-q)_m at s = m (t = 0.05, m = 0, 3, 7)', all(abs(complex(Pcont(m, arb(-0.05).exp(), 0.05)) - math.prod(1 + math.exp(-0.05*j) for j in range(1, m + 1))) < 1e-9 for m in (0, 3, 7)))
worstP = -9
for t in (0.05, 0.02):
    q = arb(-t).exp()
    for sig in (-0.5, 0.0, 5.0, 20.0, 60.0):
        for th in (0.5, 1.5, 2.5):
            v = float(abs(Pcont(acb(sig, th/t), q, t)).log().mid()) - (Bf(max(sig*t, 0)) + th*th/4)/t
            worstP = max(worstP, v)
check('|P(sigma + i theta/t)| <= C e^{(B(u+) + theta^2/4)/t}: largest log of the ratio on a grid, t = 0.05, 0.02: %.3f' % worstP, worstP < 1.5)
def inner_sum(a, b, d, n, t):
    q = arb(-t).exp(); s = arb(0); pm = arb(1); qm = arb(1); m = 0; big = arb(0)
    while True:
        if m: qm = qm*q; pm = pm*(1 + qm)
        term = pm*(arb(-t*((a*m*m + d*m)/2.0 + b*m*n))).exp() if False else pm*q**((a*m*m + d*m)//2 + b*m*n)
        s = s + term if m % 2 == 0 else s - term
        if abs(term) > big: big = abs(term)
        if m > 10 and abs(term) < big*arb(10)**(-60) and abs(term) < arb(10)**(-60): break
        m += 1
    return s, big
def left_integral(a, b, d, n, t, th0, h=0.05):
    """(1/2) int_{-th0/t}^{th0/t} g(-1/2 + i tau)/cosh(pi tau) d tau by the trapezoidal rule"""
    q = arb(-t).exp(); lq = acb(q.log()); tot = acb(0); K = int(th0/t/h)
    for k in range(-K, K + 1):
        s = acb(-0.5, k*h); g = (lq*((a*s*s + d*s)/2 + b*n*s)).exp()*Pcont(s, q, t)
        w = h if abs(k) < K else h/2
        tot += w*g/((acb.pi()*k*h).cosh())
    return tot/2
rows = []
for (a, b, d, n, t) in ((2, -1, 0, 6, 0.05), (1, 1, 1, 10, 0.05), (3, 2, 1, 4, 0.05), (2, -1, 0, 15, 0.02)):
    ctx.prec = 400; th0 = math.pi/(a + 0.5); I, big = inner_sum(a, b, d, n, t); Lq = left_integral(a, b, d, n, t, th0)
    v = n*t; M = max(-a*u*u/2 - b*v*u + Bf(u) for u in [k*0.001 for k in range(4000)]); bound = math.exp((M - PI2/(2*a + 1))/t)/t
    rows.append((abs(complex(I - Lq)), bound, abs(complex(I) - 1/(1 + 2*math.exp(-b*v)))))
    print('      (a, b, d) = (%d, %2d, %d), n = %2d, t = %.2f: largest term %.1e;  I_n = %.8f;  1/(1 + 2e^{-bnt}) = %.8f;  |I_n - L_n| = %.1e (bound e^{(M - pi^2/(2a+1))/t}/t = %.1e)  [%.0f s]' % (
          a, b, d, n, t, float(big.mid()), complex(I).real, 1/(1 + 2*math.exp(-b*v)), rows[-1][0], bound, time.time() - t0), flush=True)
check('I_n = L_n up to the two horizontal sides: |I_n - L_n| below 5 times the bound of Theorem 175, or below 1e-15 (the accuracy of the quadrature)', all(r[0] < max(5*r[1], 1e-15) for r in rows))

def inner_all(a, b, d, t, nmax):
    """I_n for n = 0..nmax"""
    q = arb(-t).exp(); mmax = int((2.5 + (abs(b)*nmax*t if b < 0 else 0))/(t*a**0.5)) + 40
    pm = [arb(1)]; qm = arb(1)
    for m in range(1, mmax + 1): qm = qm*q; pm.append(pm[-1]*(1 + qm))
    base = [(pm[m] if m % 2 == 0 else -pm[m])*q**((a*m*m + d*m)//2) for m in range(mmax + 1)]
    out = []; w = arb(1); qb = q**b if b >= 0 else (1/q)**(-b)
    for n in range(nmax + 1):
        s = arb(0); wm = arb(1); last = arb(0)
        for m in range(mmax + 1):
            last = base[m]*wm; s += last; wm = wm*w
        assert abs(last) < arb(10)**(-40), (a, b, d, t, n)
        out.append(s); w = w*qb
    return out
TS = (0.02, 0.01, 0.005); rich = lambda v: (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3
need = sorted({(k[0], k[1], cands[i]['d']) for G in (GA, GB) for k, v in G.items() for i in v})
print('Part 2. The 388 functions at q = e^{-t}, t = 0.02, 0.01, 0.005 (%d inner sums (a, b, d), shared)' % len(need), flush=True)
resA = collections.defaultdict(list); resB = collections.defaultdict(list); logA = {}
for t in TS:
    ctx.prec = 250 + int(3/t); q = arb(-t).exp(); nmax = int((0.5 + (90*t)**0.5)/t) + 20
    pn = [arb(1)]; qn = arb(1)
    for n in range(1, nmax + 1): qn = qn*q; pn.append(pn[-1]*(1 + qn))
    qpow = {}
    for (a, b, d) in need:
        I = inner_all(a, b, d, t, nmax)
        for G, res in ((GA, resA), (GB, resB)):
            for k, ids in G.items():
                if (k[0], k[1]) != (a, b): continue
                for i in ids:
                    x = cands[i]
                    if x['d'] != d: continue
                    c, e = x['c'], x['e']; f = arb(0); psi = arb(0)
                    for n in range(nmax + 1):
                        g_ = q**((c*n*n + e*n)//2)
                        if G is GA: f += g_*pn[n]*I[n]; psi += g_*pn[n]
                        else: f += g_/pn[n]*I[n]
                    if G is GA:
                        res[i].append(float((f/psi).mid())); logA[(i, t)] = t*float(abs(f).log().mid())
                    else: res[i].append(float(f.mid()))
    print('   t = %g done [%.0f s]' % (t, time.time() - t0), flush=True)
print('   Theorem 176, factors ((-q)_m, (-q)_n): class (a, b, c): functions; f/psi for the first; extrapolated; 1/(1 + 2 y_c^b); largest error; t log|f| at 0.005 (limit)')
worst = 0
for k in sorted(GA):
    lim = 1/(1 + 2*yc(k[2])**k[1]); errs = [abs(rich(resA[i]) - lim) for i in GA[k]]; i0 = GA[k][0]; worst = max(worst, max(errs))
    print('      (%d, %2d, %d): %2d;  %.6f %.6f %.6f;  %.6f;  %.6f;  %.1e;  %.4f (%.4f)' % (k[0], k[1], k[2], len(GA[k]), resA[i0][0], resA[i0][1], resA[i0][2], rich(resA[i0]), lim, max(errs), logA[(i0, 0.005)], kc(k[2])))
check('all 194: f/psi extrapolates to 1/(1 + 2 y_c^b) (largest error %.1e)' % worst, worst < 2e-4)
wk = max(abs(cells[i][(0, 1)] - kc(k[2])/(4*PI2)) for k, v in GA.items() for i in v)
check('census: the measured exponent at q = 1 of these 194 functions is k_c(v_c)/(4 pi^2) = 1/240, 0.0024569, 0.0017469 for c = 1, 2, 3 (largest difference %.1e)' % wk, wk < 3e-6)
cc = collections.Counter((cls[i], k[2]) for k, v in GA.items() for i in v)
print('   census class and c: ' + ', '.join('%s, c = %d: %d' % (a_, c_, n_) for (a_, c_), n_ in sorted(cc.items())))
check('the 166 with c = 2, 3 are of the class "neither"', sum(n_ for (a_, c_), n_ in cc.items() if c_ > 1 and a_ == 'neither') == 166 and sum(n_ for (a_, c_), n_ in cc.items() if c_ > 1) == 166)
print('   Theorem 177, factors ((-q)_m, 1/(-q)_n): f(e^{-t}) at the three t, extrapolated (two Richardson steps), for the first function of some classes')
for k in sorted(GB)[::4]:
    i0 = GB[k][0]; print('      d%-5d (%d, %2d, %d; d, e = %d, %d):  %.6f %.6f %.6f;  %.6f' % (i0, k[0], k[1], k[2], cands[i0]['d'], cands[i0]['e'], resB[i0][0], resB[i0][1], resB[i0][2], rich(resB[i0])))
wB = max(abs(rich(v) - 2/3) for v in resB.values()); w5 = max(abs(v[2] - 2/3) for v in resB.values())
check('all 194: |f(e^{-t}) - 2/3| <= %.3f at t = 0.005, and the extrapolated value is within %.1e of 2/3' % (w5, wB), wB < 3e-3 and w5 < 0.03)
bd = max(abs(km) for k, v in GB.items() for i in v for hm, km in cells[i].items() if hm == (0, 1))
check('census: these 194 functions have the measured exponent 0 at q = 1 (largest %.0e)' % bd, bd < 1e-4)
print('   first-order coefficient (f - 2/3)/t at t = 0.005: between %.3f and %.3f' % (min((v[2] - 2/3)/0.005 for v in resB.values()), max((v[2] - 2/3)/0.005 for v in resB.values())))

print('Part 3. The census at q = 1 after v173, v174 and this addendum')
sel = {i: x for i, x in cands.items() if x['cp'] == '' and x['f1'] in ('1/(-q)', '(-q)') and x['f2'] in ('1/(-q)', '(-q)')}
pat = collections.Counter()
for i, x in sel.items():
    sign_on_minus = [(s, f) for s, f in ((x['s1'], x['f1']), (x['s2'], x['f2'])) if s < 0]
    kind = 'no sign on a factor (-q)' if not any(f == '(-q)' for s, f in sign_on_minus) else ('sign on (-q)_m, other factor (-q)_n' if x['f2'] == '(-q)' else 'sign on (-q)_m, other factor 1/(-q)_n')
    pat[(kind, x['f1'], x['f2'])] += 1
for k in sorted(pat): print('      %-40s F = (%-6s, %-6s): %d' % (k + (pat[k],)))
done = set(i for v in GA.values() for i in v)
for k, v in groups.items():                                   # v174: Theorems 169 (q = 1), 170, 171 (q = -1)
    if (k[5], k[6]) == ('1/(-q)', '(-q)') and k[3] == -1: done |= set(v)
    if (k[5], k[6]) == ('1/(-q)', '1/(-q)') and k[:3] == (2, 1, 2): done |= set(v)
    if (k[5], k[6]) == ('(-q)', '1/(-q)') and k[2] == 2 and k[3] == -1: done |= set(v)
    if k[3] == 1 and k[4] == 1 and '(-q)' in (k[5], k[6]): done |= set(v)                # v173: Theorem 168 (positive terms, q = 1)
nei = [i for i in sel if cls[i] == 'neither']; left = [i for i in nei if i not in done]
print('   class "neither": %d functions of this kind; exponent proved at one root for %d; left: %d %s' % (len(nei), len(nei) - len(left), len(left), sorted(collections.Counter(key(cands[i]) for i in left).items())))
check('all 361 functions of the class "neither" have a proved exponent at one root: 181 not rational by v174, 166 not rational here, 14 with 1/240 by Theorem 168', len(nei) == 361 and not left and len([i for i in nei if i in set(j for v in GA.values() for j in v)]) == 166)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
