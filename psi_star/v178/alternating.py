"""Addendum v178: two factors 1/(-q) at a root of unity of even order N, one variable with an odd quadratic coefficient:
   its blocks of N terms alternate, and its sum is minus the sum of the terms continued to negative indices
   (Lemma P172, Theorems 181, 182, Observation M54).
python3 alternating.py     about 2 minutes; python-flint, scipy, mpmath; reads ../../census2 (cands2.json, results/stage*.jsonl), writes nothing

Roles: the alternating variable has (alpha, delta, sigma) = (odd quadratic coefficient, odd linear coefficient, sign), the growing one
(2, eps, sigma'), and b couples them:   f = sum_g sigma'^g q^{g^2 + eps g/2}/(-q)_g * I_g,   I_g = sum_h sigma^h q^{(alpha h^2 + delta h)/2 + b g h}/(-q)_h.
"""
import cmath, collections, json, math, os, sys, time
import numpy as np, mpmath as mp
from flint import arb, acb, ctx
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-116s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
PI2 = math.pi**2; phi = (1 + 5**0.5)/2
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
    if x['cp'] == '' and x['f1'] == '1/(-q)' and x['f2'] == '1/(-q)': groups[key(x)].append(i)
def roles(x):
    """(alpha, delta, sigma, eps, sigma', b) or None"""
    if x['a'] % 2 == 1 and x['c'] == 2: return (x['a'], x['d'], x['s1'], x['e'], x['s2'], x['b'])
    if x['a'] == 2 and x['c'] % 2 == 1: return (x['c'], x['e'], x['s2'], x['d'], x['s1'], x['b'])
    return None
FAM = {k: v for k, v in groups.items() if roles(cands[v[0]]) is not None}
print('Part 0. The census classes with two factors 1/(-q), one quadratic coefficient odd and the other 2')
for k in sorted(FAM): print('      (%d, %2d, %d; %s, %s): %2d functions' % (k[0], k[1], k[2], '+' if k[3] > 0 else '-', '+' if k[4] > 0 else '-', len(FAM[k])))
nf = sum(map(len, FAM.values()))
check('%d classes, %d functions; among them the classes A = (1,-1,2;-,+) and B = (1,1,2;+,+) of v166' % (len(FAM), nf), len(FAM) == 15 and nf == 144)
ev = [(i, hm, km) for v in FAM.values() for i in v for hm, km in cells[i].items() if hm[1] % 2 == 0]
check('census: all %d cells of these functions at roots of even order have the exponent 1/60' % len(ev), all(abs(km - 1/60) < 3e-6 for i, hm, km in ev) and len(ev) >= 144)

print('Part 1. The hypothesis of Theorem 182 and the bound of Lemma P172')
A_ = lambda u: PI2/6 - float(mp.polylog(2, math.exp(-u))) if u > 0 else 0.0
def S_sup(alpha, b, Th):
    best = -9; Us = np.linspace(0, 5, 101); Vs = np.linspace(0, 4, 81); AV = [-v*v + A_(v) for v in Vs]
    for U in Us:
        base = -alpha*U*U/2 + PI2/6 - float(mp.re(mp.polylog(2, math.exp(-U)*mp.e**(-1j*Th))))
        best = max(best, max(base - b*U*v + av for v, av in zip(Vs, AV)))
    return best + alpha*Th*Th/2 - math.pi*Th
forms = sorted({(roles(cands[v[0]])[0], roles(cands[v[0]])[5]) for v in FAM.values()})
Sv = {(al, b): S_sup(al, b, math.pi/(2*al - 1)) for (al, b) in forms}
print('   S at Theta_0 = pi/(2 alpha - 1), on a grid: ' + ', '.join('(alpha, b) = (%d, %d): %.3f' % (al, b, s) for (al, b), s in sorted(Sv.items())) + ';  pi^2/15 = %.3f, -pi^2/6 = %.3f' % (PI2/15, -PI2/6))
check('S < pi^2/15 for the %d pairs (alpha, b) (largest %.3f); for alpha = 1 also S <= -pi^2/6' % (len(Sv), max(Sv.values())), max(Sv.values()) < PI2/15 - 0.1 and all(s <= -PI2/6 + 1e-9 for (al, b), s in Sv.items() if al == 1))
class Q:
    def __init__(self, h, N, t):
        self.N = N; self.t = t; self.u = arb(-t).exp(); self.zp = [(acb(0, 2*h*c)*acb.pi()/N).exp() for c in range(N)]
    def pow(self, k): return self.zp[k % self.N]*self.u**k
def logD(k, r, q, J):
    """log |(-e^{-Ntk} q^{r+1}; q)_inf/(-q; q)_inf|"""
    z = (acb(k)*(-q.N*q.t)).exp(); lg = arb(0); ui = arb(1)
    for i in range(1, J + 1):
        ui = ui*q.u; qi = q.zp[i % q.N]*ui; lg -= abs(1 + qi).log()
        if i >= r + 1: lg += abs(1 + z*qi).log()
    return float(lg.mid())
ctx.prec = 200; worst = -99
for (h, N) in ((1, 2), (1, 4)):
    te = 0.05; t = te/N**2; q = Q(h, N, t)
    for r in (0, N - 1):
        for kap in (0.0, 2.0, 8.0, 20.0):
            for Th in (0.0, 0.6, 2.0, 3.1):
                U = te*kap; bound = (PI2/6 - float(mp.re(mp.polylog(2, math.exp(-U)*mp.e**(-1j*Th)))))/te
                worst = max(worst, (logD(acb(kap, Th/te), r, q, int(40/t)) - bound)/math.log(1/t))
check('log|D_r(kappa + i tau)| - (pi^2/6 - Re Li2(e^{-U - i Theta}))/(N^2 t) <= C + p log(1/t): largest value of the difference/log(1/t) on a grid: %.2f' % worst, worst < 2.5)

def prep(h, N, te, mx):
    t = te/N**2; q = Q(h, N, t); P = [acb(1)]; lg = acb(0); uk = arb(1)
    for m in range(1, mx + 1): uk = uk*q.u; lg += (1 + q.zp[m % N]*uk).log(); P.append(lg.exp())
    return q, P
def inner(q, P, alpha, delta, sigma, b, gmax, mx):
    """I_g for g = 0..gmax"""
    N = q.N; A1 = [sigma**m*q.pow((alpha*m*m + delta*m)//2)/P[m] for m in range(mx + 1)]; out = []
    for g in range(gmax + 1):
        rho = q.u**(b*g); ph = (b*g) % N; rn = arb(1); s = acb(0)
        for m in range(mx + 1):
            s += A1[m]*q.zp[(ph*m) % N]*rn; rn = rn*rho
        out.append(s)
    return out
def neg_terms(q, P, alpha, delta, sigma, b, g, jmax):
    """sum_{j=1}^{jmax} of the terms continued to h = -j: 2 sigma^j q^{((alpha-1) j^2 - (delta-1) j)/2 - b j g} (-q)_{j-1}"""
    return sum(2*sigma**j*q.pow(((alpha - 1)*j*j - (delta - 1)*j)//2 - b*j*g)*P[j - 1] for j in range(1, jmax + 1))
print('Part 2. Theorem 181: the remainder I_g + (the terms continued to h = -1, ..., -NJ), for J = 1, 2, 3')
good = True
for (h, N, alpha, delta, sigma, b, g) in ((1, 2, 1, 1, 1, 1, 3), (1, 2, 3, 1, -1, -1, 2), (1, 4, 1, 3, -1, -1, 5), (1, 4, 3, -1, 1, 2, 1)):
    row = []
    for te in (0.04, 0.02, 0.01):
        ctx.prec = 400 + int(10/te); mx = int(5.0*N/te) + 40; q, P = prep(h, N, te, mx); I = inner(q, P, alpha, delta, sigma, b, g, mx)[g]
        row.append([abs(complex(I + neg_terms(q, P, alpha, delta, sigma, b, g, N*J))) for J in (1, 2, 3)] + [abs(complex(I))])
    print('      zeta = e(%d/%d), (alpha, delta, sigma, b) = (%d, %d, %+d, %d), g = %d:  |I_g| = %.3f;  remainder for J = 1, 2, 3 at N^2 t = 0.04: %.1e %.1e %.1e;  0.02: %.1e %.1e %.1e;  0.01: %.1e %.1e %.1e  [%.0f s]' % (
          h, N, alpha, delta, sigma, b, g, row[2][3], row[0][0], row[0][1], row[0][2], row[1][0], row[1][1], row[1][2], row[2][0], row[2][1], row[2][2], time.time() - t0), flush=True)
    good &= all(row[2][J] < row[0][J]/2.5**(J + 1) for J in range(3)) and row[2][2] < row[2][1] < row[2][0]
check('the remainder is of the order t^J: from N^2 t = 0.04 to 0.01 it falls by more than 2.5^J for J = 1, 2, 3', good)

def Lam(e, h, N, s=1):
    z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); tot = 0; w = 1
    for c in range(N):
        if c: w = w/(1 + z**c*x)
        tot += s**c*z**((c*c + e*c//2) % N)*x**(2*c + e/2)*w
    return tot
def lam(e, h, N, s=1):
    if e >= 0: return Lam(e, h, N, s)
    return s*cmath.exp(2j*cmath.pi*h/N)**(1 + e//2)*lam(e + 4, h, N, s) - lam(e + 2, h, N, s)
def const(x, h, N):
    alpha, delta, sigma, eps, sig2, b = roles(x); z = cmath.exp(2j*cmath.pi*h/N); tot = 0; p = 1
    for j in range(1, N//2 + 1):
        if j > 1: p *= 1 + z**(j - 1)
        tot += sigma**j*z**((((alpha - 1)*j*j - (delta - 1)*j)//2) % N)*p*lam(eps - 2*b*j, h, N, sig2)
    return -2*tot
def sweep(h, N, ids, TE):
    res = collections.defaultdict(list); byinner = collections.defaultdict(list)
    for i in ids: byinner[roles(cands[i])[:3] + (roles(cands[i])[5],)].append(i)
    for te in TE:
        ctx.prec = 400 + int(10/te); mx = int(3.6*N/te) + 50; gmax = int(1.7*N/te) + 30; q, P = prep(h, N, te, mx)
        E = acb(0)
        for n in range(0, gmax + 1, N): E += q.pow(n*n)/P[n]
        for (alpha, delta, sigma, b), lst in byinner.items():
            I = inner(q, P, alpha, delta, sigma, b, gmax, mx)
            for i in lst:
                eps, sig2 = roles(cands[i])[3:5]; f = acb(0)
                for g in range(gmax + 1):
                    last = sig2**g*q.pow(g*g + eps*g//2)/P[g]*I[g]; f += last
                assert abs(last) < 1e-12*abs(f), ('range', i, te)
                assert f.rad() < 1e-12*float(abs(f).mid()), ('precision', i, te)
                res[i].append(complex(f/E))
    return res
print('Part 3. Theorem 182: f/E against the constant, N^2 t = 0.04, 0.02, 0.01, two Richardson steps')
allids = [i for v in FAM.values() for i in v]
res = sweep(1, 2, allids, (0.04, 0.02, 0.01)); L0 = Lam(0, 1, 2)
print('   zeta = -1: class: functions; largest relative error; the values of f/f0 (constant divided by Lambda_0) in the class')
worst = 0
for k in sorted(FAM):
    errs = [abs(rich(res[i]) - const(cands[i], 1, 2))/abs(const(cands[i], 1, 2)) for i in FAM[k]]; worst = max(worst, max(errs))
    vals = sorted({round((const(cands[i], 1, 2)/L0).real, 4) for i in FAM[k]})
    print('      (%d, %2d, %d; %s, %s): %2d;  %.1e;  %s' % (k[0], k[1], k[2], '+' if k[3] > 0 else '-', '+' if k[4] > 0 else '-', len(FAM[k]), max(errs), ' '.join('%.4f' % v for v in vals)))
check('zeta = -1: all %d functions within 2e-3 (relative) of the constant (largest %.1e)  [%.0f s]' % (nf, worst, time.time() - t0), worst < 2e-3)
B34 = {259: 2*phi**2, 287: -2, 316: 2*phi, 346: -2*phi**2, 376: 2, 404: -2*phi, 61: -2*phi, 81: 2/phi, 101: -2, 124: 2*phi, 147: -2/phi, 170: 2}
check('zeta = -1: for the classes B and A the constants divided by Lambda_0 are the twelve limits of Corollary 34 of v167', all(abs(const(cands[i], 1, 2)/L0 - v) < 1e-10 for i, v in B34.items()))
z1 = min(abs(const(cands[i], 1, 2)) for i in allids)
check('zeta = -1: no constant is 0 (smallest modulus %.3f)' % z1, z1 > 0.5)
samp = [FAM[k][0] for k in ((1, 1, 2, 1, 1, '1/(-q)', '1/(-q)'), (1, -1, 2, 1, 1, '1/(-q)', '1/(-q)'), (3, -1, 2, -1, 1, '1/(-q)', '1/(-q)'), (3, 2, 2, -1, 1, '1/(-q)', '1/(-q)'), (2, -1, 3, -1, 1, '1/(-q)', '1/(-q)'), (2, 1, 1, -1, 1, '1/(-q)', '1/(-q)'))]
res4 = sweep(1, 4, samp, (0.04, 0.02, 0.01)); w4 = max(abs(rich(res4[i]) - const(cands[i], 1, 4))/abs(const(cands[i], 1, 4)) for i in samp)
check('zeta = i: one function of six classes (ids %s), N^2 t = 0.04, 0.02, 0.01: within 3e-3 (relative) of the constant (largest %.1e)  [%.0f s]' % (samp, w4, time.time() - t0), w4 < 3e-3)
sm = min((abs(const(cands[i], h, N)), i, h, N) for i in allids for N in range(2, 21, 2) for h in range(1, N) if math.gcd(h, N) == 1)
check('the constants of the 144 functions are not 0 at the primitive roots of even order N <= 20 (smallest modulus %.3f: d%d at e(%d/%d))' % sm, sm[0] > 0.01)
print('all checks passed:', ok, ' [%.0f s]' % (time.time() - t0))
sys.exit(0 if ok else 1)
