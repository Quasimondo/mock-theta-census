"""Addendum v180: a factor (-q) at a root of unity of even order N = 2M. The weights (-q)_g vanish at zeta for g >= M, so the
   sum over such a variable is finite up to any power of t (Lemmas P174, P175, Theorems 185 to 187, Corollary 46, Observation M56).
python3 truncating.py     about 2 minutes; python-flint, numpy, mpmath; reads ../../census2 (cands2.json, results/stage*.jsonl), writes nothing

   f = sum_{m,n>=0} s1^m s2^n q^{(a m^2 + d m)/2 + b m n + (c n^2 + e n)/2} F1(m) F2(n),   F = (-q)_k or 1/(-q)_k.
   Cases:  A  one factor (-q), the other 1/(-q) with an odd quadratic coefficient (Theorem 185);
           B  two factors (-q) (Theorem 186);
           C  one factor (-q), the other 1/(-q) with the coefficient 2 (Theorem 171 of v174, and Theorem 187 if that variable has a sign).
"""
import cmath, collections, json, math, os, sys, time
import numpy as np
from flint import arb, acb, ctx
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-118s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
PI = math.pi; PI2 = PI*PI; phi = (1 + 5**0.5)/2
rich = lambda v: (4*(2*v[2] - v[1]) - (2*v[1] - v[0]))/3
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
cells = collections.defaultdict(dict)
for st in 'ABCD':
    p = os.path.join(C2, 'results', 'stage%s.jsonl' % st)
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l); cells[int(r['name'][1:])][(r['h'], r['m'])] = r['kappa']
FL = {'(-q)': 1, '1/(-q)': -1}
par = lambda x: (x['a'], x['d'], x['s1'], x['c'], x['e'], x['s2'], x['b'], FL[x['f1']], FL[x['f2']])
def roles(p):
    """for one factor (-q): ((a_g, d_g, s_g) of the variable with (-q), (alpha, delta, sigma) of the variable with 1/(-q), b)"""
    a, d, s1, c, e, s2, b, F1, F2 = p
    return ((a, d, s1), (c, e, s2), b) if F1 > 0 else ((c, e, s2), (a, d, s1), b)
def case(p):
    if p[7] > 0 and p[8] > 0: return 'B'
    return 'A' if roles(p)[1][0] % 2 else 'C'
SEL = {i: par(x) for i, x in cands.items() if x['cp'] == '' and x['f1'] in FL and x['f2'] in FL and '(-q)' in (x['f1'], x['f2'])}
key = lambda i: (cands[i]['f1'], cands[i]['f2'], cands[i]['a'], cands[i]['b'], cands[i]['c'], cands[i]['s1'], cands[i]['s2'])
CL = collections.defaultdict(list)
for i in SEL: CL[key(i)].append(i)
BY = collections.defaultdict(list)
for i, p in SEL.items(): BY[case(p)].append(i)
sg = lambda s: '+' if s > 0 else '-'
print('Part 0. The census functions with a factor (-q), the other factor (-q) or 1/(-q), no coupling factor')
C171 = [i for i in BY['C'] if roles(SEL[i])[1][2] > 0]; C187 = [i for i in BY['C'] if roles(SEL[i])[1][2] < 0]
print('      %d classes, %d functions: case A %d, case B %d, case C %d (of these %d without and %d with a sign on the variable with 1/(-q))' % (len(CL), len(SEL), len(BY['A']), len(BY['B']), len(BY['C']), len(C171), len(C187)))
check('62 classes, 616 functions: 272 (A), 200 (B), 144 (C: 78 + 66)', (len(CL), len(SEL), len(BY['A']), len(BY['B']), len(C171), len(C187)) == (62, 616, 272, 200, 78, 66))
evA = [km for i in BY['A'] for hm, km in cells[i].items() if hm[1] % 2 == 0]; nA = len({i for i in BY['A'] if any(hm[1] % 2 == 0 for hm in cells[i])})
evC = [km for i in BY['C'] for hm, km in cells[i].items() if hm[1] % 2 == 0]; nC = len({i for i in BY['C'] if any(hm[1] % 2 == 0 for hm in cells[i])})
nB = len({i for i in BY['B'] if any(hm[1] % 2 == 0 for hm in cells[i])})
check('census at even order: case A probed for %d functions, %d cells, all with the exponent 0 (largest |kappa| %.1e)' % (nA, len(evA), max(map(abs, evA))), nA == 128 and max(map(abs, evA)) < 3e-6)
check('census at even order: case C probed for %d functions, %d cells, all 1/60; case B not probed (%d)' % (nC, len(evC), nB), nC == 66 and all(abs(k - 1/60) < 3e-6 for k in evC) and nB == 0)

class Q:
    def __init__(self, h, N, t):
        self.N = N; self.t = t; self.u = arb(-t).exp(); self.zp = [(acb(0, 2*h*c)*acb.pi()/N).exp() for c in range(N)]
    def pow(self, k): return self.zp[k % self.N]*self.u**k
def prods(q, mx):
    P = [acb(1)]; lg = acb(0); uk = arb(1)
    for m in range(1, mx + 1): uk = uk*q.u; lg += (1 + q.zp[m % q.N]*uk).log(); P.append(lg.exp())
    return P
def setup(h, N, te, bits=5.0):
    t = te/N**2; ctx.prec = 400 + int(bits/te); q = Q(h, N, t); mx = int(3.2*N/te) + 50
    return q, mx, prods(q, mx)
_inner = {}
def fsum(p, q, mx, P, tag=None):
    a, d, s1, c, e, s2, b, F1, F2 = p; N = q.N; u = q.u; zp = q.zp; kk = (tag, c, e, s2, b, F2)
    if tag is None or kk not in _inner:
        A2 = [s2**n*q.pow((c*n*n + e*n)//2)*(P[n] if F2 > 0 else 1/P[n]) for n in range(mx + 1)]; S = []
        for m in range(mx + 1):
            rho = u**(b*m); ph = (b*m) % N; rn = arb(1); s = acb(0)
            for n in range(mx + 1):
                s += A2[n]*zp[(ph*n) % N]*rn; rn = rn*rho
            S.append(s)
        if tag is None: _inner.clear()
        _inner[kk] = S
    S = _inner[kk]; f = acb(0)
    for m in range(mx + 1): f += s1**m*q.pow((a*m*m + d*m)//2)*(P[m] if F1 > 0 else 1/P[m])*S[m]
    assert f.rad() < 1e-20*max(1.0, float(abs(f).mid())), f.rad()
    return f
def mainA(p, q, G, jm, P):
    """- sum_{g<G} sum_{j<=jm} s_g^g q^{(a_g g^2 + d_g g)/2} (-q)_g * 2 sigma^j q^{((alpha-1) j^2 - (delta-1) j)/2 - b j g} (-q)_{j-1}"""
    (ag, dg, s_g), (al, de, si), b = roles(p); tot = acb(0)
    for g in range(G):
        for j in range(1, jm + 1):
            tot -= s_g**g*q.pow((ag*g*g + dg*g)//2)*P[g]*2*si**j*q.pow(((al - 1)*j*j - (de - 1)*j)//2 - b*j*g)*P[j - 1]
    return tot
def mainB(p, q, G, P):
    a, d, s1, c, e, s2, b = p[:7]; tot = acb(0)
    for m in range(G):
        for n in range(G): tot += s1**m*s2**n*q.pow((a*m*m + 2*b*m*n + c*n*n + d*m + e*n)//2)*P[m]*P[n]
    return tot
def zprod(z, M):
    P = [1]
    for j in range(1, M + 1): P.append(P[-1]*(1 + z**j))
    return P
def limA(p, h, N):
    (ag, dg, s_g), (al, de, si), b = roles(p); z = cmath.exp(2j*cmath.pi*h/N); M = N//2; P = zprod(z, M)
    return -2*sum(s_g**g*si**j*z**(((ag*g*g + dg*g)//2 + ((al - 1)*j*j - (de - 1)*j)//2 - b*j*g) % N)*P[g]*P[j - 1] for g in range(M) for j in range(1, M + 1))
def limB(p, h, N):
    a, d, s1, c, e, s2, b = p[:7]; z = cmath.exp(2j*cmath.pi*h/N); M = N//2; P = zprod(z, M)
    return sum(s1**m*s2**n*z**(((a*m*m + 2*b*m*n + c*n*n + d*m + e*n)//2) % N)*P[m]*P[n] for m in range(M) for n in range(M))
def Lam(e, h, N, s=1):
    z = cmath.exp(2j*cmath.pi*h/N); x = phi**(-1.0/N); tot = 0; w = 1
    for c in range(N):
        if c: w = w/(1 + z**c*x)
        tot += s**c*z**((c*c + e*c//2) % N)*x**(2*c + e/2)*w
    return tot
def lam(e, h, N, s=1):
    if e >= 0: return Lam(e, h, N, s)
    return s*cmath.exp(2j*cmath.pi*h/N)**(1 + e//2)*lam(e + 4, h, N, s) - lam(e + 2, h, N, s)
def limC(p, h, N):
    """sum_{g<M} s_g^g zeta^{(a_g g^2 + d_g g)/2} (-zeta; zeta)_g lambda^{sigma'}_{eps + 2 b g}"""
    (ag, dg, s_g), (al, eps, sig2), b = roles(p); z = cmath.exp(2j*cmath.pi*h/N); M = N//2; P = zprod(z, M)
    return sum(s_g**g*z**(((ag*g*g + dg*g)//2) % N)*P[g]*lam(eps + 2*b*g, h, N, sig2) for g in range(M))
cx = lambda v: '%.5f%+.5fi' % (v.real, v.imag)

print('Part 1. Lemma P174 (the size of (-q)_g) and Lemma P175 (the inequality S_F < 0)')
import mpmath as mp
A_ = lambda V: PI2/6 - float(mp.polylog(2, math.exp(-V))) if V > 0 else 0.0
rows = []
for (h, N) in ((1, 2), (1, 4), (1, 6), (3, 8)):
    row = []
    for te in (0.04, 0.01, 0.0025):
        t = te/N**2; ctx.prec = 300 + int(6/te); q = Q(h, N, t); mx = int(4*N/te); P = prods(q, mx)
        row.append(max(float(abs(P[g]).log().mid()) + A_(N*t*g)/te - 0.5*math.log(1/t) for g in range(mx + 1)))
    rows.append(row); print('      e(%d/%d): max over g of log|(-q)_g| + A(V)/(N^2 t) - (1/2) log(1/t) at N^2 t = 0.04, 0.01, 0.0025: %s' % (h, N, ' '.join('%.3f' % w for w in row)))
check('(a) |(-q)_g| <= C t^{-1/2} exp(-A(V)/(N^2 t)): the maximum does not grow as t decreases', all(r[2] <= r[1] <= r[0] < 1 for r in rows))
good = True
for (h, N, a, d) in ((1, 2, 1, -1), (1, 4, 1, 1), (1, 4, 3, -1)):
    out = []
    for te in (0.04, 0.01, 0.0025):
        t = te/N**2; ctx.prec = 300 + int(6/te); q = Q(h, N, t); mx = int(4*N/te); P = prods(q, mx)
        T = [float(abs(q.pow((a*g*g + d*g)//2)*P[g]).mid())*math.exp(3*t*g) for g in range(mx + 1)]
        out.append([sum(T[G:])/t**(G/N - 0.5) for G in (0, N, 2*N, 3*N)])
    good &= all(out[2][k] <= out[1][k] <= out[0][k] for k in range(4))
    print('      e(%d/%d), (a, d) = (%d, %d): sum_{g>=G} |q^{(a g^2 + d g)/2} (-q)_g| e^{3tg} / t^{G/N - 1/2} for G = 0, N, 2N, 3N: ' % (h, N, a, d) + '; '.join(' '.join('%.3g' % v for v in r) for r in out))
check('(c) the tails are at most C t^{G/N - 1/2}: the quotients decrease with t (about like t^{1/2}: the bound is not sharp)', good)
ctx.prec = 80; Lbox, hstep = 4.0, 0.004; ngrid = int(round(Lbox/hstep)); ug = hstep*np.arange(ngrid + 1)
def Rgrid(Th):
    up = np.empty(ngrid + 1); lo = np.empty(ngrid + 1)
    for i in range(ngrid + 1):
        if Th == 0 and i == 0: up[i] = lo[i] = 0.0; continue
        x = (-arb(i)*arb(hstep)).exp(); z = acb(x)*(acb(0, -1)*acb(Th)).exp()
        v = arb.pi()**2/6 - z.polylog(2).real
        up[i] = float(v.mid()) + float(v.rad()) + 1e-12; lo[i] = float(v.mid()) - float(v.rad()) - 1e-12
    return up, lo
GA = Rgrid(0); G5 = Rgrid(PI/5)
check('on the grid: A and R(.; pi/5) increase', (np.diff(GA[1]) > -1e-9).all() and (np.diff(G5[1]) > -1e-9).all())
def SF_bound(a, b, al=3):
    """upper bound of sup_{U,V>=0} (-al U^2/2 - b U V - a V^2/2 - A(V) + R(U; pi/5)) + al Th^2/2 - pi Th, Th = pi/5; cells and outside"""
    th = PI/5; const = al*th*th/2 - PI*th; u = ug
    cu = np.maximum(G5[0][:-1], G5[0][1:]) - al*u[:-1]**2/2; cv = -GA[1][:-1] - a*u[:-1]**2/2      # -A decreases: its largest value on a cell is at the left end
    cross = -b*np.outer(u[:-1], u[:-1]) if b > 0 else -b*np.outer(u[1:], u[1:])
    box = float((cu[:, None] + cv[None, :] + cross).max()) + 1e-9
    lam_ = (al + a)/4 - math.sqrt((al - a)**2/16 + b*b/4); out = -lam_*Lbox**2 + PI2/6 + 1e-9
    est = float((G5[1][:, None] - al*u[:, None]**2/2 - GA[0][None, :] - a*u[None, :]**2/2 - b*np.outer(u, u)).max())
    return max(box, out) + const, est + const
W3 = float((np.maximum(G5[0][:-1], G5[0][1:]) - 3*ug[:-1]**2/2).max()) + 3*(PI/5)**2/2 - PI*PI/5 + 1e-9
formsA = sorted({(roles(SEL[i])[0][0], roles(SEL[i])[2], roles(SEL[i])[1][0]) for i in BY['A']})
print('      the forms (a_g, b, alpha) of case A: %s' % formsA)
need = [(a, b) for (a, b, al) in formsA if al == 3 and b < 0]; SF = {ab: SF_bound(*ab) for ab in need}
for ab in need: print('      alpha = 3, (a_g, b) = %s: S_F <= %.4f (on the grid points %.4f); W(3) <= %.4f' % (ab, SF[ab][0], SF[ab][1], W3))
check('S_F < 0: for b >= 0 it is W(alpha); for alpha = 1 it is at most -pi^2/4 if a_g >= b^2; for alpha = 3, b = -1, a_g = 1, 2, 3: S_F <= %.3f' % max(v[0] for v in SF.values()),
      need == [(1, -1), (2, -1), (3, -1)] and max(v[0] for v in SF.values()) < -0.4 and W3 < -0.447 and all(a >= b*b for (a, b, al) in formsA if al == 1) and all(a*al > b*b for (a, b, al) in formsA))

print('Part 2. Theorem 185: f plus the terms with g < NJ and the indices -1, ..., -NJ, at N^2 t = 0.04, 0.02, 0.01   [%.0f s]' % (time.time() - t0))
good = True
for (p, h, N) in (((2, 0, -1, 3, 1, 1, 1, 1, -1), 1, 2), ((2, 2, -1, 1, 1, 1, -1, 1, -1), 1, 2), ((3, 1, -1, 3, -1, 1, -1, -1, 1), 1, 2), ((1, 1, 1, 3, 1, 1, -1, 1, -1), 1, 4), ((2, 0, -1, 3, 3, 1, 2, 1, -1), 1, 4), ((3, -1, -1, 1, 3, 1, 1, -1, 1), 1, 6)):
    rows = []
    for te in (0.04, 0.02, 0.01):
        q, mx, P = setup(h, N, te); f = fsum(p, q, mx, P); rows.append([abs(complex(f - mainA(p, q, N*J, N*J, P))) for J in (1, 2, 3)])
    orders = [math.log2(rows[1][J]/rows[2][J]) for J in range(3)]; good &= all(orders[J] > J + 0.6 for J in range(3))
    print('      (a, d, s1, c, e, s2, b; F1, F2) = %s at e(%d/%d): ' % (p, h, N) + '; '.join('J = %d: %s (order %.2f)' % (J + 1, ' '.join('%.1e' % r[J] for r in rows), orders[J]) for J in range(3)) + '   [%.0f s]' % (time.time() - t0), flush=True)
check('the remainder is O(t^J) for J = 1, 2, 3: the measured order between the last two steps is above J - 0.4 in six samples', good)

print('Part 3. Case A: all %d functions at q = -e^{-t}, N^2 t = 0.02, against the terms with g < 6, j <= 6 and against the limit -2 sigma (-1)^{(alpha-delta)/2}   [%.0f s]' % (len(BY['A']), time.time() - t0))
q, mx, P = setup(1, 2, 0.02); w3 = w1 = 0; sgn = True; vals = collections.Counter()
for i in sorted(BY['A']):
    p = SEL[i]; f = fsum(p, q, mx, P, tag='A'); (ag, dg, s_g), (al, de, si), b = roles(p); F = -2*si*(-1)**(((al - de)//2) % 2)
    sgn &= abs(limA(p, 1, 2) - F) < 1e-12; vals[F] += 1; w3 = max(w3, abs(complex(f - mainA(p, q, 6, 6, P)))); w1 = max(w1, abs(complex(f) - F))
print('      largest |f - (terms with g < 6, j <= 6)| = %.1e, largest |f - limit| = %.3f; the limit is +2 for %d and -2 for %d   [%.0f s]' % (w3, w1, vals[2], vals[-2], time.time() - t0))
check('all %d: f agrees with these terms within 5e-4 (O(t^3), t = 0.005) and with the limit +-2 within 0.2 (O(t))' % len(BY['A']), w3 < 5e-4 and w1 < 0.2 and sgn)
_inner.clear()

print('Part 4. Theorem 186, case B: two factors (-q)   [%.0f s]' % (time.time() - t0))
good = True
for (p, h, N) in (((2, 1, -1, 3, 1, 1, -1, 1, 1), 1, 2), ((3, 1, -1, 3, -1, 1, 2, 1, 1), 1, 4), ((1, 1, -1, 2, 0, 1, 1, 1, 1), 1, 6)):
    rows = []
    for te in (0.04, 0.02, 0.01):
        q, mx, P = setup(h, N, te); f = fsum(p, q, mx, P); rows.append([abs(complex(f - mainB(p, q, N*J, P))) for J in (1, 2, 3)])
    orders = [math.log2(rows[1][J]/rows[2][J]) for J in range(3)]; good &= all(orders[J] > J + 0.6 for J in range(3))
    print('      %s at e(%d/%d): ' % (p, h, N) + '; '.join('J = %d: %s (order %.2f)' % (J + 1, ' '.join('%.1e' % r[J] for r in rows), orders[J]) for J in range(3)), flush=True)
check('f minus the terms with m, n < NJ is O(t^J) in three samples', good)
q, mx, P = setup(1, 2, 0.02); w3 = w1 = 0
for i in sorted(BY['B']):
    p = SEL[i]; f = fsum(p, q, mx, P, tag='B'); w3 = max(w3, abs(complex(f - mainB(p, q, 6, P)))); w1 = max(w1, abs(complex(f) - 1))
check('all %d at q = -e^{-t}, N^2 t = 0.02: within %.1e of the terms with m, n < 6, and within %.3f of the limit 1   [%.0f s]' % (len(BY['B']), w3, w1, time.time() - t0), w3 < 5e-4 and w1 < 0.1)
_inner.clear()

print('Part 5. Case C: f/E against the constant, N^2 t = 0.04, 0.02, 0.01 and two Richardson steps   [%.0f s]' % (time.time() - t0))
def sweepC(h, N, ids):
    res = collections.defaultdict(list)
    for te in (0.04, 0.02, 0.01):
        q, mx, P = setup(h, N, te, bits=10.0); E = acb(0)
        for n in range(0, mx + 1, N): E += q.pow(n*n)/P[n]
        for i in ids: res[i].append(complex(fsum(SEL[i], q, mx, P, tag=('C', te))/E))
        _inner.clear()
    return res
idsC = sorted(C187) + sorted(i for i in C171 if not any(hm[1] % 2 == 0 for hm in cells[i]))
res = sweepC(1, 2, idsC); L0 = Lam(0, 1, 2); worst = 0; tab = collections.defaultdict(set)
for i in idsC:
    cst = limC(SEL[i], 1, 2); worst = max(worst, abs(rich(res[i]) - cst)/abs(cst)); tab[(roles(SEL[i])[1][2], roles(SEL[i])[1][1])].add(round((cst/L0).real, 5))
print('      zeta = -1, the constant divided by Lambda_0, by (sign, linear coefficient) of the variable with 1/(-q): ' + '; '.join('(%s, %d): %s' % (sg(k[0]), k[1], ' '.join('%.5f' % v for v in sorted(v))) for k, v in sorted(tab.items())))
lamr = lambda e: phi**(-(e//4)) if e % 4 == 0 else -phi**(1 - (e - 2)//4)
check('zeta = -1: the constants are lambda(eps) without a sign and phi^{1/2} lambda(eps + 2) with a sign, lambda(4k) = phi^{-k}, lambda(4k+2) = -phi^{1-k}',
      all(len(v) == 1 and abs(next(iter(v)) - (lamr(k[1]) if k[0] > 0 else phi**0.5*lamr(k[1] + 2))) < 1e-4 for k, v in tab.items()))
check('zeta = -1: the %d functions with a sign (Theorem 187) and the %d without that the census did not probe (Theorem 171): f/E within 2e-3 (relative) of the constant (largest %.1e)  [%.0f s]' % (len(C187), len(idsC) - len(C187), worst, time.time() - t0), worst < 2e-3 and len(idsC) == 78)
samp = [CL[k][0] for k in (('1/(-q)', '(-q)', 2, -1, 1, -1, 1), ('1/(-q)', '(-q)', 2, 1, 3, -1, 1), ('1/(-q)', '(-q)', 2, 2, 3, -1, 1), ('(-q)', '1/(-q)', 1, -1, 2, 1, 1))]
res4 = sweepC(1, 4, samp); w4 = max(abs(rich(res4[i]) - limC(SEL[i], 1, 4))/abs(limC(SEL[i], 1, 4)) for i in samp)
check('zeta = i: four functions (ids %s): within 3e-3 (relative) of the constant (largest %.1e)  [%.0f s]' % (samp, w4, time.time() - t0), w4 < 3e-3)
smC = min((abs(limC(SEL[i], h, N)), i, h, N) for i in C187 for N in range(2, 21, 2) for h in range(1, N) if math.gcd(h, N) == 1)
check('the constants of the %d functions of Theorem 187 are not 0 at the primitive roots of even order N <= 20 (smallest modulus %.3f: d%d at e(%d/%d))' % ((len(C187),) + smC), smC[0] > 0.01)

print('Part 6. Other roots, N^2 t = 0.02, and the values of the limits   [%.0f s]' % (time.time() - t0))
good = True
for (k, h, N) in ((('(-q)', '1/(-q)', 2, 1, 3, -1, 1), 1, 4), (('(-q)', '1/(-q)', 3, -1, 3, -1, 1), 1, 6), (('1/(-q)', '(-q)', 3, 2, 3, -1, 1), 3, 8), (('1/(-q)', '(-q)', 1, -1, 2, -1, 1), 1, 10), (('(-q)', '1/(-q)', 1, 1, 3, 1, 1), 1, 4), (('(-q)', '(-q)', 3, 2, 3, -1, 1), 1, 6), (('(-q)', '(-q)', 2, -1, 2, 1, 1), 3, 8)):
    i = CL[k][len(CL[k])//2]; p = SEL[i]; q, mx, P = setup(h, N, 0.02); f = fsum(p, q, mx, P); isB = case(p) == 'B'; F = limB(p, h, N) if isB else limA(p, h, N)
    dd = [abs(complex(f - (mainB(p, q, N*J, P) if isB else mainA(p, q, N*J, N*J, P)))) for J in (1, 2, 3)]; good &= dd[2] < 5e-3 and dd[2] < dd[0]
    print('      d%d %s %s (%d, %2d, %d; %s, %s), case %s, at e(%d/%d): limit %s, f = %s, differences for J = 1, 2, 3: %.1e %.1e %.1e   [%.0f s]' % (i, k[0], k[1], k[2], k[3], k[4], sg(k[5]), sg(k[6]), case(p), h, N, cx(F), cx(complex(f)), dd[0], dd[1], dd[2], time.time() - t0), flush=True)
check('seven functions at roots of order 4 to 10: the difference for J = 3 is below 5e-3', good)
zA = zB = 0; mA = mB = 9.0; nv = 0
for N in range(2, 22, 2):
    for h in range(1, N):
        if math.gcd(h, N) > 1: continue
        for i in BY['A']:
            v = abs(limA(SEL[i], h, N)); nv += 1; zA += v < 1e-8; mA = min(mA, v) if v > 1e-8 else mA
        for i in BY['B']:
            v = abs(limB(SEL[i], h, N)); zB += v < 1e-8; mB = min(mB, v) if v > 1e-8 else mB
print('      N <= 20: case A: %d of %d values are 0, the smallest other modulus is %.3f; case B: %d are 0, the smallest other modulus is %.3f' % (zA, nv, mA, zB, mB))
check('Observation M56 (c): none of the limits of the cases A and B is 0 for N <= 20', zA == 0 and zB == 0)
print('all checks passed: %s   [%.0f s]' % (ok, time.time() - t0))
