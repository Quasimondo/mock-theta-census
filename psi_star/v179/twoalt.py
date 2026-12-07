"""Addendum v179: two factors 1/(-q) at a root of unity of even order N = 2M, both quadratic coefficients odd: both variables
   alternate from one block of N terms to the next, and the double sum is the sum of its terms continued to negative indices
   in both variables, up to any power of t (Lemma P173, Theorems 183, 184, Corollaries 44, 45, Observation M55).
python3 twoalt.py     about 1 minute; python-flint, numpy; reads ../../census2 (cands2.json, results/stage*.jsonl), writes nothing

   f = sum_{m,n>=0} s1^m s2^n q^{(a m^2 + d m)/2 + b m n + (c n^2 + e n)/2}/((-q)_m (-q)_n),   a, c, d, e odd,
   c_{j,j'} = 4 s1^j s2^j' q^{((a-1) j^2 - (d-1) j)/2 + b j j' + ((c-1) j'^2 - (e-1) j')/2} (-q)_{j-1} (-q)_{j'-1}   (the term at m = -j, n = -j').
"""
import cmath, collections, json, math, os, sys, time
import numpy as np
from flint import arb, acb, ctx, fmpz_poly
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-118s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
PI = math.pi; PI2 = PI*PI
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
cells = collections.defaultdict(dict)
for st in 'ABCD':
    p = os.path.join(C2, 'results', 'stage%s.jsonl' % st)
    if os.path.exists(p):
        for l in open(p):
            r = json.loads(l); cells[int(r['name'][1:])][(r['h'], r['m'])] = r['kappa']
key = lambda x: (x['a'], x['b'], x['c'], x['s1'], x['s2'])
par = lambda x: (x['a'], x['d'], x['s1'], x['c'], x['e'], x['s2'], x['b'])
two = lambda x: x['cp'] == '' and x['f1'] == '1/(-q)' and x['f2'] == '1/(-q)'
FAM = collections.defaultdict(list); ONE = set()
for i, x in cands.items():
    if two(x) and x['a'] % 2 == 1 and x['c'] % 2 == 1: FAM[key(x)].append(i)
    if two(x) and x['a'] % 2 == 1 and x['c'] == 2: ONE.add((x['a'], x['b']))
    if two(x) and x['a'] == 2 and x['c'] % 2 == 1: ONE.add((x['c'], x['b']))
sg = lambda s: '+' if s > 0 else '-'
print('Part 0. The census classes with two factors 1/(-q) and both quadratic coefficients odd')
for k in sorted(FAM): print('      (%d, %2d, %d; %s, %s): %2d functions' % (k[0], k[1], k[2], sg(k[3]), sg(k[4]), len(FAM[k])))
ALL = sorted(i for v in FAM.values() for i in v)
check('%d classes, %d functions; all linear coefficients odd' % (len(FAM), len(ALL)), len(FAM) == 12 and len(ALL) == 126 and all(cands[i]['d'] % 2 and cands[i]['e'] % 2 for i in ALL))
ev = [km for i in ALL for hm, km in cells[i].items() if hm[1] % 2 == 0]; od = [km for i in ALL for hm, km in cells[i].items() if hm[1] % 2 == 1]
check('census: the measured exponent is 0 in all %d cells at roots of even order (largest |kappa| %.1e) and in all %d at odd order (%.1e)' % (len(ev), max(map(abs, ev)), len(od), max(map(abs, od))), max(map(abs, ev)) < 3e-6 and max(map(abs, od)) < 2e-5 and len(ev) >= 1000)

print('Part 1. Lemma P173: the inequalities, by bounds on the cells of a grid (grid values in ball arithmetic)')
ctx.prec = 80; Lbox, hstep = 4.0, 0.004; ngrid = int(round(Lbox/hstep)); ug = hstep*np.arange(ngrid + 1)
def Rgrid(Th):
    """upper and lower bounds of R(u; Th) = pi^2/6 - Re Li2(e^{-u - i Th}) at the grid points; Th = 0 gives A(u)"""
    up = np.empty(ngrid + 1); lo = np.empty(ngrid + 1)
    for i in range(ngrid + 1):
        if Th == 0 and i == 0: up[i] = lo[i] = 0.0; continue
        x = (-arb(i)*arb(hstep)).exp()
        z = acb(-x) if Th == PI else acb(x)*(acb(0, -1)*acb(Th)).exp()
        v = arb.pi()**2/6 - z.polylog(2).real
        up[i] = float(v.mid()) + float(v.rad()) + 1e-12; lo[i] = float(v.mid()) - float(v.rad()) - 1e-12
    return up, lo
Th0 = lambda a: PI/(2*a - 1)
GR = {0: Rgrid(0), PI: Rgrid(PI), PI/5: Rgrid(PI/5)}
SUPR = {0: PI2/6, PI: PI2/4, PI/5: PI2/6}          # sup of R: R(.; pi) decreases from pi^2/4, R(.; pi/5) and A increase to pi^2/6
mono = all((np.diff(GR[th][1]) > -1e-9).all() for th in (0, PI/5)) and (np.diff(GR[PI][0]) < 1e-9).all()
check('on the grid: A and R(.; pi/5) increase, R(.; pi) decreases; R(0; pi) = pi^2/4, R(0; pi/5) = pi*Th/2 - Th^2/4', mono and abs(GR[PI][0][0] - PI2/4) < 1e-9 and abs(GR[PI/5][0][0] - (PI*PI/10 - PI2/100)) < 1e-9)
def supbound(qa, b, qc, thU, thV, const):
    """(upper bound, value on the grid points) of sup_{U,V>=0} (-qa U^2 - b U V - qc V^2 + R(U; thU) + R(V; thV)) + const"""
    RU, RV = GR[thU], GR[thV]; u = ug
    cu = np.maximum(RU[0][:-1], RU[0][1:]) - qa*u[:-1]**2; cv = np.maximum(RV[0][:-1], RV[0][1:]) - qc*u[:-1]**2
    cross = -b*np.outer(u[:-1], u[:-1]) if b > 0 else -b*np.outer(u[1:], u[1:])
    box = float((cu[:, None] + cv[None, :] + cross).max()) + 1e-9
    lam = (qa + qc)/2 - math.sqrt((qa - qc)**2/4 + b*b/4)
    out = -lam*Lbox**2 + SUPR[thU] + SUPR[thV] + 1e-9
    est = float((RU[1][:, None] - qa*u[:, None]**2 + RV[1][None, :] - qc*u[None, :]**2 - b*np.outer(u, u)).max())
    return max(box, out) + const, est + const
def Wbound(a):
    th = Th0(a); R = GR[th]
    return float((np.maximum(R[0][:-1], R[0][1:]) - a*ug[:-1]**2/2).max()) + a*th*th/2 - PI*th + 1e-9
forms = sorted({(k[0], k[1], k[2]) for k in FAM}); S0 = {}
for (a, b, c) in forms:
    t1, t2 = Th0(a), Th0(c); const = a*t1*t1/2 + abs(b)*t1*t2 + c*t2*t2/2 - PI*(t1 + t2)
    up, est = supbound(a/2, b, c/2, t1, t2, const); S0[(a, b, c)] = max(up, Wbound(a), Wbound(c))
    print('      (a, b, c) = (%d, %2d, %d): S_HH <= %.4f (on the grid points %.4f), W_1 <= %.4f, W_2 <= %.4f' % (a, b, c, up, est, Wbound(a), Wbound(c)))
check('(a) S_HH, W_1, W_2 < 0 for the %d forms of Part 0; the largest bound is %.3f, for (3, 2, 3)' % (len(forms), max(S0.values())), len(forms) == 7 and max(S0.values()) < -0.1 and max(S0, key=S0.get) == (3, 2, 3))
check('    W(1) <= -pi^2/4 and W(3) <= -0.447', Wbound(1) <= -PI2/4 + 1e-6 and Wbound(3) < -0.447)
one3 = sorted(b for (al, b) in ONE if al == 3); S178 = {}
for b in one3:
    th = Th0(3); S178[b] = supbound(1.5, b, 1.0, th, 0, 3*th*th/2 - PI*th)
    print('      v178, alpha = 3, b = %2d: S <= %.4f (on the grid points %.4f)' % (b, S178[b][0], S178[b][1]))
check('(b) the S of v178 for alpha = 3 and b = %s: S <= %.3f < pi^2/15 = %.3f' % (one3, max(v[0] for v in S178.values()), PI2/15), one3 == [-1, 1, 2] and max(v[0] for v in S178.values()) < PI2/15 - 0.25)

class Q:
    def __init__(self, h, N, t):
        self.N = N; self.t = t; self.u = arb(-t).exp(); self.zp = [(acb(0, 2*h*c)*acb.pi()/N).exp() for c in range(N)]
    def pow(self, k): return self.zp[k % self.N]*self.u**k
def prods(q, mx):
    """(-q)_m for m <= mx, as exponentials of sums of logarithms"""
    P = [acb(1)]; lg = acb(0); uk = arb(1)
    for m in range(1, mx + 1): uk = uk*q.u; lg += (1 + q.zp[m % q.N]*uk).log(); P.append(lg.exp())
    return P
def setup(h, N, te):
    t = te/N**2; ctx.prec = 400 + int(5/te); q = Q(h, N, t); mx = int(3.2*N/te) + 50
    return q, mx, prods(q, mx)
_inner = {}
def fsum(x, q, mx, P, tag=None):
    """the double sum; the sums over n are kept for members with the same (c, e, s2, b)"""
    a, d, s1, c, e, s2, b = x; N = q.N; u = q.u; zp = q.zp; kk = (tag, c, e, s2, b)
    if tag is None or kk not in _inner:
        A2 = [s2**n*q.pow((c*n*n + e*n)//2)/P[n] for n in range(mx + 1)]; S = []
        for m in range(mx + 1):
            rho = u**(b*m); ph = (b*m) % N; rn = arb(1); s = acb(0)
            for n in range(mx + 1):
                s += A2[n]*zp[(ph*n) % N]*rn; rn = rn*rho
            S.append(s)
        if tag is None: _inner.clear()
        _inner[kk] = S
    S = _inner[kk]; f = acb(0)
    for m in range(mx + 1): f += s1**m*q.pow((a*m*m + d*m)//2)/P[m]*S[m]
    assert f.rad() < 1e-25, f.rad()
    return f
def cneg(x, q, jm, P):
    """sum of c_{j,j'} for 1 <= j, j' <= jm"""
    a, d, s1, c, e, s2, b = x; tot = acb(0)
    for j in range(1, jm + 1):
        for jp in range(1, jm + 1):
            tot += 4*s1**j*s2**jp*q.pow(((a - 1)*j*j - (d - 1)*j)//2 + b*j*jp + ((c - 1)*jp*jp - (e - 1)*jp)//2)*P[j - 1]*P[jp - 1]
    return tot
def flat(x, h, N):
    """f^flat(zeta) = sum of c_{j,j'}(zeta), j, j' <= M"""
    a, d, s1, c, e, s2, b = x; z = cmath.exp(2j*cmath.pi*h/N); M = N//2; P = [1]
    for j in range(1, M): P.append(P[-1]*(1 + z**j))
    return sum(4*s1**j*s2**jp*z**((((a - 1)*j*j - (d - 1)*j)//2 + b*j*jp + ((c - 1)*jp*jp - (e - 1)*jp)//2) % N)*P[j - 1]*P[jp - 1] for j in range(1, M + 1) for jp in range(1, M + 1))
cx = lambda v: '%.5f%+.5fi' % (v.real, v.imag)

print('Part 2. Theorem 183: f minus the terms at the negative indices -1, ..., -NJ, at N^2 t = 0.04, 0.02, 0.01   [%.0f s]' % (time.time() - t0))
print('   (a) one variable: I = sum_h s^h q^{(alpha h^2 + delta h)/2}/(-q)_h plus the sum of c_j = 2 s^j q^{((alpha-1) j^2 - (delta-1) j)/2} (-q)_{j-1}, j <= NJ')
good = True
for (al, de, s, h, N) in ((1, 1, 1, 1, 2), (1, 1, 1, 1, 4), (1, 1, 1, 1, 6), (3, 1, -1, 1, 2), (3, -1, 1, 1, 4)):
    rows = []
    for te in (0.04, 0.02, 0.01):
        q, mx, P = setup(h, N, te); I = acb(0)
        for m in range(mx + 1): I += s**m*q.pow((al*m*m + de*m)//2)/P[m]
        rows.append([abs(complex(I + sum((2*s**j*q.pow(((al - 1)*j*j - (de - 1)*j)//2)*P[j - 1] for j in range(1, jm + 1)), acb(0)))) for jm in (N, 2*N, 3*N, 40*N)])
    orders = [math.log2(rows[1][J]/rows[2][J]) for J in range(3)]
    good &= all(orders[J] > J + 0.6 for J in range(3)) and rows[2][3] < 1e-15
    print('      (alpha, delta, s) = (%d, %2d, %s) at e(%d/%d): ' % (al, de, sg(s), h, N) + '; '.join('J = %d: %s (order %.2f)' % (J + 1, ' '.join('%.1e' % r[J] for r in rows), orders[J]) for J in range(3)) + '; 40N terms: ' + ' '.join('%.1e' % r[3] for r in rows))
check('the remainder is of the order t^J for J = 1, 2, 3 (measured between the last two steps), and below 1e-15 with 40N terms at N^2 t = 0.01', good)
print('   (b) two variables: f minus the sum of c_{j,j\'}, j, j\' <= NJ')
good = True; rate = []
for (x, h, N) in (((1, 1, 1, 3, 1, 1, 1), 1, 2), ((3, 1, -1, 3, 3, 1, 2), 1, 2), ((3, -1, 1, 3, 1, 1, -1), 1, 2), ((3, -1, 1, 1, 1, 1, -1), 1, 4), ((3, 1, 1, 3, 5, 1, 1), 1, 4), ((1, 3, -1, 3, -1, 1, -1), 1, 6)):
    rows = []
    for te in (0.04, 0.02, 0.01):
        q, mx, P = setup(h, N, te); f = fsum(x, q, mx, P)
        rows.append([abs(complex(f - cneg(x, q, jm, P))) for jm in (N, 2*N, 3*N, 60*N)])
    orders = [math.log2(rows[1][J]/rows[2][J]) for J in range(3)]
    good &= all(orders[J] > J + 0.6 for J in range(3)) and rows[2][3] < 1e-11
    rate.append((x, 0.01*math.log(rows[2][3]), S0[(x[0], x[6], x[3])]))
    print('      (a, d, s1, c, e, s2, b) = %s at e(%d/%d): ' % (x, h, N) + '; '.join('J = %d: %s (order %.2f)' % (J + 1, ' '.join('%.1e' % r[J] for r in rows), orders[J]) for J in range(3)) + '; 60N terms: ' + ' '.join('%.1e' % r[3] for r in rows) + '   [%.0f s]' % (time.time() - t0), flush=True)
check('the remainder is of the order t^J for J = 1, 2, 3, and below 1e-11 with 60N terms at N^2 t = 0.01 (Observation M55 (a), (b))', good)
print('      N^2 t * log|f - sum of 60N terms| at N^2 t = 0.01, and in brackets the bound S of Part 1 for the horizontal parts: ' + ', '.join('%.2f (%.2f)' % (r[1], r[2]) for r in rate))
check('with 60N terms the difference is below e^{(S + 0.09)/(N^2 t)} (0.09 allows for a factor t^{-1}); consistent with Theorem 183 for J = 60', all(r[1] < r[2] + 0.09 for r in rate))

print('Part 3. All %d functions at q = -e^{-t}, N^2 t = 0.01: f against the terms with j, j\' <= 6 and against f^flat(-1) = 4 s1 s2 (-1)^{(a+c-d-e)/2+b}   [%.0f s]' % (len(ALL), time.time() - t0))
q, mx, P = setup(1, 2, 0.01); w3 = w1 = 0; sgn = True; vals = collections.Counter()
for i in ALL:
    x = par(cands[i]); f = fsum(x, q, mx, P, tag='p3'); a, d, s1, c, e, s2, b = x
    F = 4*s1*s2*(-1)**(((a + c - d - e)//2 + b) % 2); sgn &= abs(flat(x, 1, 2) - F) < 1e-12; vals[F] += 1
    w3 = max(w3, abs(complex(f - cneg(x, q, 6, P)))); w1 = max(w1, abs(complex(f) - F))
print('      largest |f - sum_{j,j\'<=6} c| = %.1e, largest |f - f^flat(-1)| = %.3f; the limit is +4 for %d functions and -4 for %d   [%.0f s]' % (w3, w1, vals[4], vals[-4], time.time() - t0))
check('all %d: f agrees with the terms j, j\' <= 6 within 2e-4 (that is O(t^3), t = 0.0025) and with f^flat(-1) = +-4 within 0.2 (that is O(t))' % len(ALL), w3 < 2e-4 and w1 < 0.2 and sgn)
_inner.clear()

print('Part 4. Other roots of even order, N^2 t = 0.02: f against the terms with j, j\' <= NJ   [%.0f s]' % (time.time() - t0))
good = True
for (k, h, N) in (((1, -1, 3, -1, 1), 1, 4), ((3, 1, 1, -1, 1), 3, 4), ((3, -1, 3, 1, 1), 1, 4), ((3, 2, 3, -1, 1), 1, 4), ((3, 2, 3, 1, 1), 1, 6), ((1, 1, 3, 1, 1), 5, 6), ((3, 1, 3, -1, 1), 3, 8), ((3, -1, 3, -1, 1), 1, 10)):
    i = FAM[k][len(FAM[k])//2]; x = par(cands[i]); q, mx, P = setup(h, N, 0.02); f = fsum(x, q, mx, P); F = flat(x, h, N)
    dd = [abs(complex(f - cneg(x, q, N*J, P))) for J in (1, 2, 3)]
    good &= dd[2] < dd[1] < dd[0] and dd[2] < 5e-3 and abs(complex(f) - F) < 0.25*abs(F) + 0.5
    print('      d%d (%d, %2d, %d; %s, %s; d, e = %2d, %2d) at e(%d/%d): f^flat = %s, f = %s, differences for J = 1, 2, 3: %.1e %.1e %.1e   [%.0f s]' % (i, k[0], k[1], k[2], sg(k[3]), sg(k[4]), x[1], x[4], h, N, cx(F), cx(complex(f)), dd[0], dd[1], dd[2], time.time() - t0), flush=True)
check('eight functions at roots of order 4, 6, 8, 10: the differences decrease with J and are below 5e-3 for J = 3', good)

print('Part 5. The values f^flat(zeta), and the one-variable case sigma(q) of Andrews, Dyson and Hickerson')
zeros = []; small = 9.0; nv = 0
for N in range(2, 22, 2):
    for h in range(1, N):
        if math.gcd(h, N) > 1: continue
        for i in ALL:
            v = abs(flat(par(cands[i]), h, N)); nv += 1; small = min(small, v) if v > 1e-8 else small
            if v < 1e-8: zeros.append((i, h, N))
zc = collections.Counter((cands[i]['a'], cands[i]['b'], cands[i]['c'], N) for i, h, N in zeros)
print('      %d values (N <= 20): %d are 0; the smallest other modulus is %.3f' % (nv, len(zeros), small))
if zeros: print('      zeros by (a, b, c, N): ' + ', '.join('%s: %d' % kv for kv in sorted(zc.items())))
check('f^flat(-1) = +-4 is never 0; Observation M55 (c): the count of zeros of f^flat(zeta) for N <= 20 is recorded', all(N > 2 for i, h, N in zeros))
T = 80
def mul(a, b):
    c = [0]*T
    for i, x in enumerate(a):
        if x:
            for j in range(T - i): c[i + j] += x*b[j]
    return c
s = [0]*T; den = [1] + [0]*(T - 1); n = 0
while n*(n + 1)//2 < T:
    if n > 0:
        for i in range(n, T): den[i] -= den[i - n]
    for i in range(T - n*(n + 1)//2): s[i + n*(n + 1)//2] += den[i]
    n += 1
r = [1] + [0]*(T - 1); Pq = [1] + [0]*(T - 1)
for n in range(T - 1):
    if n > 0:
        fct = [0]*T; fct[0] = 1; fct[n] = -1; Pq = mul(Pq, fct)
    for i in range(T - n - 1): r[i + n + 1] += (-1)**n*Pq[i]
check('sigma(q) = sum q^{n(n+1)/2}/(-q)_n = 1 + sum (-1)^n q^{n+1} (q)_n to q^%d; sigma = 1 + q - q^2 + 2q^3 - 2q^4 + q^5 + ...' % T, s == r and s[:6] == [1, 1, -1, 2, -2, 1])
worst = 0
for N in range(2, 42, 2):
    for h in range(1, N):
        if math.gcd(h, N) > 1: continue
        z = cmath.exp(2j*cmath.pi*h/N); a_ = 0; p = 1
        for j in range(N//2):
            if j > 0: p *= 1 + z**j
            a_ += -2*p
        b_ = 1; p = 1
        for n in range(N):
            if n > 0: p *= 1 - z**n
            b_ += (-1)**n*z**(n + 1)*p
        worst = max(worst, abs(a_ - b_))
check('at all primitive roots of even order N <= 40: -2 sum_{j<M} (-zeta; zeta)_j = 1 + sum_{n<N} (-1)^n zeta^{n+1} (zeta; zeta)_n (largest difference %.0e)' % worst, worst < 1e-8)

print('Part 6. The coefficients of one function of each class, n < 1000   [%.0f s]' % (time.time() - t0))
T = 1000; mxs = int(math.sqrt(2*T)) + 8; B = [[1] + [0]*(T - 1)]
for n in range(1, mxs + 1):
    c_ = B[-1][:]
    for i in range(n, T): c_[i] -= c_[i - n]
    B.append(c_)
Bp = [fmpz_poly(c_) for c_ in B]; grow = []
for k in sorted(FAM):
    x = cands[FAM[k][0]]; out = [0]*T
    for m in range(mxs + 1):
        for n in range(mxs + 1):
            E = (x['a']*m*m + 2*x['b']*m*n + x['c']*n*n + x['d']*m + x['e']*n)//2
            if 0 <= E < T:
                for i, v in enumerate((Bp[m]*Bp[n]).coeffs()[:T - E]): out[i + E] += x['s1']**m*x['s2']**n*int(v)
    mm = [max(abs(v) for v in out[lo:hi]) for lo, hi in ((0, 100), (100, 400), (400, 1000))]; grow.append(mm)
    print('      d%d (%d, %2d, %d; %s, %s): largest |coefficient| for n < 100, 100 <= n < 400, 400 <= n < 1000: %d, %d, %d; log(max)/sqrt(1000) = %.2f' % (x['id'], k[0], k[1], k[2], sg(k[3]), sg(k[4]), mm[0], mm[1], mm[2], math.log(mm[2])/math.sqrt(1000)))
check('the coefficients grow in every class (largest for n < 1000 between %.0e and %.0e): these are not series with small coefficients like sigma(q)' % (min(m[2] for m in grow), max(m[2] for m in grow)), all(m[0] < m[1] < m[2] and m[2] > 1e4 for m in grow))
print('all checks passed: %s   [%.0f s]' % (ok, time.time() - t0))
