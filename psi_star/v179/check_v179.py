"""Independent check of addendum v179, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from twoalt.py.
  0. The 12 classes (126 functions) with two factors 1/(-q), a and c odd; their 2,436 census cells (exponent 0).
  1. Lemma P173: monotonicity of R(.; Theta) for Theta = 0, pi/5, pi (grid and the sign of X - 2 cos Theta); W(1) = -pi^2/4;
     my own cell bounds (h = 0.004 on [0, 4]^2, R at the grid points from mpmath at 30 digits, a margin 1e-9) for W(3), S_HH of the
     seven forms and S of v178 (alpha = 3), and the bound outside the square; the hand estimate for (1, +-1, 3).
  2. Theorem 183 / 184 and M55 (a), (b): f at q = zeta e^{-t} from the double sums in ball arithmetic (the inner sum over m as
     polynomials in the block index at a real point, the outer sum termwise), against sum_{j,j' <= NJ} c_{j,j'} for the six samples;
     the one-variable case (sigma(q) and two others); all 126 at q = -e^{-t}, t = 0.0025; the eight functions at other roots.
  3. Remark 2 of §3: -2 sum_{j<M} (-zeta; zeta)_j = 1 + sum_{n<N} (-1)^n zeta^{n+1}(zeta; zeta)_n at all primitive roots of even order N <= 40,
     and sigma(q) = 1 + sum (-1)^n q^{n+1}(q)_n as series to q^80.
  4. M55 (c): f^flat != 0 at the 5,670 primitive roots (N <= 20), smallest modulus; (d): the largest coefficient below q^1000.
"""
import math, cmath, json, collections, time
import numpy as np
from flint import arb, acb, acb_poly, ctx, fmpz_poly
from mpmath import mp, polylog as mpolylog, mpc
from scipy.special import spence
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
fam = sorted(i for i, c in C.items() if c['cp'] == '' and c['f1'] == '1/(-q)' and c['f2'] == '1/(-q)' and c['a'] % 2 == 1 and c['c'] % 2 == 1)
classes = collections.defaultdict(list)
for i in fam: classes[(C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'])].append(i)
cells = collections.defaultdict(dict)
for st in 'ABCD':
    for l in open(f'../../census2/results/stage{st}.jsonl'):
        try: r_ = json.loads(l)
        except json.JSONDecodeError: continue
        cells[int(r_['name'][1:])][(r_['h'], r_['m'])] = r_
allc = [r_['kappa'] for i in fam for r_ in cells[i].values()]
want = {(1, 1, 3, 1, 1): 8, (1, 1, 3, -1, 1): 8, (1, -1, 3, 1, 1): 8, (1, -1, 3, -1, 1): 8, (3, 1, 1, -1, 1): 8, (3, -1, 1, -1, 1): 8,
        (3, -1, 3, -1, 1): 16, (3, 1, 3, -1, 1): 16, (3, 2, 3, -1, 1): 16, (3, -1, 3, 1, 1): 10, (3, 1, 3, 1, 1): 10, (3, 2, 3, 1, 1): 10}
report(f'0. 12 classes, 126 functions (all linear coefficients odd); {len(allc)} census cells, largest |kappa| {max(map(abs, allc)):.1e}',
       {k: len(v) for k, v in classes.items()} == want and all(C[i]['d'] % 2 and C[i]['e'] % 2 for i in fam) and len(allc) == 2436 and max(map(abs, allc)) < 1e-4)
# ---------------- 1. Lemma P173
mp.dps = 30
h = 0.004; L = 4.0; G = np.round(np.arange(0, L + h/2, h), 10)
def Rgrid(Th):
    return np.array([float(mp.pi**2/6 - mpolylog(2, mp.exp(mpc(-u, -Th))).real) for u in G])
Rv = {k: Rgrid(Th) for k, Th in (('0', 0.0), ('pi/5', math.pi/5), ('pi', math.pi))}
okm = np.all(np.diff(Rv['0']) > 0) and np.all(np.diff(Rv['pi/5']) > 0) and np.all(np.diff(Rv['pi']) < 0)
X = np.exp(-G[1:]); okm &= np.all(X - 2*math.cos(math.pi/5) < 0) and np.all(X - 2*math.cos(math.pi) > 0)
okm &= abs(Rv['pi/5'][0] - 9*math.pi**2/100) < 1e-12 and abs(Rv['pi'][0] - math.pi**2/4) < 1e-12 and abs(Rv['0'][0]) < 1e-12
W1 = (Rv['pi'] - G**2/2).max() + math.pi**2/2 - math.pi**2
def cellmax(qa, b, qc, R1, R2, const):
    u = G[:-1][:, None]; v = G[:-1][None, :]
    quad = -qa*u*u - qc*v*v + np.maximum(-b*u*v, -b*(u + h)*(v + h))
    r1 = np.maximum(R1[:-1], R1[1:])[:, None]; r2 = np.maximum(R2[:-1], R2[1:])[None, :]
    grid = (-qa*G[:, None]**2 - b*G[:, None]*G[None, :] - qc*G[None, :]**2 + R1[:, None] + R2[None, :]).max() + const
    lam = min(np.linalg.eigvalsh([[qa, b/2], [b/2, qc]]))
    outside = -lam*L*L + max(R1.max(), math.pi**2/6) + max(R2.max(), math.pi**2/6) + const
    return (quad + r1 + r2).max() + const + 1e-9, grid, outside
def W3():
    Th = math.pi/5; R = Rv['pi/5']
    cell = (np.maximum(-1.5*G[:-1]**2, -1.5*G[1:]**2) + np.maximum(R[:-1], R[1:])).max()
    return cell + 1.5*Th**2 - math.pi*Th + 1e-9
Rof = {1: Rv['pi'], 3: Rv['pi/5']}; Tof = {1: math.pi, 3: math.pi/5}
res = {}
for (al, b, ga) in ((1, -1, 3), (1, 1, 3), (3, -1, 3), (3, 1, 3), (3, 2, 3), (3, -1, 1), (3, 1, 1)):
    const = al*Tof[al]**2/2 + abs(b)*Tof[al]*Tof[ga] + ga*Tof[ga]**2/2 - math.pi*(Tof[al] + Tof[ga])
    res[('HH', al, b, ga)] = cellmax(al/2, b, ga/2, Rof[al], Rof[ga], const)
for b in (-1, 1, 2):
    Th = math.pi/5
    res[('S178', b)] = cellmax(1.5, b, 1.0, Rv['pi/5'], Rv['0'], 1.5*Th**2 - math.pi*Th)
tabL = {('HH', 1, -1, 3): (-0.9405, -0.9433), ('HH', 3, -1, 1): (-0.9405, -0.9433), ('HH', 1, 1, 3): (-0.9412, -0.9433), ('HH', 3, 1, 1): (-0.9412, -0.9433),
        ('HH', 3, -1, 3): (-0.4516, -0.4579), ('HH', 3, 1, 3): (-0.5239, -0.5281), ('HH', 3, 2, 3): (-0.1428, -0.1469),
        ('S178', -1): (0.3581, 0.3490), ('S178', 1): (0.1703, 0.1645), ('S178', 2): (0.1703, 0.1645)}
for k, v in res.items(): print(f'    {k}: cell bound {v[0]:.4f}, max at grid points {v[1]:.4f}, outside the square {v[2]:.2f}')
w3 = W3()
ok = all(abs(res[k][0] - tabL[k][0]) < 2e-4 and abs(res[k][1] - tabL[k][1]) < 2e-4 and res[k][2] < -1.5 for k in tabL) and abs(w3 - (-0.4477)) < 2e-4
ok &= all(res[k][0] < 0 for k in res if k[0] == 'HH') and all(res[('S178', b)][0] < math.pi**2/15 for b in (-1, 1, 2)) and w3 < 0
hand = math.pi**2*(1/4 + 1/6 + 1/2 + 1/5 + 3/50 - 6/5)
print(f'    W(3) <= {w3:.4f}; W(1) = {W1:.6f} (-pi^2/4 = {-math.pi**2/4:.6f}); the hand bound for (1, +-1, 3): {hand/math.pi**2:.4f} pi^2')
report('1. Lemma P173: monotonicity of R(.; 0), R(.; pi/5) (increasing) and R(.; pi) (decreasing); W(1) = -pi^2/4; my cell bounds equal those of the table (within 2e-4), all S_HH < 0, S of v178 < pi^2/15, outside the square < -1.5; the hand bound -0.023 pi^2',
       okm and ok and abs(W1 + math.pi**2/4) < 1e-12 and abs(hand/math.pi**2 + 0.0233) < 1e-3)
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
Afun = lambda u: np.pi**2/6 - spence(1 - np.exp(-u))
def peak(al, b, ga):
    U = np.linspace(1e-9, 4, 400)[:, None]; V = np.linspace(1e-9, 4, 400)[None, :]
    return (-al*U*U/2 - b*U*V - ga*V*V/2 + Afun(U) + Afun(V)).max()
def fsum(hh, N, t, al, de, si, ga, ep, sp, b):
    K = int(4.0/(N*t)) + 4*N
    ctx.prec = int((max(peak(al, b, ga), 0) + 1)/(N*N*t)/math.log(2)) + 200
    zs = zetas(hh, N); lg = logpoch(zs, N, t, K + 4*N)
    polys = inner_polys(zs, N, t, al, de, si, lg, K)
    f = acb(0)
    for n in range(K): f += sp**n*qp(zs, N, t, (ga*n*n + ep*n)//2)*(-lg[n]).exp()*eval_inner(polys, zs, N, t, b, n)
    return f, zs, lg
def cjj(zs, N, t, lg, al, de, si, ga, ep, sp, b, JN):
    s = acb(0)
    for j in range(1, JN + 1):
        for jp in range(1, JN + 1):
            E = ((al - 1)*j*j - (de - 1)*j)//2 + b*j*jp + ((ga - 1)*jp*jp - (ep - 1)*jp)//2
            s += 4*si**j*sp**jp*qp(zs, N, t, E)*(lg[j - 1] + lg[jp - 1]).exp()
    return s
samples = [((1, 2), (1, 1, 1, 3, 1, 1, 1), ((1.5e-1, 7.9e-2, 4.0e-2), (7.9e-3, 2.3e-3, 5.8e-4), (1.2e-4, 1.0e-4, 1.4e-5))),
           ((1, 2), (3, 1, -1, 3, 3, 1, 2), ((1.1e-1, 7.8e-2, 4.0e-2), (2.9e-2, 2.1e-3, 5.7e-4), (3.6e-2, 8.4e-5, 1.3e-5))),
           ((1, 2), (3, -1, 1, 3, 1, 1, -1), ((1.6e-1, 7.8e-2, 4.0e-2), (9.6e-3, 2.2e-3, 5.7e-4), (2.3e-3, 9.7e-5, 1.3e-5))),
           ((1, 4), (3, -1, 1, 1, 1, 1, -1), ((3.6e-1, 1.8e-1, 9.0e-2), (2.0e-2, 5.3e-3, 1.3e-3), (1.2e-3, 2.5e-4, 3.2e-5))),
           ((1, 4), (3, 1, 1, 3, 5, 1, 1), ((4.6e-1, 2.4e-1, 1.2e-1), (2.2e-2, 6.5e-3, 1.7e-3), (1.3e-4, 2.9e-4, 4.0e-5))),
           ((1, 6), (1, 3, -1, 3, -1, 1, -1), ((1.9, 9.2e-1, 4.5e-1), (1.0e-1, 2.7e-2, 6.7e-3), (6.1e-3, 1.3e-3, 1.6e-4)))]
t0 = time.time(); ok = True; orders = []
for (hh, N), p, tab in samples:
    out = {J: [] for J in (1, 2, 3)}
    for N2t in (0.04, 0.02, 0.01):
        t = N2t/N**2; f, zs, lg = fsum(hh, N, t, *p)
        for J in (1, 2, 3): out[J].append(float(abs(f - cjj(zs, N, t, lg, *p, N*J)).mid()))
    for J in (1, 2, 3):
        orders.append(math.log(out[J][1]/out[J][2])/math.log(2))
        ok &= all(abs(a - b_) < 0.05*b_ for a, b_ in zip(out[J], tab[J - 1]))
    print(f'    e({hh}/{N}) {p}: ' + '; '.join(', '.join(f'{x:.1e}' for x in out[J]) for J in (1, 2, 3)) + f'  [{time.time() - t0:.0f} s]')
report(f'2. Theorem 183 (b) / M55 (a): |f - sum_{{j,j\' <= NJ}} c_{{j,j\'}}| for the six samples, J = 1, 2, 3, as in the table (within 5 %); orders between the last two steps {min(orders):.2f} to {max(orders):.2f}', ok)
# one variable
def I1(hh, N, t, al, de, si):
    K = int(4.0/(N*t)) + 4*N; ctx.prec = int((math.pi**2/6 + 1)/(N*N*t)/math.log(2)) + 200
    zs = zetas(hh, N); lg = logpoch(zs, N, t, K + 4*N)
    s = sum((si**m*qp(zs, N, t, (al*m*m + de*m)//2)*(-lg[m]).exp() for m in range(K)), acb(0))
    return s, zs, lg
okI = True; ordI = []
for (hh, N), (al, de, si) in (((1, 2), (1, 1, 1)), ((1, 4), (1, 1, 1)), ((1, 6), (1, 1, 1)), ((1, 2), (3, 1, -1)), ((1, 4), (3, -1, 1))):
    out = {J: [] for J in (1, 2, 3)}
    for N2t in (0.04, 0.02, 0.01):
        t = N2t/N**2; I, zs, lg = I1(hh, N, t, al, de, si)
        for J in (1, 2, 3):
            cs = sum((2*si**j*qp(zs, N, t, ((al - 1)*j*j - (de - 1)*j)//2)*lg[j - 1].exp() for j in range(1, N*J + 1)), acb(0))
            out[J].append(float(abs(I + cs).mid()))
    for J in (1, 2, 3): ordI.append(math.log(out[J][1]/out[J][2])/math.log(2))
print(f'    one variable: orders {[round(x, 2) for x in ordI]}')
report('   Theorem 183 (a): I + sum_{j<=NJ} c_j = O(t^J) for sigma(q) at -1, i, e(1/6), (3, 1, -) at -1, (3, -1, +) at i: orders 0.97 to 1.03, 1.91 to 2.04, 2.81 to 3.04',
       all(0.95 <= x <= 1.05 for x in ordI[0::3]) and all(1.88 <= x <= 2.06 for x in ordI[1::3]) and all(2.78 <= x <= 3.06 for x in ordI[2::3]))
# all 126 at q = -e^{-t}
t = 0.0025; plus = 0; worst36 = 0; worstlim = 0
grp = collections.defaultdict(list)
for i in fam: grp[(C[i]['a'], C[i]['d'], C[i]['s1'], C[i]['b'])].append(i)
for (al, de, si, b), mem in grp.items():
    K = int(4.0/(2*t)) + 8; ctx.prec = int((max(peak(al, b, 3), peak(al, b, 1), 0) + 1)/(4*t)/math.log(2)) + 200
    zs = zetas(1, 2); lg = logpoch(zs, 2, t, K + 8); polys = inner_polys(zs, 2, t, al, de, si, lg, K)
    Iv = [eval_inner(polys, zs, 2, t, b, n) for n in range(K)]
    for i in mem:
        ga, ep, sp = C[i]['c'], C[i]['e'], C[i]['s2']
        f = sum((sp**n*qp(zs, 2, t, (ga*n*n + ep*n)//2)*(-lg[n]).exp()*Iv[n] for n in range(K)), acb(0))
        s36 = cjj(zs, 2, t, lg, al, de, si, ga, ep, sp, b, 6)
        lim = 4*si*sp*(-1)**(((al - de)//2 + b + (ga - ep)//2) % 2)
        fv = complex(f.mid()); worst36 = max(worst36, abs(fv - complex(s36.mid()))); worstlim = max(worstlim, abs(fv - lim)); plus += lim > 0
print(f'    all 126 at q = -e^(-0.0025): |f - 36 terms| <= {worst36:.1e}, |f - f^flat(-1)| <= {worst36 and worstlim:.3f}; f^flat = +4 for {plus}, -4 for {126 - plus}')
print(f'    (|f - 36 terms| = {worst36:.3e})')
report('   all 126 functions at q = -e^{-t}, t = 0.0025: within 1.5e-5 of the 36 terms (to the printed digit), within 0.092 of +-4 (62 times +4, 64 times -4)', worst36 < 1.55e-5 and abs(worstlim - 0.092) < 0.002 and plus == 62)
# other roots
others = [(517, 1, 4, -12 + 8j, -12.286 + 8.110j), (2901, 3, 4, 8 + 4j, 8.119 + 4.044j), (3844, 1, 4, -4 - 8j, -4.070 - 8.078j), (4697, 1, 4, 4 + 16j, 3.957 + 15.978j),
          (4644, 1, 6, 2 + 10*3**0.5*1j, 1.780 + 17.488j), (785, 5, 6, -26 + 2*3**0.5*1j, -26.382 + 3.468j), (4372, 3, 8, -3.799 - 20.770j, -4.087 - 21.181j), (3896, 1, 10, -42.180 + 58.860j, -43.200 + 59.833j)]
def fflat(hh, N, c_):
    z = lambda k: cmath.exp(2j*math.pi*hh*(k % N)/N); M = N//2; p = [1]
    for j in range(1, M): p.append(p[-1]*(1 + z(j)))
    al, de, si, ga, ep, sp, b = c_['a'], c_['d'], c_['s1'], c_['c'], c_['e'], c_['s2'], c_['b']
    return sum(4*si**j*sp**jp*z(((al - 1)*j*j - (de - 1)*j)//2 + b*j*jp + ((ga - 1)*jp*jp - (ep - 1)*jp)//2)*p[j - 1]*p[jp - 1] for j in range(1, M + 1) for jp in range(1, M + 1))
ok = True
for i, hh, N, ff, fv in others:
    c_ = C[i]; t = 0.02/N**2
    f, zs, lg = fsum(hh, N, t, c_['a'], c_['d'], c_['s1'], c_['c'], c_['e'], c_['s2'], c_['b'])
    ok &= abs(fflat(hh, N, c_) - ff) < 2e-3 and abs(complex(f.mid()) - fv) < 2e-3
report('   the eight functions at other roots (N^2 t = 0.02): f^flat(zeta) and f as in the table', ok)
# ---------------- 3. sigma(q)
ok = True
for N in range(2, 41, 2):
    for hh in range(1, N):
        if math.gcd(hh, N) != 1: continue
        z = cmath.exp(2j*math.pi*hh/N); a = 0; p = 1
        for j in range(N//2):
            if j: p *= 1 + z**j
            a += p
        bsum = 1; pq = 1
        for n in range(N):
            if n: pq *= 1 - z**n
            bsum += (-1)**n*z**(n + 1)*pq
        ok &= abs(-2*a - bsum) < 1e-9*max(1, abs(bsum))
P = 81
def inv_m(m):
    s = fmpz_poly([1])
    for j in range(1, m + 1):
        c = s.coeffs() + [0]*(P - len(s.coeffs()))
        for k in range(j, P): c[k] -= c[k - j]
        s = fmpz_poly(c[:P])
    return s
sig = fmpz_poly(0)
for n in range(20):
    E = n*(n + 1)//2
    if E < P: sig += fmpz_poly([0]*E + [1])*inv_m(n)
rhs = fmpz_poly([1]); qn = fmpz_poly([1])
for n in range(P):
    if n: qn = qn*fmpz_poly([1] + [0]*(n - 1) + [-1])
    rhs += (-1)**n*fmpz_poly([0]*(n + 1) + [1])*qn
ok &= [int(x) for x in (sig.coeffs() + [0]*P)[:P]] == [int(x) for x in (rhs.coeffs() + [0]*P)[:P]]
report('3. Remark 2 of §3: -2 sum_{j<M} (-zeta;zeta)_j = 1 + sum_{n<N} (-1)^n zeta^{n+1}(zeta;zeta)_n at all primitive roots of even order N <= 40; sigma(q) = 1 + sum (-1)^n q^{n+1}(q)_n to q^80', ok)
# ---------------- 4. M55 (c), (d)
vals = [abs(fflat(hh, N, C[i])) for i in fam for N in range(2, 21, 2) for hh in range(1, N) if math.gcd(hh, N) == 1]
report(f'4. M55 (c): f^flat != 0 at all {len(vals)} primitive roots of even order N <= 20 (126 functions); smallest modulus {min(vals):.3f}', len(vals) == 5670 and abs(min(vals) - 1.657) < 1e-3)
P = 1000
invs = [fmpz_poly([1])]
for j in range(1, 60):
    c = invs[-1].coeffs() + [0]*(P - len(invs[-1].coeffs()))
    for k in range(j, P): c[k] -= c[k - j]
    invs.append(fmpz_poly(c[:P]))
per = []
for k, ids in classes.items():
    for i in ids:
        c_ = C[i]; S = fmpz_poly(0)
        for m in range(60):
            for n in range(60):
                E = (c_['a']*m*m + 2*c_['b']*m*n + c_['c']*n*n + c_['d']*m + c_['e']*n)//2
                if E >= P: continue
                assert E >= 0
                S += c_['s1']**m*c_['s2']**n*fmpz_poly([0]*E + [1])*invs[m].mul_low(invs[n], P - E)
        co = [int(x) for x in S.coeffs()]
        if i == fam[0]: okser = co[1:15] == c_['coeffs'][:14]          # the census stores the coefficients from q^1 on for this one
        per.append((max(abs(x) for x in co[:P]), i, k))
lo, hi = min(per), max(per)
rat = (math.log(lo[0])/math.sqrt(1000), math.log(hi[0])/math.sqrt(1000))
print(f'    largest coefficient below q^1000, over the 126 functions: from {lo[0]:.2e} (d{lo[1]}) to {hi[0]:.2e} (d{hi[1]}); log(max)/sqrt(1000) from {rat[0]:.2f} to {rat[1]:.2f}')
report('   M55 (d): the coefficients grow: the largest below q^1000 is 6.2e5 to 1.1e10 over the 126 functions (the addendum: 8e5 to 1e10, 0.43 to 0.73, by class); series checked against the census for one function',
       okser and 6e5 < lo[0] < 9e5 and 0.9e10 < hi[0] < 1.2e10)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
