"""Independent check of addendum v183, Claude Opus 5.5, 8 Dec 2026. Own code from the text; nothing from volumes.py.
  1. Lemma P177: (ii) k_c(v_c) = pi^2/12 + L(-y_c) to 100 digits, c = 1, 2, 3; (iii) the mirror classes have the same volumes.
  2. M60: for the 93 classes, all saddle solutions (two variables: the roots y of the resultant in x, then x from both equations;
     one variable: each variable with the other index at 0), at 120 digits (PARI through cypari2, mpmath); the field of each solution
     as the polredabs of the irreducible factor, vanishing at theta = x + 3y, of the resultant in y after x = T - 3y; the volumes
     |e1 D(-x) + e2 D(-y)| and |D(-x)|; the counts (solutions, fields, pairs (field, volume)); the largest volume of each class of
     quantum type against the table.
  3. M61: V/B(F) for the fields with one complex place (zeta_F(2) from PARI's lfun), integers to 25 digits.
  4. M62: all 223,672 manifolds of SnapPy's two orientable censuses against kV (k = 1, 2, 3, 4, 6, 8, 12) within 3e-6, then at
     25 digits with ManifoldHP; the fields of the tetrahedron shapes (algdep, degree <= 10) against the field of the saddle.
"""
import math, json, collections, time, warnings
warnings.filterwarnings('ignore')
import cypari2
from mpmath import mp, mpf, mpc, polylog, log as mlog, arg as marg, pi as mpi, findroot
pari = cypari2.Pari(); pari.allocatemem(2*10**9); pari.set_real_precision(130)
mp.dps = 120
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def D(z):
    z = mpc(z); return polylog(2, z).imag + marg(1 - z)*mlog(abs(z))
def Lrog(x): return polylog(2, x).real + mlog(abs(x))*mlog(1 - x)/2
# ---------------- 1. Lemma P177 (ii)
ok = True
for c in (1, 2, 3):
    y = findroot(lambda y: y**c*(1 + y) - 1, 0.7); v = -mlog(y)
    k = -c*v*v/2 + polylog(2, -mp.exp(-v)) + mpi**2/12
    ok &= abs(k - (mpi**2/12 + Lrog(-y))) < mpf(10)**-100
k2 = (mpi**2/12 + Lrog(-findroot(lambda y: y**3 + y**2 - 1, 0.75)))/(4*mpi**2); k3 = (mpi**2/12 + Lrog(-findroot(lambda y: y**4 + y**3 - 1, 0.8)))/(4*mpi**2)
report(f'1. Lemma P177 (ii): k_c(v_c) = pi^2/12 + L(-y_c) to 100 digits for c = 1, 2, 3; exponents 1/240, {float(k2):.7f}, {float(k3):.7f}', ok and abs(k2 - mpf('0.0024569')) < 1e-7 and abs(k3 - mpf('0.0017469')) < 1e-7)
# ---------------- 2. the saddles
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
F = [i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)')]
cls = lambda c: (c['a'], c['b'], c['c'], c['s1'], c['s2'], c['f1'], c['f2'])
classes = sorted({cls(C[i]) for i in F})
eps = lambda f: 1 if f == '1/(-q)' else -1
X, Y, T = pari('x'), pari('y'), pari('T')
def eqs(k):
    a, b, c, s1, s2, f1, f2 = k; e1, e2 = eps(f1), eps(f2)
    bp, bm = max(b, 0), max(-b, 0)
    P1 = s1*X**a*Y**bp*((1 + X) if e1 < 0 else 1) - Y**bm*((1 + X) if e1 > 0 else 1)
    P2 = s2*X**bp*Y**c*((1 + Y) if e2 < 0 else 1) - X**bm*((1 + Y) if e2 > 0 else 1)
    return P1, P2, e1, e2
FIELD = {}
def field_of(pol):
    pol = pari.subst(pol, pari.variable(pol), X)          # the same field must not be counted twice under another variable name
    s = str(pol)
    if s not in FIELD:
        red = pari.polredabs(pol); FIELD[s] = (str(red), int(pari.poldegree(red)), int(pari.nfdisc(red)), int(pari.polsturm(red)))
    return FIELD[s]
def sols_two(k):
    P1, P2, e1, e2 = eqs(k)
    RT = pari.polresultant(pari.subst(P1, X, T - 3*Y), pari.subst(P2, X, T - 3*Y), Y)
    facs = [f for f in pari.factor(RT)[0] if pari.poldegree(f, T) > 0]
    Ry = pari.polresultant(P1, P2, X)
    out = []
    for g in pari.factor(Ry)[0]:
        if pari.poldegree(g, Y) == 0 or g == Y or g == Y + 1: continue
        for y0 in pari.polroots(g):
            p1 = pari.subst(P1, Y, y0)
            for x0 in pari.polroots(p1):
                if abs(complex(pari.subst(pari.subst(P2, X, x0), Y, y0))) > 1e-25 or abs(complex(x0)) < 1e-20 or abs(complex(x0 + 1)) < 1e-20: continue
                th = x0 + 3*y0
                f = min(facs, key=lambda f: abs(complex(pari.subst(f, T, th)))/max(1, abs(complex(pari.subst(pari.deriv(f, T), T, th)))))
                xm = mpc(str(pari.real(x0)).replace(' E', 'e'), str(pari.imag(x0)).replace(' E', 'e')); ym = mpc(str(pari.real(y0)).replace(' E', 'e'), str(pari.imag(y0)).replace(' E', 'e'))
                # polish at 120 digits (PARI's roots come back with about 38 digits here)
                a, b, c, s1, s2 = k[:5]
                g1 = lambda x, y: s1*x**a*y**b - (1 + x)**e1
                g2 = lambda x, y: s2*x**b*y**c - (1 + y)**e2
                xm, ym = findroot([g1, g2], (xm, ym))
                assert abs(g1(xm, ym)) < mpf(10)**-100 and abs(g2(xm, ym)) < mpf(10)**-100
                out.append((xm, ym, field_of(f), e1, e2))
    return out
def sols_one(alpha, s, e):
    P = s*X**alpha*((1 + X) if e < 0 else 1) - ((1 + X) if e > 0 else 1)
    out = []
    for g in pari.factor(P)[0]:
        if pari.poldegree(g) == 0: continue
        for x0 in pari.polroots(g):
            xm = mpc(str(pari.real(x0)).replace(' E', 'e'), str(pari.imag(x0)).replace(' E', 'e'))
            pol = lambda x: s*x**alpha*((1 + x) if e < 0 else 1) - ((1 + x) if e > 0 else 1)
            xm = findroot(pol, xm); assert abs(pol(xm)) < mpf(10)**-100
            out.append((xm, field_of(g)))
    return out
t0 = time.time()
vols = {}            # class -> list of (volume, field)
nsol = 0
for k in classes:
    a, b, c, s1, s2, f1, f2 = k
    L = []
    for (x0, y0, fld, e1, e2) in sols_two(k):
        L.append((abs(e1*D(-x0) + e2*D(-y0)), fld)); nsol += 1
    for (alpha, s, f) in ((a, s1, f1), (c, s2, f2)):
        for (x0, fld) in sols_one(alpha, s, eps(f)):
            L.append((abs(D(-x0)), fld)); nsol += 1
    vols[k] = L
fields = {fld for L in vols.values() for (_, fld) in L}
pairs = {(fld[0], mp.nstr(v, 20)) for L in vols.values() for (v, fld) in L if v > mpf(10)**-40}
print(f'    {len(classes)} classes; {nsol} solutions; {len(fields)} fields (degrees {sorted(collections.Counter(f[1] for f in fields).items())}); {len(pairs)} pairs (field, non-zero volume) [{time.time() - t0:.0f} s]')
fl_nz = {f for L in vols.values() for v, f in L if v > 1e-40}
print(f'    fields with a non-zero volume: {len(fl_nz)}; the other {len(fields) - len(fl_nz)} (degree, discriminant): {sorted((f[1], f[2]) for f in fields - fl_nz)}')
report('2. M60: 93 classes; 999 solutions; 101 pairs (field, non-zero volume) in 33 fields (the solutions themselves lie in 37 fields: also Q, Q(sqrt 5), Q(sqrt 2) and a quartic field of discriminant -400, all with volume 0 only)',
       len(classes) == 93 and nsol == 999 and len(fl_nz) == 33 and len(fields) == 37 and len(pairs) == 101)
R = json.load(open('../../census2/results/report2.json')); klass = {x['id']: kk for kk, v in R.items() for x in v}
qclasses = sorted({cls(C[i]) for i in F if klass[i] == 'quantum type'})
top = {}
for k in qclasses:
    v, fld = max(vols[k], key=lambda p: p[0]); top[k] = (float(v), fld)
tab = {0.791583: (3, -31), 0.846406: (4, 229), 0.942707: (3, -23), 1.328182: (8, 16573601), 1.362985: (8, 16243264), 1.414061: (6, -10051),
       1.459020: (5, 4417), 1.481811: (11, -288477009179), 1.533904: (5, 2665), 1.588647: (3, -44), 1.700343: (5, 2869), 1.738087: (5, 7684),
       1.828721: (8, 10625093), 1.831931: (2, -4), 1.885415: (3, -23), 1.948712: (11, -361954584407), 1.962738: (4, -283)}
got = {round(v, 6): (fld[1], fld[2]) for v, fld in top.values()}
print(f'    {len(qclasses)} classes of quantum type; their largest volumes: {sorted(got)}')
report('   the largest volume of each of the 24 classes of quantum type: the 17 values of the table, with the degree and discriminant of the field', len(qclasses) == 24 and got == tab)
# Lemma P177 (iii): mirror classes
def mirror_class(k, var):
    a, b, c, s1, s2, f1, f2 = k
    if var == 1: return (a - 1, -b, c, s1, s2, '(-q)', f2)
    return (a, -b, c - 1, s1, s2, f1, '(-q)')
npair = 0; okm = True
for k in classes:
    for var in (1, 2):
        al, ff = (k[0], k[5]) if var == 1 else (k[2], k[6])
        if ff == '1/(-q)' and al >= 3:
            mk = mirror_class(k, var)
            if mk in vols:
                npair += 1
                A_ = sorted(mp.nstr(v, 25) for v, _ in vols[k] if v > 1e-40); B_ = sorted(mp.nstr(v, 25) for v, _ in vols[mk] if v > 1e-40)
                okm &= set(A_) == set(B_)
report(f'   Lemma P177 (iii): {npair} pairs of mirror classes among the 93, each with the same set of non-zero volumes (25 digits)', okm and npair == 24)
# one-variable table
onev = [((-1, 1, 1), 'y^2+y-1'), ((-1, 1, 2), 'y^3+y^2-1'), ((-1, 1, 3), 'y^4+y^3-1'), ((-1, -1, 1), 'x^2+x+1'), ((-1, -1, 2), 'x^3+x^2+1'), ((-1, -1, 3), 'x^4+x^3+1'),
        ((1, 1, 2), 'x^2-x-1'), ((1, 1, 3), 'x^3-x-1'), ((1, -1, 2), 'x^2+x+1'), ((1, -1, 3), 'x^3+x+1')]
wantv = {(-1, 1, 1): [], (-1, 1, 2): ['0.942707'], (-1, 1, 3): ['0.981369'], (-1, -1, 1): ['1.01494'], (-1, -1, 2): ['0.791583'], (-1, -1, 3): ['0.594841', '0.846406'],
         (1, 1, 2): [], (1, 1, 3): ['0.942707'], (1, -1, 2): ['1.01494'], (1, -1, 3): ['0.791583']}
wantd = {(-1, 1, 1): 5, (-1, 1, 2): -23, (-1, 1, 3): -283, (-1, -1, 1): -3, (-1, -1, 2): -31, (-1, -1, 3): 229, (1, 1, 2): 5, (1, 1, 3): -23, (1, -1, 2): -3, (1, -1, 3): -31}
ok = True
for (e, s, al), pol in onev:
    S_ = sols_one(al, s, e)
    vv = sorted({mp.nstr(abs(D(-x0)), 6) for x0, _ in S_ if abs(D(-x0)) > 1e-40})
    ds = {f[2] for _, f in S_}
    good = vv == wantv[(e, s, al)] and ds == {wantd[(e, s, al)]} and str(pari.polredabs(pari(pol.replace('y', 'x')))) == list({f[0] for _, f in S_})[0]
    if not good: print('     one variable:', (e, s, al), pol, vv, ds, {f[0] for _, f in S_})
    ok &= good
report('   the polynomials in one variable: discriminants 5, -23, -283, -3, -31, 229, ... and their volumes as in the table', ok)
# ---------------- 3. M61
one_cp = {f for L in vols.values() for v, f in L if f[1] - f[3] == 2 and v > 1e-40}   # one complex place, with a non-zero volume           # degree - real places = 2: one complex place
def Bfrak(f):
    pol, n, d, _ = f
    z2 = pari(f'lfun(lfuncreate({pol}), 2)')
    return mpf(abs(d))**1.5*mpf(str(z2).replace(' E', 'e'))/(4*mpi**2)**(n - 1)
mult = collections.defaultdict(set); okint = True
for L in vols.values():
    for v, f in L:
        if f in one_cp and v > 1e-40:
            r = v/Bfrak(f); n_ = int(mp.nint(r)); okint &= abs(r - n_) < mpf(10)**-25; mult[f[2]].add(n_)
print(f'    fields with one complex place: {sorted(f[2] for f in one_cp)}; multiples of B(F): {dict(mult)}')
report('3. M61: in the six fields with one complex place every volume is an integer multiple of B(F) to 25 digits, the multiples 6, 12, 18, 24 as stated',
       sorted(f[2] for f in one_cp) == [-283, -44, -31, -23, -4, -3] and okint and mult == {-4: {6}, -3: {6}, -31: {6}, -23: {6, 12, 18, 24}, -44: {6}, -283: {12, 24}})
# ---------------- 4. M62
import snappy
allV = sorted({(mp.nstr(v, 30), f) for L in vols.values() for v, f in L if v > 1e-40})
Vlist = [(mpf(s), f) for s, f in allV]
t0 = time.time()
import numpy as np
targ = sorted((kk*float(V), idx, kk) for idx, (V, f) in enumerate(Vlist) for kk in (1, 2, 3, 4, 6, 8, 12))
tv = np.array([x[0] for x in targ])
cands = collections.defaultdict(list); nman = 0
for cen in (snappy.OrientableClosedCensus, snappy.OrientableCuspedCensus):
    for M in cen:
        vol = float(M.volume()); nman += 1
        lo, hi = np.searchsorted(tv, vol - 3e-6), np.searchsorted(tv, vol + 3e-6)
        for j in range(lo, hi): cands[targ[j][1]].append((str(M), targ[j][2]))
ncand = sum(len(v) for v in cands.values()); conf = collections.defaultdict(list); fail = 0; failset = set()
for idx, lst in cands.items():
    for name, kk in lst:
        vhp = mpf(str(snappy.ManifoldHP(name).volume()))
        if abs(vhp - kk*Vlist[idx][0]) < mpf(10)**-25*vhp: conf[idx].append((name, kk))
        else: fail += 1; failset.add((mp.nstr(Vlist[idx][0], 20), name, kk))
print(f'    census scan of {nman} manifolds: {ncand} candidates within 3e-6, {fail} fail at 25 digits ({len(failset)} distinct, counting the volume 1.414061 of two fields once), {len(conf)} volumes confirmed [{time.time() - t0:.0f} s]')
for idx in sorted(conf, key=lambda i: Vlist[i][0]): print(f'      {mp.nstr(Vlist[idx][0], 7)} (disc {Vlist[idx][1][2]}): k = {conf[idx][0][1]}, {", ".join(n for n, _ in conf[idx][:4])}')
def shape_fields(name):
    sh = snappy.ManifoldHP(name).tetrahedra_shapes('rect')
    out = []
    pari.set_real_precision(55)                     # ManifoldHP carries about 63 digits; algdep must not see the zeros beyond
    for z in sh:
        zp = pari(f'{str(z.real())[:58]} + I*({str(z.imag())[:58]})')
        p = pari.algdep(zp, 10)
        p = pari.factor(p)[0]; p = min(p, key=lambda g: abs(complex(pari.subst(g, X, zp))))
        out.append(pari.polredabs(p))
    pari.set_real_precision(130)
    return out
contain = 0; notc = []
for idx in conf:
    fpol = pari(Vlist[idx][1][0])
    hit = None
    cand_names = sorted({n for n, _ in conf[idx]}, key=lambda n: (snappy.Manifold(n).num_tetrahedra(), n))[:2]
    for name in cand_names:                         # the two matched manifolds with the fewest tetrahedra (the triangulation decides which shape fields one sees)
        if any(pari.poldegree(g) % pari.poldegree(fpol) == 0 and str(pari.nfisincl(fpol, g)) != '0' for g in shape_fields(name)): hit = name; break
    if hit: contain += 1
    else: notc.append((mp.nstr(Vlist[idx][0], 7), conf[idx][0][0]))
print(f'    shape fields contain the field of the saddle for {contain} of {len(conf)}; not: {notc}')
names = {mp.nstr(Vlist[i][0], 7): {n for n, _ in conf[i]} for i in conf}
okn = {'m003(-3,1)'} <= names.get('0.9427074', set()) and {'m003(-2,3)'} <= names.get('0.9813688', set()) and {'m007(3,1)'} <= names.get('1.014942', set())
cl = [str(M) for M in snappy.OrientableClosedCensus[:3]]
report(f'4. M62: 17 of the volumes match a census manifold at 25 digits ({len(failset)} near misses within 3e-6 discarded; the addendum counts 57, the count depends on the edge of the window); the Weeks, Meyerhoff and m007(3,1) manifolds (the first three of the closed census) among them; the shape field contains the saddle field in 16 cases (not for m082(1,3))',
       len(conf) == 17 and abs(len(failset) - 57) <= 1 and okn and cl == ['m003(-3,1)', 'm003(-2,3)', 'm007(3,1)'] and contain == 16 and len(notc) == 1 and notc[0][1] == 'm082(1,3)')
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
