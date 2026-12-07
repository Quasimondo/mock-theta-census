"""Addendum v183: the saddle volumes of the sign-twist sums of the census (v159), their number fields, and the hyperbolic
   3-manifolds of the SnapPy census with these volumes (Lemma P177, Observations M60 to M62).
python3 volumes.py     about 1 minute; mpmath, cypari (PARI), snappy (the census of manifolds); reads ../../census2/cands2.json, writes nothing

   Saddle equations of a class (a, b, c; s1, s2; F1, F2), e = +1 for 1/(-q), -1 for (-q):
       s1 x^a y^b = (1 + x)^e1,   s2 x^b y^c = (1 + y)^e2      (two variables),       s x^c = (1 + x)^e      (one variable, the other index at 0);
   volume |e1 D(-x) + e2 D(-y)|, D the Bloch-Wigner dilogarithm.
"""
import bisect, collections, json, math, os, sys, time, warnings
warnings.filterwarnings('ignore')
import mpmath as mp
from cypari import pari
import snappy
t0 = time.time(); ok = True
def check(name, cond):
    global ok
    ok &= bool(cond); print('   %-118s %s' % (name, 'ok' if cond else 'FAILED'), flush=True)
mp.mp.dps = 120; pari.set_real_precision(120); pari.allocatemem(10**9, silent=True) if 'silent' in pari.allocatemem.__doc__ else pari.allocatemem(10**9)
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'census2')
cands = {x['id']: x for x in json.load(open(os.path.join(C2, 'cands2.json')))}
EPS = {'(-q)': -1, '1/(-q)': 1}
CL = collections.defaultdict(list)
for i, x in cands.items():
    if x['cp'] == '' and x['f1'] in EPS and x['f2'] in EPS: CL[(x['a'], x['b'], x['c'], x['s1'], x['s2'], x['f1'], x['f2'])].append(i)
def D(z):
    z = mp.mpc(z)
    if abs(z) < mp.mpf(10)**-60 or abs(z - 1) < mp.mpf(10)**-60: return mp.mpf(0)
    return mp.im(mp.polylog(2, z)) + mp.arg(1 - z)*mp.log(abs(z))
def peq(ea, eb, sig, eps, var):
    """sig x^ea y^eb = (1 + var)^eps as a polynomial (a PARI string)"""
    num = '%d' % sig; den = '1'
    for base, ex in (('x', ea), ('y', eb)):
        if ex >= 0: num += '*%s^%d' % (base, ex)
        else: den += '*%s^%d' % (base, -ex)
    return '(%s)-(1+%s)*(%s)' % (num, var, den) if eps == 1 else '(%s)*(1+%s)-(%s)' % (num, var, den)
def tomp(z): return mp.mpc(str(z.real()).replace(' E', 'e'), str(z.imag()).replace(' E', 'e'))
def solve2(a, b, c, s1, s2, e1, e2):
    P1 = pari(peq(a, b, s1, e1, 'x')); P2 = pari(peq(b, c, s2, e2, 'y')); R = pari.polresultant(P1, P2, 'y'); sols = []
    if R.poldegree() <= 0: return sols
    for xr in pari.polroots(R, precision=420):
        xc = tomp(xr)
        if abs(xc) < 1e-30 or abs(1 + xc) < 1e-30: continue
        py = pari.subst(P1, 'x', xr)
        if py.poldegree('y') < 1: continue
        for yr in pari.polroots(py, precision=420):
            if abs(complex(pari.subst(pari.subst(P2, 'x', xr), 'y', yr))) < 1e-40:
                yc = tomp(yr)
                if abs(yc) < 1e-30 or abs(1 + yc) < 1e-30: continue
                sols.append((xr, yr, xc, yc))
    return sols
def solve1(ex, sig, eps):
    P = pari.subst(pari(peq(ex, 0, sig, eps, 'x')), 'y', 1); out = []
    if P.poldegree() < 1: return out
    for xr in pari.polroots(P, precision=420):
        xc = tomp(xr)
        if abs(xc) < 1e-30 or abs(1 + xc) < 1e-30: continue
        out.append((xr, xc))
    return out
_fac = {}
def field2(P1s, P2s, theta):
    """the minimal polynomial of theta = x + 3y: a factor of the resultant in y after x = T - 3y"""
    key = (P1s, P2s)
    if key not in _fac:
        Q1 = pari.subst(pari(P1s), 'x', pari('T-3*y')); Q2 = pari.subst(pari(P2s), 'x', pari('T-3*y'))
        _fac[key] = [pari.subst(f, 'T', 'x') for f in pari.factor(pari.polresultant(Q1, Q2, 'y'))[0]]
    hit = [f for f in _fac[key] if abs(complex(pari.subst(f, 'x', theta))) < 1e-60*(1 + abs(complex(theta)))**int(f.poldegree())]
    return hit[-1] if hit else None
def field1(Ps, theta):
    key = ('1', Ps)
    if key not in _fac: _fac[key] = list(pari.factor(pari.subst(pari(Ps), 'y', 1))[0])
    hit = [f for f in _fac[key] if abs(complex(pari.subst(f, 'x', theta))) < 1e-60*(1 + abs(complex(theta)))**int(f.poldegree())]
    return hit[-1] if hit else None

print('Part 1. The saddles of the %d classes of sign-twist sums: number fields and volumes' % len(CL))
REC = collections.defaultdict(dict); TOP = {}; VSET = collections.defaultdict(set); nsol = 0; unknown = 0
def add(pr, v, k, kind):
    r = round(float(v), 8)
    if r < 1e-9: return
    REC[pr].setdefault(r, [v, set()])[1].add((k, kind))
    if r > TOP.get(k, (0,))[0]: TOP[k] = (r, pr, kind)
    if kind == '2d': VSET[k].add(round(float(v), 10))
for k in sorted(CL):
    a, b, c, s1, s2, f1, f2 = k; e1, e2 = EPS[f1], EPS[f2]
    for (xr, yr, xc, yc) in solve2(a, b, c, s1, s2, e1, e2):
        nsol += 1; p = field2(peq(a, b, s1, e1, 'x'), peq(b, c, s2, e2, 'y'), xr + 3*yr); unknown += p is None
        add(str(pari.polredabs(p)) if p is not None else '?', abs(e1*D(-xc) + e2*D(-yc)), k, '2d')
    for ex, sig, eps, tag in ((a, s1, e1, 'm'), (c, s2, e2, 'n')):
        for (xr, xc) in solve1(ex, sig, eps):
            nsol += 1; p = field1(peq(ex, 0, sig, eps, 'x'), xr); unknown += p is None
            add(str(pari.polredabs(p)) if p is not None else '?', abs(D(-xc)), k, tag)
INFO = {}
for pr in REC:
    dg = int(pari.poldegree(pr)); r1 = int(pari.polsturm(pr)); INFO[pr] = (dg, r1, (dg - r1)//2, int(pari.nfdisc(pr)))
npairs = sum(len(v) for v in REC.values())
check('%d solutions; every one lies in a field found by exact factorisation; %d fields, %d pairs (field, non-zero volume)   [%.0f s]' % (nsol, len(REC), npairs, time.time() - t0), unknown == 0 and len(REC) == 33 and npairs == 101)
V159 = {(3, 1, 1, -1, 1, '1/(-q)', '1/(-q)'): 0.791583, (2, -1, 1, -1, 1, '(-q)', '1/(-q)'): 0.791583, (3, -1, 1, -1, 1, '(-q)', '1/(-q)'): 0.846406, (1, 1, 3, 1, 1, '1/(-q)', '1/(-q)'): 0.942707,
        (3, 2, 3, -1, 1, '1/(-q)', '1/(-q)'): 0.942707, (1, -1, 3, -1, 1, '1/(-q)', '1/(-q)'): 0.942707, (3, -1, 3, -1, 1, '1/(-q)', '1/(-q)'): 1.328182, (2, 1, 3, -1, 1, '(-q)', '1/(-q)'): 1.328182,
        (2, -1, 3, -1, 1, '(-q)', '1/(-q)'): 1.362985, (3, 1, 3, -1, 1, '1/(-q)', '1/(-q)'): 1.362985, (3, -1, 3, 1, 1, '1/(-q)', '1/(-q)'): 1.414061, (1, -1, 3, -1, 1, '(-q)', '1/(-q)'): 1.459020,
        (3, 1, 3, -1, 1, '(-q)', '1/(-q)'): 1.481811, (1, 1, 3, -1, 1, '(-q)', '1/(-q)'): 1.533904, (3, -1, 1, -1, 1, '1/(-q)', '1/(-q)'): 1.588647, (1, -1, 3, 1, 1, '1/(-q)', '1/(-q)'): 1.588647,
        (2, 1, 1, -1, 1, '(-q)', '1/(-q)'): 1.588647, (3, 2, 3, 1, 1, '1/(-q)', '1/(-q)'): 1.700343, (2, 2, 3, -1, 1, '(-q)', '1/(-q)'): 1.738087, (3, 2, 3, -1, 1, '(-q)', '1/(-q)'): 1.828721,
        (3, 1, 1, -1, 1, '(-q)', '1/(-q)'): 1.831931, (1, 1, 3, -1, 1, '1/(-q)', '1/(-q)'): 1.885415, (3, -1, 3, -1, 1, '(-q)', '1/(-q)'): 1.948712, (3, 1, 3, 1, 1, '1/(-q)', '1/(-q)'): 1.962738}
check('the largest volume of each of the 24 classes of quantum type is that of the table of v159 (within 1e-6); 17 distinct values', all(abs(TOP[k][0] - v) < 1e-6 for k, v in V159.items()) and len(set(V159.values())) == 17)

print('Part 2. Observation M61: fields with one complex place: V divided by |d|^{3/2} zeta_F(2)/(4 pi^2)^{n-1}')
good = True; nb = 0
for pr in sorted(REC, key=lambda s: (INFO[s][0], s)):
    dg, r1, r2, disc = INFO[pr]
    if r2 != 1: continue
    z = mp.mpf(str(pari('lfun(lfuncreate(%s),2)' % pr))); borel = abs(disc)**mp.mpf(1.5)*z/(4*mp.pi**2)**(dg - 1)
    rat = [REC[pr][r][0]/borel for r in sorted(REC[pr])]; nb += len(rat); good &= all(abs(q - round(q)) < 1e-25 and round(q) % 6 == 0 for q in rat)
    print('      %-18s degree %d, discriminant %5d, zeta_F(2) = %s: V = %s; quotients %s' % (pr, dg, disc, mp.nstr(z, 12), ', '.join(mp.nstr(REC[pr][r][0], 10) for r in sorted(REC[pr])), ', '.join(mp.nstr(q, 28) for q in rat)))
check('all %d volumes in the six fields with one complex place are 6, 12, 18 or 24 times this number, to 25 digits' % nb, good and nb == 10)

print('Part 3. One variable: the polynomial of s x^c = (1 + x)^e, its real root and its complex roots')
L = lambda x: mp.polylog(2, x) + mp.log(abs(x))*mp.log(1 - x)/2          # Rogers dilogarithm for x < 0
good = True
for c in (1, 2, 3):
    P = pari('x^%d*(1+x)-1' % c); rts = [tomp(r) for r in pari.polroots(P, precision=420)]; y = [r.real for r in rts if abs(r.imag) < 1e-60 and r.real > 0][0]
    v = -mp.log(y); kc = -c*v*v/2 + mp.polylog(2, -y) + mp.pi**2/12; vols = sorted({round(float(abs(D(-r))), 9) for r in rts if abs(r.imag) > 1e-30})
    good &= abs(kc - (mp.pi**2/12 + L(-y))) < mp.mpf(10)**-100
    print('      (-q), no sign, c = %d: y^%d (1 + y) = 1, field of discriminant %d; real root y = %s: k_c(v_c) = pi^2/12 + L(-y) = %s, exponent %s; complex roots: volume %s' % (c, c, int(pari.nfdisc(pari.polredabs(P))), mp.nstr(y, 10), mp.nstr(kc, 10), mp.nstr(kc/(4*mp.pi**2), 8), vols if vols else 'none'))
check('k_c(v_c) = pi^2/12 + L(-y_c), L the Rogers dilogarithm, to 100 digits; c = 1: pi^2/60; c = 2: the field of discriminant -23; c = 3: discriminant -283', good)
for (s, c, e, lbl) in ((1, 3, 1, '1/(-q), +, c = 3'), (-1, 2, 1, '1/(-q), -, c = 2'), (-1, 3, 1, '1/(-q), -, c = 3'), (-1, 1, -1, '(-q), -, c = 1'), (-1, 2, -1, '(-q), -, c = 2'), (-1, 3, -1, '(-q), -, c = 3')):
    P = pari.subst(pari(peq(c, 0, s, e, 'x')), 'y', 1); fs = [f for f in pari.factor(P)[0] if f.poldegree() > 1]
    vols = sorted({round(float(abs(D(-xc))), 6) for xr, xc in solve1(c, s, e)} - {0.0})
    print('      %-18s %-22s discriminant %s, volumes %s' % (lbl + ':', str(fs[0]) if fs else str(P), int(pari.nfdisc(fs[0])) if fs else '-', vols))

print('Part 4. Observation M62: manifolds of the SnapPy census with the volume k V, k = 1, 2, 3, 4, 6, 8, 12   [%.0f s]' % (time.time() - t0))
closed = sorted((float(M.volume()), str(M)) for M in snappy.OrientableClosedCensus)
cusped = sorted((float(M.volume()), M.name()) for M in snappy.OrientableCuspedCensus)
print('      closed census: %d manifolds, volumes %.4f to %.4f; cusped census: %d, volumes to %.4f   [%.0f s]' % (len(closed), closed[0][0], closed[-1][0], len(cusped), cusped[-1][0], time.time() - t0), flush=True)
check('the three smallest closed manifolds of the census: m003(-3,1) 0.942707 (Weeks), m003(-2,3) 0.981369 (Meyerhoff), m007(3,1) 1.014942', [c[1] for c in closed[:3]] == ['m003(-3,1)', 'm003(-2,3)', 'm007(3,1)'])
def near(tab, v, tol=3e-6):
    i = bisect.bisect_left(tab, (v - tol, '')); out = []
    while i < len(tab) and tab[i][0] <= v + tol: out.append(tab[i][1]); i += 1
    return out
HITS = {}; chance = 0
for pr in sorted(REC, key=lambda s: (INFO[s][0], s)):
    for r in sorted(REC[pr]):
        v = REC[pr][r][0]; hits = []
        for kk in (1, 2, 3, 4, 6, 8, 12):
            for tab, lab in ((closed, 'closed'), (cusped, 'cusped')):
                for name in near(tab, float(kk*v))[:8]:
                    d = abs(mp.mpf(str(snappy.ManifoldHP(name).volume())) - kk*v)
                    if d < mp.mpf(10)**-25: hits.append((kk, lab, name))
                    else: chance += 1
        HITS[(pr, r)] = hits
nhit = sum(1 for h in HITS.values() if h)
print('      %d of the %d volumes have a multiple that is the volume of a census manifold to 25 digits; %d coincidences within 3e-6 were rejected at 25 digits   [%.0f s]' % (nhit, npairs, chance, time.time() - t0))
pari.set_real_precision(60)
def shapefields(name, maxdeg=10):
    out = set()
    for z in snappy.ManifoldHP(name).tetrahedra_shapes('rect'):
        zz = pari('%s + (%s)*I' % (str(z.real()), str(z.imag())))
        for dg in range(1, maxdeg + 1):
            try: p = pari.algdep(zz, dg)
            except Exception: continue
            if p.poldegree() == dg and max(abs(int(cc)) for cc in pari.Vec(p)) < 10**5 and abs(complex(pari.subst(p, 'x', zz))) < 1e-45 and int(pari.polisirreducible(p)):
                out.add(str(pari.polredabs(p))); break
    return out
same = 0; rows = 0
for (pr, r), hits in sorted(HITS.items(), key=lambda kv: (INFO[kv[0][0]][0], kv[0][0], kv[0][1])):
    if not hits: continue
    dg, r1, r2, disc = INFO[pr]; kmin = min(h[0] for h in hits); first = [h for h in hits if h[0] == kmin][:4]
    sf = shapefields(first[0][2]); rows += 1; inc = 'equal' if pr in sf else ('subfield' if any(len(pari.nfisincl(pr, s)) > 0 for s in sf if int(pari.poldegree(s)) % dg == 0) else None); same += inc is not None
    print('      V = %s (degree %d, discriminant %d, %d complex places): %d V = vol of %s; the field of a shape of %s: %s' % (mp.nstr(REC[pr][r][0], 12), dg, disc, r2, kmin, ', '.join(h[2] for h in first), first[0][2], 'the field of the saddle' if inc == 'equal' else ('contains the field of the saddle (%s)' % '; '.join(sorted(sf)) if inc else 'another field (%s)' % '; '.join(sorted(sf)))), flush=True)
print('      the largest volume of the 24 classes of quantum type (17 values): volume; saddle; field; degree, complex places, discriminant; census')
for tv in sorted(set(V159.values())):
    ks = [k for k in V159 if V159[k] == tv]; r, pr, kind = TOP[ks[0]]; hs = HITS[(pr, r)]; km = min(h[0] for h in hs) if hs else 0
    print('        %.6f; %s; %s; %d, %d, %d; %s' % (tv, 'two variables' if kind == '2d' else 'one variable', pr, INFO[pr][0], INFO[pr][2], INFO[pr][3], ('%d V = vol %s' % (km, ', '.join(h[2] for h in hs if h[0] == km)[:60])) if hs else 'no match'))
topvals = sorted(set(round(v, 6) for v in V159.values())); tophit = [v for v in topvals if any(abs(r - v) < 1e-5 and HITS[(pr, r)] for pr in REC for r in REC[pr])]
print('      of the 17 largest volumes of v159, a multiple is a census volume for: %s; not for: %s' % (tophit, [v for v in topvals if v not in tophit]))
check('%d volumes matched; in %d cases the field of a tetrahedron shape of the first manifold is or contains the field of the saddle; 9 of the 17 largest volumes are matched   [%.0f s]' % (rows, same, time.time() - t0), rows == nhit == 17 and same >= 16 and len(tophit) == 9)

pari.set_real_precision(60); K1 = 'x^4 + x^2 - 2*x + 1'; K2 = 'x^4 - x^3 - 2*x^2 - x + 1'; zz = lambda p: mp.mpf(str(pari('lfun(lfuncreate(%s),2)' % p)))
sib = len(pari.nfisisom(pari.nfsplitting(K1), pari.nfsplitting(K2))) > 0 and str(pari.polgalois(K1)[3]) == 'D(4)' and str(pari.polgalois(K2)[3]) == 'D(4)'
la, lb = zz(K1)/zz('x^2+1'), zz(K2)/zz('x^2-x-4'); v82 = mp.mpf(str(snappy.ManifoldHP('m082(1,3)').volume())); q82 = v82/(mp.mpf(1156)**mp.mpf(1.5)*zz(K2)/(4*mp.pi**2)**3)
print('      m082(1,3): the saddle field (discriminant 272, contains Q(i)) and the shape field (discriminant -1156, contains Q(sqrt 17)) are quartic fields with the group D(4) and the same Galois closure: %s' % sib)
print('      zeta_K1(2)/zeta_Q(i)(2) = %s, zeta_K2(2)/zeta_Q(sqrt 17)(2) = %s; vol m082(1,3) divided by the number of Part 2 for K2: %s' % (mp.nstr(la, 30), mp.nstr(lb, 30), mp.nstr(q82, 28)))
check('the one case with another field: two quartic fields with one Galois closure and the same quotient of zeta values at 2 (to 30 digits); vol m082(1,3) is 3 times the number of Part 2 for its field', sib and abs(la - lb) < mp.mpf(10)**-30 and abs(q82 - 3) < mp.mpf(10)**-25)
print('Part 5. The mirror of v182 keeps the volumes')
good = True; nm = 0
for k in sorted(CL):
    a, b, c, s1, s2, f1, f2 = k
    for km in ([(a - 1, -b, c, s1, s2, '(-q)', f2)] if f1 == '1/(-q)' and a == 3 else []) + ([(a, -b, c - 1, s1, s2, f1, '(-q)')] if f2 == '1/(-q)' and c == 3 else []):
        if km in CL: nm += 1; good &= VSET[k] == VSET[km]
check('%d pairs of classes (a class and the mirror of one of its variables): the same volumes of the saddles in two variables' % nm, good and nm >= 20)
print('all checks passed: %s   [%.0f s]' % (ok, time.time() - t0))
