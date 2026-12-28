"""Check F of census5/README.md: Nahm-type duality for the sign-twist classes (research session, 28 Dec 2026).

The duality, made precise.  With L = (log x, log y), M = (log(1+x), log(1+y)), E = diag(e1, e2) and sigma = i pi t
(t_i = 1 if s_i = -1), the saddle equations s1 x^a y^b = (1+x)^e1, s2 x^b y^c = (1+y)^e2 read  A L + sigma = E M.
The map x' = -(1+x), y' = -(1+y) (Nahm's u -> 1 - u with u = -x) gives L = M' - i pi 1, M = L' - i pi 1 and hence
    A' L' + sigma' = E M',   A' = E A^{-1} E,   t' = E 1 - E A^{-1} (t + E 1)   (sigma' = i pi t'),
same factor types.  D(1 + x) = -D(-x) flips every signed volume e1 D(-x) + e2 D(-y).
If k = |det A| > 1, A' is not integral and the dual potential (a function of L, not of x) has the critical points
    { x' : A' L' + sigma' - E M' in 2 pi i (Z^2 + A' Z^2) }      (principal logs),
a union of k cosets mod Z^2.  The images of the original saddles (which come from all branches of the original logs)
land in all of these cosets, and every genuine dual critical point is such an image.

Part 1  all 552 classes of results/runC_medium_classes.jsonl:
        det 1: dual class built, run through volfilter independently, 2d volume sets compared; dual of dual = class;
               is the dual a census class?
        det > 1: the images of the stored 2d saddles satisfy the dual condition (some coset); signed volumes flip.
Part 2  the zero-volume classes with det > 1 (d1151 and its transpose): the full dual variety (all branches, from the
        k-th powers of the equations, filtered by the branch condition) and the dual edge saddles; their volumes.
Part 3  the duals of the zero-volume classes A, B, C (det 1): which census classes they are.
No q-series is evaluated.  Run:  nice -n 19 python census5/checkF.py
"""
import os, sys, json, itertools
from fractions import Fraction as Fr
import sympy as sp, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from volfilter import volfilter, D, X, Y
mp.mp.dps = 30

def E_of(f): return 1 if f == '1/(-q)' else -1
def f_of(e): return '1/(-q)' if e == 1 else '(-q)'

def dual_data(cls):
    a, b, c, s1, s2, f1, f2 = cls
    e = (E_of(f1), E_of(f2)); det = a*c - b*b
    Ainv = [[Fr(c, det), Fr(-b, det)], [Fr(-b, det), Fr(a, det)]]
    Ad = [[e[i]*Ainv[i][j]*e[j] for j in range(2)] for i in range(2)]
    t = (0 if s1 == 1 else 1, 0 if s2 == 1 else 1)
    v = [t[j] + e[j] for j in range(2)]
    tp = [e[i] - e[i]*(Ainv[i][0]*v[0] + Ainv[i][1]*v[1]) for i in range(2)]
    return dict(e=e, det=det, Ad=Ad, t=t, tp=tp)

def dual_class(cls):
    d = dual_data(cls); Ad, tp = d['Ad'], d['tp']
    assert all(x.denominator == 1 for row in Ad for x in row) and all(x.denominator == 1 for x in tp)
    sgn = [1 if int(x) % 2 == 0 else -1 for x in tp]
    return [int(Ad[0][0]), int(Ad[0][1]), int(Ad[1][1]), sgn[0], sgn[1], cls[5], cls[6]]

def vols2d(res, nd=6):
    return sorted({round(s[3], nd) for s in res['saddles'] if s[0] == '2d' and s[3] > 1e-9})

def branch_residual(xp, yp, dd):
    """(A' L' + sigma' - E M') / (2 pi i) with principal logs, as two complex numbers."""
    L = [mp.log(xp), mp.log(yp)]; M = [mp.log(1 + xp), mp.log(1 + yp)]
    out = []
    for i in range(2):
        s = sum(mp.mpf(dd['Ad'][i][j].numerator)/dd['Ad'][i][j].denominator*L[j] for j in range(2))
        s += 1j*mp.pi*mp.mpf(dd['tp'][i].numerator)/dd['tp'][i].denominator - dd['e'][i]*M[i]
        out.append(s/(2j*mp.pi))
    return out

def in_lattice(r, dd, tol=1e-8):
    """is r (real parts, imaginary parts ~ 0) in Z^2 + A' Z^2 ?  Returns (ok, which coset rep m)."""
    if max(abs(mp.im(x)) for x in r) > tol: return False, None
    k = abs(dd['det'])
    for m in itertools.product(range(k), repeat=2):
        shift = [sum(dd['Ad'][i][j]*m[j] for j in range(2)) for i in range(2)]
        if all(abs(mp.re(r[i]) - float(shift[i]) - round(float(mp.re(r[i]) - float(shift[i])))) < tol for i in range(2)):
            return True, m
    return False, None

def signed_vol(x, y, e): return e[0]*D(-x) + e[1]*D(-y)

# ------------------------------------------------------------------ part 1
def part1(rows):
    keys = {tuple(r['cls']) for r in rows}
    n1 = ok1 = inv_ok = incensus = 0; bad = []
    n2 = ok2 = 0; worst_eq = 0; worst_vol = 0; bad2 = []
    for r in rows:
        cls = r['cls']; dd = dual_data(cls)
        if dd['det'] == 1:
            n1 += 1
            dc = dual_class(cls)
            inv_ok += dual_class(dc) == list(cls)
            incensus += tuple(dc) in keys
            same = vols2d(volfilter((dc[0], dc[1], dc[2], 0, 0, dc[3], dc[4], dc[5], dc[6]))) == vols2d(r)
            ok1 += same
            if not same: bad.append((cls, dc))
        else:
            n2 += 1; good = True
            for tag, xs, ys, v in r['saddles']:
                if tag != '2d': continue
                x = mp.mpc(*xs); y = mp.mpc(*ys)
                xp, yp = -(1 + x), -(1 + y)
                res = branch_residual(xp, yp, dd)
                ok, m = in_lattice(res, dd, tol=1e-7)
                okz = ok
                dv = abs(signed_vol(xp, yp, dd['e']) + signed_vol(x, y, dd['e']))
                worst_vol = max(worst_vol, dv)
                if not okz or dv > 1e-8: good = False
            ok2 += good
            if not good: bad2.append(cls)
    print('Part 1, det 1: %d classes; volfilter on the dual gives the same 2d volume set for %d; dual of dual = class for %d; '
          'dual is itself a class of the list for %d' % (n1, ok1, inv_ok, incensus))
    if bad: print('   mismatches:', bad[:5])
    print('Part 1, det > 1: %d classes; images of all stored 2d saddles are critical points of the dual potential (some coset of Z^2 + A\'Z^2) with '
          'flipped signed volume for %d (max |V + V\'| = %s)' % (n2, ok2, mp.nstr(worst_vol, 3)))
    if bad2: print('   failures:', bad2[:5])
    return n1 == ok1 == inv_ok and n2 == ok2

# ------------------------------------------------------------------ part 2
def poly_side(expo_row, var_e, sgn, var, k):
    """polynomial for  sgn * x^{E0} y^{E1} = (1 + var)^{k e}  with integer exponents, negatives moved across."""
    num = sp.Integer(sgn); den = sp.Integer(1)
    for base, ex in ((X, expo_row[0]), (Y, expo_row[1])):
        if ex >= 0: num *= base**ex
        else: den *= base**(-ex)
    p = k*var_e
    rhs_num = (1 + var)**p if p >= 0 else sp.Integer(1)
    rhs_den = sp.Integer(1) if p >= 0 else (1 + var)**(-p)
    return sp.expand(num*rhs_den - rhs_num*den)

def dual_variety(cls):
    dd = dual_data(cls); k = abs(dd['det'])
    At = [[int(dd['Ad'][i][j]*k) for j in range(2)] for i in range(2)]
    st = [1 if int(dd['tp'][i]*k) % 2 == 0 else -1 for i in range(2)]
    P1 = poly_side(At[0], dd['e'][0], st[0], X, k); P2 = poly_side(At[1], dd['e'][1], st[1], Y, k)
    R = sp.Poly(sp.resultant(P1, P2, Y), X)
    cy = [sp.lambdify(X, tt, 'mpmath') for tt in sp.Poly(P1, Y).all_coeffs()]
    f2 = sp.lambdify((X, Y), P2, 'mpmath')
    sols = []
    for xr in mp.polyroots([mp.mpf(int(tt)) for tt in R.all_coeffs()], maxsteps=800, extraprec=800):
        if abs(xr) < 1e-12 or abs(1 + xr) < 1e-12: continue
        for yr in mp.polyroots([g(xr) for g in cy], maxsteps=800, extraprec=800):
            if abs(yr) < 1e-12 or abs(1 + yr) < 1e-12: continue
            if abs(f2(xr, yr)) > 1e-15*(1 + abs(yr))**(3*k + 6): continue
            res = branch_residual(xr, yr, dd); ok, m = in_lattice(res, dd)
            sols.append(dict(x=xr, y=yr, genuine=ok, branch=m, V=signed_vol(xr, yr, dd['e'])))
    # dual edge saddles: one index at 0, rank-1 equation a'' L + sigma''_i = e_i M with a'' = A'_ii
    edges = []
    for i, var in ((0, X), (1, Y)):
        aii = dd['Ad'][i][i]; den = aii.denominator; num = aii.numerator
        tpi = dd['tp'][i]; kk = den*tpi.denominator
        # (x^{aii} e^{i pi tpi})^kk = (1+x)^{e kk}
        expo = int(aii*kk); sg = 1 if int(tpi*kk) % 2 == 0 else -1; pe = dd['e'][i]*kk
        Z = sp.Symbol('z')
        lhs = sg*Z**expo if expo >= 0 else sp.Integer(sg); lden = sp.Integer(1) if expo >= 0 else Z**(-expo)
        rn = (1 + Z)**pe if pe >= 0 else sp.Integer(1); rd = sp.Integer(1) if pe >= 0 else (1 + Z)**(-pe)
        P = sp.Poly(sp.expand(lhs*rd - rn*lden), Z)
        for zr in mp.polyroots([mp.mpf(int(tt)) for tt in P.all_coeffs()], maxsteps=800, extraprec=400):
            if abs(zr) < 1e-12 or abs(1 + zr) < 1e-12: continue
            r = (aii.numerator*mp.log(zr)/aii.denominator + 1j*mp.pi*tpi.numerator/tpi.denominator - dd['e'][i]*mp.log(1 + zr))/(2j*mp.pi)
            # branch condition for the edge: r in Z + aii Z
            ok = abs(mp.im(r)) < 1e-8 and any(abs(mp.re(r) - float(aii)*m - round(float(mp.re(r) - float(aii)*m))) < 1e-8 for m in range(den))
            edges.append(dict(index=i, z=zr, genuine=ok, V=D(-zr)))
    return dd, sols, edges

def part2(zero):
    allzero = True
    for z in zero:
        cls = z['cls']
        if abs(cls[0]*cls[2] - cls[1]**2) == 1: continue
        dd, sols, edges = dual_variety(cls)
        print('Part 2, class %s (%s), det %d: A\' = E A^-1 E = %s, t\' = %s' % (cls, z.get('known') or 'transpose',
              dd['det'], [[str(v) for v in row] for row in dd['Ad']], [str(v) for v in dd['tp']]))
        gen = [s for s in sols if s['genuine']]
        orig = [t for t in z_saddles(cls) if t[0] == '2d']
        print('   original 2d saddles: %d; their images are among the genuine dual points: %s' % (len(orig), all(any(abs(-(1 + mp.mpc(*t[1])) - g['x']) < 1e-10 and abs(-(1 + mp.mpc(*t[2])) - g['y']) < 1e-10 for g in gen) for t in orig)))
        print('   k-th power system: %d solutions; genuine critical points of the dual potential: %d' % (len(sols), len(gen)))
        for s in sorted(gen, key=lambda s: (str(s['branch']), float(mp.re(s['x'])))):
            print('     branch %s  x\' = %s  y\' = %s  signed volume %s' % (s['branch'], mp.nstr(s['x'], 8), mp.nstr(s['y'], 8), mp.nstr(s['V'], 8)))
        ge = [e for e in edges if e['genuine']]
        print('   dual edge saddles (one index at 0): %d genuine' % len(ge))
        for e in ge: print('     index %d  z = %s  D(-z) = %s' % (e['index'], mp.nstr(e['z'], 8), mp.nstr(e['V'], 8)))
        nz = [s for s in gen if abs(s['V']) > 1e-9] + [e for e in ge if abs(e['V']) > 1e-9]
        print('   nonzero volumes: %s' % (sorted({round(float(abs(s['V'])), 6) for s in nz}) or 'none'))
        if nz: allzero = False
    return allzero

def z_saddles(cls):
    a, b, c, s1, s2, f1, f2 = cls
    return volfilter((a, b, c, 0, 0, s1, s2, f1, f2))['saddles']

def part3(zero, rows):
    keys = {tuple(r['cls']): r for r in rows}
    named = {tuple(z['cls']): (z.get('known') or 'transpose') for z in zero}
    for z in zero:
        cls = z['cls']
        if abs(cls[0]*cls[2] - cls[1]**2) != 1: continue
        dc = dual_class(cls)
        r = keys.get(tuple(dc))
        print('Part 3, %s %s -> dual %s: %s; volumes %s' % (named[tuple(cls)], cls, dc,
              ('a class of the list, ' + named.get(tuple(dc), 'not one of the zero-volume classes')) if r else 'not in the list',
              r['volumes'] if r else volfilter((dc[0], dc[1], dc[2], 0, 0, dc[3], dc[4], dc[5], dc[6]))['volumes']))

if __name__ == '__main__':
    rows = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'runC_medium_classes.jsonl'))]
    zero = json.load(open(os.path.join(HERE, 'results', 'runC_medium_zero.json')))
    ok1 = part1(rows)
    allzero = part2(zero)
    part3(zero, rows)
    print('Step 1 (consistency): %s' % ('passed' if ok1 else 'FAILED'))
    print('Step 2 (duals of zero-volume classes zero-volume?): %s' % ('yes' if allzero else 'NO, see Part 2'))
