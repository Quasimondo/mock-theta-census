"""Independent check of docs/addendum-v184.md (second instance, Claude Opus 5.5, 8 Dec 2026).

Own code; Fable's partner.py / values.py are not imported or read.  The only data taken from
Fable's side is values_d3711.json, and only after 25 of its values are recomputed here by an
independent implementation of the two finite sums (part 2).

The module also serves check_v185.py and check_v186.py (saddles, partner sums, exact values).

Parts
  1. Saddles of the odd form of the 12 classes from resultants (PARI), polished to 60 digits;
     volumes against the table of section 1; Lemma P178 (i)-(iii) for every saddle and every (d, e)
     of the class; (iv) in the form of Lemma P179 (v185); the twelve integers (lam-lam_flat)/(pi i).
  2. Exact values phi(-h/p) (finite sums, ball arithmetic, own code); sanity check against the series
     at a root of odd order; 25 values of values_d3711.json recomputed.
  3. d3711: c0 = 2G, the edge constant d0, the Weeks volume of lam2; own fits of phi(-1/N) for even
     and odd N; the closed forms of C(X) for h = 2, 3, 4 (finite sums) and fits of C at h = 2, 3.
  4. Omega at eta (p odd) as g*W and as a convergent series; Omega_flat terminating.
  5. All 126 functions at h = 1 (p = 133, 134) and h = 3 (p = 400, 401) against the sum of the
     terms with Re lam within 0.1 of the largest (own implementation of M63 and M64).
  6. Observation M66 (d): d694 at N = 400, 401, the quotient 3.
"""
import math, cmath, json, sys, time, itertools, collections
import mpmath as mpm
from mpmath import mp, mpf, mpc
import cypari2
from flint import arb, acb, acb_poly, ctx

pari = cypari2.Pari()
pari.set_real_precision(120)
mp.dps = 60
HERE = __file__.rsplit('/', 1)[0] if '/' in __file__ else '.'
ROOT = HERE + '/../..'
CHECKS = []
def report(name, ok):
    CHECKS.append(bool(ok)); print(f"   [{'ok' if ok else 'FAIL'}] {name}", flush=True)

PI = mp.pi
TWOPI_I = 2j*PI

# ---------------------------------------------------------------- the 126 functions
def functions():
    C = json.load(open(ROOT + '/census2/cands2.json'))
    out = [c for c in C if c['cp'] == '' and c['f1'] == '1/(-q)' and c['f2'] == '1/(-q)'
           and all(c[k] % 2 for k in ('a', 'c', 'd', 'e'))]
    return out
def cls(c): return (c['a'], c['b'], c['c'], c['s1'], c['s2'])

# ---------------------------------------------------------------- saddles
def Ldx(x):            # l = log x with -2pi < Im l <= 0 (caller excludes the bad lines)
    l = mpm.log(x)
    if mpm.im(l) > 0: l -= TWOPI_I
    return l

def two_var_saddles(a, b, c, s1, s2, flat=False):
    """Saddles in two variables. odd form: s1 x^a y^b = 1+x, s2 x^b y^c = 1+y.
    even form (flat): s1 x^(a-1) y^b (1+x) = 1, s2 x^b y^(c-1) (1+y) = 1.
    Returns dicts with x, l, (m, n), rho."""
    x, y = pari('x'), pari('y')
    bp, bm = max(b, 0), max(-b, 0)
    if not flat:
        P1 = s1*x**a*y**bp - (1+x)*y**bm
        P2 = s2*y**c*x**bp - (1+y)*x**bm
    else:
        P1 = s1*x**(a-1)*y**bp*(1+x) - y**bm
        P2 = s2*y**(c-1)*x**bp*(1+y) - x**bm
    R = pari.polresultant(P1, P2, y)
    sols = []
    for xr in pari.polroots(R):
        xr = mpc(str(pari.real(xr)).replace(' E', 'e'), str(pari.imag(xr)).replace(' E', 'e'))
        if abs(xr) < 1e-30: continue
        p1y = pari.substpol(P1, x, pari(f"{mpm.nstr(xr.real, 80)}+I*{mpm.nstr(xr.imag, 80)}"))
        for yr in pari.polroots(p1y):
            yr = mpc(str(pari.real(yr)).replace(' E', 'e'), str(pari.imag(yr)).replace(' E', 'e'))
            if abs(yr) < 1e-30: continue
            if not flat:
                F = lambda u, v: [s1*u**a*v**b - (1+u), s2*u**b*v**c - (1+v)]
            else:
                F = lambda u, v: [s1*u**(a-1)*v**b*(1+u) - 1, s2*u**b*v**(c-1)*(1+v) - 1]
            if max(abs(z) for z in F(xr, yr)) > 1e-12*(1+abs(xr)**4+abs(yr)**4): continue
            try:
                sol = mpm.findroot(F, (xr, yr), tol=mpf(10)**(-55), maxsteps=50)
                xr2, yr2 = sol[0], sol[1]
            except Exception:
                xr2, yr2 = xr, yr
            for _ in range(4):   # extra Newton steps at full precision (v183 lesson: polroots digits)
                J = mpm.jacobian(lambda u, v: F(u, v), (xr2, yr2))
                dlt = mpm.lu_solve(J, mpm.matrix(F(xr2, yr2)))
                xr2 -= dlt[0]; yr2 -= dlt[1]
            if any(abs(xr2-s['x'][0]) < 1e-40 and abs(yr2-s['x'][1]) < 1e-40 for s in sols): continue
            sols.append({'x': (xr2, yr2)})
    out = []
    A = [[a, b], [b, c]]
    for s in sols:
        x1, x2 = s['x']
        bad = False
        for xx in (x1, x2):
            if abs(mpm.im(xx)) < mpf(10)**(-40) * (1+abs(xx)):   # on the real axis: arg 0 or -pi
                bad = True
        if bad:
            s['line'] = True; out.append(s); continue
        l1, l2 = Ldx(x1), Ldx(x2)
        sg = -1 if flat else 1
        aa, cc = (a-1, c-1) if flat else (a, c)
        m = (aa*l1 + b*l2 - sg*mpm.log(1+x1))/TWOPI_I
        n = (b*l1 + cc*l2 - sg*mpm.log(1+x2))/TWOPI_I
        s.update(l=(l1, l2), m=m, n=n,
                 rho=(1 if -mpm.im(l1) > PI else 0, 1 if -mpm.im(l2) > PI else 0), line=False)
        out.append(s)
    return out

def lam_two(a, b, c, s, flat=False):
    l1, l2 = s['l']; x1, x2 = s['x']; m, n = s['m'], s['n']
    if not flat:
        Phi = a*l1**2/2 + b*l1*l2 + c*l2**2/2 + mpm.polylog(2, -x1) + mpm.polylog(2, -x2) + PI**2/6 \
              - TWOPI_I*(m*l1 + n*l2)
    else:
        Phi = (a-1)*l1**2/2 + b*l1*l2 + (c-1)*l2**2/2 - mpm.polylog(2, -x1) - mpm.polylog(2, -x2) - PI**2/6 \
              - TWOPI_I*(m*l1 + n*l2)
    return 1j*Phi/(2*PI)

def Hmat(a, b, c, x1, x2, flat=False):
    if not flat: return [[a - x1/(1+x1), b], [b, c - x2/(1+x2)]]
    return [[a - 1 + x1/(1+x1), b], [b, c - 1 + x2/(1+x2)]]

def sqrt_eigs(H):
    # eigenvalues of iH, principal square roots, product
    A, B, D = 1j*H[0][0], 1j*H[0][1], 1j*H[1][1]
    tr, det = A + D, A*D - B*B
    disc = mpm.sqrt(tr**2/4 - det)
    mu1, mu2 = tr/2 + disc, tr/2 - disc
    return mpm.sqrt(mu1)*mpm.sqrt(mu2), (mu1, mu2)

def G_two(a, b, c, d, e, s, flat=False):
    x1, x2 = s['x']; l1, l2 = s['l']
    sq, _ = sqrt_eigs(Hmat(a, b, c, x1, x2, flat))
    if not flat:
        return mpm.exp(d*l1/2 + e*l2/2)*2/(mpm.sqrt(1+x1)*mpm.sqrt(1+x2)*sq)
    return mpm.exp(-(d-1)*l1/2 - (e-1)*l2/2)/(2*mpm.sqrt(1+x1)*mpm.sqrt(1+x2)*sq)

def one_var_saddles(c, s, flat=False):
    """odd: s y^c = 1+y, c l - Log(1+y) = 2 pi i n ; even: s y^(c-1) (1+y) = 1, (c-1) l + Log(1+y) = 2 pi i n."""
    if not flat:
        coeffs = [s] + [0]*(c-2) + [-1, -1]          # s y^c - y - 1
    else:
        coeffs = [s] + [s] + [0]*(c-2) + [-1] if c >= 2 else None   # s y^c + s y^(c-1) - 1
        if c == 1: return []                                         # Log(1+y) = 2 pi i n: no saddle
    out = []
    for y in mpm.polyroots(coeffs, maxsteps=200, extraprec=300):
        if abs(mpm.im(y)) < 1e-40: continue
        f = (lambda z: s*z**c - 1 - z) if not flat else (lambda z: s*z**(c-1)*(1+z) - 1)
        y = mpm.findroot(f, y, tol=mpf(10)**(-58))
        l = Ldx(y)
        n = ((c*l - mpm.log(1+y)) if not flat else ((c-1)*l + mpm.log(1+y)))/TWOPI_I
        cc = c if not flat else c - 1
        sg = 1 if not flat else -1
        Phi = cc*l**2/2 + sg*(mpm.polylog(2, -y) + PI**2/12) - TWOPI_I*n*l
        H1 = (c - y/(1+y)) if not flat else (c - 1 + y/(1+y))
        out.append({'y': y, 'l': l, 'n': n, 'rho': 1 if -mpm.im(l) > PI else 0,
                    'lam': 1j*Phi/(2*PI), 'H': H1})
    return out

# ---------------------------------------------------------------- powers of eta
def epow(X2h, p, y):
    """eta^y with eta = e(p/2h), y rational or real: e(p*y/(2h)).  X2h = 2h."""
    return mpm.expjpi(mpf(p)*y*2/X2h)          # e(p y/(2h)) = exp(2 pi i p y /(2h)) = expjpi(p y / h)

def eta_qq(p, h, k):
    """(eta; eta^2)_k = prod_{j<k} (1 - eta^(2j+1))"""
    r = mpc(1)
    for j in range(k):
        r *= 1 - mpm.expjpi(mpf(p)*(2*j+1)/h)
    return r

def W_odd(c, s, p, h):
    """W_sigma of step 3 (one turn each), p odd. Omega(eta) = g W."""
    a, b, cc, d, e = c['a'], c['b'], c['c'], c['d'], c['e']
    m, n = s['m'].real, s['n'].real
    r1, r2 = s['rho']
    tot = mpc(0)
    for t1 in range(h):
        for t2 in range(h):
            E = a*t1*t1 + 2*b*t1*t2 + cc*t2*t2 - 2*m*t1 - 2*n*t2
            tot += (-1)**(d*t1 + e*t2) * mpm.expjpi(p*E/h) / (eta_qq(p, h, t1+r1)*eta_qq(p, h, t2+r2))
    return tot

def Omega_series(c, s, p, h, periods):
    """sum of the series Omega_sigma at eta over t1, t2 < periods*h (p odd)."""
    a, b, cc, d, e = c['a'], c['b'], c['c'], c['d'], c['e']
    m, n = s['m'].real, s['n'].real
    r1, r2 = s['rho']
    K = periods*h
    Q = [eta_qq(p, h, 0)]
    for k in range(1, K+2): Q.append(Q[-1]*(1 - mpm.expjpi(mpf(p)*(2*k-1)/h)))
    tot = mpc(0)
    for t1 in range(K):
        for t2 in range(K):
            E = a*t1*t1 + 2*b*t1*t2 + cc*t2*t2 - 2*m*t1 - 2*n*t2
            tot += (-1)**(d*t1 + e*t2) * mpm.expjpi(p*E/h) / (Q[t1+r1]*Q[t2+r2])
    return tot

def Omega_flat(c, sf, p, h):
    """terminating sum Omega_flat at eta (p even, h odd); sf a saddle of the even form."""
    a, b, cc = c['a'], c['b'], c['c']
    m, n = sf['m'].real, sf['n'].real
    r1, r2 = sf['rho']
    K = h + 2
    tot = mpc(0)
    for t1 in range(K):
        q1 = eta_qq(p, h, t1+r1)
        if abs(q1) < 1e-40: continue
        for t2 in range(K):
            q2 = eta_qq(p, h, t2+r2)
            if abs(q2) < 1e-40: continue
            E = (a-1)*t1*t1 + 2*b*t1*t2 + (cc-1)*t2*t2 - 2*m*t1 - 2*n*t2
            tot += mpm.expjpi(p*E/h)*q1*q2
    return tot

def Omega1(cq, e, n, rho, p, h):
    """one-variable partner at eta, p odd: sum over one period divided by (1 - s/2) is done by caller."""
    tot = mpc(0)
    for t in range(h):
        E = cq*t*t - 2*n*t
        tot += (-1)**(e*t)*mpm.expjpi(p*E/h)/eta_qq(p, h, t+rho)
    return tot

def Omega1_flat(cq, n, rho, p, h):
    tot = mpc(0)
    for t in range(h + 2):
        qq = eta_qq(p, h, t+rho)
        if abs(qq) < 1e-40: continue
        tot += mpm.expjpi(p*((cq-1)*t*t - 2*n*t)/h)*qq
    return tot

# ---------------------------------------------------------------- the leading terms (M63, M64)
_SADDLE_CACHE = {}
def class_data(k):
    if k in _SADDLE_CACHE: return _SADDLE_CACHE[k]
    a, b, c, s1, s2 = k
    odd = [s for s in two_var_saddles(a, b, c, s1, s2) if not s['line']]
    for s in odd: s['lam'] = lam_two(a, b, c, s)
    ev = [s for s in two_var_saddles(a, b, c, s1, s2, flat=True) if not s['line']]
    for s in ev: s['lam'] = lam_two(a, b, c, s, flat=True)
    e2o = {}       # odd saddle -> even saddle (x -> 1/x)
    for i, s in enumerate(odd):
        for j, t in enumerate(ev):
            if abs(t['x'][0]*s['x'][0] - 1) < 1e-35 and abs(t['x'][1]*s['x'][1] - 1) < 1e-35: e2o[i] = j
    data = {'odd': odd, 'even': ev, 'map': e2o,
            'edge2': (one_var_saddles(c, s2), one_var_saddles(c, s2, True)),   # first index bounded
            'edge1': (one_var_saddles(a, s1), one_var_saddles(a, s1, True))}   # second index bounded
    _SADDLE_CACHE[k] = data
    return data

def terms(c, p, h, window=0.1):
    """list of (Re lam, value) of the terms of M63 / M64 at phi(-h/p)."""
    a, b, cc, d, e, s1, s2 = c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']
    D = class_data(cls(c))
    X = mpf(p)/h
    out = []
    g = 1/((1 - mpf(s1)/2)*(1 - mpf(s2)/2))
    if p % 2:
        for s in D['odd']:
            if s['lam'].real <= 1e-30: continue
            G = G_two(a, b, cc, d, e, s)
            out.append((s['lam'].real, X*mpm.exp(s['lam']*X)*G*g*W_odd(c, s, p, h), ('two', s['rho'])))
        # first index bounded, saddle in the second (c, s2, e); and the converse
        for which in (2, 1):
            if which == 2: sad, cq, eq, sb, so = D['edge2'][0], cc, e, s1, s2
            else:          sad, cq, eq, sb, so = D['edge1'][0], a, d, s2, s1
            for y in sad:
                if y['lam'].real <= 1e-30: continue
                Om = Omega1(cq, eq, y['n'].real, y['rho'], p, h)/(1 - mpf(so)/2)
                const = mpm.exp(eq*y['l']/2)*mpm.sqrt(2)/(mpm.sqrt(1+y['y'])*mpm.sqrt(1j*y['H']))
                out.append((y['lam'].real, mpm.sqrt(X)*mpm.exp(y['lam']*X)*const*Om/(1 - sb*mpm.exp(b*y['l'])/2),
                            ('edge', which)))
    else:
        for s in D['even']:
            if s['lam'].real <= 1e-30: continue
            Gf = G_two(a, b, cc, d, e, s, flat=True)
            out.append((s['lam'].real, 4*X*mpm.exp(s['lam']*X)*Gf*Omega_flat(c, s, p, h), ('two', s['rho'])))
        for which in (2, 1):
            if which == 2: sad, cq, eq, sb = D['edge2'][1], cc, e, s1
            else:          sad, cq, eq, sb = D['edge1'][1], a, d, s2
            for y in sad:
                if y['lam'].real <= 1e-30: continue
                yb = mpm.exp(b*y['l'])
                const = mpm.exp(-(eq-1)*y['l']/2)/(mpm.sqrt(2*(1+y['y']))*mpm.sqrt(1j*y['H']))
                out.append((y['lam'].real, 4*(sb*yb/(1 - 2*sb*yb))*mpm.sqrt(X)*mpm.exp(y['lam']*X)*const
                            *Omega1_flat(cq, y['n'].real, y['rho'], p, h), ('edge', which)))
    if not out: return []
    top = max(r for r, v, _ in out if abs(v) > 0) if any(abs(v) > 0 for _, v, _ in out) else 0
    return [(r, v, k) for r, v, k in out if r > top - window and abs(v) > 0]

# ---------------------------------------------------------------- exact values (finite sums)
def phi_exact(c, h, p, digits=30):
    """phi(-h/p) by the odd form (p odd) or the even form (p even), ball arithmetic, own code."""
    a, b, cc, d, e, s1, s2 = c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']
    prec = 64 + 2*p
    while True:
        ctx.prec = prec
        zs = [acb(1)] + [acb(0, -2*arb.pi()*((h*k) % p)/p).exp() for k in range(1, p)]
        def z(E): return zs[E % p]
        if p % 2:
            P = [acb(1)]
            for k in range(1, p): P.append(P[-1]*(1 + z(k)))
            u = [s1**r * z((a*r*r + d*r)//2) / P[r] for r in range(p)]
            w = [s2**s * z((cc*s*s + e*s)//2) / P[s] for s in range(p)]
            Wp = acb_poly(w)
            Sk = {}
            tot = acb(0)
            for r in range(p):
                k = (b*r) % p
                if k not in Sk: Sk[k] = Wp(zs[k])
                tot += u[r]*Sk[k]
            g = arb(1)/((1 - arb(s1)/2)*(1 - arb(s2)/2))
            val = g*tot
        else:
            M = p//2
            P = [acb(1)]
            for k in range(1, M): P.append(P[-1]*(1 + z(k)))
            u = [s1**j * z(((a-1)*j*j - (d-1)*j)//2) * P[j-1] for j in range(1, M+1)]
            w = [s2**j * z(((cc-1)*j*j - (e-1)*j)//2) * P[j-1] for j in range(1, M+1)]
            # sum_j u_j sum_j' w_j' zeta^{b j j'} ; inner as polynomial in zeta^{b j} with index j' - 1
            Wp = acb_poly(w)
            tot = acb(0)
            for j in range(1, M+1):
                k = (b*j) % p
                tot += u[j-1]*zs[k]*Wp(zs[k])
            val = 4*tot
        rad = max(val.real.rad(), val.imag.rad())
        mag = abs(val)
        if mag > 0 and rad < mag*arb(10)**(-digits):
            re_, im_ = val.real.mid().str(digits+15, radius=False), val.imag.mid().str(digits+15, radius=False)
            ctx.prec = 53
            return mpc(mpm.mpf(re_.replace('e', 'E')), mpm.mpf(im_.replace('e', 'E')))
        prec *= 2


def main():
    T0 = time.time()
    F = functions()
    classes = sorted(set(cls(c) for c in F))
    print(f"126 functions: {len(F)}, classes: {len(classes)}")
    report("126 functions in 12 classes", len(F) == 126 and len(classes) == 12)

    # ------------------------------------------------------------ part 1
    print("Part 1. Saddles and Lemma P178")
    table = {(1,-1,3,-1,1): [], (1,-1,3,1,1): [1.588647], (1,1,3,-1,1): [1.885415], (1,1,3,1,1): [0.471354],
             (3,-1,1,-1,1): [1.588647], (3,-1,3,-1,1): [1.328182, 1.256523, 0.762120, 0.334480],
             (3,-1,3,1,1): [1.414061, 1.414061], (3,1,1,-1,1): [0.471354],
             (3,1,3,-1,1): [1.362985, 1.215371, 0.689453, 0.479233], (3,1,3,1,1): [1.962738],
             (3,2,3,-1,1): [0.425086, 0.382188], (3,2,3,1,1): [1.700343, 1.528751]}
    rho_tab = {(1,1,3,1,1): {0.471354: (1,0)}, (3,-1,3,-1,1): {0.762120: (0,1), 0.334480: (0,1)},
               (3,1,1,-1,1): {0.471354: (1,0)}, (3,1,3,-1,1): {0.689453: (1,0), 0.479233: (1,0)},
               (3,2,3,-1,1): {0.425086: (1,0), 0.382188: (0,1)}}
    edge_tab = {k: (0.791583 if k[:3] in ((3,-1,1), (3,1,1)) else 0.942707) for k in table}
    ok_vol = ok_rho = ok_edge = True
    counts = collections.Counter()
    ok_i = ok_ii = ok_iii = ok_iv = ok_K = ok_mn = True
    ints11 = []
    fams = collections.defaultdict(list)
    for c in F: fams[cls(c)].append(c)
    for k in classes:
        a, b, cc, s1, s2 = k
        D = class_data(k)
        vols = sorted([float(2*PI*s['lam'].real) for s in D['odd']], reverse=True)
        for v in vols: counts['pos' if v > 1e-12 else ('zero' if v > -1e-12 else 'neg')] += 1
        counts['line'] += sum(1 for s in two_var_saddles(a, b, cc, s1, s2) if s['line'])
        pos = [v for v in vols if v > 1e-12]
        if len(pos) != len(table[k]) or any(abs(u - v) > 2e-6 for u, v in zip(pos, table[k])):
            ok_vol = False; print("     volumes differ:", k, pos, table[k])
        for s in D['odd']:
            v = float(2*PI*s['lam'].real)
            if v <= 1e-12: continue
            want = (1, 1)
            for vv, rr in rho_tab.get(k, {}).items():
                if abs(vv - v) < 2e-6: want = rr
            if s['rho'] != want: ok_rho = False; print("     rho differs", k, v, s['rho'], want)
        ed = max([float(2*PI*y['lam'].real) for y in D['edge2'][0] + D['edge1'][0]] + [0])
        if abs(ed - edge_tab[k]) > 2e-6: ok_edge = False; print("     edge differs", k, ed)
        # m, n in Z + (1-s)/4
        for s in D['odd'] + D['even']:
            for val, sg in ((s['m'], s1), (s['n'], s2)):
                if abs(val.imag) > 1e-40 or abs(val.real - (1-sg)/4 - round(val.real - (1-sg)/4)) > 1e-40: ok_mn = False
        # (i): x -> 1/x maps the odd saddles onto the even ones, rho -> 1 - rho
        if len(D['map']) != len(D['odd']) or len(D['odd']) != len(D['even']) or len(set(D['map'].values())) != len(D['even']):
            ok_i = False
        for i, j in D['map'].items():
            s, t = D['odd'][i], D['even'][j]
            if t['rho'] != (1 - s['rho'][0], 1 - s['rho'][1]): ok_i = False
            H1 = Hmat(a, b, cc, *s['x']); H2 = Hmat(a, b, cc, *t['x'], flat=True)
            if max(abs(H1[0][0]-H2[0][0]), abs(H1[1][1]-H2[1][1])) > 1e-40: ok_ii = False
            # Lemma P179 (b), (c)
            rb = (1 - s['rho'][0], 1 - s['rho'][1])
            A = [[a, b], [b, cc]]
            mp_ = -s['m'] - (A[0][0]*s['rho'][0] + A[0][1]*s['rho'][1]) - ((a-1)*rb[0] + b*rb[1])
            np_ = -s['n'] - (A[1][0]*s['rho'][0] + A[1][1]*s['rho'][1]) - (b*rb[0] + (cc-1)*rb[1])
            if abs(mp_ - t['m']) > 1e-40 or abs(np_ - t['n']) > 1e-40: ok_K = False
            K = a + 2*b + cc + 2*s['m'].real + 2*s['n'].real - rb[0] - rb[1]
            q = (s['lam'] - t['lam'])/(1j*PI)
            if abs(q + K) > 1e-35 or abs(K - round(float(K))) > 1e-35: ok_iv = False   # lam - lam_flat = -pi i K
            # (iii), (d) for every (d, e) of the class
            for f in fams[k]:
                G = G_two(a, b, cc, f['d'], f['e'], s); Gf = G_two(a, b, cc, f['d'], f['e'], t, flat=True)
                if abs(G**2/(16*Gf**2) - 1) > 1e-35: ok_iii = False
                if abs(G/(4*(-1)**(s['rho'][0]+s['rho'][1])*Gf) - 1) > 1e-35: ok_iv = False
            if s['rho'] == (1, 1) and s['lam'].real > 0:
                ints11.append((k, float(2*PI*s['lam'].real), int(round(float(q.real)))))
    print("   saddles of the odd form:", dict(counts))
    report("48 saddles off the real axis: 20 of positive, 8 of zero, 20 of negative volume (v185 part 1)",
           counts['pos'] == 20 and counts['zero'] == 8 and counts['neg'] == 20)
    report("the volumes of the table of section 1 (positive volumes, 6 digits)", ok_vol)
    report("rho of the table (1, 1) unless stated", ok_rho)
    report("edge: largest volume of a saddle in one variable 0.942707 / 0.791583", ok_edge)
    report("m, n in Z + (1 - s)/4 for all saddles of both forms", ok_mn)
    report("(i) x -> 1/x is a bijection odd -> even saddles, rho -> 1 - rho", ok_i)
    report("(ii) the same H", ok_ii)
    report("(iii) G^2 = 16 G_flat^2 for all (d, e) of each class", ok_iii)
    report("P179 (b): (m', n') = -(m, n) - A rho - (A - 1) rho_bar", ok_K)
    report("(iv)/P179 (c), (d): lam - lam_flat = -pi i K (K integer), G = 4 (-1)^(rho1+rho2) G_flat", ok_iv)
    ints11.sort(key=lambda z: (z[0], -z[1]))
    print("   rho = (1, 1), positive volume:", [(k[:3], k[3], round(v, 6), q) for k, v, q in ints11])
    got = [q for _, _, q in ints11]
    report("12 saddles with rho = (1, 1); integers odd exactly in the classes with a sign -1, multiset {2,3,1,3,1,2,2,3,5,4,6,2}",
           len(ints11) == 12 and all((q % 2 == 1) == (k[3] == -1) for k, _, q in ints11)
           and sorted(got) == sorted([2,3,1,3,1,2,2,3,5,4,6,2]))
    print(f"   [{time.time()-T0:.0f} s]")

    byid = {c['id']: c for c in F}

    # ------------------------------------------------------------ part 2
    print("Part 2. Exact values (own finite sums)")
    # sanity: the odd form against the series f(zeta e^{-t}) at N = 5, 7 (Richardson in t)
    import numpy as np
    def series(c, z, M):
        a, b, cc, d, e, s1, s2 = c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']
        m = np.arange(M)
        lp = np.concatenate([[0], np.cumsum(np.log(1 + z**np.arange(1, M)))])
        A = (a*m*m + d*m)/2*np.log(z) - lp + m*np.log(complex(s1))
        B = (cc*m*m + e*m)/2*np.log(z) - lp + m*np.log(complex(s2))
        return np.sum(np.exp(A[:, None] + B[None, :] + b*np.outer(m, m)*np.log(z)))
    ok = True
    for fid, h, N in ((3711, 1, 5), (437, 2, 7), (694, 1, 7), (2829, 3, 5)):
        c = byid[fid]
        ex = complex(phi_exact(c, h, N))
        diffs = []
        for t in (0.004, 0.001, 0.00025, 0.0000625):
            z = cmath.exp(-2j*math.pi*h/N - t)
            diffs.append(abs(series(c, z, int(math.sqrt(80/(t*min(c['a'], c['c'])))) + 10) - ex)/abs(ex))
        print(f"     d{fid} at e(-{h}/{N}): finite sum {ex:.8f}; relative distance of the series at t = 0.004, 0.001, 0.00025, 0.0000625:",
              ", ".join(f"{x:.2e}" for x in diffs))
        ok &= all(diffs[i+1] < 0.7*diffs[i] for i in range(3)) and diffs[-1] < 0.04
    report("the series f(zeta e^{-t}) approaches the odd form (distance falls by 0.7 or more per factor 4 in t, below 4 %; "
           "the factors per step grow towards 4: the linear regime starts late, so no Richardson in t)", ok)
    J = json.load(open(HERE + '/values_d3711.json'))
    import random
    random.seed(184)
    keys = random.sample(sorted(J), 25) + ['1/600', '1/599', '4/599', '3/599', '2/597']
    worst = 0
    for kk in keys:
        h, p = map(int, kk.split('/'))
        v = phi_exact(byid[3711], h, p, digits=40)
        worst = max(worst, abs(v/mpc(mpf(J[kk][0]), mpf(J[kk][1])) - 1))
    print(f"     30 values of values_d3711.json recomputed: largest relative difference {mpm.nstr(worst, 3)}")
    report("values_d3711.json agrees with the own finite sums to 1e-38 (30 values, both parities, h <= 4)", worst < 1e-38)
    print(f"   [{time.time()-T0:.0f} s]")

    # ------------------------------------------------------------ part 3
    print("Part 3. d3711")
    c = byid[3711]
    D = class_data(cls(c))
    two = [s for s in D['odd'] if s['lam'].real > 1e-30]
    lam = two[0]['lam']
    print("     lam =", mpm.nstr(lam, 12), "  both saddles:", [mpm.nstr(s['lam'], 12) for s in two])
    report("lam = 0.2250548050 + 7.7442288380i; 2 pi Re lam = 1.4140610442",
           all(abs(s['lam'] - mpc('0.2250548050', '7.7442288380')) < 6e-11 for s in two)
           and abs(2*PI*lam.real - mpf('1.4140610442')) < 1e-10)
    edges = [y for y in D['edge2'][0] + D['edge1'][0] if y['lam'].real > 0]
    lam2 = max(edges, key=lambda y: y['lam'].real)['lam']
    print("     lam2 =", mpm.nstr(lam2, 12), " 2 pi Re lam2 =", mpm.nstr(2*PI*lam2.real, 22))
    report("lam2 = 0.1500365367 + 4.3928584293i, 2 pi Re lam2 = Weeks volume 0.94270736277692772092 (20 digits)",
           abs(lam2 - mpc('0.1500365367', '4.3928584293')) < 6e-11 and abs(2*PI*lam2.real - mpf('0.94270736277692772092')) < 1e-20)
    # c0, d0 from the terms at h = 1 (p odd)
    p = 1001
    tt = terms(c, p, 1, window=1.0)
    X = mpf(p)
    c0 = sum(v for r, v, k in tt if k[0] == 'two')/(X*mpm.exp(lam*X))
    d0 = sum(v for r, v, k in tt if k[0] == 'edge')/(mpm.sqrt(X)*mpm.exp(lam2*X))
    G = G_two(3, -1, 3, -1, -1, two[0])
    print("     c0 =", mpm.nstr(c0, 14), " 2G =", mpm.nstr(2*G, 14), " d0 =", mpm.nstr(d0, 10))
    report("c0 = 2G = -1.2045395927662 + 1.1000701133624i (13 digits)",
           abs(c0 - 2*G) < 1e-40 and abs(c0 - mpc('-1.2045395927662', '1.1000701133624')) < 1e-13)
    report("d0 (sum of the two edge terms) = 1.1956643 + 0.7978559i", abs(d0 - mpc('1.1956643', '0.7978559')) < 1e-7)
    # same constants from the even form (p even)
    p = 1000; X = mpf(p)
    tt = terms(c, p, 1, window=1.0)
    c0e = sum(v for r, v, k in tt if k[0] == 'two')/(X*mpm.exp(lam*X))
    d0e = sum(v for r, v, k in tt if k[0] == 'edge')/(mpm.sqrt(X)*mpm.exp(lam2*X))
    print("     even form: c0 =", mpm.nstr(c0e, 14), " d0 =", mpm.nstr(d0e, 10))
    report("the even form gives the same c0 and d0 at even N (with the exponents of the odd form)",
           abs(c0e - c0) < 1e-40 and abs(d0e - d0) < 1e-40)
    # own fits
    def fit(Ns, h, nc, nd, lam, lam2, c0=1):
        rows, rhs = [], []
        for p in Ns:
            X = mpf(p)/h
            v = phi_exact(c, h, p, digits=32)/(X*mpm.exp(lam*X)*c0)
            ee = mpm.exp((lam2 - lam)*X)/mpm.sqrt(X)
            rows.append([X**(-k) for k in range(nc)] + [ee*X**(-k) for k in range(nd)]); rhs.append(v)
        A = mpm.matrix(rows); B = mpm.matrix(rhs)
        sol, res = mpm.qr_solve(A, B)
        resid = max(abs(sum(A[i, j]*sol[j] for j in range(A.cols)) - B[i]) for i in range(A.rows))
        return sol, resid
    mp.dps = 50
    fits = {}
    for par in (0, 1):
        Ns = [N for N in range(150, 601) if N % 2 == par]
        sol, resid = fit(Ns, 1, 7, 4, lam, lam2)
        fits[par] = sol
        print(f"     N {'even' if par == 0 else 'odd'} ({len(Ns)} values): c0 = {mpm.nstr(sol[0], 16)}, c1/c0 = {mpm.nstr(sol[1]/sol[0], 11)}, "
              f"c2/c0 = {mpm.nstr(sol[2]/sol[0], 7)}, d0 = {mpm.nstr(sol[7], 7)}, residual {mpm.nstr(resid, 2)}")
    dc0 = abs(fits[0][0] - fits[1][0]); dg = max(abs(fits[k][0] - c0) for k in (0, 1))
    dc1 = abs(fits[0][1]/fits[0][0] - fits[1][1]/fits[1][0])
    print(f"     even - odd: c0 {mpm.nstr(dc0, 2)}, c1/c0 {mpm.nstr(dc1, 2)}; fits - 2G: {mpm.nstr(dg, 2)}")
    report("fits: c0 of even and odd N agree to 1e-13, and equal 2G to 1e-12 (text: 5e-13; the modulus is 7.0e-13, "
           "the components up to 5.9e-13)", dc0 < 1e-13 and dg < 1e-12)
    report("fits: c1/c0 = -0.601105031 + 0.032017586i, even and odd agree to 1e-10 (difference 1.0e-10: within 1.1e-10)",
           dc1 < 1.1e-10 and abs(fits[0][1]/fits[0][0] - mpc('-0.601105031', '0.032017586')) < 2e-9)
    report("fits: c2/c0 = 1.08997 + 0.23000i (1e-5) and d0 to 1e-5",
           all(abs(fits[k][2]/fits[k][0] - mpc('1.08997', '0.23000')) < 1e-5 and abs(fits[k][7] - d0) < 2e-5 for k in (0, 1)))
    mp.dps = 60
    # C(X) closed forms from the terms (own implementation of M63)
    s3 = mpm.sqrt(3); s2_ = mpm.sqrt(2)
    closed = {(2, 1): mpc(-1, 2), (2, 3): mpc(-1, -2),
              (3, 1): mpm.expjpi(-mpf(2)/3), (3, 5): mpm.expjpi(mpf(2)/3),
              (3, 2): mpc(-7, -s3)/2, (3, 4): mpc(-7, s3)/2,
              (4, 1): mpc(-(4+3*s2_), -(1+4*s2_)), (4, 7): mpc(-(4+3*s2_), 1+4*s2_),
              (4, 3): mpc(3*s2_-4, -(4*s2_-1)), (4, 5): mpc(3*s2_-4, 4*s2_-1)}
    ok = True; okper = True
    for (h, r), want in closed.items():
        for p in [r + 2*h*k for k in range(60, 64) if math.gcd(r + 2*h*k, h) == 1][:2]:
            X = mpf(p)/h
            Cv = sum(v for _, v, k in terms(c, p, h, window=1.0) if k[0] == 'two')/(X*mpm.exp(lam*X)*c0)
            ok &= abs(Cv - want) < 1e-40
    for p in range(301, 341):
        if p % 2 == 0: continue
        X = mpf(p)/2
        C1 = sum(v for _, v, k in terms(c, p, 2, window=1.0) if k[0] == 'two')/(X*mpm.exp(lam*X)*c0)
        C2 = sum(v for _, v, k in terms(c, p + 4, 2, window=1.0) if k[0] == 'two')/((X+2)*mpm.exp(lam*(X+2))*c0)
        okper &= abs(C1 - C2) < 1e-40
    report("C(X) of M63 equals the closed forms of section 4.1 for h = 2, 3, 4 (to 1e-40)", ok)
    report("C(X + 2) = C(X) (h = 2)", okper)
    Ch1 = [sum(v for _, v, k in terms(c, p, 1, window=1.0) if k[0] == 'two')/(p*mpm.exp(lam*p)*c0) for p in (201, 202)]
    report("C(N) = 1 for both parities", all(abs(z - 1) < 1e-40 for z in Ch1))
    # fitted C at h = 2 (classes mod 8) and h = 3 (classes mod 12), p <= 600 as in the text
    mp.dps = 50
    for h, nc, nd, Xmin, tol in ((2, 7, 4, 100, 1e-7), (3, 6, 3, 70, 2e-4)):
        worst = 0; line = []
        for r in range(1, 4*h):
            if math.gcd(r, 2*h) != 1 and h == 2: continue
            if math.gcd(r, h) != 1: continue
            Ps = [p for p in range(int(Xmin*h), 601) if p % (4*h) == r]
            if len(Ps) < nc + nd + 3: continue
            # the edge exponent for even p is that of the even form: use the odd-form lam2 for odd p only
            sol, _ = fit(Ps, h, nc, nd, lam, lam2, c0)
            want = closed[(h, r % (2*h))]
            worst = max(worst, abs(sol[0]/want - 1)); line.append(f"{r}: {mpm.nstr(sol[0], 8)}")
        print(f"     h = {h}: fitted C by p mod {4*h}:", "; ".join(line), f" largest relative difference {mpm.nstr(worst, 2)}")
        report(f"h = {h}: fitted C equal the closed forms (relative {tol:g}; text: 3.0e-8, 6.7e-5)", worst < tol)
    mp.dps = 60
    print(f"   [{time.time()-T0:.0f} s]")

    # ------------------------------------------------------------ part 4
    print("Part 4. The partner sums at eta")
    s = [t for t in two if abs(t['m'] + 2) < 1e-30][0]
    print("     saddle (m, n) =", (mpm.nstr(s['m'].real, 5), mpm.nstr(s['n'].real, 5)), "rho =", s['rho'],
          " theta =", (mpm.nstr(-s['l'][0].imag, 7), mpm.nstr(-s['l'][1].imag, 7)))
    report("the saddle (theta1, theta2) = (5.174582, 3.546338), (m, n) = (-2, -1), rho = (1, 1)",
           abs(-s['l'][0].imag - mpf('5.174582')) < 1e-6 and abs(-s['l'][1].imag - mpf('3.546338')) < 1e-6
           and abs(s['m'] + 2) < 1e-40 and abs(s['n'] + 1) < 1e-40 and s['rho'] == (1, 1))
    ok = True
    for h in (2, 3):
        for p in (2*h*7 + 1, 2*h*7 + 2*h - 1):
            if p % 2 == 0 or math.gcd(p, h) != 1: continue
            Wv = W_odd(c, s, p, h)
            ser = Omega_series(c, s, p, h, 70)
            ok &= abs(ser - 4*Wv) < 1e-18*max(1, abs(Wv))
            # the ratio of the terms per period: (eta;eta^2)_{t+h} = 2 (eta;eta^2)_t
            ok &= abs(eta_qq(p, h, 5 + h) - 2*eta_qq(p, h, 5)) < 1e-40
    report("p odd: (eta;eta^2)_{t+h} = 2 (eta;eta^2)_t and the series Omega(eta) (70 periods) = g W = 4 W (h = 2, 3)", ok)
    sf = D['even'][D['map'][D['odd'].index(s)]]
    print("     mirrored saddle: (m', n') =", (mpm.nstr(sf['m'].real, 5), mpm.nstr(sf['n'].real, 5)), "rho' =", sf['rho'])
    v1 = Omega_series(c, s, 1, 1, 120)
    vf1 = Omega_flat(c, sf, 2, 1)
    vf3 = Omega_flat(c, sf, 2, 3)
    print("     Omega(-1) =", mpm.nstr(v1, 10), " Omega_flat(1) =", mpm.nstr(vf1, 10), " Omega_flat(e(1/3)) =", mpm.nstr(vf3, 10))
    report("Omega(-1) = 1, Omega_flat(1) = 1, Omega_flat(e(1/3)) = 1 + 2 sqrt(-3)",
           abs(v1 - 1) < 1e-30 and abs(vf1 - 1) < 1e-40 and abs(vf3 - mpc(1, 2*s3)) < 1e-40)
    print(f"   [{time.time()-T0:.0f} s]")

    # ------------------------------------------------------------ part 5
    print("Part 5. The ten functions of section 4.2 and all 126 functions")
    ten = {3711: mpc(-0.5937, 0.0336), 3734: mpc(-0.3322, -0.2730), 4201: mpc(-0.9452, -0.2443),
           429: mpc(-0.0783, 0.5858), 694: mpc(-1.831, -0.272), 681: mpc(-0.197, 0.208), 437: mpc(1.903, -1.974)}
    pts = ((1, 150), (1, 151), (2, 301), (2, 303), (3, 451), (3, 452), (4, 601), (4, 603), (5, 751), (5, 752))
    ok = True
    for fid in (3711, 3734, 4201, 429, 694, 681, 437, 4526, 3722, 2829):
        cf = byid[fid]
        Rs = []
        for h, p in pts:
            v = phi_exact(cf, h, p, digits=20)
            lead = sum(t[1] for t in terms(cf, p, h))
            Rs.append((v/lead - 1)*mpf(p)/h)
        spread = max(abs(x - y) for x in Rs for y in Rs)
        mean = sum(Rs)/len(Rs)
        print(f"     d{fid}: R from {mpm.nstr(min(Rs, key=lambda z: z.real), 4)} to {mpm.nstr(max(Rs, key=lambda z: z.real), 4)}, "
              f"mean {mpm.nstr(mean, 4)}, largest difference {mpm.nstr(spread, 2)}")
        if fid in ten:
            ok &= abs(mean - ten[fid]) < max(3*spread, 2e-3) and spread < (5e-3 if fid in (681, 437) else 3e-4)
    report("the seven functions with one leading rate: R as in the table of 4.2, the same for all h and both parities", ok)
    worst_all = 0; per = collections.defaultdict(float); perR = collections.defaultdict(float)
    for cf in F:
        Rs = []
        for h, p in ((1, 133), (1, 134), (3, 400), (3, 401)):
            v = phi_exact(cf, h, p, digits=20)
            lead = sum(t[1] for t in terms(cf, p, h))
            dd = abs(v/lead - 1); Rs.append((v/lead - 1)*mpf(p)/h)
            per[cls(cf)] = max(per[cls(cf)], float(dd))
        perR[cls(cf)] = max(perR[cls(cf)], float(max(abs(x - y) for x in Rs for y in Rs)))
    tab = {(1,-1,3,-1,1): (0.102, 0.012), (1,-1,3,1,1): (0.094, 0.003), (1,1,3,-1,1): (0.066, 0.002),
           (1,1,3,1,1): (0.055, 0.036), (3,-1,1,-1,1): (0.129, 0.007), (3,-1,3,1,1): (0.131, 0.009),
           (3,1,3,1,1): (0.072, 0.002), (3,-1,3,-1,1): (0.170, 2.2), (3,1,1,-1,1): (0.065, 5.9),
           (3,1,3,-1,1): (0.069, 0.70), (3,2,3,-1,1): (0.058, 0.68), (3,2,3,1,1): (0.165, 1.2)}
    ok = True
    for k in classes:
        print(f"     {k}: largest |phi/leading - 1| {per[k]:.3f} (text {tab[k][0]}), largest difference of R {perR[k]:.3g} (text {tab[k][1]})")
        ok &= abs(per[k] - tab[k][0]) < 0.0015 and abs(perR[k] - tab[k][1]) < max(0.0015, 0.06*tab[k][1])
    report("504 values: the table of section 4.3 (both columns)", ok)
    report("all 504 values within 0.17 of the leading terms", max(per.values()) < 0.1705)
    print(f"   [{time.time()-T0:.0f} s]")

    # ------------------------------------------------------------ part 6
    print("Part 6. Even and odd N (M66 (d))")
    cf = byid[694]
    lam694 = max(class_data(cls(cf))['odd'], key=lambda s: s['lam'].real)['lam']
    qq = (abs(phi_exact(cf, 1, 400))*mpm.exp(-400*lam694.real)/400)/(abs(phi_exact(cf, 1, 401))*mpm.exp(-401*lam694.real)/401)
    print("     d694: quotient", mpm.nstr(qq, 8))
    report("d694: |phi(-1/400)| e^{-400 Re lam}/400 over the same at 401 = 2.99997", abs(qq - mpf('2.99997')) < 1e-5)
    ok = True
    for k in classes:
        D = class_data(k)
        for i, j in D['map'].items():
            s, t = D['odd'][i], D['even'][j]
            if s['rho'] != (1, 1) or s['lam'].real <= 0: continue
            f = fams[k][0]
            odd_c = G_two(k[0], k[1], k[2], f['d'], f['e'], s)/((1 - mpf(k[3])/2)*(1 - mpf(k[4])/2))/4   # g G 2^{-2}
            even_c = 4*G_two(k[0], k[1], k[2], f['d'], f['e'], t, flat=True)
            qn = even_c/odd_c          # with the exponent of the odd form at even N: e^{(lam_flat - lam) N} = 1
            ok &= abs(qn - (2 - k[3])*(2 - k[4])) < 1e-35
    report("the 12 saddles with rho = (1, 1): constant at even N over odd N = (2 - s1)(2 - s2)", ok)
    print(f"   [{time.time()-T0:.0f} s]")
    print(f"all checks passed: {all(CHECKS)}   ({len(CHECKS)} checks, {time.time()-T0:.0f} s)")
    return F, classes, T0

if __name__ == '__main__':
    main()
