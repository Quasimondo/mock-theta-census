"""Independent check of addendum v182, Claude Opus 5.5, 8 Dec 2026. Own code from the text; nothing from mirror.py.
  1. Lemma P176 (a)-(d) as exact power series (to q^300).
  2. Observation M58 (a)-(c): nullities of the coefficient matrices of q^k F_i (k <= D), coefficients below q^420, modulo 2^61 - 1
     (my own implementation with flint's nmod_mat); (d) F(t) = d1152(e^{-t}) t e^{-pi^2/(30t)}/C in double precision (positive
     terms), the constant C = pi phi/sqrt((1+s)(3+s)) and C/pi = 2 phi/sqrt(50 - 14 sqrt 5), a1, a2; the norm 1520.
  3. The relation (M) term by term (exact rational exponents) for random terms; the mirrors of the 528 variables with 1/(-q) and the
     coefficient 3 in the 916 functions: 144 in the census (72 / 48 / 24 by the other factor), 60 not positive definite, 324 outside the
     range; 131 functions with a mirror, 136 images, 19 double mirrors; the six double mirrors of the class of d1152.
  4. Theorems 190, 191 / M59: all 144 pairs at q = -e^{-t} (N^2 t = 0.04, 0.02) in ball arithmetic; the samples at -1, i, e(1/6), e(1/3);
     the one-variable example at q = -e^{-0.0025}.
"""
import math, cmath, json, collections, random, time
import numpy as np
from flint import fmpz_poly, nmod_mat, arb, acb, acb_poly, ctx
from scipy.special import spence
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
# ---------------- series helpers (exact integers, exponents >= 0)
P = 421
def poch_plus(M, P):                   # (-q)_k for k <= M, truncated at q^P
    out = [fmpz_poly([1])]
    for k in range(1, M + 1): out.append(out[-1].mul_low(fmpz_poly([1] + [0]*(k - 1) + [1]), P))
    return out
PP = poch_plus(60, P)
def mono(E): return fmpz_poly([0]*E + [1])
def G(d, e, P=P):                       # the class of d1152
    s = fmpz_poly(0)
    for m in range(40):
        for n in range(40):
            E2 = 2*m*m - 2*m*n + 2*n*n + d*m + e*n
            if E2 < 0: raise ValueError
            E = E2//2
            if E < P: s += mono(E)*PP[m].mul_low(PP[n], P - E)
    return trunc(s, P)
def trunc(f, P): c = f.coeffs()[:P]; return fmpz_poly(c)
def Psi(e, P=P):
    s = fmpz_poly(0)
    for n in range(40):
        E = n*n + e*n//2
        if 0 <= E < P: s += mono(E)*trunc(PP[n], P - E)
    return trunc(s, P)
def qs(k, f, P=P): return trunc(mono(k)*f, P) if k >= 0 else None
P2 = 300
ok = True
for (d, e) in ((0, 0), (2, 0), (0, 4), (2, 2), (4, 2)):
    lhs = G(d, e, P2)
    ok &= lhs == trunc(Psi(e, P2) + mono(1 + d//2)*G(d + 4, e - 2, P2) + mono(2 + d//2)*G(d + 6, e - 2, P2), P2) if e >= 2 else True
    rhs = Psi(d, P2) + Psi(e, P2) - 1 + mono(1 + (d + e)//2)*(G(d + 2, e + 2, P2) + mono(1)*G(d + 4, e + 2, P2) + mono(1)*G(d + 2, e + 4, P2) + mono(2)*G(d + 4, e + 4, P2))
    ok &= lhs == trunc(rhs, P2)
for e in (0, 2, 4, -2):
    ok &= Psi(e, P2) == trunc(1 + mono(1 + e//2)*Psi(e + 4, P2) + mono(2 + e//2)*Psi(e + 6, P2), P2)
def A(d, j, P=P):
    s = fmpz_poly(0)
    for n in range(40):
        E = n*n + (d + j)*n
        if 0 <= E < P: s += mono(E)*PP[n].mul_low(PP[n + d], P - E)
    return trunc(s, P)
S = {d: A(d, 0, P2) for d in range(19)}           # q^{d^2} < q^300 needs d <= 17
ok &= G(0, 0, P2) == trunc(S[0] + 2*sum((mono(d*d)*S[d] for d in range(1, 19)), fmpz_poly(0)), P2)
for d in range(4):
    for j in range(4):
        ok &= A(d + 1, j, P2) == trunc(A(d, j + 1, P2) + mono(d + 1)*A(d, j + 2, P2), P2)
        ok &= A(d, j, P2) == trunc(PP[d] + mono(1 + d + j)*(A(d, j + 2, P2) + (mono(1) + mono(d + 1))*A(d, j + 3, P2) + mono(d + 2)*A(d, j + 4, P2)), P2)
report('1. Lemma P176 (a), (b), (c), (d) as exact power series to q^300 (several (d, e), j, d)', ok)
# ---------------- 2. M58
PR = 2**61 - 1
def nullity(funcs, D, P=P):
    rows = P - D
    cols = []
    for f in funcs:
        c = [int(x) for x in f.coeffs()] + [0]*P
        for k in range(D + 1): cols.append([0]*k + c[:rows - k])
    M = nmod_mat([[col[r] % PR for col in cols] for r in range(rows)], PR)
    return len(cols) - M.rank()
one = fmpz_poly([1])
six = [G(0, 0), G(0, 2), G(0, 4), G(2, 2), G(2, 4), G(4, 4)]
base = six + [Psi(0), Psi(2), Psi(4), one]
na = [nullity(base, D) for D in (6, 10, 14)]
nb = nullity([G(0, 0), G(0, 2), G(0, 4), G(2, 2), G(2, 4), Psi(0), Psi(2), Psi(4), one], 14)
nc = nullity([G(0, 0), G(0, 2), G(2, 2), Psi(0), Psi(2), Psi(4), one], 14)
psi0 = fmpz_poly(0); psi1 = fmpz_poly(0)
for n in range(40):
    E0 = (n + 1)*(n + 2)//2; E1 = n*(n + 1)//2
    if E0 < P: psi0 += mono(E0)*trunc(PP[n], P - E0)
    if E1 < P: psi1 += mono(E1)*trunc(PP[n], P - E1)
psi0, psi1 = trunc(psi0, P), trunc(psi1, P)
nd = nullity([G(0, 0), trunc(psi0*psi0, P), trunc(psi0*psi1, P), trunc(psi1*psi1, P), psi0, psi1, one], 16)
SS = [A(d, 0) for d in range(5)]
ne = nullity(SS[:4] + [one], 12); nf = [nullity(SS + [one], D) for D in (8, 12)]
rel = trunc(G(0, 0) - (mono(1)*G(2, 2) + 2*mono(2)*G(2, 4) + mono(3)*G(4, 4) + 2*Psi(0) - 1), P) == fmpz_poly(0)
print(f'    nullities: six + Psi(0), Psi(2), Psi(4), 1: {na} (D = 6, 10, 14); without d1329: {nb}; d1152, d1177, d1244 with the Psi and 1: {nc}; d1152 with the products of psi0, psi1: {nd}; S0..S3, 1: {ne}; S0..S4, 1: {nf}')
report('2. M58 (a)-(c): nullities 4, 8, 12 (one relation of degree 3, the one of Lemma P176 (b)), 0 without d1329, 0 for d1152, d1177, d1244; 0 with psi0^2, psi0 psi1, psi1^2, psi0, psi1, 1 at D = 16; 0 for S0..S3, 1 at D = 12; 4, 8 for S0..S4, 1',
       na == [4, 8, 12] and nb == 0 and nc == 0 and nd == 0 and ne == 0 and nf == [4, 8] and rel)
s_ = 1/PHI**2; Cc = math.pi*PHI/math.sqrt((1 + s_)*(3 + s_))
def d1152_scaled(t):
    K = int((math.log(PHI) + math.sqrt(100*t))/t) + 50
    j = np.arange(1, K + 1); lp = np.concatenate([[0], np.cumsum(np.log1p(np.exp(-t*j)))])
    m = np.arange(K + 1)[:, None]; n = np.arange(K + 1)[None, :]
    L = -t*(m*m - m*n + n*n) + lp[:, None] + lp[None, :] - math.pi**2/(30*t)
    return math.exp(math.log(np.exp(L).sum()) + math.log(t)) / Cc
ts = (0.01, 0.005, 0.0025, 0.00125, 0.000625)
Fv = [d1152_scaled(t) for t in ts]
tabF = (1.0008990300, 1.0004495445, 1.0002247797, 1.0001123917, 1.0000561963)
X = np.array([[1, t, t*t, t**3] for t in ts[1:]]); coef = np.linalg.solve(X, np.array(Fv[1:]))
a1, a2 = coef[1], coef[2]
norm = 50**2 - 14**2*5
ok = all(abs(x - y) < 2e-10 for x, y in zip(Fv, tabF)) and abs(coef[0] - 1) < 1e-10 and abs(a1 - 0.0899148) < 2e-6 and abs(a2 + 0.00118) < 1e-4
ok &= abs(Cc - 2.351279258) < 1e-9 and abs(Cc/math.pi - 2*PHI/math.sqrt(50 - 14*5**0.5)) < 1e-14 and norm == 1520 and int(math.isqrt(1520))**2 != 1520 and int(math.isqrt(1520//5))**2*5 != 1520
print(f'    F(t) = {[f"{x:.10f}" for x in Fv]}; fit: limit {coef[0]:.12f}, a1 = {a1:.7f}, a2 = {a2:.5f}, a1^2/2 = {a1*a1/2:.5f}')
report('   M58 (d): F(t) as in the table (to 2e-10), limit 1 within 1e-10, a1 = 0.0899148, a2 = -0.00118 != a1^2/2; C = pi phi/sqrt((1+s)(3+s)) = 2.351279258 = pi 2 phi/sqrt(50 - 14 sqrt 5); 1520 neither a square nor 5 times one', ok)
# ---------------- 3. the mirror
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
F = [i for i, c in C.items() if c['cp'] == '' and c['f1'] in ('(-q)', '1/(-q)') and c['f2'] in ('(-q)', '1/(-q)')]
key = lambda c: (c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2'], c['f1'], c['f2'])
swap = lambda c: dict(a=c['c'], b=c['b'], c=c['a'], d=c['e'], e=c['d'], s1=c['s2'], s2=c['s1'], f1=c['f2'], f2=c['f1'])
index = {}
for i in F: index[key(C[i])] = i
def find(c): return index.get(key(c)) or index.get(key(swap(c)))
def mirror(c, var):                    # var 1 = m, 2 = n
    c = dict(c)
    if var == 2: c = swap(c)
    al, de, b = c['a'], c['d'], c['b']
    out = dict(c); out['f1'] = '(-q)'; out['a'] = al - 1; out['d'] = 2*al - 1 - de; out['b'] = -b; out['e'] = c['e'] - 2*b
    factor = (2*c['s1'], Fraction(al - de, 2))
    return (swap(out) if var == 2 else out), factor
from fractions import Fraction
def term(c, m, n, q):                  # a term with indices possibly negative (1/(-q) continued as in v178), q a float in (0, 1)
    def fac(F_, k):
        if F_ == '(-q)':
            assert k >= 0; return np.prod([1 + q**j for j in range(1, k + 1)])
        if k >= 0: return 1/np.prod([1 + q**j for j in range(1, k + 1)])
        j = -k; return 2*q**(-j*(j - 1)/2)*np.prod([1 + q**i for i in range(1, j)])
    E = (c['a']*m*m + 2*c['b']*m*n + c['c']*n*n + c['d']*m + c['e']*n)/2
    return c['s1']**m*c['s2']**n*q**E*fac(c['f1'], m)*fac(c['f2'], n)
random.seed(1); okM = True
for i in F:
    c = C[i]
    for var in (1, 2):
        if (c['f1'] if var == 1 else c['f2']) == '1/(-q)' and (c['a'] if var == 1 else c['c']) >= 3:
            mc, (sig2, ex) = mirror(c, var)
            for _ in range(2):
                hh, g = random.randrange(0, 6), random.randrange(0, 6)
                other_neg = random.random() < 0.3 and (c['f2'] if var == 1 else c['f1']) == '1/(-q)'
                if other_neg: g = -1 - g
                q = 0.7
                lhs = term(c, -1 - hh, g, q) if var == 1 else term(c, g, -1 - hh, q)
                rhs = sig2*q**float(ex)*(term(mc, hh, g, q) if var == 1 else term(mc, g, hh, q))
                okM &= abs(lhs - rhs) < 1e-10*abs(lhs)
nv = 0; inC = []; nonpd = 0; outside = 0; kinds = collections.Counter()
for i in F:
    c = C[i]
    for var in (1, 2):
        if (c['f1'] if var == 1 else c['f2']) == '1/(-q)' and (c['a'] if var == 1 else c['c']) == 3:
            nv += 1; mc, fac_ = mirror(c, var)
            if mc['a']*mc['c'] - mc['b']**2 <= 0: nonpd += 1; continue
            j = find(mc)
            if j is None: outside += 1; continue
            inC.append((i, var, j, fac_))
            of, oc = (c['f2'], c['c']) if var == 1 else (c['f1'], c['a'])
            kinds['(-q)' if of == '(-q)' else ('1/(-q) odd' if oc % 2 else '1/(-q) 2')] += 1
srcs = {i for i, *_ in inC}; imgs = {j for *_, j, _ in inC}
dbl = 0; dbl_comm = True
for i in F:
    c = C[i]
    if c['f1'] == c['f2'] == '1/(-q)' and c['a'] == 3 and c['c'] == 3:
        m12, _ = mirror(mirror(c, 1)[0], 2); m21, _ = mirror(mirror(c, 2)[0], 1)
        dbl_comm &= key(m12) == key(m21)
        if m12['a']*m12['c'] - m12['b']**2 > 0 and find(m12) is not None: dbl += 1
print(f'    {nv} variables; mirrors in the census {len(inC)} {dict(kinds)}; not positive definite {nonpd}; outside the range {outside}; functions with a mirror {len(srcs)}, images {len(imgs)}, double mirrors in the census {dbl}')
d1152_pairs = {3926: 1152, 3844: 1177, 3757: 1202, 3821: 1244, 3734: 1269, 3711: 1329}
okd = True
for f_, g_ in d1152_pairs.items():
    c = C[f_]; m1, _ = mirror(c, 1); m2, _ = mirror(m1, 2); okd &= find(m2) == g_
report('3. the relation (M) term by term (incl. the other variable at negative indices); 528 variables, 144 mirrors in the census (72, 48, 24), 60 not positive definite, 324 outside; 131 functions, 136 images, 19 double mirrors; the six double mirrors of the class of d1152',
       okM and nv == 528 and len(inC) == 144 and kinds == {'(-q)': 72, '1/(-q) odd': 48, '1/(-q) 2': 24} and nonpd == 60 and outside == 324 and len(srcs) == 131 and len(imgs) == 136 and dbl == 19 and dbl_comm and okd)
# ---------------- 4. ball arithmetic
Afun = lambda u: np.pi**2/6 - spence(1 - np.exp(-u))
def zetas(hh, N): return [acb(1) if (hh*k) % N == 0 else acb(0, 2*arb.pi()*((hh*k) % N)/N).exp() for k in range(N)]
def logpoch(zs, N, t, M):
    lg = [acb(0)]; s = acb(0)
    for j in range(1, M + 1): s += (zs[j % N]*(arb(-t)*j).exp() + 1).log(); lg.append(s)
    return lg
def qp(zs, N, t, E): return zs[E % N]*(arb(-t)*E).exp()
def fvalue(c, hh, N, N2t, extra=0):
    """f at q = zeta e^{-t} for any sign-twist sum; the inner variable is n (as polynomials in the block index at a real point)."""
    t = N2t/N**2
    a, b, cc, d, e, s1, s2 = c['a'], c['b'], c['c'], c['d'], c['e'], c['s1'], c['s2']
    lam = min(np.linalg.eigvalsh([[a/2, b/2], [b/2, cc/2]]))
    Umax = math.sqrt((math.pi**2/3 + 3)/lam) + 0.5; K = int(Umax/(N*t)) + 4*N
    eps = lambda F_: 1 if F_ == '1/(-q)' else -1
    Ug = np.linspace(1e-9, Umax, 200)[:, None]; Vg = np.linspace(1e-9, Umax, 200)[None, :]
    Hm = (-(a*Ug*Ug + 2*b*Ug*Vg + cc*Vg*Vg)/2 + eps(c['f1'])*Afun(Ug) + eps(c['f2'])*Afun(Vg)).max()
    ctx.prec = int((max(Hm, 0) + 1)/N2t/math.log(2)) + 250 + extra
    zs = zetas(hh, N); lg = logpoch(zs, N, t, K + 4*N)
    fac = lambda F_, k: lg[k].exp() if F_ == '(-q)' else (-lg[k]).exp()
    co = [s2**n*qp(zs, N, t, (cc*n*n + e*n)//2)*fac(c['f2'], n) for n in range(K)] if (cc + e) % 2 == 0 else None
    if co is None: raise ValueError
    polys = [acb_poly([co[k*N + r] for k in range((K - r + N - 1)//N)]) for r in range(N)]
    f = acb(0)
    for m in range(K):
        rho = (arb(-t)*(b*m)).exp(); X = acb(rho**N); inner = acb(0)
        for r in range(N): inner += zs[(b*m*r) % N]*acb(rho**r)*polys[r](X)
        f += s1**m*qp(zs, N, t, (a*m*m + d*m)//2)*fac(c['f1'], m)*inner
    return f, zs
def pair_diff(i, var, j, fac_, hh, N, N2t):
    c = C[i]; mc, (sig2, ex) = mirror(c, var)
    f, zs = fvalue(c, hh, N, N2t); g, _ = fvalue(mc, hh, N, N2t)
    t = N2t/N**2; exq = ex                                  # q^{(alpha - delta)/2}: (alpha - delta) is even here
    assert exq.denominator == 1
    qk = qp(zs, N, t, int(exq)) if exq >= 0 else 1/qp(zs, N, t, -int(exq))
    return float(abs(f + sig2*qk*g).mid())/float(abs(f).mid()), f
t0 = time.time(); rng = {k: [1, 0] for k in kinds}; drop = 1e9
for (i, var, j, fac_) in inC:
    c = C[i]; of, oc = (c['f2'], c['c']) if var == 1 else (c['f1'], c['a'])
    kk = '(-q)' if of == '(-q)' else ('1/(-q) odd' if oc % 2 else '1/(-q) 2')
    r04, _ = pair_diff(i, var, j, fac_, 1, 2, 0.04); r02, _ = pair_diff(i, var, j, fac_, 1, 2, 0.02)
    rng[kk][0] = min(rng[kk][0], r02); rng[kk][1] = max(rng[kk][1], r02); drop = min(drop, r04/r02)
print(f'    at q = -e^(-t), N^2 t = 0.02: relative differences by kind { {k: (f"{v[0]:.1e}", f"{v[1]:.1e}") for k, v in rng.items()} }; smallest drop from 0.04 to 0.02: {drop:.0f} [{time.time() - t0:.0f} s]')
lo = min(v[0] for v in rng.values()); hi = max(v[1] for v in rng.values())
report('4. Theorems 190, 191 / M59 (a): all 144 pairs at q = -e^{-t}: at N^2 t = 0.02 the relative differences between 1e-12 and 1.3e-8, and they fall by more than 1000 from 0.04', lo > 5e-13 and hi < 1.4e-8 and drop > 1000)
def dmirror_diff(fid, gid, hh, N, N2t):
    c = C[fid]; f, zs = fvalue(c, hh, N, N2t, extra=200); g, _ = fvalue(C[gid], hh, N, N2t, extra=200)
    t = N2t/N**2; k = 2 - (c['d'] + c['e'])//2
    qk = qp(zs, N, t, k) if k >= 0 else 1/qp(zs, N, t, -k)
    return float(abs(f - 4*qk*g).mid())/float(abs(f).mid())
rows = []
for (fid, gid, hh, N) in ((3821, 1244, 1, 2), (3821, 1244, 1, 4), (3844, 1177, 1, 6), (3821, 1244, 1, 3)):
    rows.append([dmirror_diff(fid, gid, hh, N, x) for x in (0.04, 0.02, 0.01)])
for r_ in rows: print('    ' + ', '.join(f'{x:.1e}' for x in r_) + f'; N^2 t log at 0.01: {0.01*math.log(r_[2]):+.3f}')
tabS = ((5.3e-4, 1.4e-8, 7.4e-19), (6.2e-4, 1.6e-8, 8.7e-19), (3.0e-4, 8.9e-9, 4.5e-19), (1.9e5, 1.2e9, 3.2e16))
okS = all(abs(x - y) < 0.06*y for r_, tr in zip(rows, tabS) for x, y in zip(r_, tr))
report('   M59 (b): d3821 against 4q d1244 at -1 and i, d3844 against 4 d1177 at e(1/6), as in the table (within 6 %), N^2 t log -0.42; at e(1/3) the two differ by a factor 10^16', okS)
# (c) one variable
ctx.prec = 600; t = 0.0025; q = -arb(-t).exp()
def qa(E): return (arb(-t)*E).exp()*(-1 if E % 2 else 1)
s1 = acb(0); poch = arb(1); s2 = acb(0)
for h in range(2000):
    if h: poch *= 1 + qa(h)
    s1 += qa((3*h*h + h)//2)/poch; s2 += qa(h*h + 2*h)*poch
val = float(abs(s1 + 2*qa(1)*s2).mid())
report(f'   M59 (c): sum q^((3h^2+h)/2)/(-q)_h + 2q sum q^(h^2+2h)(-q)_h = {val:.1e} at q = -e^(-0.0025) (the addendum: 4.5e-20)', abs(val - 4.5e-20) < 0.1e-20)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
