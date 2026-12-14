"""Independent check of docs/addendum-v209.md (Claude Opus).
Own code: the K0-series U_x, V_x built from lattice points with integer weights,
the matrices of Theorem 219 built from their definitions, exact Fourier coefficients.
Nothing imported from vector2.py."""
import numpy as np, math, cmath, sys, time
from fractions import Fraction as Fr
from scipy.special import k0
t0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(ok); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()

def pts(k, X0, Y0, step, Qmax):
    """lattice points X = X0 + step_X*n, Y = Y0 + step_Y*nu with weight w>0 and |Q| <= Qmax.
    Returns arrays X, Y, n, nu, 2w (integer), Q*16pp' (integer)."""
    p, pp = 2*k+2, 2*k+1
    sx, sy = step
    Bx = int(4*p*math.sqrt(Qmax) + 4*math.sqrt(p*pp*Qmax)) + sx + 2
    By = Bx
    n = np.arange(-(Bx//sx)-2, Bx//sx+3); nu = np.arange(-(By//sy)-2, By//sy+3)
    N, NU = np.meshgrid(n, nu, indexing='ij')
    X = X0 + sx*N; Y = Y0 + sy*NU
    aX, aY = np.abs(X), np.abs(Y)
    w2 = 2*(pp*aX > p*aY) + (pp*aX == p*aY) + 2*(aX < aY) + (aX == aY)
    Q16 = pp*X*X - p*Y*Y
    m = (w2 > 0) & (np.abs(Q16) <= Qmax*16*p*pp)
    return X[m], Y[m], N[m], NU[m], w2[m], Q16[m]

def series(k, cls, kind, tau, Qmax=12.0):
    """U (kind='U', with sign (-1)^{n+nu}) or V for class cls = ('e', alpha, beta) or ('o', j, l)."""
    p, pp = 2*k+2, 2*k+1
    if cls[0] == 'e':
        X0, Y0, st = 2*cls[1], 2*cls[2], (4*p, 4*pp)
    else:
        X0, Y0, st = cls[1], cls[2], (4*p, 4*pp)
    X, Y, n, nu, w2, Q16 = pts(k, X0, Y0, st, Qmax)
    u, v = tau.real, tau.imag
    Q = Q16/(16*p*pp)
    s = np.where((n+nu) % 2 == 0, 1.0, -1.0) if kind == 'U' else 1.0
    return math.sqrt(v)*np.sum(0.5*w2*s*k0(2*np.pi*np.abs(Q)*v)*np.exp(2j*np.pi*Q*u))

def coeffs(k, cls, kind, Qmax):
    """exact Fourier coefficients: dict 16pp'Q -> 2*c (integer)."""
    p, pp = 2*k+2, 2*k+1
    if cls[0] == 'e': X0, Y0 = 2*cls[1], 2*cls[2]
    else: X0, Y0 = cls[1], cls[2]
    X, Y, n, nu, w2, Q16 = pts(k, X0, Y0, (4*p, 4*pp), Qmax)
    s = np.ones_like(w2) if kind == 'V' else 1 - 2*((n + nu) % 2)
    keys, inv = np.unique(Q16, return_inverse=True)
    acc = np.zeros(len(keys), dtype=np.int64); np.add.at(acc, inv, s*w2)
    return {int(q): int(c) for q, c in zip(keys, acc) if c}

e = lambda x: cmath.exp(2j*math.pi*x)
taus = [0.3+0.9j, -0.4+1.1j, 0.15+1.05j]

# ---------- Part 1: Lemma P237 (a) symmetries, (b) T-law, (d) S-law (all classes, also beta even)
for k in (1, 2):
    p, pp = 2*k+2, 2*k+1
    err_a = err_b = err_d = 0.0
    for tau in taus[:2]:
        # (a): odd classes: V periodic and even, U antiperiodic and even; even class likewise
        for (j, l) in [(1, 1), (3, 1), (1, 3)]:
            if l >= 4*pp: continue
            Vy = series(k, ('o', j, l), 'V', tau); Uy = series(k, ('o', j, l), 'U', tau)
            err_a = max(err_a, abs(series(k, ('o', -j, l), 'V', tau) - Vy), abs(series(k, ('o', j, -l), 'U', tau) - Uy),
                        abs(series(k, ('o', j + 4*p, l), 'U', tau) + Uy), abs(series(k, ('o', j, l + 4*pp), 'V', tau) - Vy))
            # (b)
            Qy = Fr(j*j, 16*p) - Fr(l*l, 16*pp)
            err_b = max(err_b, abs(series(k, ('o', j, l), 'V', tau + 1) - e(Qy)*Uy),
                        abs(series(k, ('o', j, l), 'U', tau + 1) - e(Qy)*Vy))
        # U for even classes (Uhat_a = e(-B(a,b)) Phi_{a,b}; U = sum with sign) : T-law and S-law
        # S-law for even class a not in Z^2, any alpha, beta (Remark after P237)
        for (al, be) in [(1, 1), (2, 1), (0, 1), (3, 2), (1, 0), (p-1, 2*pp-1)]:
            Ua = series(k, ('e', al, be), 'U', tau)
            Qa = Fr(al*al, 4*p) - Fr(be*be, 4*pp)
            err_b = max(err_b, abs(series(k, ('e', al, be), 'U', tau + 1) - e(Qa)*Ua))
            lhs = series(k, ('e', al, be), 'U', -1/tau)
            rhs = 0
            for jj in range(1, 4*p, 2):
                for ll in range(1, 4*pp, 2):
                    B = Fr(al*jj, 4*p) - Fr(be*ll, 4*pp)
                    rhs += e(B)*series(k, ('o', jj, ll), 'V', tau)
            rhs /= math.sqrt(4*p*pp)
            err_d = max(err_d, abs(lhs - rhs))
        # S-law for odd classes
        for (j, l) in [(1, 1), (3, 5 if k == 2 else 1)]:
            lhs = series(k, ('o', j, l), 'U', -1/tau)
            rhs = 0
            for jj in range(1, 4*p, 2):
                for ll in range(1, 4*pp, 2):
                    B = Fr(j*jj, 8*p) - Fr(l*ll, 8*pp)
                    rhs += e(B)*series(k, ('o', jj, ll), 'U', tau)
            rhs /= math.sqrt(4*p*pp)
            err_d = max(err_d, abs(lhs - rhs))
    report(f'P237 (a) symmetries, k={k}', err_a < 1e-12, f'{err_a:.1e}')
    report(f'P237 (b) tau->tau+1, k={k}', err_b < 1e-12, f'{err_b:.1e}')
    report(f'P237 (d) tau->-1/tau over all 4pp\' odd classes (also beta even), k={k}', err_d < 1e-12, f'{err_d:.1e}')

# ---------- Part 2: the matrices of Theorem 219, exact identities (floating, k <= 6)
def mats(k):
    p, pp = 2*k+2, 2*k+1
    J = list(range(1, 2*p, 2)); L = list(range(1, 2*k, 2))
    C1 = np.array([[math.cos(math.pi*a*j/(2*p)) for j in J] for a in range(p)])
    C2 = np.array([[math.cos(math.pi*b*l/(2*pp)) for l in L] for b in L])
    K1 = np.array([[math.cos(math.pi*j*jj/(4*p)) for jj in J] for j in J])
    sig = lambda l, ll: (-1)**((pp-l)//2 + (ll-1)//2)
    K2 = np.array([[math.cos(math.pi*l*ll/(4*pp)) - sig(l, ll)*math.sin(math.pi*l*ll/(4*pp)) for ll in L] for l in L])
    eps = np.array([0.5] + [1.0]*(p-1))
    C = 2/math.sqrt(p*pp)*np.kron(C1, C2)
    Ci = 4/math.sqrt(p*pp)*np.kron(C1.T @ np.diag(eps), C2)
    K = 2/math.sqrt(p*pp)*np.kron(K1, K2)
    return C1, C2, K1, K2, C, Ci, K, J, L
for k in range(1, 7):
    p, pp = 2*k+2, 2*k+1
    C1, C2, K1, K2, C, Ci, K, J, L = mats(k)
    d1 = np.abs(C1 @ C1.T - (p/2)*np.diag([2]+[1]*(p-1))).max()
    d2 = np.abs(C2 @ C2 - (pp/4)*np.eye(k)).max()
    d3 = np.abs(K1 @ K1 - (p/2)*np.eye(p)).max()
    d4 = np.abs(K2 - K2.T).max()
    d5 = np.abs(C @ Ci - np.eye(p*k)).max()
    d6 = np.abs(K @ K - np.eye(p*k)).max()
    report(f'Thm 219 (b),(c) matrices k={k}: C1C1^T, C2^2, K1^2, K2 sym, C C^-1, K^2', max(d1, d2, d3, d4, d5, d6) < 1e-12,
           f'{max(d1,d2,d3,d4,d5,d6):.1e}')

# ---------- Part 3: Theorem 219 (a)-(d) on the functions
def blocks(k, tau):
    p, pp = 2*k+2, 2*k+1
    L = list(range(1, 2*k, 2)); J = list(range(1, 2*p, 2))
    u = np.array([series(k, ('e', a, b), 'U', tau) for a in range(p) for b in L])
    vv = np.array([series(k, ('o', j, l), 'V', tau) - series(k, ('o', j, 2*pp-l), 'V', tau) for j in J for l in L])
    ww = np.array([series(k, ('o', j, l), 'U', tau) - (-1)**((pp-l)//2)*series(k, ('o', j, 2*pp-l), 'U', tau) for j in J for l in L])
    return u, vv, ww
for k in (1, 2, 3):
    p, pp = 2*k+2, 2*k+1
    C1, C2, K1, K2, C, Ci, K, J, L = mats(k)
    eS = eT = 0.0; mx = 0
    for tau in taus[:2]:
        u, vv, ww = blocks(k, tau)
        u2, vv2, ww2 = blocks(k, -1/tau)
        mx = max(mx, np.abs(u).max(), np.abs(vv).max(), np.abs(ww).max())
        eS = max(eS, np.abs(u2 - C @ vv).max(), np.abs(vv2 - Ci @ u).max(), np.abs(ww2 - K @ ww).max())
        u3, vv3, ww3 = blocks(k, tau + 1)
        fu = np.array([e(Fr(a*a, 4*p) - Fr(b*b, 4*pp)) for a in range(p) for b in L])
        fv = np.array([e(Fr(j*j, 16*p) - Fr(l*l, 16*pp)) for j in J for l in L])
        eT = max(eT, np.abs(u3 - fu*u).max(), np.abs(vv3 - fv*ww).max(), np.abs(ww3 - fv*vv).max())
    report(f'Thm 219 (a),(b),(c) S-law on the blocks, k={k} (functions up to {mx:.2f})', eS < 1e-12, f'{eS:.1e}')
    report(f'Thm 219 (d) T-law on the blocks, k={k}', eT < 1e-12, f'{eT:.1e}')

# ---------- Part 4: P237 (c): no edge p'|X| = p|Y| for odd classes and for even classes with beta odd, alpha<=p-1;
#            Thm 219 (e) frequencies; P237 (e) hypotheses of the criterion (exact)
for k in range(1, 9):
    p, pp = 2*k+2, 2*k+1
    M = 4*k+3
    g = ((2*p-1, 2*pp), (2*p, 2*pp+1))
    assert g == ((M, M-1), (M+1, M))
    ok = True
    def crit(x, shifts):
        xs = (-x[0], x[1])
        gx = (g[0][0]*x[0] + g[0][1]*x[1], g[1][0]*x[0] + g[1][1]*x[1])
        gxs = (g[0][0]*xs[0] + g[0][1]*xs[1], g[1][0]*xs[0] + g[1][1]*xs[1])
        c = all((gx[i] - xs[i]).denominator == 1 for i in range(2)) and all((gxs[i] - x[i]).denominator == 1 for i in range(2))
        for mu in shifts:
            B1 = 2*p*x[0]*mu[0] - 2*pp*x[1]*mu[1]; B2 = 2*p*xs[0]*mu[0] - 2*pp*xs[1]*mu[1]
            c = c and B1.denominator == 1 and B2.denominator == 1
        c = c and x != (0, 0) and (x[0]+x[1]).denominator != 1 and (x[0]-x[1]).denominator != 1
        return c
    # second argument b: gamma b == b*, gamma b* == b
    b = (Fr(1, 4*p), Fr(1, 4*pp)); bs = (-b[0], b[1])
    gb = (g[0][0]*b[0]+g[0][1]*b[1], g[1][0]*b[0]+g[1][1]*b[1]); gbs = (g[0][0]*bs[0]+g[0][1]*bs[1], g[1][0]*bs[0]+g[1][1]*bs[1])
    ok &= all((gb[i]-bs[i]).denominator == 1 and (gbs[i]-b[i]).denominator == 1 for i in range(2))
    for a in range(p):
        for be in range(1, 2*k, 2):
            ok &= crit((Fr(a, 2*p), Fr(be, 2*pp)), [(1, 1)])
    for j in range(1, 2*p, 2):
        for l in range(1, 2*pp, 2):
            ok &= crit((Fr(j, 4*p), Fr(l, 4*pp)), [(1, 1), (0, 0)])
    # edges and frequencies
    for j in range(1, 4*p, 2):
        for l in range(1, 4*pp, 2):
            X, Y, n, nu, w2, Q16 = pts(k, j, l, (4*p, 4*pp), 6)
            ok &= not np.any(pp*np.abs(X) == p*np.abs(Y)) and np.all(Q16 % 2 == 1)
    for a in range(p):
        for be in range(1, 2*k, 2):
            X, Y, n, nu, w2, Q16 = pts(k, 2*a, 2*be, (4*p, 4*pp), 6)
            ok &= not np.any(pp*np.abs(X) == p*np.abs(Y)) and np.all(Q16 % 4 == 0)
            if (a - be) % 2: ok &= not np.any(np.abs(X) == np.abs(Y))
    report(f'P237 (c),(e), Thm 219 (e): edges, parities of 16pp\'Q, hypotheses of the criterion, k={k}', bool(ok))

# ---------- Part 5: Cor 72 (b) / M84 (a): non-vanishing and rank of the 6k(k+1) functions, exact mod a prime
PR = 1000003
def rank_mod(Mx, P=PR):
    M = [[x % P for x in row] for row in Mx]; r = 0; rows = len(M); cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c]), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]; inv = pow(M[r][c], P-2, P)
        M[r] = [x*inv % P for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(x - f*y) % P for x, y in zip(M[i], M[r])]
        r += 1
    return r
def addc(d1, d2, s):
    d = dict(d1)
    for q, c in d2.items(): d[q] = d.get(q, 0) + s*c
    return {q: c for q, c in d.items() if c}
for k in range(1, 5):
    p, pp = 2*k+2, 2*k+1
    L = list(range(1, 2*k, 2)); J = list(range(1, 2*p, 2))
    Qm = 4
    fs = []
    for a in range(p):
        for be in L: fs.append(coeffs(k, ('e', a, be), 'U', Qm))
    nz = all(len(f) > 0 for f in fs)
    for j in J:
        for l in L: fs.append(addc(coeffs(k, ('o', j, l), 'V', Qm), coeffs(k, ('o', j, 2*pp-l), 'V', Qm), -1))
    for j in J:
        for l in L: fs.append(addc(coeffs(k, ('o', j, l), 'U', Qm), coeffs(k, ('o', j, 2*pp-l), 'U', Qm), -(-1)**((pp-l)//2)))
    nz2 = all(len(f) > 0 for f in fs)
    keys = sorted(set().union(*fs))
    r = rank_mod([[f.get(q, 0) for q in keys] for f in fs])
    report(f'Cor 72 (b), M84 (a): k={k}, no u vanishes ({nz}), no component vanishes, rank {r} = 6k(k+1) = {6*k*(k+1)}', nz and nz2 and r == 6*k*(k+1))
# k = 5: non-vanishing of the u only
k = 5; p, pp = 12, 11
report('Cor 72 (b): k=5, no u_{alpha,beta} vanishes (|Q|<=4)', all(len(coeffs(5, ('e', a, b), 'U', 4)) > 0 for a in range(p) for b in range(1, 10, 2)))

# ---------- Part 6: M84 (b), k = 1: u_(1,1), u_(3,1) against Cohen's T(n); u_(2,1) carries T(n) at n/6
N = 60
def sigma_coeffs(N):
    # sigma(q) = sum q^{n(n+1)/2}/(-q;q)_n ; sigma*(q) = 2 sum (-1)^n q^{n^2}/(q;q^2)_n
    from flint import fmpz_poly
    def trunc(P): return fmpz_poly(P.coeffs()[:N])
    s = fmpz_poly([0]*N); s = fmpz_poly([1])
    tot = fmpz_poly([0])
    n = 0; den_inv = fmpz_poly([1])
    while n*(n+1)//2 < N:
        tot += trunc(fmpz_poly([0]*(n*(n+1)//2) + [1]) * den_inv)
        n += 1
        # multiply den_inv by 1/(1+q^n)
        inv = fmpz_poly([((-1)**(i//n) if i % n == 0 else 0) for i in range(N)])
        den_inv = trunc(den_inv*inv)
    c1 = [int(x) for x in tot.coeffs()] + [0]*N
    tot = fmpz_poly([0]); n = 0; den_inv = fmpz_poly([1])
    while n*n < N:
        tot += trunc(fmpz_poly([0]*(n*n) + [2*(-1)**n]) * den_inv)
        n += 1
        e2 = 2*n - 1
        inv = fmpz_poly([1 if i % e2 == 0 else 0 for i in range(N)])
        den_inv = trunc(den_inv*inv)
    c2 = [int(x) for x in tot.coeffs()] + [0]*N
    return c1[:N], c2[:N]
sg, sgs = sigma_coeffs(N)
def T(n):
    if n > 0: return sg[(n-1)//24]
    return sgs[(1-n)//24]   # n = 1 - 24 m, |n| = 24 m - 1 -> q^{-1/24} q^m
k = 1; p, pp = 4, 3
ok = True; cnt = 0
for (a, res) in [(1, 1), (3, 25)]:
    c = coeffs(1, ('e', a, 1), 'U', 20)   # key 16*12*Q = 192 Q ; frequency -n/48 -> key -4n
    for n in range(-959, 961):
        if n % 24 != 1: continue
        if abs(n)/48 > 20: continue
        chi = 1 if n % 96 in (1, 25) else -1
        expect = chi*T(n) if n % 48 == res else 0    # 2*c = chi*T(n)
        ok &= c.get(-4*n, 0) == expect; cnt += 1 if n % 48 == res else 0
    ok &= all((-q) % 4 == 0 and ((-q)//4) % 48 == res for q in c)
c = coeffs(1, ('e', 2, 1), 'U', 20)
for n in range(-479, 481):
    if n % 24 != 1 or abs(n)/6 > 20: continue
    ok &= c.get(32*n, 0) == 2*T(n)
report(f'M84 (b): k=1, u_(1,1), u_(3,1) have +-T(n)/2 at -n/48, u_(2,1) has T(n) at n/6 ({cnt} coefficients)', bool(ok))

# ---------- Part 7: Theorem 220 spot check at x0 = 0, 1/2, 1/3 (k = 1): fit a0 + a1 h + a2 h^2 from above and from below
# The term x^{-1} W F(-1/x) is exponentially small only when Im(-1/x)*(smallest |frequency| = 1/192) is large,
# so the points are at |h| ~ 0.001-0.002 and the coefficients are needed up to |Q| ~ 60000.
def halves_np(qs, cs, scale, x):
    m = qs/scale
    if x.imag > 0: sel = m > 0; sg = 1.0
    else: sel = m < 0; sg = -1.0
    return sg*np.sum(0.5*cs[sel]*np.exp(2j*np.pi*m[sel]*x))
k = 1; p, pp = 4, 3
QM = 60000
def arr(d): 
    ks = np.array(sorted(d)); return ks.astype(float), np.array([d[q] for q in sorted(d)], dtype=float)
g_list = {'u_(2,1)': coeffs(1, ('e', 2, 1), 'U', QM), 'u_(1,1)': coeffs(1, ('e', 1, 1), 'U', QM)}
vw = addc(coeffs(1, ('o', 1, 1), 'V', QM), coeffs(1, ('o', 1, 5), 'V', QM), -1)
ww = addc(coeffs(1, ('o', 1, 1), 'U', QM), coeffs(1, ('o', 1, 5), 'U', QM), -(-1)**((pp-1)//2))
g_list['v_(1,1)+w_(1,1)'] = addc(vw, ww, 1)
g_list['v_(3,1)-w_(3,1)'] = addc(addc(coeffs(1, ('o', 3, 1), 'V', QM), coeffs(1, ('o', 3, 5), 'V', QM), -1),
                                 addc(coeffs(1, ('o', 3, 1), 'U', QM), coeffs(1, ('o', 3, 5), 'U', QM), -(-1)**((pp-1)//2)), -1)
res = []
for name, cf in g_list.items():
    qs, cs = arr(cf)
    for x0, den in ((0.0, 1), (0.5, 2), (1/3, 3)):
        diffs = []
        for r0 in ((0.0024, 0.0012, 0.0006) if den == 1 else (0.0005, 0.00035, 0.00025) if den == 2 else (0.0002, 0.00014, 0.0001)):
            hs = [r0*f*np.exp(1j*th) for f, th in ((1, 1.25), (1.3, 1.57), (1.15, 1.9), (1.45, 1.4), (1.2, 1.7))]
            up = [halves_np(qs, cs, 192, x0 + h) for h in hs]
            dn = [halves_np(qs, cs, 192, x0 - h) for h in hs]
            Hu = np.array([[h**i for i in range(3)] for h in hs]); Hd = np.array([[(-h)**i for i in range(3)] for h in hs])
            cu = np.linalg.lstsq(Hu, up, rcond=None)[0]; cd = np.linalg.lstsq(Hd, dn, rcond=None)[0]
            diffs.append(abs(cu[0]-cd[0]))
        res.append((name, x0, cu[0], cd[0], diffs))
ok = True
for name, x0, a, b, d in res:
    print('    %-16s x0=%.3f  limit above %.5f%+.5fi, below %.5f%+.5fi; |diff| at three decreasing radii: %s' % (name, x0, a.real, a.imag, b.real, b.imag, ', '.join('%.1e' % t for t in d)))
    ok &= d[2] < 0.75*d[0] and d[2] < 2e-3*max(1, abs(a))
report('Thm 220 spot check: the limits from above and below agree at x0 = 0, 1/2, 1/3 and the gap shrinks with the radius (k=1, four functions)', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-t0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
