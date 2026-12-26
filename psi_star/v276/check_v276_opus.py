# Independent check of addendum v276 (Claude Opus 5.5, 26 Dec 2026). Own code; nothing imported from
# verify_trivial_all_orders.py.
#  1. Lemma P376: c_k from the recursion of L Y = 1 (sympy, exact) against (a) the v33 definition
#     c_k = sum (2z)^n pi_k(n) at z = 1/5 and (b) the residue series sum -z^{-n-1} [t^k] tau_n at four z, |z| > 1/2;
#     c_k(1) = -1, 3, -57/2, 873/2; the constants A0, B0.
#  2. Lemma P377 (1): the elementary bounds on log(1 + e^{-u e^{i alpha}}) on a grid.
#  3. Lemma P377 (3): the quadratic margins q_L, q_R evaluated directly on a 0.05 degree grid of every block
#     (no monotonicity argument), the linear margins over a grid of a; and, independently of the chain of bounds,
#     the true leading exponent Re(e^{-i theta} G(w)) - 2 pi c rho cos(gamma) <= -kappa rho on each block.
#  4. Lemma P375 and Theorem 307 (3): the state integral e^{t/8} int H_a computed with my own Phi_b (product
#     formula, complex x), the shift identity with N = 2, and the truncation errors against c_K t^K.
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, quad, polylog, cos, sin, tan, re, im, inf, nstr, factorial
import sympy as sp, math, sys
I1 = mpc(0, 1)
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()

# ---------- 1. Lemma P376 ----------
z = sp.symbols('z'); K = 7
D = lambda f: sp.together(z*sp.diff(f, z))
def Dp1(f, j):
    for _ in range(j): f = sp.together(D(f) + f)
    return f
c = [1/(1 - 2*z)]
for k in range(1, K + 1):
    s = sum(sp.Rational((-1)**j + (-2)**j) / sp.factorial(j) * Dp1(c[k - j], j) for j in range(1, k + 1))
    c.append(sp.factor(sp.together(z*s/(1 - 2*z))))
c1vals = [sp.nsimplify(ck.subs(z, 1)) for ck in c[:4]]
rep('c_k(1) = -1, 3, -57/2, 873/2', c1vals == [-1, 3, sp.Rational(-57, 2), sp.Rational(873, 2)], str(c1vals))
# (a) v33 definition at z = 1/5: [t^k] of z^n q^{n(n+1)/2} (-q;q)_n, q = e^{-t}
t = sp.symbols('t')
mp.dps = 30
uu = sp.symbols('u'); LOGS = sp.series(sp.log(1 + sp.exp(-uu)), uu, 0, K + 2).removeO()
LC = [mpf(str(sp.N(LOGS.coeff(uu, m), 40))) for m in range(K + 2)]
def expser(a, K):  # exp of power series a (a[0] included)
    b = [mpf(0)]*(K + 1); b[0] = exp(a[0])
    for k in range(1, K + 1):
        b[k] = sum(m*a[m]*b[k - m] for m in range(1, k + 1))/k
    return b
def series_term(n, K, kind):
    # kind 'F': log of q^{n(n+1)/2}(-q;q)_n ; kind 'tau': log of q^{n^2+n}/(2(-q;q)_n), q = e^{-t}
    ps = [sum(mpf(j)**m for j in range(1, n + 1)) for m in range(K + 1)]
    L = [LC[m]*ps[m] for m in range(K + 1)]
    if kind == 'F':
        a = [mpf(0)]*(K + 1); a[0] = L[0]; 
        for m in range(1, K + 1): a[m] = L[m]
        a[1] += -mpf(n*(n + 1))/2
    else:
        a = [-x for x in L]; a[0] += -log(2); a[1] += -mpf(n*n + n)
    return expser(a, K)
z0 = mpf(1)/5
vF = [mpf(0)]*(K + 1)
for n in range(0, 200):
    tc = series_term(n, K, 'F')
    for k in range(K + 1): vF[k] += z0**n*tc[k]
err = max(abs(vF[k] - mpf(sp.Rational(c[k].subs(z, sp.Rational(1, 5))))) for k in range(K + 1))
rep('v33 definition = recursion of L Y = 1 at z = 1/5, k <= %d' % K, err < 1e-20, nstr(err, 3))
# (b) residue series at |z| > 1/2
for zz in [mpf('0.6'), exp(2*pi*I1*mpf('0.3')), mpf(1), mpc('-0.55', '0.3')]:
    acc = [mpc(0)]*(K + 1)
    for n in range(0, 700):
        tc = series_term(n, K, 'tau')
        for k in range(K + 1): acc[k] += -zz**(-n - 1)*tc[k]
    zs = sp.nsimplify(str(zz.real)) + sp.I*sp.nsimplify(str(zz.imag)) if isinstance(zz, mpc) else sp.nsimplify(str(zz))
    ex = [complex(sp.N(ck.subs(z, sp.N(zs, 40)), 30)) for ck in c]
    e = max(abs(acc[k] - mpc(ex[k]))/max(1, abs(ex[k])) for k in range(K + 1))
    rep('residue series = c_k at z = %s, k <= %d' % (nstr(zz, 4), K), e < 1e-12, nstr(e, 3))
lam = exp(mpf('0.3'))/(1 + exp(mpf('-0.3'))*cos(mpf('0.3')))
rep('lambda(0.3), A0, B0', abs(lam - mpf('0.7904')) < 1e-4 and abs(exp(mpf('0.3'))/(2*(1 - lam)) - 3.22) < 0.005
    and abs(1/(mpf('0.3')*(1 - lam)) - 15.91) < 0.01, '%s %s %s' % (nstr(lam, 6), nstr(exp(mpf('0.3'))/(2*(1 - lam)), 5), nstr(1/(mpf('0.3')*(1 - lam)), 5)))
# |c_k(z)| <= A0 k! B0^k on the unit circle (spot)
ok = True
for a in [0.01, 0.1, 0.3, 0.5, 0.9, 1.0]:
    zz = complex(math.cos(2*math.pi*a), math.sin(2*math.pi*a))
    for k in range(K + 1):
        ok &= abs(complex(c[k].subs(z, zz))) <= 3.22*math.factorial(k)*15.91**k
rep('|c_k| <= A0 k! B0^k (spot, k <= 7)', ok)

# ---------- 2. Lemma P377 (1) ----------
mp.dps = 20
def consts_alpha(al):
    A = abs(al)
    if A == 0: return 0., 0., 0., 1/math.sqrt(2)
    lam_ = math.log(1 - math.exp(-math.pi/2/math.tan(A)))
    tau_ = 0.5*math.sin(A)*math.exp(-math.pi/math.tan(A))
    M_ = 2*abs(lam_)*math.sin(A)/math.pi
    K_ = max(1/math.sqrt(2), 2*(math.log(2) - lam_)*math.sin(A)/math.pi)
    return lam_, tau_, M_, K_
import cmath
ok = True; worst = 1e9
for adeg in [x*0.5 for x in range(-178, 179)]:
    al = math.radians(adeg); lam_, tau_, M_, K_ = consts_alpha(al)
    for i in range(1, 4000):
        u = i*0.01
        v = cmath.log(1 + cmath.exp(-u*cmath.exp(1j*al)))
        if al <= 0: lo, hi = -tau_*u, 0.5*abs(math.sin(al))*u
        else: lo, hi = -0.5*math.sin(al)*u, tau_*u
        m = min(v.imag - lo, hi - v.imag, v.real - max(-M_*u, math.log(2) - K_*u), math.log(2) - v.real)
        worst = min(worst, m); ok &= m > -1e-12
rep('P377 (1) bounds on alpha in (-89, 89) deg, 0 < u < 40', ok, 'min slack %.2e' % worst)

# ---------- 3. Lemma P377 (3) ----------
L2 = math.log(2)
blocks = {  # name: (gamma, alpha_lo, alpha_hi, function 'J'/'JI', option for gamma>0 right half)
 'A-1': (47, -83, 31, 'JI', 'B'), 'A-2': (83, -60, 62, 'JI', 'B'),
 'BC-1': (-36, -76, -50, 'J', 'A'), 'BC-2': (-20, -84, -30, 'J', 'A'), 'BC-3': (0, -84, -2, 'J', 'A'),
 'B-4': (41, -84, 29, 'J', 'A'), 'C-4': (52, -84, 40, 'J', 'A'),
 'D-1': (10, -82, 6, 'J', 'B'), 'D-2': (80, -68, 58, 'J', 'B'), 'C5-5': (75, -65, 64, 'J', 'A')}
patches = {'A': (['A-1', 'A-2'], 1e-9, 0.11, 0.035), 'B': (['BC-1', 'BC-2', 'BC-3', 'B-4'], 0.10, 0.16, 0.019),
           'C': (['BC-1', 'BC-2', 'BC-3', 'C-4'], 0.15, 0.88, 0.034), 'D': (['D-1', 'D-2'], 0.85, 1.0, 0.120),
           'C5': (['C5-5'], 0.5, 0.5, 0.143)}
def quad_margins(g, al, opt):
    G = math.radians(g); lam_, tau_, M_, K_ = consts_alpha(al)
    iota_m = tau_ if al <= 0 else 0.5*math.sin(al)
    iota_p = tau_ if al >= 0 else 0.5*abs(math.sin(al))
    qL = math.sin(G - al) - iota_m*math.cos(G) - (M_*abs(math.sin(G)) if G < 0 else 0)
    if G <= 0: qR = 2*math.sin(G - al) - iota_p*math.cos(G)
    elif opt == 'A': qR = 2*math.sin(G - al) - iota_p*math.cos(G) - M_*math.sin(G)
    else: qR = 2*math.sin(G - al) - iota_p*math.cos(G) - K_*math.sin(G)
    return qL, qR
def lin_margins(g, a, fn, opt):
    G = math.radians(g); cp, cm = ((1 - a, a) if fn == 'J' else (-a, 1 + a))
    lL = 2*math.pi*cm*math.cos(G) - (L2*math.sin(G) if G >= 0 else 0)
    if G <= 0: lR = 2*math.pi*cp*math.cos(G) - L2*abs(math.sin(G))
    elif opt == 'A': lR = 2*math.pi*cp*math.cos(G)
    else: lR = 2*math.pi*cp*math.cos(G) + L2*math.sin(G)
    return lL, lR
for name, (g, lo, hi, fn, opt) in blocks.items():
    m = min(min(quad_margins(g, math.radians(lo + i*0.05), opt)) for i in range(int(round((hi - lo)/0.05)) + 1))
    rep('P377 (3) block %s: quadratic margins > 0 on the grid' % name, m > 0, 'min %.5f' % m)
for pn, (bl, alo, ahi, kap) in patches.items():
    m = min(min(lin_margins(blocks[b][0], alo + (ahi - alo)*i/200, blocks[b][3], blocks[b][4])) for b in bl for i in range(201))
    rep('P377 (3) patch %s: linear margins >= kappa = %.3f' % (pn, kap), m >= kap, 'min %.4f' % m)
# true leading exponent with the actual G (v15 section 1.1), divided by rho
def Gf(w):
    if re(w) <= 0: return -w**2/2 + polylog(2, -exp(w)) + pi**2/12
    return -w**2 - polylog(2, -exp(-w)) - pi**2/12
def true_margin(g, al, a, fn):
    G = math.radians(g); th = al + G - math.pi/2; cp, cm = ((1 - a, a) if fn == 'J' else (-a, 1 + a))
    m = 1e9
    for rho in [0.02, 0.1, 0.3, 0.6, 1, 1.5, 2, 3, 4, 6, 9, 13, 20, 30]:
        for sgn, cc in ((1, cp), (-1, cm)):
            w = sgn*rho*exp(I1*al)
            val = float(re(exp(-I1*th)*Gf(w))) - 2*math.pi*cc*rho*math.cos(G)
            m = min(m, -val/rho)
    return m
mp.dps = 15
for pn, (bl, alo, ahi, kap) in patches.items():
    m = 1e9
    for b in bl:
        g, lo, hi, fn, opt = blocks[b]
        for al in [lo + (hi - lo)*i/12 for i in range(13)]:
            for a in sorted(set([alo, ahi, (alo + ahi)/2])):
                m = min(m, true_margin(g, math.radians(al), a, fn))
    rep('true exponent on patch %s: <= -kappa rho (kappa = %.3f)' % (pn, kap), m >= kap, 'min decay rate %.4f' % m)

# ---------- 4. Lemma P375, Theorem 307 (3) ----------
mp.dps = 20
def qp(a, q, N=4000):
    r = mpc(1)
    for k in range(N):
        f = a*q**k; r *= 1 - f   # (a; q)_inf
        if abs(f) < mpf(10)**-22: break
    return r
# Phi_b(y) = (-q^{1/2} e^{2 pi b y}; q)_inf / (-p e^{2 pi y/b}; p^2)_inf for Im x > 0, and Phi_b = Phi_{1/b}
def Phi_b(y, x):
    # on Re(2 pi b y) > 0 the slowly converging product is avoided by inversion:
    # Phi_b(y) Phi_b(-y) = Phi_b(0)^2 e^{pi i y^2}
    if re(2*pi*sqrt(x)*y) > 0:
        return Phi_b0(mpc(0), x)**2*exp(pi*I1*y**2)/Phi_b0(-y, x)
    return Phi_b0(y, x)
def Phi_b0(y, x):
    if im(x) > 0:
        b = sqrt(x); q = exp(2*pi*I1*x); p = exp(-pi*I1/x)
        return qp(-exp(pi*I1*x)*exp(2*pi*b*y), q)/qp(-p*exp(2*pi*y/b), p**2)
    xt = 1/x; bt = sqrt(xt); q = exp(2*pi*I1*xt); p = exp(-pi*I1/xt)
    return qp(-exp(pi*I1*xt)*exp(2*pi*bt*y), q)/qp(-p*exp(2*pi*y/bt), p**2)
def state(a, x, gdeg, which='J', ND=0):
    t = -2*pi*I1*x; b = sqrt(x); C0 = exp(pi**2/(12*t) + t/24)/sqrt(2); zz = exp(2*pi*I1*a)
    e = exp(-I1*mp.radians(gdeg))
    def f(r):
        s = r*e - I1*ND
        v = I1*C0*exp(-pi*I1*a)*exp(t*s**2/2 + 2*pi*a*s)/Phi_b(b*s, x)
        v *= 1/(1 + exp(2*pi*s)) if which == 'J' else -exp(2*pi*s)/(1 + exp(2*pi*s))
        return v*e
    return exp(t/8)*quad(f, [-inf, -6, -2, 0, 2, 6, inf])
def tau(n, t):
    q = exp(-t); P = mpf(1)
    for j in range(1, n + 1): P *= 1 + q**j
    return q**(n*n + n)/(2*P)
# P375 shift identity: int over Gamma - i N equals z^N int H D_N (transformation law), so check
# I(Gamma) = sum_{n<N} -z^{-n-1} tau_n + I(Gamma - iN) directly
for (a, eps, g, which, X) in [(0.3, 30, 41, 'J', 5), (0.07, 40, 47, 'JI', 5), (0.9, -50, 10, 'J', 20), (0.12, -90, -20, 'J', 20)]:
    x = mpf(1)/X*exp(I1*mp.radians(eps)); t = -2*pi*I1*x; zz = exp(2*pi*I1*a); N = 2
    al = eps - g
    adm = (N - 0.5)*abs(t)*math.cos(math.radians(g)) < math.pi*math.cos(math.radians(al))
    lhs = state(a, x, g, which); rhs = sum(-zz**(-n - 1)*tau(n, t) for n in range(N)) + state(a, x, g, which, ND=N)
    rep('P375 shift identity N = 2, |x| = 1/%d, a = %s, eps = %d, gamma = %d, %s (admissible %s)' % (X, a, eps, g, which, adm),
        adm and abs(lhs - rhs) < 1e-12, nstr(abs(lhs - rhs), 3))
# Theorem 307 (3): truncation errors against c_K t^K at |t| = 0.08 and 0.04, complex directions in the patches.
# Criterion: r = err_K/|c_K t^K + c_{K+1} t^{K+1}| tends to 1 at the rate O(t^2): |r - 1| shrinks by a factor
# <= 0.4 when |t| is halved, or is below 0.01 (near z = 1 the coefficients grow fast, so one omitted term is not
# enough at |t| = 0.08).
cnum = [sp.lambdify(z, ck, 'mpmath') for ck in c]
def case307(args):
    a, eps, g, which = args[:4]
    Ts = args[4] if len(args) > 4 else ['0.08', '0.04']
    mp.dps = 20
    zz = exp(2*pi*I1*a); ratios = {}
    for T in [mpf(v) for v in Ts]:
        x = T/(2*pi)*exp(I1*mp.radians(eps)); t = -2*pi*I1*x
        Fv = state(a, x, g, which)
        for KK in [1, 2, 3]:
            errK = abs(Fv - sum(cnum[k](zz)*t**k for k in range(KK)))
            ratios.setdefault(KK, []).append(float(errK/abs(cnum[KK](zz)*t**KK + cnum[KK + 1](zz)*t**(KK + 1))))
    return args, ratios
from multiprocessing import Pool
# a = 1 near the edge of Patch D: c_k(1) = -1, 3, -57/2, 873/2, ... grow fast, so |t| = 0.02, 0.01 there
cases = [(0.3, 30, 41, 'J'), (0.5, 80, 52, 'J'), (0.07, 100, 83, 'JI'), (1.0, 120, 80, 'J', ['0.02', '0.01']), (0.9, -40, 10, 'J'), (0.12, -90, -20, 'J')]
with Pool(2) as pool:
    for args, ratios in pool.map(case307, cases):
        a, eps, g, which = args[:4]
        ok = all(abs(r[1] - 1) < 0.4*abs(r[0] - 1) or abs(r[1] - 1) < 0.01 for r in ratios.values())
        rep('Thm 307 (3) a = %s, eps = %d (gamma = %d, %s): err_K/|c_K t^K + c_K+1 t^K+1| -> 1' % (a, eps, g, which), ok,
            ' '.join('K=%d: %.4f/%.4f' % (k, r[0], r[1]) for k, r in ratios.items()))
print('all pass' if all(res) else '%d FAIL' % res.count(False))
