"""Independent check of docs/addendum-v211.md (Claude Opus).
Own code; nothing from minus.py. The recipe for the b_j (and a_j) and the Bessel terms are my own code from
psi_star/v190/check_v190.py (executed from its source; checked there against v190 and v45).
Parts:
  1  Lemma P244 (b): the product on Im u = t/2 near the saddle against the Laplace integral cut at s = 1
  2  Lemma P245: the real axis (b), the angles (c), the inequality (d) on a grid, (e)
  3  Lemma P246 (a), (b): b_i(0); the Laplace integral of the Borel sum (from the b_j) against g_i
  4  Lemma P247 (a): the growth of the b_j and of the Borel coefficients
  5  Theorems 222, 223: the arc integral W*(n) by quadrature against W_{J'}(n), and OE(n) against both cut series
"""
import sys, time, math, io, contextlib, ast
import mpmath as mp
import numpy as np
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
mp.mp.dps = 30
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2; LAM = mp.sqrt(15); x0 = -mp.pi/6
Phi_i = lambda u: -u**2/2 + mp.polylog(2, 1j*mp.expj(u))/2
f_i = lambda u: A1 - Phi_i(u)
def y(w): return w/(1 - w)
NN = 120
def rhohat(z, s):
    tot = mp.fsum((y(z*mp.expj(s/(mp.pi*n))) + y(z*mp.expj(-s/(mp.pi*n))))/(2*mp.pi**2*n*n) for n in range(1, NN+1))
    return tot + y(z)/mp.pi**2*mp.polygamma(1, NN+1) - s*s*mp.polylog(-2, z)/(2*mp.pi**4)*mp.polygamma(3, NN+1)/6
def logprod_inv(z, tau):
    Q = mp.exp(-2*tau); s = 0; m = 1; zm = z; Qm = Q
    while True:
        term = zm/(m*(1 - Qm)); s += term
        if abs(zm) < mp.mpf(10)**-25 and m > 10: return s
        m += 1; zm *= z; Qm *= Q

# ---------------------------------------------------------------- 1
print('Part 1. Lemma P244 (b)')
rows = []; ok = True
for t in (mp.mpf('0.08'), mp.mpf('0.05'), mp.mpf('0.03')):
    for sg in (0, 1, -1, 3):
        tau = t*(1 + 1j*sg); kap = mp.re(1/tau)
        for ure in (x0, x0 + 0.3):
            u = ure + 1j*t/2; z = 1j*mp.expj(u)
            exact = logprod_inv(z, tau) - mp.polylog(2, z)/(2*tau) + mp.log(1 - z)/2     # log of the bracket
            cut = mp.quad(lambda s: mp.exp(-s/tau)*rhohat(z, s), [0, 0.25, 0.5, 1])
            d = abs(exact - cut)
            rows.append((t, sg, d/mp.exp(-kap)))
            ok &= d <= 8*mp.exp(-kap)*1.5      # eta_2 <= 8 e^{-kappa} in the proof; exp of it changes little
mx = max(r[2] for r in rows)
report(f'P244 (b): |log(bracket) - int_0^1 e^(-s/tau) rho-hat_i| <= {mp.nstr(mx, 3)} e^(-kappa) on Im u = t/2 (t = 0.08, 0.05, 0.03; sigma = -1, 0, 1, 3; two u)', ok)
# the singular points of rho-hat_i: s = +-pi n (2 pi k - arg z) ; nearest for u in U: pi (pi/3 - 1/2) = 1.7 > 1
report('P244 (a): the nearest singular point pi*(pi/3 - 1/2) = %.3f > 1' % float(mp.pi*(mp.pi/3 - 0.5)), mp.pi*(mp.pi/3 - 0.5) > 1)

# ---------------------------------------------------------------- 2
print('Part 2. Lemma P245')
ok = abs(Phi_i(x0) - A1) < 1e-25 and abs(mp.diff(Phi_i, x0)) < 1e-20 and abs(mp.diff(Phi_i, x0, 2) + mp.sqrt(3)/2*mp.expj(mp.pi/6)) < 1e-18
report('P245: Phi_i(x0) = A1, Phi_i\'(x0) = 0, Phi_i\'\'(x0) = -(sqrt3/2) e^{i pi/6}', ok)
up = (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/12)
# u'(0) from the local inverse: s(u) = (u - x0)(2 g)^{1/2}, g = f_i/(u-x0)^2 -> s'(x0) = (sqrt3/2)^{1/2} e^{i pi/12}
report('P245 (a): u\'(0) = 1/s\'(x0) = (2/sqrt3)^{1/2} e^{-i pi/12}', abs(1/(mp.sqrt(2*(mp.sqrt(3)/4)*mp.expj(mp.pi/6))) - up) < 1e-25)
xs = np.linspace(-np.pi/2 + 1e-3, 7*np.pi/6 - 1e-3, 401)
vals = [f_i(mp.mpf(x)) for x in xs]
ok = all(abs(v - (mp.mpf(3)/8*(x - x0)**2 + 0.5j*(V - mp.clsin(2, x + mp.pi/2)))) < 1e-20 for x, v in zip(xs, vals))
ok &= all(mp.re(v) >= 0 and mp.im(v) >= -1e-25 for v in vals)
left = [v for x, v in zip(xs, vals) if x < x0]; right = [v for x, v in zip(xs, vals) if x > x0]
ok &= all(mp.re(a) > mp.re(b) and mp.im(a) > mp.im(b) for a, b in zip(left, left[1:]))
ok &= all(mp.re(a) < mp.re(b) and mp.im(a) < mp.im(b) for a, b in zip(right, right[1:]))
qq = [mp.im(f_i(x0 + h))/mp.re(f_i(x0 + h)) for h in (1e-3, -1e-3)]
ok &= all(abs(q - 1/mp.sqrt(3)) < 1e-3 for q in qq)
report('P245 (b): A1 - Phi_i(x) = (3/8)(x-x0)^2 + (i/2)(V - Cl2(x + pi/2)) on (-pi/2, 7pi/6), both parts increase with |x - x0|, Im/Re -> 1/sqrt3', ok)
# (c): the angles for small sigma_1
for s1 in (mp.mpf('0.05'), mp.mpf('0.01')):
    def bis(a_, b_):      # |f_i| - s1 changes sign on [a_, b_]; |f_i| increases with |x - x0|
        for _ in range(100):
            m_ = (a_ + b_)/2
            if (abs(f_i(m_)) - s1)*(abs(f_i(a_)) - s1) > 0: a_ = m_
            else: b_ = m_
        return (a_ + b_)/2
    xp = bis(x0, x0 + 1); xm = bis(x0, x0 - 1)
    ap, am = mp.arg(f_i(xp)), mp.arg(f_i(xm))
    print(f'    sigma_1 = {s1}: x- = {mp.nstr(xm, 7)}, x+ = {mp.nstr(xp, 7)}, 2alpha- = {mp.nstr(am, 4)}, 2alpha+ = {mp.nstr(ap, 4)}')
    report(f'P245 (c): sigma_1 = {s1}: 0 < 2 alpha^+- <= pi/5', 0 < ap <= mp.pi/5 and 0 < am <= mp.pi/5)
# (d): cos(2a - th)/cos(th) >= 0.8 for 0 <= th <= arctan(lambda), 0 <= a <= pi/10 (both cases)
mn = min(math.cos(2*a - th)/math.cos(th) for a in np.linspace(0, math.pi/10, 201) for th in np.linspace(0, math.atan(math.sqrt(15)), 401))
report(f'P245 (d): min cos(2 alpha - theta)/cos(theta) over 0 <= alpha <= pi/10, 0 <= theta <= arctan(lambda) = {mn:.4f} >= 0.8', mn >= 0.8)
# (e): Re Phi_i(x) <= -(3/8)(x - x0)^2 and Im Phi_i(x) <= V/2 for all real x (grid on [-20, 20])
ok = True
for x in np.linspace(-20, 20, 2001):
    P = Phi_i(mp.mpf(x)); ok &= mp.re(P) <= -mp.mpf(3)/8*(x - x0)**2 + 1e-20 and mp.im(P) <= V/2 + 1e-20
report('P245 (e): Re Phi_i(x) <= -(3/8)(x - x0)^2, Im Phi_i(x) <= V/2 on a grid of [-20, 20]', ok)

# ---------------------------------------------------------------- 3, 4
print('Part 3, 4. Lemmas P246, P247')
src = open('../v190/check_v190.py').read()
ns = {'__name__': 'v190', '__file__': '../v190/check_v190.py'}
with contextlib.redirect_stdout(io.StringIO()):
    exec('\n'.join(src.split('\n')[:122]).replace('JM = 20', 'JM = 26'), ns)
for name in ('bess_series', 'oe_series'):
    node = [n for n in ast.parse(src).body if isinstance(n, ast.FunctionDef) and n.name == name][0]
    exec(ast.get_source_segment(src, node), ns)
mp.mp.dps = 40
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2; x0 = -mp.pi/6
bj = [mp.mpc(x.c()) for x in ns['b']]
bi0 = mp.sqrt(2)*mp.expj(-mp.pi/12)*mp.expj(mp.pi/6)*(2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/12)
report('P246 (a): b_i(0) Gamma(1/2)/(2 pi)^{1/2} = (2/sqrt3)^{1/2}', abs(bi0*mp.gamma(0.5)/mp.sqrt(2*mp.pi) - (2/mp.sqrt(3))**0.5) < 1e-25)
JB = len(bj)
e8 = [(-mp.mpf(1)/8)**m/mp.factorial(m) for m in range(JB)]
Bi = [mp.sqrt(2*mp.pi)*(2/mp.sqrt(3))**0.5*mp.fsum(bj[i]*e8[j - i] for i in range(j + 1))/mp.gamma(j + 0.5) for j in range(JB)]
ratios = [abs(Bi[j]/Bi[j-2])**0.5 for j in range(4, JB)]
print('    root ratios |B_j/B_{j-2}|^{1/2}: ' + ', '.join(mp.nstr(r, 3) for r in ratios[::3]))
rate = [abs(bj[j])/(mp.factorial(j)*mp.mpf('0.28')**-j) for j in range(JB)]
report(f'P247 (a): Borel coefficient B_0 = b_i(0); root ratios of the B_j <= {mp.nstr(max(ratios), 3)}; |b_j| 0.28^j/j! <= {mp.nstr(max(rate), 3)} (j <= {JB-1})',
       abs(Bi[0] - bi0) < 1e-25 and max(rate) < 3)
def g_i(tau):
    with mp.workdps(30 + int(0.5/mp.re(tau)/2.3)):
        tau = mp.mpc(tau); Q = mp.exp(-2*tau); s = 0; term = mp.mpc(1); n = 0
        while True:
            s += term
            if n > 5 and abs(term) < mp.mpf(10)**-25*abs(s): return +s
            n += 1; term = term*1j*mp.exp(-tau*n)/(1 - Q**n)
rows = []; ok = True
for s1 in (mp.mpf('0.2'), mp.mpf('0.05')):
    k0 = {mp.mpf('0.2'): mp.mpf('0.15709'), mp.mpf('0.05'): None}[s1]
    for tau in (mp.mpf('0.03'), mp.mpf('0.02'), mp.mpc('0.02', '0.02'), mp.mpc('0.015', '0.03'), mp.mpc('0.01', '0.03')):
        bs = lambda sg: mp.fsum(Bi[j]*sg**j for j in range(JB))
        lap = mp.quad(lambda sg: mp.exp(-sg/tau)*sg**-0.5*bs(sg), [0, s1/8, s1])
        lhs = g_i(tau)*mp.sqrt(2*mp.pi*tau)*mp.exp(-tau/8)*mp.exp(-A1/tau)
        kap = mp.re(1/tau)
        gain = mp.exp(-(k0 if k0 is not None else 0.8*s1)*kap)
        rows.append((s1, tau, abs(lhs - lap)/gain))
        ok &= abs(lhs - lap) < gain
for s1, tau, r in rows: print(f'    sigma_1 = {s1}, tau = {mp.nstr(tau, 3)}: |difference| = {mp.nstr(r, 3)} times the gain')
report('P246 (b): g_i (2 pi tau)^{1/2} e^{-tau/8 - A1/tau} = Laplace integral over [0, sigma_1] of the Borel sum b_i (from the b_j) up to e^{-kappa0 kappa} (sigma_1 = 0.2 with kappa0 = 0.157; 0.05 with 0.8 sigma_1)', ok)

# ---------------------------------------------------------------- 5
print('Part 5. Theorems 222, 223')
mp.mp.dps = 60
V = mp.clsin(2, mp.pi/3); A0 = mp.pi**2/20; A1 = 1j*V/2; LAM = mp.sqrt(15)
ac = [mp.mpc(x.c()) for x in ns['a']]; bj = [mp.mpc(x.c()) for x in ns['b']]
bess = ns['bess_series']
Mterm = lambda j, n: (mp.sqrt(2/mp.sqrt(5))*ac[j]*bess(j, A0, n)).real
Wc = lambda j, n: mp.sqrt(2/mp.sqrt(3))*bj[j]*bess(j, A1, n)
def g_i_fast(tau, tol):
    Q = mp.exp(-2*tau); s = 0; term = mp.mpc(1); n = 0; Qn = mp.mpf(1); qn = mp.mpf(1); e = mp.exp(-tau)
    while True:
        s += term
        if n > 5 and abs(term) < tol*abs(s): return s
        n += 1; Qn *= Q; qn *= e; term = term*1j*qn/(1 - Qn)
def arcW(n, npan=60, deg=24):
    t = mp.sqrt(V/(4*n))
    xs, ws = np.polynomial.legendre.leggauss(deg); tot = 0
    for p in range(npan):
        lo = -LAM + 2*LAM*p/npan; hi = lo + 2*LAM/npan
        for x, w in zip(xs, ws):
            sg = (lo + hi)/2 + (hi - lo)/2*mp.mpf(x)
            tau = t*(1 + 1j*sg)
            tot += mp.mpf(w)*(hi - lo)/2*g_i_fast(tau, mp.mpf(10)**-45)*mp.exp(n*tau)
    return tot*t/(2*mp.pi)       # (1/2 pi i) int g e^{n tau} d tau, d tau = i t d sigma
OE = ns['oe_series'](2501)
ok = True
for n in (400, 900, 1600):
    J = int(mp.floor(mp.mpf('0.26')*mp.sqrt(4*n/V))); Jp = int(mp.floor(mp.sqrt(n)/4))
    Jc = arcW(n); Ws = mp.re((1 + 1j)*Jc)
    WJ = mp.re((1 + 1j)*mp.fsum(Wc(j, n) for j in range(Jp)))
    d = abs(Ws - WJ)
    MJ = mp.fsum(Mterm(j, n) for j in range(J))
    R = OE[n] - MJ - (-1)**n*WJ
    print(f'    n = {n}: J = {J}, J\' = {Jp}; |W* - W_J\'| = e^({mp.nstr(mp.log(d)/mp.sqrt(n), 4)} sqrt n), |W*| = e^({mp.nstr(mp.log(abs(Ws))/mp.sqrt(n), 4)} sqrt n); '
          f'|OE - M_J - (-1)^n W_J\'| = e^({mp.nstr(mp.log(abs(R))/mp.sqrt(n), 4)} sqrt n)   [{time.time()-T0:.0f} s]'); sys.stdout.flush()
    ok &= mp.log(d)/mp.sqrt(n) < mp.sqrt(V) - 0.05 and mp.log(abs(R))/mp.sqrt(n) < mp.sqrt(V) - 0.05
for n in (2500, 2501):
    J = int(mp.floor(mp.mpf('0.26')*mp.sqrt(4*n/V))); Jp = int(mp.floor(mp.sqrt(n)/4))
    R = OE[n] - mp.fsum(Mterm(j, n) for j in range(J)) - (-1)**n*mp.re((1 + 1j)*mp.fsum(Wc(j, n) for j in range(Jp)))
    print(f'    n = {n}: |OE - M_J - (-1)^n W_J\'| = e^({mp.nstr(mp.log(abs(R))/mp.sqrt(n), 4)} sqrt n), e^(sqrt(V n)) = e^({mp.nstr(mp.sqrt(V), 5)} sqrt n)')
    ok &= mp.log(abs(R))/mp.sqrt(n) < mp.sqrt(V) - 0.05
report('Theorems 222, 223 (with the cut J\' = floor(sqrt n/4) of v212): W* - W_J\' and OE - M_J - (-1)^n W_J\' are exponentially below e^{sqrt(V n)}', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
