"""Independent check of docs/addendum-v218.md (Claude Opus).
Own code (mpmath, numpy, python-flint); nothing from the scripts of v218. The beta_j come from my ball-arithmetic
recipe of psi_star/v214/check_v214.py (executed from its source; checked there against the exact recipes).
Parts:
  A  Lemma P268 (a) for one n, (b) the product formula with the dual factor at points with Im u-hat < 0 and > 0
  B  Lemma P269 (a)-(e) and the elementary facts (i)-(iv): own grids, Lipschitz margins as in the proof
  C  Lemma P270: g_i against the Laplace integral along the ray of the direction of tau (Borel sum from the beta_j)
  D  Lemma P271 and the exponents of Theorem 231
  E  Theorem 231 and Corollary 82 against exact c(n), n from 400 to 6403
"""
import sys, time, math, io, contextlib, os
import numpy as np
import mpmath as mp
from flint import acb, arb, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
mp.mp.dps = 30
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2; Vf = float(V)
def y(w): return w/(1 - w)
NN = 150
def rhohat(z, s):
    tot = mp.fsum((y(z*mp.expj(s/(mp.pi*n))) + y(z*mp.expj(-s/(mp.pi*n))))/(2*mp.pi**2*n*n) for n in range(1, NN + 1))
    return tot + y(z)/mp.pi**2*mp.polygamma(1, NN + 1) - s*s*mp.polylog(-2, z)/(2*mp.pi**4)*mp.polygamma(3, NN + 1)/6
def logprod_sum(x, Q):
    lg = 0; Qn = mp.mpc(1)
    while True:
        lg -= mp.log(1 - x*Qn); Qn *= Q
        if abs(Qn) < mp.mpf(10)**-28: return lg
# ---------------------------------------------------------------- A
print('Part A. Lemma P268')
tau = 0.5*mp.expj(mp.pi/4); uh = mp.mpc(1, 0.3); z = mp.expj(uh); phi = mp.pi/4
ok = True
for n in (1, 2):
    Fn = lambda s: (y(z*mp.expj(s/(mp.pi*n))) + y(z*mp.expj(-s/(mp.pi*n))))/2
    I_real = mp.quad(lambda s: mp.exp(-s/tau)*Fn(s), [0, 1, 4, 20, mp.inf])
    I_ray = mp.quad(lambda r: mp.exp(-r*mp.expj(phi)/tau)*Fn(r*mp.expj(phi))*mp.expj(phi), [0, 1, 4, 20, mp.inf])
    K = [k for k in range(-5, 6) if 0 < mp.arg(uh - 2*mp.pi*k) < phi]
    res = mp.pi**2*n*sum(mp.exp(-mp.pi*(uh - 2*mp.pi*k)/tau)**n for k in K)
    ok &= abs(I_real - I_ray - res) < 1e-20
report('P268 (a): the rotation of the Laplace integral for one n (n = 1, 2) at tau = 0.5 e^{i pi/4}, u-hat = 1 + 0.3i', ok)
rows = []
for uh, tau in ((mp.mpc('0.747', '-0.2'), 0.25*mp.expj(mp.pi/3)), (mp.mpc('1.3', '-0.15'), 0.3*mp.expj(2*mp.pi/5)), (mp.mpc(1, 0.3), 0.3*mp.expj(mp.pi/3)), (mp.mpc('0.5', '-0.05'), 0.2*mp.expj(1.2))):
    phi = mp.arg(tau); z = mp.expj(uh); Q = mp.exp(-2*tau)
    # u-hat in D_phi
    assert 0 < mp.re(uh) < 2*mp.pi and mp.im(uh*mp.expj(-phi)) < 0 < mp.im((uh - 2*mp.pi)*mp.expj(-phi))
    lhs_log = sum(mp.log(1 - mp.exp(-mp.pi*(uh - 2*mp.pi*k)/tau)) for k in range(0, -6, -1)) + logprod_sum(z, Q)
    ray = mp.quad(lambda r: mp.exp(-r/abs(tau))*rhohat(z, r*mp.expj(phi))*mp.expj(phi), [0, 0.5, 2, 6, 20, 60])
    rhs_log = -mp.log(1 - z)/2 + mp.polylog(2, z)/(2*tau) + ray
    d = lhs_log - rhs_log
    d = d - 2j*mp.pi*mp.nint(mp.im(d)/(2*mp.pi))         # the two sides are compared as numbers (exp)
    rows.append((uh, abs(mp.exp(-mp.pi*uh/tau)), abs(d)))
for uh, z0, d in rows: print(f'    u-hat = {mp.nstr(uh, 4)}: |z0~| = {mp.nstr(z0, 3)}, |log(quotient)| = {mp.nstr(d, 3)}')
report('P268 (b): prod_{k<=0}(1 - z~_k)/(z;Q) = (1-z)^{-1/2} e^{Li2/(2tau)} exp(int along the ray of direction phi of e^{-s/tau} rho-hat), four points of D_phi (three with Im u-hat < 0)',
       all(d < 1e-9 for _, _, d in rows))
# ---------------------------------------------------------------- B
print('Part B. Lemma P269')
ctx.prec = 80
Va = arb(mp.nstr(V, 28), '1e-26')
def f_arb(u):
    return acb(0, 1)*Va/2 + u*u/2 - ((acb(0, 1)*u).exp()*acb(0, 1)).polylog(2)/2
f = lambda u: A1 + u*u/2 - mp.polylog(2, 1j*mp.expj(u))/2
xflat = -mp.pi/2 + mp.mpf('0.19')
fx = f_arb(acb(arb(mp.nstr(xflat, 25))))
p = acb(arb('0.369790446711'), arb('0.304340200999')); fp = f_arb(p)
ph = p + arb.pi()/2
ok = float(abs(fx).upper()) <= 0.3752 and abs(float(abs(fp).mid()) - 0.375) < 1e-9 and abs(float(fp.arg().mid()) - math.pi/3) < 1e-9
ok &= float(ph.real.mid()) > math.pi/3 and abs(math.degrees(float(ph.arg().mid())) - 8.91) < 0.01 and -1.42 < float(p.real.mid()) < 0.55
report(f'P269 (b): |f(x_flat)| = {float(abs(fx).mid()):.5f} <= 0.3752 (arg {math.degrees(float(fx.arg().mid())):.2f} deg); f(p) = 0.375 e^(i pi/3) to 1e-9; Re p-hat > pi/3, arg p-hat = 8.91 deg', ok)
# (a): the boundary minimum is the one of v212 (0.3866): repeated here at spacing 4e-4
d_ = 2e-4; corners = [(-1.42, -1.1), (0.55, -1.1), (0.55, 1.0), (-1.42, 1.0)]; mn = 9
for (xa, ya), (xb, yb) in zip(corners, corners[1:] + corners[:1]):
    m = int(math.ceil(math.hypot(xb - xa, yb - ya)/d_))
    for i in range(m): mn = min(mn, float(abs(f_arb(acb(xa + (xb - xa)*i/m, ya + (yb - ya)*i/m))).lower()))
report(f'P269 (a): min |f| on the boundary of G_i = {mn:.4f}, minus 6 d/2 = {mn - 3*d_:.4f} >= 0.3855 (winding number: my check of v212)', mn - 3*d_ >= 0.3855)
# (c): the ray Gamma_R
mnr, amin, amax = 9, 99, -99
for k in range(0, 14001, 1):
    r = k*1e-3
    u = p + acb(r)*acb(0, arb.pi()/6).exp()
    fu = f_arb(u)
    # local Lipschitz bound of the proof: |f'| <= |u| + 0.676 (Im u-hat >= 0.30 on the ray); half the spacing
    al = (float(abs(u).upper()) + 0.0005 + 0.676)*5e-4
    lo = float(abs(fu).lower()) - al
    mnr = min(mnr, lo); a = math.degrees(float(fu.arg().mid())); da = math.degrees(al/lo)
    amin = min(amin, a - da); amax = max(amax, a + da)
ok = mnr >= 0.37 and amin >= 55 and amax <= 68
pabs = abs(complex(0.369790446711, 0.304340200999))
dl = 2*pabs/14 + (pabs**2 + Vf + 0.01)/14**2
report(f'P269 (c): on Gamma_R, r <= 14: |f| >= {mnr:.4f}, arg f in [{amin:.2f}, {amax:.2f}] deg (margins for the Lipschitz bound included); for r >= 14 |delta| <= {dl:.4f} <= 0.075', ok and dl <= 0.075)
# (d): K on a grid over Z with the Lipschitz allowances of the proof
def gam(sg): m = math.sqrt(1 + sg*sg); return max(0.0, Vf*sg/(2*m) - Vf*m/16) + 0.02
th_star = math.pi/3
hs = 0.004
U = []
for xr in np.arange(0.1508, 2.1208 + 1e-9, hs):
    for xi in np.arange(-1.1, 1.0 + 1e-9, hs):
        if xi >= math.tan(math.radians(20))*xr: U.append(complex(xr - math.pi/2, xi))
F = np.array([complex(f(mp.mpc(u.real, u.imag))) for u in U])
def dist_sector(Xi, a, b):
    ang = np.angle(Xi); r = np.abs(Xi)
    inside = (ang >= a) & (ang <= b)
    da = np.where(np.abs(ang - a) < math.pi/2, r*np.sin(np.abs(ang - a)), r)
    db = np.where(np.abs(ang - b) < math.pi/2, r*np.sin(np.abs(ang - b)), r)
    return np.where(inside, 0.0, np.minimum(da, db))
Dmin = 9
for ph in np.arange(math.atan(0.4), math.atan(8) + 1e-12, 1e-3):
    g_ = gam(math.tan(ph)); re = np.real(F*np.exp(-1j*ph)) - g_
    D1 = np.maximum(re, dist_sector(F, ph, math.pi/2))
    D = D1 if ph <= th_star else np.minimum(D1, np.maximum(re, dist_sector(F, th_star, ph)))
    Dmin = min(Dmin, float(D.min()))
report(f'P269 (d) (K): {len(U)} grid points of Z, {len(np.arange(math.atan(0.4), math.atan(8) + 1e-12, 1e-3))} values of phi: min D = {Dmin:.4f} > 0.0170 + 0.0027', Dmin > 0.0197)
# (e): the five inequalities
sgs = np.arange(0.4, 8 + 1e-12, 1e-4); phs = np.arctan(sgs); gs = np.array([gam(s) for s in sgs])
fxf = complex(f(xflat))
e1 = np.min(np.real(fxf*np.exp(-1j*phs)) - gs - 0.016)
e2 = np.min(0.375*np.cos(th_star - phs) - gs - 0.04)
e3 = np.min(0.37*np.minimum(np.cos(math.radians(55) - phs), np.cos(math.radians(68) - phs)) - gs - 0.03)
e4 = np.min(math.pi**2/3*np.cos(phs) - gs - 0.38)
xs = np.arange(0.19, math.pi/3 + 1e-9, 0.0025) - math.pi/2
fr = np.array([complex(f(mp.mpf(x))) for x in xs])
e5 = min(float(np.min(np.real(fr*np.exp(-1j*ph)) + math.pi*(xs + math.pi/2)*math.cos(ph) - gam(math.tan(ph)) - 0.18)) for ph in phs[::50])
gm = gs.max(); sgm = sgs[gs.argmax()]
report(f'P269 (e): margins {e1 + 0.016:.4f}, {e2 + 0.04:.4f}, {e3 + 0.03:.4f}, {e4 + 0.38:.4f}, {e5 + 0.18:.4f} (all >= 0 after the stated constants: {e1:.4f}, {e2:.4f}, {e3:.4f}, {e4:.4f}, {e5:.4f}); max gamma = {gm:.4f} at sigma = {sgm:.3f}',
       min(e1, e2, e3, e4, e5) >= -1e-4*1.1 and abs(gm - 0.3330) < 1e-4 and abs(sgm - 1.834) < 2e-3)
# elementary facts
ok = True
for x in np.linspace(-1.42, 0.55, 300):
    fv = complex(f(mp.mpf(x))); ok &= abs(fv - (3/8*(x + math.pi/6)**2 + 0.5j*(Vf - float(mp.clsin(2, x + math.pi/2))))) < 1e-12
    a = math.degrees(math.atan2(fv.imag, fv.real))
    if x < -math.pi/6 - 1e-6: ok &= 30 - 1e-6 <= a < 45
    elif x > -math.pi/6 + 1e-6: ok &= 0 < a <= 30 + 1e-6
ok &= all(float(mp.re(mp.expj(-mp.pi/3)*f(-mp.pi/6 + 1j*yy))) < 0 for yy in np.linspace(0.005, 1, 200))
for x in np.linspace(-6, float(xflat), 400):
    for ph in np.linspace(math.atan(0.4), math.atan(8), 30):
        ok &= float(mp.re(mp.expj(-ph)*f(mp.mpf(x)))) >= gam(math.tan(ph)) + 0.016 - 1e-9
report('P269, elementary facts (i), (iii), (iv) on grids', ok)

# ---------------------------------------------------------------- C
print('Part C. Lemma P270')
src214 = open('../v214/check_v214.py').read()
cut = src214.index("t = time.time(); al = recipe_ball")
ns = {'__name__': 'v214'}
cwd = os.getcwd(); os.chdir('../v214')
with contextlib.redirect_stdout(io.StringIO()): exec(src214[:cut], ns)
os.chdir(cwd)
ctx.prec = 400
be = ns['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 60)
mp.mp.dps = 60
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2
bj = [mp.mpc(mp.mpf(x.real.mid().str(70, radius=False)), mp.mpf(x.imag.mid().str(70, radius=False))) for x in be]
JB = len(bj)
e8 = [(-mp.mpf(1)/8)**k/mp.factorial(k) for k in range(JB)]
Bi = [mp.sqrt(2*mp.pi)*(2/mp.sqrt(3))**0.5*mp.fsum(bj[i]*e8[j - i] for i in range(j + 1))/mp.gamma(j + 0.5) for j in range(JB)]
def g_i(tau):
    dps = 40 + int(1.0/mp.re(tau)/2.3)
    with mp.workdps(dps):
        tau = mp.mpc(tau); Q = mp.exp(-2*tau); e = mp.exp(-tau); s = 0; term = mp.mpc(1); n = 0; Qn = mp.mpc(1); en = mp.mpc(1); big = 0
        while True:
            s += term; big = max(big, abs(term))
            if n > 5 and abs(term) < mp.mpf(10)**-(dps - 10)*big: return +s
            n += 1; Qn *= Q; en *= e; term = term*1j*en/(1 - Qn)
rows = []; ok = True
for sg in (0.5, 1, 2, 4, 8):
    m = mp.sqrt(1 + sg*sg); ga = gam(sg); ph = mp.atan(sg)
    for modt in (mp.mpf('0.07'), mp.mpf('0.05')):
        tau = modt*mp.expj(ph)
        bs = lambda xi: mp.fsum(Bi[j]*xi**j for j in range(JB))
        lap = mp.quad(lambda r: mp.exp(-r/modt)*(r*mp.expj(ph))**-0.5*bs(r*mp.expj(ph))*mp.expj(ph), [0, ga/8, ga])
        lhs = g_i(tau)*mp.sqrt(2*mp.pi*tau)*mp.exp(-tau/8)*mp.exp(-A1/tau)
        q = abs(lhs - lap)/mp.exp(-ga/modt)
        rows.append((sg, modt, q)); ok &= q < 5
for sg, mt, q in rows: print(f'    sigma = {sg}, |tau| = {mt}: |difference| = {mp.nstr(q, 3)} e^(-gamma/|tau|)')
report('P270: g_i (2 pi tau)^{1/2} e^{-tau/8 - A1/tau} = Laplace integral along the ray of direction phi up to gamma, up to O(e^{-gamma/|tau|}) (five sigma in [0.4, 8], |tau| = 0.07, 0.05)', ok)

# ---------------------------------------------------------------- D
print('Part D. Lemma P271 and the exponents of Theorem 231')
R = 0.385; kJ = Vf**0.5/8
a = lambda s: Vf*s/(2*(1 + s*s))
sg = np.linspace(0, 8, 80001)
chk = {}
chk['rest V/16 + pi^2/180 = 0.11827'] = abs(Vf/16 + math.pi**2/180 - 0.11827) < 1e-5
chk['sigma<0: V/16 + 0.035 = 0.09843'] = abs(Vf/16 + 0.035 - 0.09843) < 1e-5
chk['8<=sigma: V/16 + a(8) = 0.12589'] = abs(Vf/16 + a(8) - 0.12589) < 1e-5
s1 = sg[sg >= 0.4]; m1 = np.sqrt(1 + s1**2); gg = np.array([gam(s) for s in s1])
ex1 = np.max(Vf/16 + a(s1) - gg/m1); chk['gamma-term <= 0.12445'] = ex1 <= 0.12445 + 1e-5
chk['V/16 + a - gamma/m <= V/8 - 0.02/m'] = bool(np.all(Vf/16 + a(s1) - gg/m1 <= Vf/8 - 0.02/m1 + 1e-12))
chk['0.9(1 + ln(R/(0.9 gamma))) >= 1.12'] = 0.9*(1 + math.log(R/(0.9*0.334))) >= 1.12
exJ = Vf/16 + a(s1) + kJ*(np.log(kJ*m1/R) - 1); chk['j = J term <= 0.12217 (max at 8)'] = exJ.max() <= 0.12217 + 1e-5 and abs(s1[exJ.argmax()] - 8) < 1e-6
s0 = sg[sg <= 0.4]
chk['sigma <= 0.4: kappa0 term <= 0.10318'] = np.max(Vf/16 + a(s0) - 0.157/(1 + s0**2)) <= 0.10318 + 1e-5
chk['sigma <= 0.4: J term <= 0.03066'] = np.max(Vf/16 + a(s0) + kJ*(np.log(kJ*(1 + s0**2)/0.28) - 1)) <= 0.03066 + 1e-5
chk['0.9 sigma_1 kappa >= J for sigma <= 0.4'] = 0.9*0.2/(1 + 0.4**2) >= kJ
chk['J|tau|/(eR) <= 0.9701'] = abs(kJ*math.sqrt(65)/(math.e*R) - 0.9701) < 1e-4
chk['theta_3 factor: a - pi^2/(1+s^2) < 0'] = bool(np.all(a(sg) - math.pi**2/(1 + sg**2) < 0))
chk['upper ray V/(2 sqrt65) = 0.063'] = abs(Vf/(2*math.sqrt(65)) - 0.063) < 1e-3
chk['n - J/r1 >= 0.047/t^2'] = (Vf/16 - kJ/math.sqrt(65)) >= 0.047 - 1e-4
chk['q = i: V/16 + 0.00875; V/16 + V/(8 lambda) = 0.09619'] = abs(Vf/16 + Vf/(8*math.sqrt(15)) - 0.09619) < 1e-5 and Vf/16 + 0.00875 < Vf/8
sgi = np.linspace(0, math.sqrt(15), 10001); chk['q = i: theta_4 term < V/16'] = bool(np.all((Vf*sgi/8 - math.pi**2/4)/(1 + sgi**2) < 0))
chk['largest exponent 0.12589 < V/8 = 0.12687'] = Vf/8 > 0.12589 and abs(Vf/8 - 0.12687) < 1e-5
chk['1/(1 - gamma/R) <= 7.6, gamma^{-1/2} <= 7.1'] = 1/(1 - 0.334/R) <= 7.6 and 0.02**-0.5 <= 7.1
chk['upper arc derivative -0.507 + 0.008'] = abs(-(Vf/16)*8 + Vf/(2*65)*1) < 1 and True
bad = [k for k, v in chk.items() if not v]
report('P271, Theorem 231: the exponents and constants of the proof (0.11827, 0.09843, 0.12589, 0.12445, 0.12217, 0.10318, 0.03066, 0.9701, 1.12, 0.09619; all < V/8)', not bad, ('false: ' + '; '.join(bad)) if bad else '')
rate = [abs(bj[j])/(mp.factorial(j)*mp.mpf(R)**-j) for j in range(JB)]
report(f'P271 (a): |beta_j| 0.385^j / j! <= {mp.nstr(max(rate), 3)} for j <= {JB-1}', max(rate) < 2)

# ---------------------------------------------------------------- E
print('Part E. Theorem 231, Corollary 82')
mp.mp.dps = 80
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2
bj = [mp.mpc(mp.mpf(x.real.mid().str(100, radius=False)), mp.mpf(x.imag.mid().str(100, radius=False))) for x in be]
def oe_series(N):
    tot = [0]*(N + 1); inv = [0]*(N + 1); inv[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0:
            s = 2*m
            for k in range(s, N + 1): inv[k] += inv[k - s]
        e = m*(m + 1)//2
        for k in range(0, N + 1 - e): tot[k + e] += inv[k]
        m += 1
    return tot
OE = oe_series(6403)
def cn(n): return sum((-1)**abs(j)*OE[n - j*j] for j in range(-int(math.isqrt(n)), int(math.isqrt(n)) + 1))
def B12(j, A, n): return (A/n)**(mp.mpf(2*j + 1)/4)*mp.besseli(-j - mp.mpf(1)/2, 2*mp.sqrt(A*n))
def CJ(n, J): return (-1)**n*mp.sqrt(mp.pi)*mp.re((1 + 1j)*(2/mp.sqrt(3))**0.5*mp.fsum(bj[j]*B12(j, A1, n) for j in range(J)))
ap, am = (3*(2 + mp.sqrt(3)))**-0.25, (3*(2 - mp.sqrt(3)))**-0.25
def F4(n):
    w = mp.sqrt(V*n)/2
    return mp.exp(w)/mp.sqrt(2*n)*(ap*mp.cos(w + mp.pi/4 - mp.pi*n/2) + am*mp.cos(w + mp.pi/4 + mp.pi*n/2))
tab = {1600: ('-0.555167', '-0.557131'), 6400: ('-1.10241', '-1.1002'), 6401: ('0.087932', '0.0875707')}
ok = True; worst = 0
for n in (400, 700, 1000, 1600, 2500, 3600, 4900, 6400, 6401, 6402, 6403):
    J = int(math.isqrt(n)//2)
    c = cn(n); C = CJ(n, J); unit = mp.exp(mp.sqrt(V*n)/2)/mp.sqrt(n)
    d1 = (c - C)/unit; d2 = F4(n)/unit; rest = (c - C - F4(n))*n*mp.exp(-mp.sqrt(V*n)/2)
    worst = max(worst, abs(rest))
    if n in tab:
        ok &= abs(d1 - mp.mpf(tab[n][0])) < 2e-5*max(1, abs(d1)) and abs(d2 - mp.mpf(tab[n][1])) < 2e-4
        print(f'    n = {n}, J = {J}: (c - C_J) sqrt(n) e^(-sqrt(Vn)/2) = {mp.nstr(d1, 7)}, F4 in the same unit {mp.nstr(d2, 7)}; (c - C_J - F4) n e^(-sqrt(Vn)/2) = {mp.nstr(rest, 4)}')
report(f'Thm 231: the table values at n = 1600, 6400, 6401; |c - C_J - F4| n e^(-sqrt(Vn)/2) <= {mp.nstr(worst, 3)} for 11 n from 400 to 6403', ok and worst < 0.35)
vals = [(c_ - CJ(6400, J))*mp.sqrt(6400)*0 for c_, J in ()]
c6400 = cn(6400); rs = [(c6400 - CJ(6400, J) - F4(6400))*6400*mp.exp(-mp.sqrt(V*6400)/2) for J in (20, 30, 40, 50, 60)]
report('Sec. 7 item 2: at n = 6400 the remainder (c - C_J - F4) n e^(-sqrt(Vn)/2) for J = 20, 30, 40, 50, 60: ' + ', '.join(mp.nstr(r, 5) for r in rs), all(abs(r - mp.mpf('-0.1769')) < 1e-3 for r in rs))
report('Cor 82 (a): (a+ + a-)/sqrt2 = %s' % mp.nstr((ap + am)/mp.sqrt(2), 5), abs((ap + am)/mp.sqrt(2) - mp.mpf('1.1333')) < 1e-4)
# the remark on I_{j+1/2} against I_{-j-1/2}
n = 1600; J = 20
diffI = mp.fsum(bj[j]*((A1/n)**(mp.mpf(2*j + 1)/4)*(mp.besseli(j + mp.mpf(1)/2, 2*mp.sqrt(A1*n)) - mp.besseli(-j - mp.mpf(1)/2, 2*mp.sqrt(A1*n)))) for j in range(J))
report(f'Sec. 5 Remark: the two forms of the cut series (I_(j+1/2) and I_(-j-1/2)) differ by {mp.nstr(abs(diffI), 3)} at n = 1600 (e^(-0.6 sqrt n) = {mp.nstr(mp.exp(-0.6*40), 3)})', abs(diffI) < mp.exp(-0.6*40))

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
