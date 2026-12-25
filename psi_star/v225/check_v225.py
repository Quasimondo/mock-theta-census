"""Independent check of docs/addendum-v225.md (Claude Opus). Own code (python-flint ball arithmetic, mpmath, numpy);
nothing from the scripts of v225 or from the script relayed from ChatGPT. The beta_j from my ball recipe of
psi_star/v214/check_v214.py (executed from its source).
Parts: A Lemma P285 (a)-(f) on my own grids with the allowances of the proof; B the exponents of Theorem 236 and the
margins of the cuts; C Lemma P286 numerically, Lemma P287 (c), Theorem 236 and Corollary 91 against exact p(n)."""
import sys, time, math, io, contextlib, os
import numpy as np
import mpmath as mp
from flint import acb, arb, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
ctx.prec = 80; mp.mp.dps = 30
V = mp.clsin(2, mp.pi/3); Vf = float(V); A1 = 1j*V/2
Va = arb(mp.nstr(V, 28), '1e-26')
def f_arb(u): return acb(0, 1)*Va/2 + u*u/2 - ((acb(0, 1)*u).exp()*acb(0, 1)).polylog(2)/2
f = lambda u: A1 + u*u/2 - mp.polylog(2, 1j*mp.expj(u))/2
d0 = 0.0007
def m_(s): return math.sqrt(1 + s*s)
def a_(s): return Vf*s/(2*(1 + s*s))
def need(s): return a_(s) - Vf/36
def gam(s): return m_(s)*(max(0.0, need(s)) + d0)
# ---------------------------------------------------------------- A1
print('Part A. Lemma P285')
d = 2e-4
corners = [(-1.54, -1.2), (0.75, -1.2), (0.75, 1.2), (-1.54, 1.2)]
vals = []; side = []
for (xa, ya), (xb, yb) in zip(corners, corners[1:] + corners[:1]):
    mm = int(math.ceil(math.hypot(xb - xa, yb - ya)/d)); mn = 9
    for i in range(mm):
        v = f_arb(acb(xa + (xb - xa)*i/mm, ya + (yb - ya)*i/mm)); vals.append(v); mn = min(mn, float(abs(v).lower()))
    side.append(mn)
w = arb(0)
for a__, b__ in zip(vals, vals[1:] + vals[:1]): w += (b__/a__).arg()
wn = w/(2*arb.pi())
report(f'P285 (a): min |f| on the sides of G\'\' (bottom, right, top, left) = ' + ', '.join(f'{x:.4f}' for x in side) + f'; certified {min(side) - 3*d:.4f} > 0.482; winding number {wn.mid().str(8)}; {len(vals)} points',
       min(side) - 3*d > 0.482 and abs(float(wn.mid()) - 2) < 1e-6 and float(wn.rad()) < 1e-6 and abs(side[0] - 0.5017) < 1e-4)
# A2, A3
fx = f_arb(acb(arb('-1.47')))
p = acb(arb('0.475371213849'), arb('0.347123554234')); fp = f_arb(p); ph = p + arb.pi()/2
ok = float(fx.real.lower()) > 0 and float(fx.imag.lower()) > 0 and float(abs(fx).upper()) <= 0.4790
ok &= abs(float(abs(fp).mid()) - 0.47) < 1e-9 and abs(float(fp.arg().mid()) - math.pi/3) < 1e-9 and float(p.imag.mid()) > 0.3 and float(ph.real.mid()) > math.pi/3
report(f'P285 (b): f(x_flat) = {float(fx.real.mid()):.6f} + {float(fx.imag.mid()):.6f}i, |f| = {float(abs(fx).mid()):.5f} <= 0.4790; f(p) = 0.47 e^(i pi/3) to 1e-9; arg p-hat = {math.degrees(float(ph.arg().mid())):.2f} deg', ok)
# A4
mnr, amin, amax = 9, 99, -99
for k in range(0, 16001):
    r = k*1e-3
    u = p + acb(r)*acb(0, arb.pi()/6).exp(); fu = f_arb(u)
    al = (float(abs(u).upper()) + 0.0005 + 0.676)*5e-4
    lo = float(abs(fu).lower()) - al
    mnr = min(mnr, lo); a = math.degrees(float(fu.arg().mid())); da = math.degrees(al/lo)
    amin = min(amin, a - da); amax = max(amax, a + da)
pa = abs(complex(0.475371213849, 0.347123554234)); dl = 2*pa/16 + (pa**2 + Vf + 0.001)/256
report(f'P285 (c): on Gamma_R, r <= 16: |f| >= {mnr:.5f}, arg f in [{amin:.3f}, {amax:.3f}] deg (local Lipschitz margins); |delta| <= {dl:.4f} for r >= 16',
       mnr >= 0.468 and amin >= 59.7 and amax <= 66.0 and dl <= 0.08)
# A5: (K)
h = 0.002
th_star = float(fp.arg().mid())
a_idx = np.arange(0, 1146); b_idx = np.arange(0, 601)
UH = (math.pi/2 - 1.54 + h*a_idx)[:, None] + 1j*(h*b_idx)[None, :]
UH = UH.ravel(); U = UH - math.pi/2
t1 = time.time()
# f at the nodes in double precision: Li2(e^w) = pi^2/6 + w(1 - log(-w)) - w^2/4 + sum_{k odd >= 3} zeta(2-k) w^k/k!, |w| < 2 pi
ZC = [(k, float(mp.zeta(2 - k))/math.factorial(k)) for k in range(3, 80, 2)]
def Li2_exp(wv):
    out = math.pi**2/6 + wv*(1 - np.log(-wv)) - wv*wv/4
    wp = wv**3; w2 = wv*wv
    for k, c in ZC:
        out = out + c*wp; wp = wp*w2
    return out
def f_np(u):
    uh = u + math.pi/2
    return 0.5j*Vf + u*u/2 - Li2_exp(1j*uh)/2
test = [complex(-1.3, 0.01), complex(0.5, 0.9), complex(-0.2, 0.0001), complex(0.74, 1.19), complex(-1.53, 0.5)]
errf = max(abs(f_np(np.array([z]))[0] - complex(f(mp.mpc(z.real, z.imag)))) for z in test)
assert errf < 1e-12, errf
F = f_np(U)
print(f'    f at {len(U)} nodes in {time.time() - t1:.0f} s (double precision; the series for Li2 agrees with mpmath to {errf:.0e} at five points)')
cand = np.abs(F) <= 0.46 + 4.66*h/math.sqrt(2)
Fc, UHc = F[cand], UH[cand]
thr = 0.004 + h/math.sqrt(2) + 2.62*0.001
argu = np.angle(UHc); modu = np.abs(UHc)
phimax = argu + np.arcsin(np.minimum(1.0, thr/np.maximum(modu, 1e-12)))
sig = 0.35 + 0.002*np.arange(0, 9826)
sig = sig[sig <= 20 + 1e-12]
def dist_sector(Xi, a, b):
    ang = np.angle(Xi); r = np.abs(Xi)
    inside = (ang >= a) & (ang <= b)
    da = np.where(np.abs(ang - a) < math.pi/2, r*np.sin(np.abs(ang - a)), r)
    db = np.where(np.abs(ang - b) < math.pi/2, r*np.sin(np.abs(ang - b)), r)
    return np.where(inside, 0.0, np.minimum(da, db))
npairs = 0; mn_marg = 9; mnD = 9; last_sigma = None; where = None
for s in sig:
    ph = math.atan(s)
    sel = phimax >= ph
    if not sel.any(): continue
    Xi = Fc[sel]; uh = UHc[sel]
    ell = uh.real*math.sin(ph) - uh.imag*math.cos(ph)
    sel2 = ell <= thr
    if not sel2.any(): continue
    Xi = Xi[sel2]; npairs += len(Xi); last_sigma = s
    g_ = gam(s); re = np.real(Xi*np.exp(-1j*ph)) - g_
    D1 = np.maximum(re, dist_sector(Xi, ph, math.pi/2))
    D2 = np.maximum(re, dist_sector(Xi, min(th_star, ph), ph))
    D = np.minimum(D1, D2)
    marg = D - 4.66*h/math.sqrt(2) - (np.abs(Xi) + 4.66*h/math.sqrt(2) + 0.51)*0.001
    i = int(np.argmin(marg))
    if marg[i] < mn_marg: mn_marg = float(marg[i]); where = (s, uh[sel2][i])
    mnD = min(mnD, float(D.min()))
report(f'P285 (d) (K): {len(U)} nodes, {int(cand.sum())} candidates, {npairs} pairs with sigma; smallest D = {mnD:.4f}, smallest D minus the allowances = {mn_marg:.4f} at sigma = {where[0]:.3f}, u-hat = {where[1]:.3f}; no pairs beyond sigma = {last_sigma:.3f}',
       mn_marg > 0.03 and abs(mnD - 0.0408) < 2e-3 and last_sigma <= 1.968)
# A6: (e1)-(e7)
sgs = np.arange(0.35, 20 + 1e-12, 1e-3); phs = np.arctan(sgs); gs = np.array([gam(s) for s in sgs])
fxl = complex(float(fx.real.lower()), float(fx.imag.lower()))
rho = float(abs(fp).lower())
e = {}
e[1] = np.min(np.real(fxl*np.exp(-1j*phs)) - gs) - 5e-4*1
e[2] = np.min(rho*np.cos(th_star - phs) - gs) - 5e-4*1
e[3] = np.min(0.468*np.minimum(np.cos(math.radians(59.7) - phs), np.cos(math.radians(66.0) - phs)) - gs) - 5e-4*1
e[4] = np.min(math.pi**2/3*np.cos(phs) - gs) - 5e-4*2
xh = np.concatenate([np.arange(float(-1.47 + math.pi/2), math.pi/3, 2e-4), [math.pi/3]]); xr = xh - math.pi/2
fr = np.array([complex(f(mp.mpf(x))) for x in xr])
e5 = 9
for ch in np.array_split(np.arange(len(phs)), 40):
    P_ = phs[ch][:, None]; vals_ = np.real(fr[None, :]*np.exp(-1j*P_)) + math.pi*xh[None, :]*np.cos(P_) - gs[ch][:, None]
    e5 = min(e5, float(vals_.min()))
e[5] = e5 - 5e-4*2.3 - 1e-4*(4.66 + math.pi)
e[6] = np.min(0.411*np.cos(phs) + Vf/2*np.sin(phs) - gs) - 5e-4*1.2
e[7] = np.min(6.5*np.cos(phs) - gs) - 5e-4*3.1
need_m = {1: 0.03, 2: 0.06, 3: 0.06, 4: 0.09, 5: 0.007, 6: 0.2, 7: 0.3}
txt = {1: 0.0321, 2: 0.0655, 3: 0.0630, 4: 0.0951, 5: 0.0075, 6: 0.2120, 7: 0.3090}
ok = all(e[k] >= need_m[k] for k in e)
report('P285 (e): the margins (e1)..(e7) with my allowances: ' + ', '.join(f'{e[k]:.4f}' for k in sorted(e)) + ' (text ' + ', '.join(str(txt[k]) for k in sorted(txt)) + '); each above its constant', ok)
gmax = max(gam(s) for s in np.arange(0.35, 20, 0.001)); smax = np.arange(0.35, 20, 0.001)[int(np.argmax([gam(s) for s in np.arange(0.35, 20, 0.001)]))]
mneed = max(m_(s)*need(s) for s in np.arange(0.35, 20, 0.0001))
root = mp.findroot(lambda s: s*(1 + s*s) - 18, 2.5)
chk = [gmax < 0.3975, abs(gmax - 0.397152) < 2e-6, abs(smax - 2.517) < 2e-3, abs(mneed - 0.395264) < 2e-6, abs(root - 2.4937) < 1e-4,
       Vf/2 - 2*(Vf/36 - d0) <= 0.4525, 0.3975/math.cos(math.radians(30) + 1e-8) <= 0.4590, (-1.2*math.cos(math.atan(0.35)) + (2*math.pi - (math.pi/2 + 0.75))*math.sin(math.atan(0.35))) >= 0.1763 - 1e-4,
       (math.pi/2 - 1.54)*math.sin(math.atan(0.35)) >= 0.0101, float(Va.mid())/(math.pi/3)**2 - 0.9255 < 1e-4, abs(math.degrees(math.atan(4/3*Vf/(math.pi/3)**2)) - 50.98) < 0.01]
report(f'P285 (f), facts: max gamma = {gmax:.6f} at {smax:.3f}, max m need = {mneed:.6f} at the root {mp.nstr(root, 5)} of s(1+s^2) = 18; the bounds 0.4525, 0.4590, 0.1763, 0.0101 (tested as such; the text had 0.0102, corrected 25 Dec); 0.9255 and 50.98 deg', all(chk), f'{chk.count(False)} false')
# ---------------------------------------------------------------- B
print('Part B. the exponents of Theorem 236')
R = 0.48; k1, k2, kJ, sc = 0.05, 0.13, Vf**0.5/12, 5.5
G = lambda k, s: k*(1 - math.log(k*m_(s)/R))
s_all = np.linspace(0.35, 20, 19651)
x = {}
x['sigma<=0'] = Vf/36 + 0.0265
x['sigma>=20'] = Vf/36 + a_(20)
x['theta'] = Vf/36 + max(0, max((Vf*s/2 - math.pi**2)/(1 + s*s) for s in np.linspace(0, 70, 7001)))
x['sigma<=0.35 kappa0'] = max(Vf/36 + a_(s) - 0.15709/(1 + s*s) for s in np.linspace(0, 0.35, 3501))
x['sigma<=0.35 J2'] = max(Vf/36 + a_(s) - k2*(1 - math.log(k2*(1 + s*s)/R)) for s in np.linspace(0, 0.35, 3501))
x['Laplace'] = max(Vf/36 + a_(s) - gam(s)/m_(s) for s in s_all)
x['cut J2'] = max(Vf/36 + a_(s) - G(k2, s) for s in np.linspace(0.35, sc, 5151))
x['cut J1'] = max(Vf/36 + a_(s) - G(k1, s) for s in np.linspace(sc, 20, 14501))
x['turn'] = Vf/36 + a_(sc) - min(G(k1, sc), G(k2, sc))
x['upper rays'] = max(Vf/(2*m_(20)), Vf/(2*m_(sc)) - min(G(k1, sc), G(k2, sc)))
def T(k, c): return k*(math.log(k*c/R) - 1) + math.sqrt((Vf/(2*c))**2 + (Vf*c/36)**2)
x['between'] = max(T(kJ, 3.3), T(k2, 3.3))
for k_, v_ in x.items(): print(f'    {k_}: {v_:.5f}')
chk = [abs(x['sigma<=0'] - 0.05469) < 1e-5, abs(x['sigma>=20'] - 0.05350) < 1e-5, x['theta'] <= 0.03481, x['sigma<=0.35 kappa0'] <= 0.04658, x['sigma<=0.35 J2'] < 0,
       abs(x['Laplace'] - (Vf/18 - d0)) < 1e-9, x['cut J2'] <= 0.04153, x['cut J1'] <= 0.04057, abs(x['turn'] - 0.04143) < 1e-5, abs(Vf/(2*m_(20)) - 0.02534) < 1e-5,
       Vf/(2*m_(sc)) - min(G(k1, sc), G(k2, sc)) <= 0.0147 + 1e-5, x['between'] <= 0.04969, max(x.values()) <= Vf/18 - d0 + 1e-12,
       abs((Vf/18 - d0)/(Vf/18) - 0.98759) < 1e-5, 0.9*(1 + math.log(R/(0.9*0.3975))) >= 1.16, max(k2*m_(s)/(math.e*R) for s in np.linspace(0.35, sc, 100)) <= 0.557,
       abs(k1*m_(20)/(math.e*R) - 0.767) < 1e-3, 0.18/1.1225 >= k2 - 1e-12, abs(k2*6/Vf**0.5 - 0.7742) < 1e-4, Vf/36 - k2/(2*m_(sc)) > 0.0166 - 1e-4, Vf/36 - k1/(2*m_(20)) > 0,
       sc*(1 + sc*sc) > 18 and 20*(1 + 400) > 18, (36*k2**2/Vf)/(math.e**2*R) <= 0.169 + 1e-3]
mg = [min(G(k2, s) - need(s) for s in np.linspace(0.35, sc, 5151)), min(G(k1, s) - need(s) for s in np.linspace(sc, 20, 14501)), min(G(k, sc) - need(sc) for k in np.linspace(k1, k2, 801))]
chk += [abs(mg[0] - 0.0150) < 2e-4, abs(mg[1] - 0.0159) < 2e-4, abs(mg[2] - 0.0150) < 2e-4]
report('Thm 236: all exponents of the proof at or below the values of the text (mine are up to 1e-4 smaller; largest V/18 - delta0 = 0.055686, e^{0.98759 x}); the margins of the cuts 0.0150, 0.0159, 0.0150; the constants 1.16, 0.557, 0.767, 0.7742, 0.0166, 0.169',
       all(chk), f'false at {[i for i, c in enumerate(chk) if not c]}')
# ---------------------------------------------------------------- C
print('Part C. Lemma P286, Lemma P287 (c), Theorem 236, Corollary 91')
src214 = open('../v214/check_v214.py').read(); cut = src214.index("t = time.time(); al = recipe_ball")
ns2 = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir('../v214')
with contextlib.redirect_stdout(io.StringIO()): exec(src214[:cut], ns2)
os.chdir(cwd); ctx.prec = 400
be = ns2['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 60)
mp.mp.dps = 60
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2
bj = [mp.mpc(mp.mpf(x_.real.mid().str(70, radius=False)), mp.mpf(x_.imag.mid().str(70, radius=False))) for x_ in be]
JB = len(bj)
e8 = [(-mp.mpf(1)/8)**k/mp.factorial(k) for k in range(JB)]
Bi = [mp.sqrt(2*mp.pi)*(2/mp.sqrt(3))**0.5*mp.fsum(bj[i]*e8[j - i] for i in range(j + 1))/mp.gamma(j + 0.5) for j in range(JB)]
def g_i(tau):
    dps = 40 + int(1.0/mp.re(tau)/2.3)
    with mp.workdps(dps):
        tau = mp.mpc(tau); Q = mp.exp(-2*tau); e_ = mp.exp(-tau); s = 0; term = mp.mpc(1); n = 0; Qn = mp.mpc(1); en = mp.mpc(1); big = 0
        while True:
            s += term; big = max(big, abs(term))
            if n > 5 and abs(term) < mp.mpf(10)**-(dps - 10)*big: return +s
            n += 1; Qn *= Q; en *= e_; term = term*1j*en/(1 - Qn)
ok = True; rows = []
for sg in (0.35, 1, 2.5, 5.5, 10):
    ga = gam(sg); ph = mp.atan(sg); modt = mp.mpf('0.05'); tau = modt*mp.expj(ph)
    bs = lambda xi: mp.fsum(Bi[j]*xi**j for j in range(JB))
    lap = mp.quad(lambda r: mp.exp(-r/modt)*(r*mp.expj(ph))**-0.5*bs(r*mp.expj(ph))*mp.expj(ph), [0, ga/8, ga])
    lhs = g_i(tau)*mp.sqrt(2*mp.pi*tau)*mp.exp(-tau/8)*mp.exp(-A1/tau)
    q = abs(lhs - lap)/mp.exp(-ga/modt); rows.append((sg, ga, q)); ok &= q < 5
for sg, ga, q in rows: print(f'    sigma = {sg}, gamma = {ga:.4f}, |tau| = 0.05: |difference| = {mp.nstr(q, 3)} e^(-gamma/|tau|)')
report('P286: g_i = Laplace integral along the ray of direction phi up to gamma(sigma) (Borel sum from 61 beta_j) up to O(e^{-gamma/|tau|}), sigma = 0.35, 1, 2.5, 5.5, 10', ok)
# Lemma P287 (c): |beta_j B_j(A1, n)| against the bracket (without K), several j, n, r
ok = True
def B12(j, A, n): return (A/n)**(mp.mpf(2*j + 1)/4)*mp.besseli(-j - mp.mpf(1)/2, 2*mp.sqrt(A*n))
for n in (400, 1600):
    for j in (2, 10, 25):
        lhs = abs(B12(j, A1, n))
        best = min(r**(j + 0.5)*mp.exp(mp.sqrt((V/(2*r))**2 + (n*r)**2)) + mp.gamma(j + 0.5)*mp.mpf(n)**(-j - 0.5) for r in [mp.mpf(k)/(1000*mp.sqrt(n)) for k in range(5, 400, 5)])
        ok &= lhs <= best
report('P287 (c): |B_j(A1, n)| <= min_r [r^(j+1/2) e^((V/(2r))^2 + (nr)^2)^(1/2) + Gamma(j+1/2) n^(-j-1/2)] for n = 400, 1600, j = 2, 10, 25', ok)
# Corollary 91 and the other cuts against exact p(n) (P from (L1))
mp.mp.dps = 90
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2
bj = [mp.mpc(mp.mpf(x_.real.mid().str(100, radius=False)), mp.mpf(x_.imag.mid().str(100, radius=False))) for x_ in be]
def mul_inv(s, e_, sign, N):
    for k in range(e_, N + 1): s[k] += sign*s[k - e_]
N = 6402
O = [0]*(N + 1); v1 = [0]*(N + 1); invp = [0]*(N + 1); invm = [0]*(N + 1); invp[0] = invm[0] = 1; m = 0
while m*(m + 1)//2 <= N:
    if m > 0: mul_inv(invp, 2*m, 1, N); mul_inv(invm, 2*m, -1, N)
    e_ = m*(m + 1)//2
    for k in range(0, N + 1 - e_): O[k + e_] += invp[k]; v1[k + e_] += invm[k]
    m += 1
th = [0]*(N + 1); j = 0
while j*j <= N: th[j*j] += 1 if j == 0 else 2*(-1)**j; j += 1
nzk = [k for k in range(N + 1) if th[k]]
def cn(n): return sum(th[k]*O[n - k] for k in nzk if k <= n)
def m2p(n): return cn(n) - (-1)**n*v1[n]                 # -2 p(n) by (L1)
def CJ(n, J): return (-1)**n*mp.sqrt(mp.pi)*mp.re((1 + 1j)*(2/mp.sqrt(3))**0.5*mp.fsum(bj[j]*B12(j, A1, n) for j in range(J)))
def S6(n):
    x_ = mp.sqrt(V*n)/3
    return 3**(-mp.mpf(7)/12)/mp.sqrt(n)*mp.exp(x_)*mp.cos(x_ + mp.pi*n/3 + mp.pi/4)
tab = {400: (-0.0208, -2.1e-7), 401: (-0.813, 2.4e-7), 1600: (-0.231, -1.1e-10), 1602: (0.253, -1.1e-10), 3600: (0.0492, -1.5e-14), 3601: (0.142, 1.4e-14), 6400: (-0.131, -3.5e-19), 6402: (-0.0207, -3.1e-19)}
ok = True
for n, (r1, r2) in tab.items():
    J = math.isqrt(n)//2; Jp = int(0.77*math.sqrt(n)); x_ = mp.sqrt(V*n)/3
    a1 = (m2p(n) - CJ(n, J) - S6(n))*n*mp.exp(-x_); a2 = (CJ(n, Jp) - CJ(n, J))*mp.exp(-x_)
    print(f'    n = {n}, J = {J}, J\' = {Jp}: (-2p - C_J - S6) n e^(-x) = {mp.nstr(a1, 4)}, (C_J\' - C_J) e^(-x) = {mp.nstr(a2, 2)}')
    ok &= abs(a1 - r1) < 2e-3*max(1, abs(r1)*10) and abs(a2 - r2) < 0.15*abs(r2)
report('Cor 91 (b) and Theorem 236 with other cuts: the table of section 6 at eight n', ok)
report('Cor 91 (c): 3^(-7/12) = %s' % mp.nstr(3**(-mp.mpf(7)/12), 5), abs(3**(-mp.mpf(7)/12) - mp.mpf('0.5268')) < 1e-4)
n = 6400; J = 40; Jp = 61
diffI = mp.fsum(bj[j]*((A1/n)**(mp.mpf(2*j + 1)/4)*(mp.besseli(j + mp.mpf(1)/2, 2*mp.sqrt(A1*n)) - mp.besseli(-j - mp.mpf(1)/2, 2*mp.sqrt(A1*n)))) for j in range(Jp))
report(f'Sec. 4 Remark: the two forms of the cut series (J = 61, n = 6400) differ by {mp.nstr(abs(diffI), 3)} (e^(-0.17 sqrt n) = {mp.nstr(mp.exp(-0.17*80), 3)}); 0.4204', abs(diffI) < mp.exp(-0.17*80) and abs(math.sqrt(Vf/2)/(math.e*0.48)*0.77 - 0.4204) < 1e-4)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
