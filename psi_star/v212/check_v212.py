"""Independent check of docs/addendum-v212.md (Claude Opus).
Own code (python-flint ball arithmetic, mpmath); nothing from explicit.py or probe_formal.py.
Parts:
  1  Lemma P248 (certified): |f_i| on the boundary of G_i, winding number, |f_i'| <= 6 (bound and sample),
     the distance to u = -pi/2, the branch of Li2
  2  Lemma P249: x-, x+ by certified bisection, the angles, delta, kappa0; (b) and (c) on grids
  3  Lemma P250, Theorem 224: the constants and exponents (0.4408, G on [0, 2], 0.45 V, 3V/8, 0.662, 0.827, 3.5)
  4  Theorems 224, 225 against the numbers of my check of v211 (W* by quadrature, exact OE(n))
Observation M85 is tested for all orders in my check of v213 (Corollary 74 there).
"""
import sys, time, math, re
import numpy as np
import mpmath as mp
from flint import acb, arb, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
ctx.prec = 80
mp.mp.dps = 30
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2; x0 = -mp.pi/6; LAM = mp.sqrt(15)
Va = acb(arb(str(mp.nstr(V, 28))), 0)   # V as a ball from the 28-digit value (radius below)
Va = acb(arb(mp.nstr(V, 28), '1e-26'))
def f_arb(u):
    z = acb(0, 1)*(acb(0, 1)*u).exp()
    return acb(0, 1)*Va/2 + u*u/2 - z.polylog(2)/2
Phi_i = lambda u: -u**2/2 + mp.polylog(2, 1j*mp.expj(u))/2
f_i = lambda u: A1 - Phi_i(u)

# ---------------------------------------------------------------- 1
print('Part 1. Lemma P248')
# arb's principal polylog against mpmath's at points of G_i with Im(u + pi/2) < 0 (|z| > 1), where the branch matters
ok = True
for u in (mp.mpc(-1.3, -1.0), mp.mpc(0.5, -0.9), mp.mpc(-0.2, 0.9), mp.mpc(-1.0, -0.3)):
    a = f_arb(acb(float(u.real), float(u.imag)))
    ok &= abs(complex(a.real.mid(), a.imag.mid()) - complex(f_i(u))) < 1e-12
report('P248: arb and mpmath agree on f_i (principal Li2) at four points of G_i, two with |z| > 1', ok)
d = 2e-4
corners = [(-1.42, -1.1), (0.55, -1.1), (0.55, 1.0), (-1.42, 1.0)]
pts = []
for (xa, ya), (xb, yb) in zip(corners, corners[1:] + corners[:1]):
    m = int(math.ceil(math.hypot(xb - xa, yb - ya)/d))
    for i in range(m): pts.append(acb(xa + (xb - xa)*i/m, ya + (yb - ya)*i/m))
vals = [f_arb(u) for u in pts]
mn = min(float(abs(v).lower()) for v in vals)
w = arb(0)
for a_, b_ in zip(vals, vals[1:] + vals[:1]): w += (b_/a_).arg()
wn = w/(2*arb.pi())
report(f'P248 (a): min |f_i| on the boundary of G_i at {len(pts)} points = {mn:.4f}; minus 6d/2 > 0.30; winding number {wn.mid().str(8)} (rad {float(wn.rad()):.0e})',
       mn - 3*d > 0.30 and abs(float(wn.mid()) - 2) < 1e-6 and float(wn.rad()) < 1e-6 and 6*d < mn)
# |f_i'| <= 6: the bound of the proof, and a sample
lo = abs(2*math.sin(0.0754))*math.exp(-0.5); hi = 2*math.sqrt(math.sin(1.0604)**2 + math.sinh(0.55)**2)*math.exp(0.55)
bnd = math.hypot(1.42, 1.1) + 0.5*math.hypot(max(abs(math.log(lo)), abs(math.log(hi))), math.pi)
smp = max(abs(mp.mpc(x, yv) + 0.5j*mp.log(1 - 1j*mp.expj(mp.mpc(x, yv)))) for x in np.linspace(-1.42, 0.55, 60) for yv in np.linspace(-1.1, 1.0, 60))
report(f'P248 (a): 0.091 <= |1 - e^(i u-hat)| <= 3.7 ({lo:.3f}, {hi:.3f}); |f_i\'| <= {bnd:.3f} < 6 (sampled max {mp.nstr(smp, 4)})', lo >= 0.091 and hi <= 3.7 and bnd < 6 and smp < bnd)
report('P248 (c): pi/2 - 1.42 = %.4f >= 0.1508, pi*0.1508 = %.4f > 0.4' % (math.pi/2 - 1.42, math.pi*0.1508), math.pi/2 - 1.42 > 0.1507 and math.pi*0.1508 > 0.4)
ok = abs(f_i(x0)) < 1e-25 and abs(mp.diff(f_i, x0)) < 1e-20 and abs(mp.diff(f_i, x0, 2) - mp.sqrt(3)/2*mp.expj(mp.pi/6)) < 1e-18
report('P248 (a): x0 a double zero, f_i\'\'(x0) = (sqrt3/2) e^{i pi/6}', ok)

# ---------------------------------------------------------------- 2
print('Part 2. Lemma P249')
s1 = arb('0.2')
def absf_real(x):       # |f_i(x)| for real x as a ball
    return abs(f_arb(acb(x)))
def bis(a_, b_):
    # |f_i| - 0.2 has opposite certified signs at a_, b_
    for _ in range(45):
        m_ = (a_ + b_)/2
        v = absf_real(m_) - s1
        if v > 0: (b_ if b_ > a_ else None); 
        if (v > 0) == (absf_real(b_) - s1 > 0): b_ = m_
        else: a_ = m_
    return a_, b_
xp_lo, xp_hi = bis(float(x0), float(x0) + 1.0)
xm_lo, xm_hi = bis(float(x0), float(x0) - 1.0)
cert = all(((absf_real(x_) - s1) < 0) or ((absf_real(x_) - s1) > 0) for x_ in (xp_lo, xp_hi, xm_lo, xm_hi))
xp, xm = (xp_lo + xp_hi)/2, (xm_lo + xm_hi)/2
fp, fm = f_i(mp.mpf(xp)), f_i(mp.mpf(xm))
al_p, al_m = mp.arg(fp), mp.arg(fm)
delta = mp.mpf(x0) - xm
k0 = mp.mpf(3)/8*delta**2
print(f'    x- = {xm:.9f}, x+ = {xp:.9f} (brackets {abs(xp_hi - xp_lo):.0e}); 2alpha- = {mp.nstr(al_m, 6)}, 2alpha+ = {mp.nstr(al_p, 6)}; delta = {mp.nstr(delta, 6)}; kappa0 = {mp.nstr(k0, 6)}')
ok = cert and abs(xm + 1.170830807) < 1e-8 and abs(xp - 0.172992335) < 1e-8 and abs(al_m - mp.mpf('0.66737')) < 1e-5 and abs(al_p - mp.mpf('0.42794')) < 1e-5
ok &= abs(delta - mp.mpf('0.64723')) < 1e-5 and delta < xp - x0 and abs(k0 - mp.mpf('0.2')*mp.cos(al_m)) < 1e-9 and abs(k0 - mp.mpf('0.15709')) < 1e-5
ok &= -1.42 < xm < 0.55 and -1.42 < xp < 0.55
report('P249 (a): x-, x+, 2alpha-, 2alpha+, delta, kappa0 = (3/8) delta^2 = sigma_1 cos(2 alpha-), as in the text; both points in G_i', ok)
# (b): cos(2a - th)/cos th >= cos(2 alpha-) for 0 <= a <= alpha-, 0 <= th <= arctan(lambda)
am = float(al_m)/2
mnq = min(math.cos(2*a - th)/math.cos(th) for a in np.linspace(0, am, 301) for th in np.linspace(0, math.atan(math.sqrt(15)), 601))
report(f'P249 (b): min cos(2 alpha - theta)/cos theta = {mnq:.5f} >= cos(2 alpha-) = {math.cos(2*am):.5f}', mnq >= math.cos(2*am) - 1e-12)
# (c) on a grid of real x outside (x-, x+) and sigma in [0, lambda]
ok = True; worst = -1e9
for x in list(np.linspace(-20, xm, 400)) + list(np.linspace(xp, 20, 400)):
    P = Phi_i(mp.mpf(x))
    for sg in np.linspace(0, float(LAM), 25):
        lhs = (mp.re(P) + sg*mp.im(P))/(1 + sg*sg)          # t Re(Phi/tau)
        rhs = (V/2*sg)/(1 + sg*sg) - k0/(1 + sg*sg)          # t Re(A1/tau) - kappa0 t kappa
        worst = max(worst, lhs - rhs); ok &= lhs <= rhs + 1e-20
report(f'P249 (c): t Re(Phi_i(x)/tau) <= t Re(A1/tau) - kappa0 t kappa outside (x-, x+), sigma in [0, lambda] (grid; max of lhs - rhs {mp.nstr(worst, 3)})', ok)

# ---------------------------------------------------------------- 3
print('Part 3. constants of Lemma P250 and Theorem 224')
rho, kap = mp.mpf('0.28'), mp.sqrt(V)/8
G = lambda sg: V/4 + V*sg/(2*(1 + sg**2)) + kap*(mp.log(kap*(1 + sg**2)/rho) - 1)
gm = max(G(mp.mpf(s)) for s in np.linspace(0, 2, 20001))
e1 = V/4 + (mp.sqrt(k0**2 + V**2/4) - k0)/2
sup1 = max((V*s/2 - k0)/(1 + s*s) for s in np.linspace(0, 2, 20001))
chk = [abs(1/(1 - mp.mpf('0.2')/rho) - 3.5) < 1e-12, abs(kap - mp.mpf('0.12593')) < 1e-5, abs(4*kap/(mp.e*rho) - mp.mpf('0.662')) < 1e-3,
       abs(5*kap/(mp.e*rho) - mp.mpf('0.827')) < 1e-3, abs(e1 - mp.mpf('0.4408')) < 1e-4, sup1 <= (mp.sqrt(k0**2 + V**2/4) - k0)/2 + 1e-12,
       abs(gm - mp.mpf('0.4328')) < 1e-4 and abs(G(2) - gm) < 1e-12, abs(G(1) - mp.mpf('0.3682')) < 1e-4,
       abs(mp.mpf('0.9')*0.2/(mp.e*rho))**1 > 0 and abs(-0.9*0.2*(1 + mp.log(rho/(0.9*0.2))) + mp.mpf('0.2595')) < 1e-4,
       abs(V/4 + V/5 - mp.mpf('0.45')*V) < 1e-20 and abs(mp.mpf('0.45')*V - mp.mpf('0.4567')) < 1e-4, abs(3*V/8 - mp.mpf('0.3806')) < 1e-4,
       max(e1, gm, mp.mpf('0.45')*V, 3*V/8) < V/2, abs(mp.mpf('0.9')*mp.sqrt(V) - mp.mpf('0.90670')) < 1e-5,
       abs(2*mp.mpf('0.45')*V/mp.sqrt(V) - mp.mpf('0.9')*mp.sqrt(V)) < 1e-25, abs(mp.mpf('0.26')*2/mp.sqrt(V) - mp.mpf('0.51615')) < 1e-5,
       abs(kap*2/mp.sqrt(V) - mp.mpf('0.25')) < 1e-25]
report('P250, Thm 224: 3.5; kappa = sqrt(V)/8; 0.662, 0.827; 0.4408; max G on [0,2] = 0.4328 at 2, G(1) = 0.3682; 0.2595; 0.45V = 0.4567; 3V/8; all < V/2; 0.9 sqrt V = 0.9067; J\' = floor(sqrt n/4)',
       all(chk), f'{chk.count(False)} false')

# ---------------------------------------------------------------- 4
print('Part 4. Theorems 224, 225 against my check of v211')
log = open('../v211/run_log_check_v211.txt').read()
rows = re.findall(r'n = (\d+): J = \d+, J\' = \d+; \|W\* - W_J\'\| = e\^\(([\d.]+) sqrt n\).*?\|OE - M_J - \(-1\)\^n W_J\'\| = e\^\(([\d.]+) sqrt n\)', log)
rows2 = re.findall(r'n = (\d+): \|OE - M_J - \(-1\)\^n W_J\'\| = e\^\(([\d.]+) sqrt n\)', log)
for r in rows: print(f'    n = {r[0]}: W* - W_J\' = e^({r[1]} sqrt n) against 0.9067; OE - M_J - (-1)^n W_J\' = e^({r[2]} sqrt n) against 0.994')
for r in rows2: print(f'    n = {r[0]}: OE - M_J - (-1)^n W_J\' = e^({r[1]} sqrt n) against 0.994')
ok = len(rows) == 3 and len(rows2) == 2 and all(float(r[1]) < 0.9067 and float(r[2]) < 0.994 for r in rows) and all(float(r[1]) < 0.994 for r in rows2)
report('Theorems 224, 225: the observed exponents are below 0.9067 and 0.994 (n = 400, 900, 1600, 2500, 2501)', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
