"""Independent check of docs/addendum-v222.md (Claude Opus). Own code (python-flint ball arithmetic, mpmath); nothing
from the script of v222. The beta_j from my ball recipe of psi_star/v214/check_v214.py (executed from its source)."""
import sys, time, math, io, contextlib, os
import numpy as np
import mpmath as mp
from flint import acb, arb, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
ctx.prec = 80; mp.mp.dps = 30
V = mp.clsin(2, mp.pi/3); Va = arb(mp.nstr(V, 28), '1e-26')
def f_arb(u): return acb(0, 1)*Va/2 + u*u/2 - ((acb(0, 1)*u).exp()*acb(0, 1)).polylog(2)/2
# A1: boundary of G' = [-1.54, 0.75] x [-1.4, 1.2]
d = 2e-4
corners = [(-1.54, -1.4), (0.75, -1.4), (0.75, 1.2), (-1.54, 1.2)]
vals = []; side_min = []
for (xa, ya), (xb, yb) in zip(corners, corners[1:] + corners[:1]):
    m = int(math.ceil(math.hypot(xb - xa, yb - ya)/d)); mn = 9
    for i in range(m):
        v = f_arb(acb(xa + (xb - xa)*i/m, ya + (yb - ya)*i/m)); vals.append(v); mn = min(mn, float(abs(v).lower()))
    side_min.append(mn)
w = arb(0)
for a_, b_ in zip(vals, vals[1:] + vals[:1]): w += (b_/a_).arg()
wn = w/(2*arb.pi())
mn = min(side_min)
# sides: bottom, right, top, left (the order of the corners)
report(f'P281 (a): min |f| on the sides (bottom, right, top, left) = ' + ', '.join(f'{x:.4f}' for x in side_min) + f'; certified bound {mn - 3*d:.4f} >= 0.482; winding number {wn.mid().str(8)} (rad {float(wn.rad()):.0e}); {len(vals)} points',
       mn - 3*d >= 0.482 and abs(float(wn.mid()) - 2) < 1e-6 and float(wn.rad()) < 1e-6 and abs(side_min[3] - 0.4833) < 1e-4)
# |f'| bound of the proof
lo = 2*math.sin(0.0154)*math.exp(-0.6); hi = 2*math.sqrt(math.sin(1.1604)**2 + math.sinh(0.7)**2)*math.exp(0.7)
lg = max(abs(math.log(lo)), abs(math.log(hi)))
bnd = math.hypot(1.54, 1.4) + 0.5*math.hypot(lg, math.pi)
smp = max(abs(mp.mpc(x, y) + 0.5j*mp.log(1 - 1j*mp.expj(mp.mpc(x, y)))) for x in np.linspace(-1.54, 0.75, 80) for y in np.linspace(-1.4, 1.2, 80))
report(f'P281 (a): 0.0169 <= |1 - e^(i u-hat)| <= 4.80 ({lo:.4f}, {hi:.3f}); |log| <= {math.hypot(lg, math.pi):.3f} < 5.15; |f\'| <= {bnd:.3f} < 4.66 (sampled max {mp.nstr(smp, 4)}); 6 used as the Lipschitz constant',
       lo >= 0.0169 and hi <= 4.80 and math.hypot(lg, math.pi) < 5.15 and bnd < 4.66 and smp < bnd)
# A2 / (c): pi |u-hat| + |f| on the part with |u-hat| <= 0.16
mn2 = 9; arg = None
for x in np.arange(-1.54, -1.40 + 1e-12, 0.002):
    for y in np.arange(-0.162, 0.162 + 1e-12, 0.002):
        u = acb(x, y); uh = u + arb.pi()/2
        v = math.pi*float(abs(uh).lower()) + float(abs(f_arb(u)).lower())
        if v < mn2: mn2, arg = v, (x, y)
report(f'P281 (c): min pi|u-hat| + |f| near the branch point = {mn2:.4f} at u = {arg[0]:.3f}{arg[1]:+.3f}i; minus (pi + 6) 0.002/sqrt2 = {mn2 - (math.pi + 6)*0.002/math.sqrt(2):.4f} >= 0.5; pi*0.16 = {math.pi*0.16:.4f}; Re u-hat >= {math.pi/2 - 1.54:.4f}; |u-hat| < 2.72 < pi',
       mn2 - (math.pi + 6)*0.002/math.sqrt(2) >= 0.5 and math.pi*0.16 > 0.5 and math.pi/2 - 1.54 > 0.0307 and math.hypot(2.3208, 1.4) < 2.72)
ok = abs(mp.diff(lambda u: V*1j/2 + u*u/2 - mp.polylog(2, 1j*mp.expj(u))/2, -mp.pi/6, 2) - mp.sqrt(3)/2*mp.expj(mp.pi/6)) < 1e-20
report('P281 (b): f\'\'(x0) = (sqrt3/2) e^{i pi/6}, so s\'(x0) = (sqrt3/2)^{1/2} e^{i pi/12}', ok)
# C: the beta_j
src214 = open('../v214/check_v214.py').read(); cut = src214.index("t = time.time(); al = recipe_ball")
ns2 = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir('../v214')
with contextlib.redirect_stdout(io.StringIO()): exec(src214[:cut], ns2)
os.chdir(cwd); ctx.prec = 400
be = ns2['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 60)
mp.mp.dps = 60
bj = [mp.mpc(mp.mpf(x.real.mid().str(70, radius=False)), mp.mpf(x.imag.mid().str(70, radius=False))) for x in be]
r = [abs(bj[j])*mp.mpf('0.48')**j/mp.factorial(j) for j in range(61)]
tab = {0: 1, 10: 8.8e-6, 20: 2.5e-9, 40: 3.9e-16, 60: 8.1e-23}
ok = all(abs(r[j] - v)/v < 0.06 for j, v in tab.items()) and max(r) == r[0]
qq = [abs(bj[j]/bj[j - 1])/j for j in (20, 40, 60)]
ok &= all(abs(a - b) < 2e-4 for a, b in zip(qq, (0.9364, 0.9607, 0.9689)))
report('Thm 235 (a), sec. 4: |beta_j| 0.48^j/j! at j = 0, 10, 20, 40, 60: ' + ', '.join(mp.nstr(r[j], 2) for j in tab) + '; |beta_j/beta_(j-1)|/j at 20, 40, 60: ' + ', '.join(mp.nstr(x, 4) for x in qq), ok)
Vf = float(V); kJ = Vf**0.5/8; m8 = math.sqrt(65)
e385 = Vf/16 + Vf*8/(2*65) + kJ*(math.log(kJ*m8/0.385) - 1); e48 = Vf/16 + Vf*8/(2*65) + kJ*(math.log(kJ*m8/0.48) - 1)
report(f'Thm 235: the term of the cut in Theorem 231 at sigma = 8: {e385:.4f} with R = 0.385, {e48:.4f} with R = 0.48; 1/(1 - 0.334/0.48) = {1/(1 - 0.334/0.48):.2f}, 1/(1 - 0.2/0.48) = {1/(1 - 0.2/0.48):.2f}',
       abs(e385 - 0.1221) < 1e-4 and abs(e48 - 0.0943) < 1e-4 and 1/(1 - 0.334/0.48) <= 3.3 and 1/(1 - 0.2/0.48) <= 1.8)
print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
