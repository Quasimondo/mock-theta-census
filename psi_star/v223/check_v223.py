"""Independent check of docs/addendum-v223.md (Claude Opus). Own code (numpy, mpmath); nothing from side.py."""
import sys, time, math
import numpy as np
import mpmath as mp
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
V = float(mp.clsin(2, mp.pi/3))
# Clausen function on a fine table (mpmath), interpolated; and Cl2' = -log(2 sin(y/2)) exactly
ys = np.linspace(0, 2*math.pi, 400001)
cl = np.array([float(mp.clsin(2, y)) for y in ys[::10]]); cl = np.interp(ys, ys[::10], cl)
def Cl2(y): return np.interp(np.mod(y, 2*math.pi), ys, cl)
# A: the lemma directly from Phi_i on a grid of u (|u| <= 14) and s (0 .. 80)
u = np.arange(-14, 14, 0.0002)
x = np.mod(u + math.pi/2, 2*math.pi)
Re = -u*u/2 + (math.pi**2/6 - x*(2*math.pi - x)/4)/2
Im = Cl2(u + math.pi/2)/2
best = (-1, 0, 0)
for s in np.arange(0, 80.0001, 0.005):
    v = (Re - s*Im)/(1 + s*s); i = int(np.argmax(v))
    if v[i] > best[0]: best = (float(v[i]), s, float(u[i] + math.pi/2))
report(f'P283: max (Re Phi_i - s Im Phi_i)/(1 + s^2) over |u| <= 14, 0 <= s <= 80 = {best[0]:.6f} at s = {best[1]:.3f}, x\' = {best[2]:.4f} (text 0.026324 at 8.165, -0.5165) <= 0.0265',
       best[0] <= 0.0265 and abs(best[0] - 0.026324) < 2e-6 and abs(best[1] - 8.165) < 0.02 and abs(best[2] + 0.5165) < 0.002)
# the two functions N0, N1 and the case split
y = np.arange(0.0005, math.pi, 0.0005); cly = Cl2(y)
def N0(y, s, cly): return -math.pi**2/24 - 3/8*y*y - 3*math.pi/4*y + s/2*cly
def N1(y, s, cly): return -3/8*(5*math.pi/3 - y)**2 + s/2*cly
b0 = max((np.max(N0(y, s, cly))/(1 + s*s), s) for s in np.arange(0, 60, 0.005))
b1 = max((np.max(N1(y, s, cly))/(1 + s*s), s) for s in np.arange(0, 60, 0.005))
report(f'P283: max N0/(1+s^2) = {b0[0]:.6f} at s = {b0[1]:.3f}; max N1/(1+s^2) = {b1[0]:.6f} at s = {b1[1]:.2f} (text 0.026324, 0.010580 at 22.9)',
       abs(b0[0] - 0.026324) < 2e-6 and abs(b1[0] - 0.010580) < 5e-6 and abs(b1[1] - 22.9) < 0.1)
# N0, N1 equal the left side on the two intervals j = 0, 1
ok = True
for yy in (0.3, 1.1, 2.5):
    for s in (4, 9):
        uu0 = -yy - math.pi/2; uu1 = 2*math.pi - yy - math.pi/2
        for uu, Nf in ((uu0, N0), (uu1, N1)):
            xx = mp.mpf(uu); P = -xx**2/2 + mp.polylog(2, 1j*mp.expj(xx))/2
            ok &= abs(float(mp.re(P) - s*mp.im(P)) - float(Nf(yy, s, float(mp.clsin(2, yy))))) < 1e-12
report('P283: N0 and N1 are the left side for x\' = -y and x\' = 2 pi - y', ok)
chk = [(-math.pi**2/24 + math.pi/6*3*math.exp(-3*math.pi/6)) < -0.0847 + 1e-4, math.pi/6/20 <= 0.02618, V/2/20 <= 0.02538,   # 0.025374, printed as 0.02537
       3*V/2 - math.pi**2/6 < 0, 10*float(mp.clsin(2, 0.005)) < 0.315, -math.pi**2/24 + 0.315 < 0, (V/2)**2 - 4*0.0265*20.1265 < 0]
report('P283: the pieces outside the grid (s <= 3: -0.0847; s >= 20: 0.02618, 0.02537; y <= 0.005; j not 0, 1)', all(chk), f'{chk.count(False)} false')
report('Cor 89 (c): V/36 + 0.0265 = %.4f < V/18 = %.4f; 0.0265/4, 0.0265/9' % (V/36 + 0.0265, V/18), V/36 + 0.0265 < V/18)
# M89
R = 0.48
G = lambda k, s: k*(1 - np.log(k*np.sqrt(1 + np.asarray(s)**2)/R))
need = lambda s: V*s/(2*(1 + s*s)) - V/36
sg = np.linspace(0.001, 30, 300001)
nz = sg[(need(sg) > 0)]
k_end = math.e*R/math.sqrt(1 + 17.94**2)
Rneed = None
for Rt in np.arange(0.48, 0.7, 0.0005):
    ke = math.e*Rt/math.sqrt(1 + 17.94**2)
    if ke*(1 - math.log(ke*math.sqrt(2)/Rt)) >= need(1): Rneed = Rt; break
s1 = np.linspace(0.37, 5, 50001); s2 = np.linspace(5, 17.94, 50001)
m1 = np.min(G(0.15, s1) - need(s1)); m2 = np.min(G(0.07, s2) - need(s2)); m3 = min(G(k, 5) - need(5) for k in np.linspace(0.07, 0.15, 801))
def bess_exp(k):
    c = np.linspace(0.05, 50, 200001)
    return np.min(k*(np.log(k*c/R) - 1) + np.sqrt((V/(2*c))**2 + (V*c/36)**2))
be = [bess_exp(k) for k in (0.07, 0.084, 0.15)]
cross = [k for k in np.arange(0.06, 0.09, 0.0001) if bess_exp(k) <= V/18][0]
chk = [abs(nz[0] - 0.056) < 2e-3 and abs(nz[-1] - 17.94) < 1e-2, abs(need(1) - 0.2255) < 1e-4, abs(V/4 - V/36 - 0.2255) < 1e-4, abs(k_end - 0.0726) < 1e-4,
       abs(G(k_end, 1) - 0.1846) < 1e-4, abs(need(1) - G(k_end, 1) - 0.0409) < 1e-4, abs(Rneed - 0.586) < 2e-3,
       abs(m1 - 0.0107) < 2e-4, m2 >= 0.0013, m3 >= 0.0107 - 2e-4,
       all(abs(a - b) < 2e-4 for a, b in zip(be, (0.0583, 0.0496, 0.0273))), abs(cross - 0.0728) < 2e-4,
       abs(0.9*(1 + math.log(R/(0.9*0.40))) - 1.158) < 1e-3, abs(max(V*(s/(2*math.sqrt(1 + s*s)) - math.sqrt(1 + s*s)/36) for s in np.linspace(0, 20, 20001)) - 0.3953) < 1e-4]
report(f'M89: need > 0 on ({nz[0]:.3f}, {nz[-1]:.2f}), need(1) = 0.2255; one J: kappa = {k_end:.4f}, G(1) = {G(k_end, 1):.4f}, R needed {Rneed:.4f}; two cuts: margins {m1:.4f}, {m2:.4f} (text 0.0013; G(0.07, 17.94) = {float(G(0.07, 17.94)):.4f}), {m3:.4f}; the Bessel-term exponents {be[0]:.4f}, {be[1]:.4f}, {be[2]:.4f}, crossing V/18 at kappa = {cross:.4f}; 1.158; 0.3953',
       all(chk), f'false at {[k for k, c in enumerate(chk) if not c]}')
print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
