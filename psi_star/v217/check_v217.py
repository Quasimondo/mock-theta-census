"""Independent check of docs/addendum-v217.md (Claude Opus). Own code (mpmath, numpy); nothing from circle.py.
Parts: A Lemma P265; B Lemma P266 (grid and the arithmetic of the four cases); C Lemma P267 (c) on a grid;
D Lemma P267 (b) and the numbers of section 5; E Theorem 230 (a) by a scan of the circle, the cases of its proof;
F Corollary 81.
"""
import sys, time, math, random
import numpy as np
import mpmath as mp
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
mp.mp.dps = 30
V = float(mp.clsin(2, mp.pi/3)); LAM = math.sqrt(15); BLAM = math.sqrt(224)
# ---------------------------------------------------------------- A
print('Part A. Lemma P265')
def S(t, beta):
    m = np.arange(1, int(60/t) + 1)
    return float(np.sum(np.exp(-m*t/2)/(m*np.abs(1 - np.exp(-2*m*t + 1j*m*beta)))))
def dirichlet(x, N):
    best = None
    for k in range(1, N + 1):
        h = round(x*k)
        if abs(x - h/k) <= 1/(k*N) + 1e-15 and math.gcd(h, k) == 1: return h, k
    raise ValueError
random.seed(5)
worst = -1e9; cnt = 0
for t in (0.01, 0.0025, 0.0009):
    N = int(t**-0.5)
    betas = [random.uniform(0, 2*math.pi) for _ in range(150)]
    for k in range(1, 6):
        for h in range(0, 2*k):
            if math.gcd(h, k) != 1: continue
            for dd in (0, 1, 3, 10, -2):
                betas.append(2*math.pi*h/k + dd*t)
    for beta in betas:
        h, k = dirichlet(beta/(2*math.pi), N)
        b0 = beta - 2*math.pi*h/k
        y = abs(complex(2*t, -b0))
        ex = (S(t, beta) - math.pi**2/(6*k*k*y))/(t**-0.5*math.log(1/t))
        worst = max(worst, ex); cnt += 1
report(f'P265: (S - pi^2/(6k^2|y|))/(t^(-1/2) log(1/t)) <= {worst:.3f} over {cnt} (t, beta) (random and near h/k, k <= 5)', worst < 1)
# the function 1/(1 - e^{-w}) - 1/w is bounded on Re w >= 0, |Im w| <= pi
mx = max(abs(1/(1 - np.exp(-w)) - 1/w) for w in [complex(x, y) for x in np.linspace(1e-6, 30, 300) for y in np.linspace(-math.pi, math.pi, 121)] if abs(w) > 1e-9)
report(f'P265: |1/(1 - e^-w) - 1/w| <= {mx:.3f} on Re w > 0, |Im w| <= pi (grid)', mx < 10)
# ---------------------------------------------------------------- B
print('Part B. Lemma P266')
xs = np.linspace(0, 2*math.pi, 200001)
cl = np.array([float(mp.clsin(2, x)) for x in xs[::20]])
cl = np.interp(xs, xs[::20], cl)
def Cl2(x): return np.interp(np.mod(x, 2*math.pi), xs, cl)
def RePhi_i(u):
    x = np.mod(u + math.pi/2, 2*math.pi)
    return -u*u/2 + (math.pi**2/6 - x*(2*math.pi - x)/4)/2
u = np.arange(-14, 14, 0.0005)
Re = RePhi_i(u); Im = Cl2(u + math.pi/2)/2
mx = -1
for s in np.arange(0, 60.0001, 0.05):
    mx = max(mx, float(np.max((Re - s*Im)/(1 + s*s))))
report(f'P266: max (Re Phi_i - s Im Phi_i)/(1 + s^2) on |u| <= 14, 0 <= s <= 60 = {mx:.4f} <= 0.035', mx <= 0.035)
# the arithmetic of the proof
Ls = lambda s: math.pi/6*math.exp(-3*math.pi/(2*s))
r = lambda s: 0.035*s + 0.4462/s
chk = [0.4462 < 0.035 + math.pi**2/24, Ls(6.3) < 0.2479, 2*math.sqrt(0.035*0.4462) > 0.2499]
for (lo, hi), (Lb, rb) in zip([(6.3, 7.5), (7.5, 9.5), (9.5, 12.5), (12.5, 15)], [(0.2794, 0.2913), (0.3189, 0.3219), (0.3592, 0.3794), (0.3825, 0.4731)]):
    chk += [Ls(hi) < Lb, r(lo) > rb]
chk += [math.pi/6 <= 0.035*15, abs(math.pi/math.log(2) - 4.53) < 0.01]
beta_b = lambda s: -math.pi**2/6 + max(0, s*math.log(2)/2 - math.pi/2)**2/1.5
chk += [abs(beta_b(10) - 0.749) < 1e-3, 0.035*(1 + 4.53**2) >= 0.753 - 1e-3, all(beta_b(s) <= 0.035*(1 + s*s) for s in np.linspace(0, 10, 1001))]
root = (V/2 + math.sqrt(V*V/4 - 4*0.035*(0.035 + math.pi**2/6)))/(2*0.035)
chk += [abs(root - 9.39) < 0.01, (V/2)**2 - 4*0.035*(0.035 + 20.1) < 0, (3/8)*(7*math.pi/3)**2 > 20.1]
# the three bounds of the proof divided by 1 + s^2 on 0 < s <= 200
ss = np.linspace(1e-3, 200, 200000)
b1 = (-math.pi**2/24 + np.pi/6*ss*np.exp(-3*np.pi/(2*ss)))/(1 + ss**2)
b2 = np.minimum(ss*V/2 - math.pi**2/6, -math.pi**2/6 + np.maximum(0, ss*math.log(2)/2 - math.pi/2)**2/1.5)/(1 + ss**2)
b3 = (ss*V/2 - 20.1)/(1 + ss**2)
chk += [b1.max() < 0.0295, b2.max() < 0.0279, b3.max() < 0.0033]
report(f'P266: the arithmetic of the four cases (interval table, 0.749, 0.753, 9.39, negative discriminant); the three bounds / (1+s^2) at most {b1.max():.4f}, {b2.max():.4f}, {b3.max():.4f}', all(chk), f'{chk.count(False)} false')
# ---------------------------------------------------------------- C
print('Part C. Lemma P267 (c)')
def RePhi_1(u):
    x = np.mod(u, 2*math.pi)
    return -u*u/2 + (math.pi**2/6 - x*(2*math.pi - x)/4)/2
u = np.arange(-30, 30, 0.001)
Re1 = RePhi_1(u); Im1 = Cl2(u)/2
worst = -1
for s in list(np.arange(-60, 60.001, 0.1)):
    rhs = math.pi**2/12 + (math.pi/6)*abs(s)*math.exp(-math.pi/(2*abs(s))) if s != 0 else math.pi**2/12
    worst = max(worst, float(np.max(Re1 - s*Im1)) - rhs)
report(f'P267 (c): max of Re Phi_1 - s Im Phi_1 - (pi^2/12 + (pi/6)|s| e^(-pi/(2|s|))) on |u| <= 30, |s| <= 60 = {worst:.2e} <= 0', worst <= 1e-9)
bb = lambda sg: (math.pi**2/12 + math.pi/6*abs(sg)*math.exp(-math.pi/(2*abs(sg))))/(1 + sg*sg)
report('P267 (c): b(1), b(sqrt15), b(15) = %.3f, %.3f, %.3f (text 0.466, 0.136, 0.035)' % (bb(1), bb(LAM), bb(15)),
       abs(bb(1) - 0.466) < 1e-3 and abs(bb(LAM) - 0.136) < 1e-3 and abs(bb(15) - 0.035) < 1e-3)
# ---------------------------------------------------------------- D
print('Part D. Lemma P267 (b) and section 5')
mp.mp.dps = 30
def g(c, tau):
    # where g is exponentially small (sigma < 0) the terms reach e^{0.44/t}: the working precision and the stopping
    # rule are taken relative to the largest term, not to the sum
    dps = 40 + int(1.0/mp.re(tau)/2.3)
    with mp.workdps(dps):
        tau = mp.mpc(tau); Q = mp.exp(-2*tau); e = mp.exp(-tau); s = 0; term = mp.mpc(1); n = 0; Qn = mp.mpc(1); en = mp.mpc(1); big = 0
        while True:
            s += term; big = max(big, abs(term))
            if n > 5 and abs(term) < mp.mpf(10)**-(dps - 10)*big: return +s
            n += 1; Qn *= Q; en *= e; term = term*c*en/(1 - Qn)
b1 = -17*mp.sqrt(3)*1j/216            # beta_1 (v190, v213)
rows = []
for sg in (6, 10, 14):
    t = mp.mpf('0.002'); tau = t*(1 + 1j*sg)
    val = g(1j, tau)/(mp.exp(1j*mp.clsin(2, mp.pi/3)/(2*tau))*(2/mp.sqrt(3))**0.5)
    rows.append(abs(val - 1 - b1*tau)/abs(tau)**2)
report('P267 (b): g_i in the wide sector, |g/lead - 1 - beta_1 tau|/|tau|^2 at sigma = 6, 10, 14 (t = 0.002): ' + ', '.join(mp.nstr(r, 3) for r in rows), all(0.1 < r < 0.2 for r in rows))
neg = [(sg, float(mp.mpf('0.002')*mp.log(abs(g(1j, mp.mpf('0.002')*(1 + 1j*mp.mpf(sg))))))) for sg in (-0.5, -2, -5, -8, -11, -14)]
okn = all(v < 0.035 for _, v in neg) and all(abs(v - sg*V/(2*(1 + sg*sg))) < 0.003 for sg, v in neg[:4])
report('P267 (b): t log|g_i| at sigma < 0: ' + ', '.join(f'{v:.3f}' for _, v in neg) + ' (below 0.035; equal to sigma V/(2(1+sigma^2)) to 0.003 for sigma = -0.5 to -8, larger beyond; the table of sec. 5 has -0.157 at sigma = -0.5)', okn)
pos = [(sg, float(mp.mpf('0.002')*mp.log(abs(g(1, mp.mpf('0.002')*(1 + 1j*mp.mpf(sg))))))) for sg in (1, 2, 4, 8, 12, 15)]
okp = all(v <= bb(sg) for sg, v in pos) and all(abs(v - float(mp.pi**2/(20*(1 + sg*sg)))) < 0.002 for sg, v in pos)
report('P267 (c), sec. 5 item 1 (ii): t log|g_1| at sigma = 1 .. 15: ' + ', '.join(f'{v:.4f}' for _, v in pos) + ' (below b(sigma), close to pi^2/(20(1+sigma^2)))', okp)
# ---------------------------------------------------------------- E
print('Part E. Theorem 230 (a)')
def O_val(q):
    s = 0; term = mp.mpc(1); m = 0; q2 = q*q; q2m = mp.mpc(1)
    while True:
        s += term
        if m > 5 and abs(term) < mp.mpf(10)**-20*max(1, abs(s)): return s
        m += 1; q2m *= q2; term = term*q**m/(1 - q2m)
mp.mp.dps = 25
t = 0.01
best = (-1, None); near = {}
for th in np.arange(0, math.pi + 1e-9, 0.004):
    if th < BLAM*t or abs(th - math.pi) < BLAM*t or abs(th - math.pi/2) < LAM*t: continue
    val = t*float(mp.log(abs(O_val(mp.exp(-t + 1j*th)))))
    if val > best[0]: best = (val, th)
    for name, c in (('pi/3', math.pi/3), ('pi/4', math.pi/4), ('2pi/5', 2*math.pi/5)):
        if abs(th - c) < 0.003: near[name] = val
report(f'Thm 230 (a): largest t log|O(q)| outside the sectors at t = 0.01 is {best[0]:.4f} at theta = {best[1]:.3f} (2pi/3 = 2.094; pi^2/180 = 0.0548 plus the t^(-1/2)log(1/t) term)',
       abs(best[1] - 2*math.pi/3) < 0.01 and best[0] < 0.0548 + 0.06)
print('    near pi/3, pi/4, 2pi/5: ' + ', '.join(f'{k}: {v:.4f}' for k, v in near.items()))
chk = [abs(math.pi**2/(6*30) - math.pi**2/180) < 1e-15, abs(math.pi**2/(6*4*8) - math.pi**2/192) < 1e-15, abs(math.pi**2/(6*9*8) - math.pi**2/432) < 1e-15,
       abs(math.pi**2/(6*16*2) - math.pi**2/192) < 1e-15, math.sqrt(1 + BLAM**2) == 15, abs(0.035/4 - 0.00875) < 1e-15]
report('Thm 230 (a), (b): the cases k = 1, 2, 3, >= 4 of the proof (pi^2/180, /192, /432, /192), (1 + Lambda^2)^(1/2) = 15, 0.035/4', all(chk))
# ---------------------------------------------------------------- F
print('Part F. Corollary 81')
sg = np.linspace(0, 20, 200001); fn = (math.pi/6*sg - math.pi**2/6)/(1 + sg**2)
report(f'Cor 81: max ((pi/6) sigma - pi^2/6)/(1 + sigma^2) = {fn.max():.4f} at sigma = {sg[fn.argmax()]:.2f} < pi^2/180', fn.max() < 0.041 + 5e-5 and abs(sg[fn.argmax()] - 6.44) < 0.01 and fn.max() < math.pi**2/180)
mp.mp.dps = 30
ok = True
for tau in (mp.mpc('0.05', '0.1'), mp.mpc('0.02', '-0.2')):
    th4 = mp.jtheta(4, 0, mp.exp(-tau)); tr = mp.sqrt(mp.pi/tau)*mp.nsum(lambda n: mp.exp(-mp.pi**2*(n + 0.5)**2/tau), [-mp.inf, mp.inf])
    ok &= abs(th4 - tr) < 1e-20
report('Cor 81: theta_4(e^-tau) = (pi/tau)^(1/2) sum e^(-pi^2 (n+1/2)^2/tau) at two tau', ok)
mp.mp.dps = 25
best = -1
for th in np.arange(0, math.pi + 1e-9, 0.004):
    if abs(th - math.pi) < BLAM*t or abs(th - math.pi/2) < LAM*t: continue
    q = mp.exp(-t + 1j*th)
    best = max(best, t*float(mp.log(abs(mp.jtheta(4, 0, q)*O_val(q)))))
report(f'Cor 81: largest t log|theta_4 O| outside the sectors at -1, +-i (t = 0.01) = {best:.4f}', best < 0.0548 + 0.06)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
