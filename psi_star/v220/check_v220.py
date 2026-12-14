"""Independent check of docs/addendum-v220.md (Claude Opus). Own code (mpmath, numpy); nothing from the scripts of v220.
Parts: A the identity (L1) with P from its definition; B Lemma P274; C Lemma P275 (grids with the derivative bounds of
the proof); D Lemma P276 and Corollary 86 numerically; E the exponents; F Theorem 233 and Corollary 85 against the
numbers of my check of v219.
"""
import sys, time, math, re
import numpy as np
import mpmath as mp
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
V = float(mp.clsin(2, mp.pi/3))
# ---------------------------------------------------------------- A
print('Part A. (L1)')
N = 3000
def mul(a, b):
    out = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, N + 1 - i):
                if b[j]: out[i + j] += x*b[j]
    return out
def inv_one_plus(e):          # 1/(1 + q^e) to q^N
    out = [0]*(N + 1)
    for k in range(0, N//e + 1): out[k*e] = (-1)**k
    return out
def series_mul_inv_factor(s, e, sign):   # s/(1 + sign*q^e)
    out = s[:]
    for k in range(e, N + 1): out[k] -= sign*out[k - e]
    return out
# P = sum_{m>=1} (-1)^{m-1} q^{2m^2}/(-q;q^2)_{2m}, (-q;q^2)_{2m} = prod_{k<2m}(1 + q^{2k+1})
P = [0]*(N + 1)
m = 1
while 2*m*m <= N:
    s = [0]*(N + 1); s[2*m*m] = (-1)**(m - 1)
    for k in range(2*m): s = series_mul_inv_factor(s, 2*k + 1, 1)
    P = [a + b for a, b in zip(P, s)]; m += 1
O = [0]*(N + 1); v1 = [0]*(N + 1); m = 0
while m*(m + 1)//2 <= N:
    s = [0]*(N + 1); s[m*(m + 1)//2] = 1; s2 = s[:]
    for k in range(1, m + 1): s = series_mul_inv_factor(s, 2*k, -1); s2 = series_mul_inv_factor(s2, 2*k, 1)
    O = [a + b for a, b in zip(O, s)]; v1 = [a + b for a, b in zip(v1, s2)]; m += 1
th = [0]*(N + 1); j = 0
while j*j <= N: th[j*j] += 1 if j == 0 else 2*(-1)**j; j += 1
lhs = mul(th, O); rhs = [(-1)**n*v1[n] - 2*P[n] for n in range(N + 1)]
report('(L1): theta_4 O = v1(-q) - 2P with P from its definition, exact to q^3000', lhs == rhs)
# ---------------------------------------------------------------- B
print('Part B. Lemma P274')
mp.mp.dps = 25
worst_a = worst_b = 0
roots = [(h, k) for k in range(1, 6) for h in range(0, 2*k) if math.gcd(h, k) == 1]
for (h, k) in roots:
    zeta = mp.expj(mp.pi*h/k); nu = k; eps = (-1)**nu*zeta**nu; eps = mp.nint(mp.re(eps))
    for t in (mp.mpf('0.004'), mp.mpf('0.001')):
        for sg in (0, 3, -12, 30):
            tau = t*(1 + 1j*sg); q = zeta*mp.exp(-tau)
            for Mt in (0.05, 0.3, 1, 3):
                M = int(Mt/t)
                L = -mp.fsum(mp.log(abs(1 + q**(2*kk + 1))) for kk in range(M))
                main = mp.re((mp.polylog(2, eps) - mp.polylog(2, eps*mp.exp(-2*nu*M*tau)))/(2*nu*nu*tau))
                worst_a = max(worst_a, abs(L - main)/mp.log(2/t))
                if (h, k) == (0, 1):
                    Lb = -mp.fsum(mp.log(abs(1 + q**(2*kk))) for kk in range(1, M + 1))
                    mb = mp.re((-mp.pi**2/12 - mp.polylog(2, -mp.exp(-2*M*tau)))/(2*tau))
                    worst_b = max(worst_b, abs(Lb - mb)/mp.log(2/t))
report(f'P274 (a): |difference| <= {mp.nstr(worst_a, 3)} log(2/t) for {len(roots)} roots (k <= 5), t = 0.004, 0.001, sigma = 0, 3, -12, 30, Mt = 0.05 .. 3; (b): <= {mp.nstr(worst_b, 3)} log(2/t)', worst_a < 1 and worst_b < 1)
ok = all(((-1)**k*mp.expj(mp.pi*h/k)**k - (-1)**(h + k)) == 0 or abs((-1)**k*mp.expj(mp.pi*h/k)**k - (-1)**(h + k)) < 1e-20 for (h, k) in roots)
report('P274: nu = k and epsilon = (-1)^(h+k) for zeta = e^{i pi h/k}', ok)
# ---------------------------------------------------------------- C
print('Part C. Lemma P275')
phi = (1 + 5**0.5)/2
e0 = lambda Y: -Y*Y/8 + 0.5*(float(mp.pi**2/6) - float(mp.polylog(2, math.exp(-Y))))
Ystar = 2*math.log(phi)
report(f'P275 (c): the maximum of E^-(Y; 0) is at Y = 2 log phi with the value pi^2/20 (e = {e0(Ystar):.10f}); Li2(phi^-2) = pi^2/15 - log^2 phi',
       abs(e0(Ystar) - math.pi**2/20) < 1e-12 and abs(float(mp.polylog(2, phi**-2)) - (math.pi**2/15 - math.log(phi)**2)) < 1e-14 and abs((1 - phi**-2)**2 - phi**-2) < 1e-14)
def Egrid(sign, sgs, Ymax=2.62, dx=2e-5):
    x = np.arange(dx, Ymax + dx/2, dx)
    out = []
    for s in sgs:
        t1 = complex(1, s)
        if sign > 0:
            g = np.log(np.abs(1 + np.exp(-x*t1)))
            I = np.concatenate([[0], np.cumsum((np.concatenate([[math.log(2)], g[:-1]]) + g)/2*dx)])
        else:
            reg = np.log(np.abs((1 - np.exp(-x*t1))/(x*t1)))
            Ireg = np.concatenate([[0], np.cumsum((np.concatenate([[0.0], reg[:-1]]) + reg)/2*dx)])
            xx = np.concatenate([[0], x])
            I = Ireg + np.where(xx > 0, xx*np.log(np.maximum(xx, 1e-300)*abs(t1)) - xx, 0)
        xx = np.concatenate([[0], x])
        out.append(-xx*xx/8 - I/2)
    return np.concatenate([[0], x]), np.array(out)
sgs = np.arange(0, 30.0001, 0.02)
xx, Ep = Egrid(1, sgs)
i, jx = np.unravel_index(np.argmax(Ep), Ep.shape)
# derivative bounds of the proof on cells of the text: |dE/dY| <= Y/4 + max(log2, -log(1-e^-Y))/2, |dE/dsigma| <= Y/2
dEdY = xx/4 + 0.5*np.maximum(math.log(2), -np.log(1 - np.exp(-np.maximum(xx, 1e-12))))
margin_p = np.max(Ep + 0.01*xx[None, :] + 0.0075*xx[None, :]*dEdY[None, :])      # half cell in sigma (0.01) and in Y (0.75 %)
Echk = -0.228**2/8 - 0.5*float(mp.re((mp.polylog(2, -mp.exp(-0.228*mp.mpc(1, 18.24))) + mp.pi**2/12)/mp.mpc(1, 18.24)))
report(f'P275 (a): max E+ on the grid = {Ep.max():.4f} at sigma = {sgs[i]:.2f}, Y = {xx[jx]:.3f} (mpmath at (18.24, 0.228): {Echk:.5f}; the text names 0.0133 at 15.84, 0.265, a smaller local maximum); with the cell variation {margin_p:.4f} <= 0.03',
       margin_p <= 0.03 and abs(Ep.max() - Echk) < 1e-4)
sgm = np.arange(10, 30.0001, 0.02)
xx, Em = Egrid(-1, sgm)
i, jx = np.unravel_index(np.argmax(Em), Em.shape)
margin_m = np.max(Em + 0.01*xx[None, :] + 0.0075*xx[None, :]*dEdY[None, :])
report(f'P275 (b): max E- on the grid for 10 <= sigma <= 30 = {Em.max():.4f} at sigma = {sgm[i]:.2f}, Y = {xx[jx]:.3f} (text 0.0504 at 10, 0.108); with the cell variation {margin_m:.4f} <= 0.058',
       abs(Em.max() - 0.0504) < 2e-4 and margin_m <= 0.058)
# spot check of the closed forms against the integral forms
ok = True
for s, Y in ((3.0, 0.4), (15.84, 0.265), (10, 0.108)):
    t1 = mp.mpc(1, s)
    Epc = -Y*Y/8 - 0.5*mp.re((mp.polylog(2, -mp.exp(-Y*t1)) + mp.pi**2/12)/t1)
    Emc = -Y*Y/8 + 0.5*mp.re((mp.pi**2/6 - mp.polylog(2, mp.exp(-Y*t1)))/t1)
    Epi = -Y*Y/8 - 0.5*mp.quad(lambda x: mp.log(abs(1 + mp.exp(-x*t1))), [0, Y])
    Emi = -Y*Y/8 - 0.5*mp.quad(lambda x: mp.log(abs(1 - mp.exp(-x*t1))), [0, Y])
    ok &= abs(Epc - Epi) < 1e-12 and abs(Emc - Emi) < 1e-10
report('P275: the two forms of E+ and E- agree (three points)', ok)
report('P275: Y <= 0.01 gives E <= 0.0281; Y >= 2.62 gives E < 0', 0.5*float(mp.quad(lambda x: -mp.log(1 - mp.exp(-x)), [0, 0.01])) <= 0.0281 and -2.62**2/8 + math.pi**2/12 < 0)
# ---------------------------------------------------------------- D
print('Part D. Lemma P276, Corollary 86')
def Pval(q, tol=mp.mpf(10)**-30):
    s = 0; m = 1; den = mp.mpc(1); qq = q*q
    while True:
        den *= (1 + q**(4*m - 3))*(1 + q**(4*m - 1))
        term = (-1)**(m - 1)*q**(2*m*m)/den; s += term
        if m > 3 and abs(term) < tol*max(1, abs(s)) and abs(q)**(2*m*m) < tol: return s
        m += 1
def v1val(q, tol=mp.mpf(10)**-30):
    s = 0; m = 0; den = mp.mpc(1); term = mp.mpc(1)
    while True:
        s += term
        if m > 3 and abs(term) < tol*max(1, abs(s)): return s
        m += 1; den = 1 + q**(2*m); term = term*q**m/den
mp.mp.dps = 40
t = mp.mpf('0.002')
rowsP = [float(t*mp.log(abs(Pval(-mp.exp(-t*(1 + 1j*s)))))) for s in (10, 12, 15, 20, 30)]
ok = all(abs(a - b) < 5e-4 for a, b in zip(rowsP, (0.0534, 0.0449, 0.0364, 0.0277, 0.0189))) and max(rowsP) <= 0.058
nearI = [float(t*mp.log(abs(Pval(1j*mp.exp(-t*(1 + 1j*s)))))) for s in (0, 2, -5, 15)]
six = [float(t*mp.log(abs(Pval(mp.expj(mp.pi/3)*mp.exp(-t*(1 + 1j*s)))))) for s in (0, 1, 3.5)]
v1r = [float(t*mp.log(abs(v1val(mp.exp(-t*(1 + 1j*s)))))) for s in (0, 3, 10, 30)]
ok &= all(abs(v) < 2e-3 for v in nearI) and all(abs(a - b) < 5e-4 for a, b in zip(six, (0.0048, 0.0212, 0.0090))) and max(v1r) <= 0.03 and all(0.0010 <= v <= 0.0021 for v in v1r)
report('P276: t log|P| at zeta = -1, sigma = 10..30: ' + ', '.join(f'{v:.4f}' for v in rowsP) + '; near i: ' + ', '.join(f'{v:.4f}' for v in nearI) +
       '; at e^(i pi/3): ' + ', '.join(f'{v:.4f}' for v in six) + '; t log|v1| near 1: ' + ', '.join(f'{v:.4f}' for v in v1r), ok)
mp.mp.dps = 30
t = 0.004; best = (-1, 0)
for th in np.arange(0, math.pi - 10*t + 1e-12, 0.0005):
    v = t*float(mp.log(abs(Pval(mp.exp(-t + 1j*th)))))
    if v > best[0]: best = (v, th)
report(f'P276 (b): scan of 0 <= theta <= pi - 10t at t = 0.004: max t log|P| = {best[0]:.4f} at theta = {best[1]:.4f} (pi - 10t = {math.pi - 10*t:.4f}); bound 0.058',
       best[0] <= 0.058 and abs(best[1] - (math.pi - 10*t)) < 0.002)
mp.mp.dps = 40
t = mp.mpf('0.002'); worst = -9
for s in (0, 1, -3, 10, 30):
    for z in (1j, -1j):
        q = z*mp.exp(-t*(1 + 1j*s)); theta4 = mp.jtheta(4, 0, q)
        Ov = mp.nsum(lambda m: q**(m*(m + 1)/2)/mp.qp(q*q, q*q, m), [0, mp.inf]) if False else None
        d = abs(v1val(-q) - 2*Pval(q))  # theta_4 O by (L1) is v1(-q) - 2P; the corollary bounds |v1(-q) - theta_4 O| = 2|P|
        worst = max(worst, float(t*mp.log(2*abs(Pval(q)))))
report(f'Cor 86 (a): t log(2|P(+-i e^-tau)|) <= {worst:.4f} for |sigma| <= 30 (bound 0.0075 + log terms)', worst <= 0.0075 + 0.01)
# ---------------------------------------------------------------- E
print('Part E. the exponents')
chk = [abs(V/16 + 0.058 - 0.12143) < 1e-5, V/16 + 0.058 < V/16 + 4*V/65, V/16 + 0.03 < V/16 + 4*V/65,
       abs(math.pi**2/(6*36) - 0.0457) < 1e-4, math.pi**2/(6*math.sqrt(1 + 30**2)) <= 0.0548 + 1e-4, abs(math.pi**2/20/9 - 0.0548) < 1e-4, 0.0548 < 0.058,
       abs(0.03/4 - 0.0075) < 1e-15, 4*(V/16 + 4*V/65)/math.sqrt(V) < 0.4999]
report('Thm 233: x = V/16 + 0.058 = 0.12143 < x* = 0.125892; the crude-bound constants 0.0457, 0.0548; (pi^2/20)/9; 0.03/4', all(chk), f'{chk.count(False)} false')
# ---------------------------------------------------------------- F
print('Part F. Theorem 233, Corollary 85 against my check of v219')
log = open('../v219/run_log_check_v219.txt').read()
rows = re.findall(r"n = (\d+), J = \d+, J4 = \d+: \(c - C_J - C4\)e\^\(-sqrt\(Vn\)/3\) = (\S+), \(-2p - C_J\) \.\.\. = (\S+), \(\(-1\)\^n V1 - C4\) \.\.\. = (\S+)", log)
for r in rows: print(f'    n = {r[0]}: (-2p - C_J) e^(-sqrt(Vn)/3) = {r[2]}, ((-1)^n V1 - C4) e^(-sqrt(Vn)/3) = {r[3]}')
ok = len(rows) == 4 and all(abs(float(r[2])) < 0.02 and abs(float(r[3])) < 1e-3 for r in rows)
report('Thm 233, Cor 85: at n = 1600 .. 6401, -2p - C_J and (-1)^n V1 - C4 are of the size e^(sqrt(Vn)/3) or less, far below e^(0.4999 sqrt n)', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
