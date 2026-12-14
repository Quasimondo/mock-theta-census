"""Independent check of docs/addendum-v219.md (Claude Opus).
Own code; nothing from fourth_cut.py. The recipe (R4) is my own of psi_star/v215/check_v215.py and the beta_j come from
my ball recipe of psi_star/v214/check_v214.py (both executed from their source).
Parts: A Lemma P272 (a); B the d^+-_j to j = 12; C Lemma P273 (c) numerically, (a) b_c(0); D Corollary 83 (a) and the
numbers of section 5; E the exponents of Theorem 232; F Theorem 232 and Corollary 84 against exact c(n), V_1(n), p(n).
"""
import sys, time, math, io, contextlib, os
import mpmath as mp
from flint import acb, arb, acb_poly, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()
mp.mp.dps = 30
def y(w): return w/(1 - w)
NN = 150
def rhohat(z, s):
    tot = mp.fsum((y(z*mp.expj(s/(mp.pi*n))) + y(z*mp.expj(-s/(mp.pi*n))))/(2*mp.pi**2*n*n) for n in range(1, NN + 1))
    return tot + y(z)/mp.pi**2*mp.polygamma(1, NN + 1) - s*s*mp.polylog(-2, z)/(2*mp.pi**4)*mp.polygamma(3, NN + 1)/6
def logprod_sum(x, base):
    lg = 0; bn = mp.mpc(1)
    while True:
        lg -= mp.log(1 - x*bn); bn *= base
        if abs(bn) < mp.mpf(10)**-28: return lg
print('Part A. Lemma P272 (a)')
ok = True; info = []
for w, tau in ((0.8*mp.expj(0.7), 0.3*mp.expj(0.5)), (0.7*mp.expj(2.6), 0.4*mp.expj(-0.3))):
    r4 = lambda s: 2*rhohat(w, 2*s) + rhohat(-w, s) - 2*rhohat(-w, 2*s)
    I = mp.quad(lambda s: mp.exp(-s/tau)*r4(s), [0, 0.5, 2, 6, 20, 80])
    lhs = logprod_sum(w, -mp.exp(-2*tau)); rhs = mp.polylog(2, w*w)/(8*tau) - mp.log(1 - w)/2 + I
    info.append(abs(lhs - rhs)); ok &= abs(lhs - rhs) < 1e-12
    ok &= all(abs(r4(s)) <= 5*abs(w)/(6*(1 - abs(w))) + 1e-15 for s in (0, 0.3, 1.7, 9))
report('P272 (a): log 1/(w; -Q) = Li2(w^2)/(8 tau) - log(1-w)/2 + int e^{-s/tau} rho4; the bound 5|w|/(6(1-|w|))', ok, 'diffs ' + ', '.join(mp.nstr(d, 2) for d in info))
print('Part B. the coefficients d^+-_j')
src = open('../v215/check_v215.py').read()
a_ = src.index("ctx.prec = 300") if "ctx.prec = 300" in src else src.index("print('Part D. the recipe (R4)')")
b_ = src.index("def a2m(x)")
ns = {'mp': mp, 'acb': acb, 'arb': arb, 'acb_poly': acb_poly, 'ctx': ctx, 'math': math}
ctx.prec = 400; mp.mp.dps = 130
exec(src[src.index("def ppolys(N):"):b_], ns)
recipe4 = ns['recipe4']
def a2m(x): return mp.mpc(mp.mpf(x.real.mid().str(110, radius=False)), mp.mpf(x.imag.mid().str(110, radius=False)))
pi6 = acb(0, arb.pi()/6).exp()
JD = 13
bp = [a2m(x) for x in recipe4(pi6, JD)]; bm = [a2m(x) for x in recipe4(-pi6, JD)]
z = mp.expj(mp.pi/4); wp, wm = mp.expj(mp.pi/6), -mp.expj(mp.pi/6)
cp = (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/8)*(1 - wp)**-0.5; cm = (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/8)*(1 - wm)**-0.5
dp = [z/2*(cp*bp[j] - cm*bm[j]) for j in range(JD + 1)]; dm = [mp.conj(cp*bp[j] + cm*bm[j])/2 for j in range(JD + 1)]
q = lambda d, j: abs(d[j]/d[j - 1])/j
ok = abs(dp[1] - mp.mpf('0.519770510954063')) < 1e-14 and abs(dm[1] - mp.mpf('0.300050372539102')*1j) < 1e-14
tab = [(4, 2.968, 3.011), (8, 3.453, 3.463), (12, 3.615, 3.619)]
ok &= all(abs(q(dp, j) - a) < 1e-3 and abs(q(dm, j) - b) < 1e-3 for j, a, b in tab)
report('B: d+_1, d-_1 and |d_j/d_(j-1)|/j at j = 4, 8, 12 as in the table: ' + '; '.join(f'{mp.nstr(q(dp, j), 4)} ({mp.nstr(q(dm, j), 4)})' for j, _, _ in tab), ok)
rate = max(abs(dp[j])*mp.mpf('0.096')**j/mp.factorial(j) for j in range(JD + 1))
report(f'P273 (c): |d^+-_j| 0.096^j/j! <= {mp.nstr(rate, 3)} (j <= 13)', rate < 3)
print('Part C. Lemma P273')
mp.mp.dps = 40
V = mp.clsin(2, mp.pi/3)
def G(c, tau, tol=mp.mpf(10)**-35):
    Q = mp.exp(-2*tau); s = 0; term = mp.mpc(1); m = 0; mQm = mp.mpc(1); e = mp.exp(-tau)
    while True:
        s += term
        if m > 5 and abs(term) < tol*max(1, abs(s)): return s
        m += 1; mQm *= -Q; term = term*c*e**m/(1 - mQm)
lo, hi = 9, 0
for c, b, cc in ((z, bp, cp), (-z, bm, cm)):
    for sg in (0, 1, 2, 3.8):
        tau = mp.mpf('0.03')/mp.sqrt(1 + sg*sg)*(1 + 1j*sg)
        val = G(c, tau)*mp.exp(-1j*V/(8*tau))/cc
        for J in (4, 8):
            r = abs(val - mp.fsum(b[j]*tau**j for j in range(J)))/abs(b[J]*tau**J)
            lo, hi = min(lo, r), max(hi, r)
report(f'P273 (c): at |tau| = 0.03, sigma = 0, 1, 2, 3.8, the remainder after 4 and 8 terms is {mp.nstr(lo, 3)} to {mp.nstr(hi, 3)} times the next term (text: 0.72 to 2.3)', 0.5 < lo and hi < 3)
x_m, x_p = mp.mpf('-1.170830807')/2, mp.mpf('0.172992335')/2
report('P273: x^+-_(4) = x^+-/2 = %s, %s; constants sigma1/4, rho_G/4 = 0.096375, kappa0/4 = 0.03927, 1/(1 - 0.05/0.096) = %.3f; (pi/2) * 0.0754 = %.4f > 0.1'
       % (mp.nstr(x_m, 7), mp.nstr(x_p, 7), 1/(1 - 0.05/0.096), math.pi/2*0.0754),
       abs(x_m + mp.mpf('0.585415')) < 1e-6 and abs(x_p - mp.mpf('0.086496')) < 1e-6 and abs(0.3855/4 - 0.096375) < 1e-9 and abs(0.15709/4 - 0.03927) < 1e-5 and abs(1/(1 - 0.05/0.096) - 2.09) < 0.01 and math.pi/2*0.0754 > 0.1184 - 1e-4)
print('Part D, F. Corollaries 83, 84, Theorem 232')
mp.mp.dps = 90
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2
ap, am = (3*(2 + mp.sqrt(3)))**-0.25, (3*(2 - mp.sqrt(3)))**-0.25
def F4(n):
    w = mp.sqrt(V*n)/2
    return mp.exp(w)/mp.sqrt(2*n)*(ap*mp.cos(w + mp.pi/4 - mp.pi*n/2) + am*mp.cos(w + mp.pi/4 + mp.pi*n/2))
def Mfmrs(n):
    w = mp.sqrt(V*n)/2; gp, gm = am/2, ap/2
    return (-1)**(n//2)*mp.exp(w)/mp.sqrt(n)*(gp + (-1)**n*gm)*(mp.cos(w) - (-1)**n*mp.sin(w))
ok = all(abs((-1)**n*Mfmrs(n) - F4(n)) < mp.mpf(10)**-70*mp.exp(mp.sqrt(V*n)/2) for n in range(1, 200))
report('Cor 83 (a): (-1)^n M(n) = F4(n) for n < 200 (with gamma+ = a-/2, gamma- = a+/2)', ok)
# beta_j
src214 = open('../v214/check_v214.py').read(); cut = src214.index("t = time.time(); al = recipe_ball")
ns2 = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir('../v214')
with contextlib.redirect_stdout(io.StringIO()): exec(src214[:cut], ns2)
os.chdir(cwd); ctx.prec = 400
be = ns2['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 45)
bj = [mp.mpc(mp.mpf(x.real.mid().str(110, radius=False)), mp.mpf(x.imag.mid().str(110, radius=False))) for x in be]
mp.mp.dps = 130; ctx.prec = 500
bp = [a2m(x) for x in recipe4(pi6, JD)]; bm = [a2m(x) for x in recipe4(-pi6, JD)]
mp.mp.dps = 90
V = mp.clsin(2, mp.pi/3); A1 = 1j*V/2; z = mp.expj(mp.pi/4)
cp = (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/8)*(1 - mp.expj(mp.pi/6))**-0.5; cm = (2/mp.sqrt(3))**0.5*mp.expj(-mp.pi/8)*(1 + mp.expj(mp.pi/6))**-0.5
dp = [z/2*(cp*bp[j] - cm*bm[j]) for j in range(JD + 1)]; dm = [mp.conj(cp*bp[j] + cm*bm[j])/2 for j in range(JD + 1)]
N = 6500
def series_coeffs(N):
    # O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m ; v1(q) = sum q^{m(m+1)/2}/(-q^2;q^2)_m ; theta_4
    O = [0]*(N + 1); v1 = [0]*(N + 1); invp = [0]*(N + 1); invm = [0]*(N + 1); invp[0] = invm[0] = 1; m = 0
    while m*(m + 1)//2 <= N:
        if m > 0:
            s = 2*m
            for k in range(s, N + 1): invp[k] += invp[k - s]           # 1/(1 - q^{2m})
            for k in range(N, s - 1, -1): pass
            # 1/(1 + q^{2m}): sum (-1)^i q^{2mi}
            for k in range(s, N + 1): invm[k] -= invm[k - s]
        e = m*(m + 1)//2
        for k in range(0, N + 1 - e): O[k + e] += invp[k]; v1[k + e] += invm[k]
        m += 1
    th = [0]*(N + 1)
    j = 0
    while j*j <= N:
        th[j*j] += (1 if j == 0 else 2*(-1)**j); j += 1
    return O, v1, th
O, v1, th = series_coeffs(N)
c = [sum(th[k]*O[n - k] for k in range(0, n + 1) if th[k]) for n in range(N + 1)]
V1 = v1
p2 = [(-1)**n*V1[n] - c[n] for n in range(N + 1)]       # = 2 p(n) by Ramanujan's identity, if it holds
# Ramanujan's identity: P = (v1(-q) - theta_4 O)/2 must have the coefficients of P; test that 2p(n) is even and that
# P(q) = sum q^{m(m+1)}... is not computed here: the identity is used as in the text, and p(n) is defined by it.
ok = all(x % 2 == 0 for x in p2)
report('Ramanujan\'s identity as used: (-1)^n V1(n) - c(n) is even for n <= 6500 (p(n) defined by it)', ok)
def B12(j, A, n): return (A/n)**(mp.mpf(2*j + 1)/4)*mp.besseli(-j - mp.mpf(1)/2, 2*mp.sqrt(A*n))
def CJ(n, J): return (-1)**n*mp.sqrt(mp.pi)*mp.re((1 + 1j)*(2/mp.sqrt(3))**0.5*mp.fsum(bj[j]*B12(j, A1, n) for j in range(J)))
def C4(n, J): return mp.sqrt(mp.pi)*mp.re(1j**(-n)*(1 - 1j)*mp.fsum(dp[j]*B12(j, 1j*V/8, n) + dm[j]*B12(j, -1j*V/8, n) for j in range(J)))
tab = {1600: (0.0116, 0.0118, -1.2e-4), 3600: (-0.00442, -0.0043, -1.2e-4), 6400: (0.00598, 0.00598, -8.3e-6), 6401: (0.000621, 0.000621, 3.2e-7)}
ok = True
for n in (1600, 3600, 6400, 6401):
    J, J4 = math.isqrt(n)//2, math.isqrt(n)//8
    sc = mp.exp(-mp.sqrt(V*n)/3)
    r1 = (c[n] - CJ(n, J) - C4(n, J4))*sc; r2 = (-p2[n] - CJ(n, J))*sc; r3 = ((-1)**n*V1[n] - C4(n, J4))*sc
    print(f'    n = {n}, J = {J}, J4 = {J4}: (c - C_J - C4)e^(-sqrt(Vn)/3) = {mp.nstr(r1, 4)}, (-2p - C_J) ... = {mp.nstr(r2, 4)}, ((-1)^n V1 - C4) ... = {mp.nstr(r3, 3)}')
    t1, t2, t3 = tab[n]
    ok &= abs(r1 - t1) < 0.02*abs(t1) + 2e-5 and abs(r2 - t2) < 0.03*abs(t2) + 2e-5 and abs(r3 - t3) < 0.1*abs(t3) + 1e-7
    ok &= abs(c[n] - CJ(n, J) - C4(n, J4)) < mp.exp(mp.mpf('0.4999')*mp.sqrt(n))
report('Thm 232, Cor 84: the table of section 5 at n = 1600, 3600, 6400, 6401; |c - C_J - C4_J4| < e^(0.4999 sqrt n)', ok)
n = 6400; w = mp.sqrt(V*n)/2
vals = [abs(c[n] - CJ(n, 40) - C4(n, J4))*mp.exp(-w) for J4 in (1, 2, 4, 6, 8, 10, 12)]
report('Sec. 5: n = 6400, |c - C_40 - C4_J4| e^(-w), J4 = 1, 2, 4, 6, 8, 10, 12: ' + ', '.join(mp.nstr(v, 2) for v in vals),
       abs(vals[0] - 2.8e-5) < 0.2e-5 and abs(vals[1] - 1.5e-7) < 0.1e-7 and all(abs(v - 8.8e-9) < 0.2e-9 for v in vals[3:]))
rows = [((-1)**n*V1[n] - F4(n))*n*mp.exp(-mp.sqrt(V*n)/2) for n in (6400, 6401, 6402, 6403)]
report('Sec. 5: ((-1)^n V1 - F4) n e^(-w) at n = 6400..6403: ' + ', '.join(mp.nstr(r, 4) for r in rows),
       all(abs(r - t) < 2e-3 for r, t in zip(rows, (-0.177, 0.0289, 0.1776, -0.0286))))
print('Part E. the exponents of Theorem 232')
Vf = float(V); k4 = Vf**0.5/32
import numpy as np
sg = np.linspace(0, math.sqrt(15), 100001); a4 = Vf*sg/(8*(1 + sg**2))
chk = [np.max(Vf/16 + a4 - 0.0392/(1 + sg**2)) <= 0.11023 + 1e-5,
       np.max(Vf/16 + a4 + k4*(np.log(k4*(1 + sg**2)/0.096) - 1)) <= 0.11485 + 1e-5 and abs(sg[np.argmax(Vf/16 + a4 + k4*(np.log(k4*(1 + sg**2)/0.096) - 1))] - math.sqrt(15)) < 1e-6,
       abs(0.9*0.05*(1 + math.log(0.096/(0.9*0.05))) - 0.0791) < 1e-4, np.max(Vf/16 + a4 - 0.0791/(1 + sg**2)) <= 0.09864 + 1e-5,
       abs(Vf/16 + Vf*math.sqrt(15)/(8*16) - 0.09414) < 1e-5, abs(4*k4/(math.e*0.096) - 0.483) < 1e-3, 1/(64*math.e**2*0.096) < 1,
       abs(Vf/16 + 4*Vf/65 - 0.125892) < 1e-6, abs(129*Vf**0.5/260 - 0.499847) < 1e-6, abs(4*(Vf/16 + 4*Vf/65)/Vf**0.5 - 0.499847) < 1e-6,
       abs(k4 - 0.03148) < 1e-5, Vf/16 - k4/4 > 0]
report('Thm 232: the exponents at +-i (0.11023, 0.11485 at lambda, 0.0791, 0.09864, 0.09414), 0.483, x* = 0.125892, 129 sqrt(V)/260 = 0.499847, n - J4/(4t) > 0', all(chk), f'{chk.count(False)} false')

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
