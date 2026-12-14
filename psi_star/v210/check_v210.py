"""Independent check of docs/addendum-v210.md (Claude Opus).
Own code. Nothing from borel.py. The recipe for the a_j, the arc integral M*(n) and the Bessel terms are my own
code from psi_star/v190/check_v190.py (executed from its source; checked against v190 there).
Parts:
  1  Lemma P238: the Laplace formula at several (z, tau); the bound for rho-hat; the Taylor coefficients of rho-hat
     in s give the series of Lemma P191 term by term (exact, k <= 8)
  2  Lemma P240 (certified with arb): |f| on the boundary of G, the winding number, |f'| <= 6 on G-bar (grid + margin),
     u0 a double zero, the box near u = 0 (|f| + pi|u| > rho)
  3  Lemma P241: u1, H on the line, the bound beyond 3.5, the bound for X >= 8
  4  Lemma P242: b(0); the contour integral of g_1 over Gamma = Gamma_L + Gamma_0 + Gamma_R equals g_1; the tails
     against e^{0.2445/t}; the Laplace integral of the Borel sum (b from the a_j) against g_1 up to e^{-sigma_1 kappa}
  5  Lemma P243 / Theorem 221: the numerical constants; the growth of the a_j and of the b_j
  6  Theorem 221 and Corollary 73 against M*(n) and exact OE(n)
"""
import sys, time, math, io, contextlib, ast
import mpmath as mp
import numpy as np
from flint import acb, arb, ctx
T0 = time.time()
ALL = []
def report(name, ok, extra=''):
    ALL.append(bool(ok)); print(('OK   ' if ok else 'FAIL ') + name + ('  ' + extra if extra else '')); sys.stdout.flush()

mp.mp.dps = 30
V = mp.clsin(2, mp.pi/3); A0 = mp.pi**2/20; PHI = (1 + mp.sqrt(5))/2; LAM = mp.sqrt(15)
s1, RHO, RHOG = mp.mpf(1)/4, mp.mpf('0.26'), mp.mpf('0.27')

# ---------------------------------------------------------------- 1. Lemma P238
print('Part 1. Lemma P238')
def logprod_inv(z, tau):   # log 1/(z;Q)_inf = sum_m z^m/(m(1-Q^m)), Q = e^{-2 tau}
    Q = mp.exp(-2*tau); s = 0; m = 1; zm = z
    while True:
        term = zm/(m*(1 - Q**m)); s += term
        if abs(zm) < mp.mpf(10)**-28: return s
        m += 1; zm *= z
def y(w): return w/(1 - w)
NN = 120
def rhohat(z, s):
    tot = mp.fsum((y(z*mp.expj(s/(mp.pi*n))) + y(z*mp.expj(-s/(mp.pi*n))))/(2*mp.pi**2*n*n) for n in range(1, NN+1))
    # tail: the terms are [2y(z) - (s/(pi n))^2 Li_{-2}(z) + O(s^4/n^4)]/(2 pi^2 n^2)
    return tot + y(z)/mp.pi**2*mp.polygamma(1, NN+1) - s*s*mp.polylog(-2, z)/(2*mp.pi**4)*mp.polygamma(3, NN+1)/6
ok = True; worst = 0; bnd = True
for z, tau in [(mp.mpf('0.5'), mp.mpf('0.1')), (mp.mpc('0.3', '0.4'), mp.mpc('0.05', '0.03')), (mp.mpc('-0.6', '0.2'), mp.mpc('0.2', '-0.15')),
               (mp.expj(mp.mpc('1.0', '0.3')), mp.mpc('0.04', '0.02'))]:
    lhs = logprod_inv(z, tau)
    kap = mp.re(1/tau)
    I = mp.quad(lambda s: mp.exp(-s/tau)*rhohat(z, s), [0, 2/kap, 10/kap, 40/kap, 120/kap])
    rhs = mp.polylog(2, z)/(2*tau) - mp.log(1 - z)/2 + I
    d = abs(lhs - rhs); worst = max(worst, d/abs(lhs))
    for s in (0, 0.7, 3.3, 11.0):
        bnd &= abs(rhohat(z, s)) <= abs(z)/(6*(1 - abs(z))) + 1e-12
report('P238 (a): log 1/(z;Q) = Li2/(2tau) - log(1-z)/2 + Laplace integral of rho-hat, four (z, tau)', worst < 1e-8, f'rel. diff {mp.nstr(worst, 3)}')
report('P238 (a): |rho-hat(z, s)| <= |z|/(6(1-|z|)) at 16 points', bnd)
# Taylor coefficients: rho-hat(z, s) = sum_k (-1)^{k-1} zeta(2k)/(pi^{2k} (2k-2)!) Li_{2-2k}(z) s^{2k-2}; Laplace -> B_{2k}(2tau)^{2k-1}Li/(2k)!
import sympy as sp
ok = True
for k in range(1, 9):
    lhs = (-1)**(k-1)*sp.zeta(2*k)/sp.pi**(2*k)                 # coefficient of Li_{2-2k} tau^{2k-1} after the Laplace transform
    rhs = sp.bernoulli(2*k)*2**(2*k-1)/sp.factorial(2*k)
    ok &= sp.simplify(lhs - rhs) == 0
# and the coefficient from rho-hat itself, numerically at one z: d^{2k-2}/ds^{2k-2} rho-hat(z, 0)/(2k-2)!
z = mp.mpc('0.3', '0.2')
def rh_exact(s):   # the double series summed in closed form over m for the Taylor test: sum_n (1/pi^2 n^2) Re-part form
    return rhohat(z, s)
tay = mp.taylor(rh_exact, 0, 6)
for k in range(1, 4):
    expect = (-1)**(k-1)*mp.zeta(2*k)/(mp.pi**(2*k)*mp.factorial(2*k-2))*mp.polylog(2-2*k, z)
    ok &= abs(tay[2*k-2] - expect) < 1e-6*abs(expect)
report('P238 Remark 1: rho-hat is the Borel transform of the series of Lemma P191 (exact for k <= 8; Taylor of rho-hat for k <= 3)', ok)

# ---------------------------------------------------------------- 2. Lemma P240, certified
print('Part 2. Lemma P240 (arb)')
ctx.prec = 80
def f_arb(u):     # f = A0 - Phi, Phi(u) = -u^2/2 + Li2(e^{iu})/2
    A0a = arb.pi()**2/20
    return A0a + u*u/2 - ((acb(0, 1)*u).exp()).polylog(2)/2
def absmin_lower(vals):
    return min(float(abs(v).lower()) for v in vals)
# boundary of G: |Re u| < 0.8, 0.005 < Im u < 1.3 ; grid spacing d, Lipschitz 6 -> margin 6 d/2
d = 4e-4
corners = [(-0.8, 0.005), (0.8, 0.005), (0.8, 1.3), (-0.8, 1.3)]
pts = []
for (x0, y0), (x1, y1) in zip(corners, corners[1:] + corners[:1]):
    L = math.hypot(x1 - x0, y1 - y0); m = int(math.ceil(L/d))
    for i in range(m):
        pts.append(acb(x0 + (x1 - x0)*i/m, y0 + (y1 - y0)*i/m))
vals = [f_arb(u) for u in pts]
mn = absmin_lower(vals)
# winding number: sum of principal arguments of consecutive quotients
w = arb(0)
for a_, b_ in zip(vals, vals[1:] + vals[:1]):
    w += (b_/a_).arg()
wn = w/(2*arb.pi())
report(f'P240 (a): |f| on the boundary of G >= {mn:.4f} at {len(pts)} points, margin 6d/2 = {3*d:.1e}; > rho_G', mn - 3*d > 0.27)
report(f'P240 (a): winding number of f along the boundary of G = 2 (enclosure {wn.mid().str(8)} +- {float(wn.rad()):.1e})',
       abs(float(wn.mid()) - 2) < 1e-6 and float(wn.rad()) < 1e-6 and 6*d < mn)
# |f'| <= 6 on G-bar (sampled; the analytic bound is in the text and was redone here)
fpmax = 0
for x in np.linspace(-0.8, 0.8, 81):
    for yv in np.concatenate([np.linspace(0.005, 0.05, 30), np.linspace(0.05, 1.3, 60)]):
        u = mp.mpc(x, yv)
        fpmax = max(fpmax, abs(u + 0.5j*mp.log(1 - mp.expj(u))))
ub = 1.53 + 0.5*(abs(math.log(1 - math.exp(-0.005))) + math.pi/2)
report(f'P240 (a): |f\'| on G-bar: sampled max {mp.nstr(fpmax, 4)}; analytic bound 1.53 + (|ln(1-e^-0.005)| + pi/2)/2 = {ub:.3f} < 6', fpmax < 6 and ub < 6)
u0 = 1j*mp.log(PHI)
Phi = lambda u: -u**2/2 + mp.polylog(2, mp.expj(u))/2
f = lambda u: A0 - Phi(u)
ok = abs(f(u0)) < 1e-25 and abs(mp.diff(f, u0)) < 1e-20 and abs(mp.diff(f, u0, 2) - (1 + PHI/2)) < 1e-20
report('P240 (a): u0 = i log phi: f(u0) = 0, f\'(u0) = 0, f\'\'(u0) = 1 + phi/2', ok)
# box near 0: |Re u| <= 0.085, 0.005 <= Im u <= 0.085, N = |f| + pi|u| with Lipschitz 9.2
dd = 1e-3
mnN = 1e9
for x in np.arange(-0.085, 0.085 + 1e-12, dd):
    for yv in np.arange(0.005, 0.085 + 1e-12, dd):
        u = acb(x, yv)
        mnN = min(mnN, float(abs(f_arb(u)).lower()) + math.pi*float(abs(u).lower()))
report(f'P240 (c): min(|f| + pi|u|) on the box near 0 = {mnN:.4f} (grid {dd}), minus 9.2*dd/sqrt2 = {mnN - 9.2*dd/math.sqrt(2):.4f} > rho = 0.26; pi*0.085 = {math.pi*0.085:.4f} > rho',
       mnN - 9.2*dd/math.sqrt(2) > 0.26 and math.pi*0.085 > 0.26)
report('P240 (c) margin note: f(0) = A0 - Li2(1)/2 = A0 - pi^2/12', abs(f(mp.mpc(0, 1e-30)) - (A0 - mp.pi**2/12)) < 1e-20, f'= {mp.nstr(A0 - mp.pi**2/12, 4)}')

# ---------------------------------------------------------------- 3. Lemma P241 and the path Gamma_0
print('Part 3. Lemma P241 and the path')
# the steepest descent path: u(s) with f(u(s)) = s^2/2, followed by continuation in s from 0 to s1 = sqrt(2 sigma_1)
def u_of(s_target, sign=1, steps=200):
    s_t = mp.sqrt(2*s1)*0 + s_target
    du = s_t/steps/mp.sqrt(1 + PHI/2)        # u'(0) = (1 + phi/2)^{-1/2}; predictor along the path
    prev, u = u0 - du, u0
    path = []
    for i in range(1, steps + 1):
        sv = s_t*i/steps
        unew = mp.findroot(lambda uu: f(uu) - sv**2/2, 2*u - prev)
        prev, u = u, unew
        path.append(u)
    return path
P = u_of(mp.sqrt(2*s1))
u1 = P[-1]
P2 = u_of(-mp.sqrt(2*s1), sign=-1)
ims = [mp.im(u) for u in P + P2]
ok = abs(u1 - mp.mpc('0.53996', '0.43208')) < 1e-5 and abs(f(u1) - 0.25) < 1e-20 and abs(P2[-1] + mp.conj(u1)) < 1e-15
ok &= all(abs(mp.im(Phi(u))) < 1e-15 for u in P)
report(f'P241 (b)/P242: u1 = u(s1) = {mp.nstr(u1, 8)}, f(u1) = 1/4, u(-s1) = -conj(u1), Phi real on Gamma_0; Im u on Gamma_0 in [{mp.nstr(min(ims), 5)}, {mp.nstr(max(ims), 5)}]', ok)
H = lambda u: (abs(Phi(u)) + mp.re(Phi(u)))/2
xs = np.arange(0, 3.5 - float(mp.re(u1)), 0.01)
Hv = [H(u1 + x) for x in xs]
imax = int(np.argmax([float(h) for h in Hv]))
report(f'P241 (b): max H on the line u1 + x, x up to Re u = 3.5: {mp.nstr(max(Hv), 6)} at x = {xs[imax]:.2f} (A0 - sigma_1 = {mp.nstr(A0 - s1, 6)})',
       max(Hv) < 0.2445 - 6.3e-4 + 1e-9 and imax == 0)
y1 = mp.im(u1); cL = mp.polylog(2, mp.exp(-y1))/2
bnd = lambda X: (X*y1 + cL)**2/(2*(X**2 - y1**2 - 2*cL))
okb = cL < 0.42 and abs(bnd(3.5) - 0.163) < 1e-3 and all(bnd(X) >= bnd(X + 0.5) for X in np.arange(3.5, 50, 0.5))
okb &= all(H(mp.mpc(X, y1)) <= bnd(X) + 1e-15 for X in np.arange(3.5, 40, 0.37))
report(f'P241 (b): beyond Re u = 3.5: c_L = {mp.nstr(cL, 4)} < 0.42, H <= bound, bound decreasing, bound(3.5) = {mp.nstr(bnd(3.5), 4)}', okb)
ok = True
for X in np.arange(8, 60, 0.5):
    u = mp.mpc(X, y1)
    for sg in np.linspace(-float(LAM), float(LAM), 21):
        val = (mp.re(Phi(u)) + sg*mp.im(Phi(u)))/(1 + sg*sg)
        ok &= val <= -X**2/64
        ok &= val <= H(u) + 1e-20     # (a)
report('P241 (a), (b): t Re(Phi/tau) <= H; for X >= 8, |sigma| <= lambda: t Re(Phi/tau) <= -X^2/64 (grid X <= 60)', ok)

# ---------------------------------------------------------------- 4. Lemma P242
print('Part 4. Lemma P242')
b0 = mp.sqrt(2)*mp.sqrt(PHI)/mp.sqrt(1 + PHI/2)
report('P242 (a): b(0) Gamma(1/2)/(2 pi)^{1/2} = (2/sqrt5)^{1/2}', abs(b0*mp.gamma(0.5)/mp.sqrt(2*mp.pi) - mp.sqrt(2/mp.sqrt(5))) < 1e-25,
       mp.nstr(b0*mp.gamma(0.5)/mp.sqrt(2*mp.pi), 12))
def g1(tau):     # O(e^{-tau}) from the series, O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m
    with mp.workdps(30 + int(0.5/mp.re(tau)/2.3)):
        q = mp.exp(-tau); Q = q*q; s = 0; term = mp.mpc(1); m = 0
        while True:
            s += term
            if m > 5 and abs(term) < mp.mpf(10)**-25*abs(s): return +s
            m += 1; term = term*q**m/(1 - Q**m)
def integrand(u, tau):   # (2 pi tau)^{-1/2} e^{tau/8} e^{-u^2/(2 tau) + iu/2}/(e^{iu}; Q)_inf
    Q = mp.exp(-2*tau); z = mp.expj(u)
    return mp.exp(-u*u/(2*tau) + 1j*u/2 + logprod_inv(z, tau))
def contour(tau, which):
    pref = (2*mp.pi*tau)**-0.5*mp.exp(tau/8)
    # Gamma_0 through the path points (u(-s1) ... u0 ... u(s1)), Gamma_R = u1 + x, Gamma_L = -conj(u1) - x
    nodes = (list(reversed(P2)) + [u0] + P)[::10] + [P[-1]]
    gx, gw = np.polynomial.legendre.leggauss(16)
    tot = 0
    if '0' in which:
        for a_, b_ in zip(nodes, nodes[1:]):
            tot += mp.fsum(mp.mpf(w)/2*integrand(a_ + (b_ - a_)*(1 + mp.mpf(x))/2, tau) for x, w in zip(gx, gw))*(b_ - a_)
    if 'R' in which:
        tot += mp.quad(lambda x: integrand(u1 + x, tau), [0, 0.5, 2, 5, 12])
    if 'L' in which:
        tot += mp.quad(lambda x: integrand(-mp.conj(u1) - x, tau), [0, 0.5, 2, 5, 12])   # u = -conj(u1) - x, x from infinity to 0: du = -dx
    return pref*tot
ok = True; info = []
for tau in (mp.mpc('0.08', '0'), mp.mpc('0.06', '0.04'), mp.mpc('0.05', '-0.08')):
    G = g1(tau); full = contour(tau, '0RL'); tails = contour(tau, 'RL')
    t = mp.re(tau)
    info.append(f'tau={mp.nstr(tau, 3)}: |g1 - integral over Gamma|/|g1| = {mp.nstr(abs(G - full)/abs(G), 2)}, |tails| t^{{1/2}} e^{{-0.2445/t}} = {mp.nstr(abs(tails)*mp.sqrt(t)*mp.exp(-0.2445/t), 3)}')
    ok &= abs(G - full) < 1e-12*abs(G) and abs(tails)*mp.sqrt(t)*mp.exp(-0.2445/t) < 5
for s in info: print('    ' + s)
report('P242 (b): g_1 = (2 pi tau)^{-1/2} e^{tau/8} integral over Gamma (the path of the proof); the tails are O(t^{-1/2} e^{0.2445/t})', ok)

# ---------------------------------------------------------------- 5. the a_j, the b_j, and the constants
print('Part 5. the coefficients and the constants')
src = open('../v190/check_v190.py').read().split('\n')
ns = {'__name__': 'v190', '__file__': '../v190/check_v190.py'}
with contextlib.redirect_stdout(io.StringIO()):
    exec('\n'.join(src[:122]).replace('JM = 20', 'JM = 26'), ns)
mp.mp.dps = 40
V = mp.clsin(2, mp.pi/3); A0 = mp.pi**2/20; LAM = mp.sqrt(15)
ac = [mp.re(mp.mpc(x.c())) for x in ns['a']]
# b_j Gamma(j+1/2) = (2 pi)^{1/2} (2/sqrt5)^{1/2} [e^{-tau/8} sum a_j tau^j]_j
JB = len(ac)
e8 = [(-mp.mpf(1)/8)**m/mp.factorial(m) for m in range(JB)]
cj = [mp.fsum(ac[i]*e8[j - i] for i in range(j + 1)) for j in range(JB)]
bj = [mp.sqrt(2*mp.pi)*mp.sqrt(2/mp.sqrt(5))*cj[j]/mp.gamma(j + 0.5) for j in range(JB)]
ok = abs(bj[0] - b0) < 1e-25
ratios = [abs(bj[j]/bj[j-2])**0.5 for j in range(4, JB)]
print('    |b_j/b_{j-2}|^{1/2}, j = 4..: ' + ', '.join(mp.nstr(r, 3) for r in ratios[::3]))
aj_rate = [abs(ac[j]/(mp.factorial(j)*RHO**-j)) for j in range(JB)]
ok &= max(ratios) < 1/RHO and max(aj_rate) < 2
report(f'P243 (a): b_0 from the a_j = sqrt2 phi^(1/2)(1+phi/2)^(-1/2); the b_j decay (root ratio <= {mp.nstr(max(ratios), 3)} << 1/rho); |a_j| rho^j/j! <= {mp.nstr(max(aj_rate), 3)} (j <= {JB-1})', ok)
# the Laplace integral of the Borel sum (b from its 27 Taylor coefficients) against g_1, the difference against e^{-sigma_1 kappa}
okL = True; rows = []
for tau in (mp.mpf('0.03'), mp.mpf('0.02'), mp.mpc('0.02', '0.01'), mp.mpc('0.02', '-0.02'), mp.mpc('0.015', '0.03')):
    b_s = lambda sg: mp.fsum(bj[j]*sg**j for j in range(JB))
    lap = mp.quad(lambda sg: mp.exp(-sg/tau)*sg**-0.5*b_s(sg), [0, s1/8, s1])
    lhs = g1(tau)*mp.sqrt(2*mp.pi*tau)*mp.exp(-tau/8)*mp.exp(-A0/tau)
    kap = mp.re(1/tau)
    rows.append((tau, abs(lhs - lap)/mp.exp(-s1*kap)))
    okL &= abs(lhs - lap) < mp.exp(-s1*kap)
for tau, r in rows: print(f'    tau = {mp.nstr(tau, 3)}: |g1 (2 pi tau)^(1/2) e^(-tau/8 - A0/tau) - int_0^sigma1 e^(-sigma/tau) sigma^(-1/2) b(sigma)| = {mp.nstr(r, 3)} e^(-sigma_1 kappa)')
report('P242 (b) as a formula: the Laplace integral over [0, sigma_1] of the Borel sum b (from the a_j) equals g_1 up to O(e^{-sigma_1 kappa}), five tau', okL)
# constants of P243 and Theorem 221
E = lambda v: A0/(1 + v) - RHO*(1 - mp.log(1 + v))
c1 = mp.sqrt(V)/2 + A0/mp.sqrt(V)
chk = [abs(1/(1 - s1/RHO) - 26) < 1e-9,
       0.9*(1 + mp.log(RHO/(0.9*s1))) > 1.03,
       abs(A0 - s1 - mp.mpf('0.2435')) < 1e-4, abs(E(0) - mp.mpf('0.2335')) < 1e-4, abs(E(1) - mp.mpf('0.167')) < 1e-3,
       abs(A0/2 - mp.mpf('0.2467')) < 1e-4, abs(A0/16 + RHO*(mp.log(4) - 1) - mp.mpf('0.131')) < 1e-3,
       max(A0/2, mp.mpf('0.2445'), A0 - s1, E(0), E(1), mp.pi**2/48) < V/4,
       abs(c1 - mp.mpf('0.99355')) < 1e-5, c1 < mp.sqrt(V), abs(RHO*2/mp.sqrt(V) - mp.mpf('0.5162')) < 1e-4,
       all(E(v) <= max(E(0), E(1)) for v in np.linspace(0, 1, 101)),
       (1 + 15)/mp.e > 1 and mp.sqrt(1 + 15) <= 4, s1 > A0 - V/4]
report('P243, Thm 221: the constants (26, 1.03, 0.2435, 0.2335, 0.167, 0.2467, 0.131, all < V/4, c1 = 0.99355 < sqrt V, 0.5162, E on [0,1])', all(chk), str(chk.count(False)) + ' false')

# ---------------------------------------------------------------- 6. Theorem 221 and Corollary 73
print('Part 6. Theorem 221 and Corollary 73')
for name in ('bess_series', 'oe_series', 'O_val', 'arcM'):
    node = [n for n in ast.parse(open('../v190/check_v190.py').read()).body if isinstance(n, ast.FunctionDef) and n.name == name][0]
    exec(ast.get_source_segment(open('../v190/check_v190.py').read(), node), ns)
mp.mp.dps = 80
ns['V'] = mp.clsin(2, mp.pi/3); ns['LAM'] = mp.sqrt(15); ns['mp'] = mp; ns['np'] = np
V = ns['V']; A0 = mp.pi**2/20
ac = [mp.mpc(x.c()) for x in ns['a']]; bcf = [mp.mpc(x.c()) for x in ns['b']]
A1 = 1j*V/2
Mterm = lambda j, n: (mp.sqrt(2/mp.sqrt(5))*ac[j]*ns['bess_series'](j, A0, n)).real
Wterm = lambda j, n: mp.re((1 + 1j)*mp.sqrt(2/mp.sqrt(3))*bcf[j]*ns['bess_series'](j, A1, n))
OE = ns['oe_series'](2501)
ok = True
for n in (400, 900, 1600, 2500):
    J = int(mp.floor(RHO*mp.sqrt(4*n/V)))
    Ms = ns['arcM'](n) if n <= 1600 else None
    MJ = mp.fsum(Mterm(j, n) for j in range(J))
    line = f'    n = {n}: J(n) = {J}'
    if Ms is not None:
        d = abs(Ms - MJ)
        line += f'; |M* - M_J| = e^({mp.nstr(mp.log(d)/mp.sqrt(n), 4)} sqrt n), bound e^(0.994 sqrt n)'
        ok &= mp.log(d)/mp.sqrt(n) < 0.994
    # Corollary 73 (b) with J' = 2: the remainder against the size of the term J' of W (amp |b_J'| (V/2n)^{J'/2});
    # for larger J' the terms are hidden below n = 2500 by the roots of unity of order 4 (rate sqrt(V)/2)
    Jp = 2
    R = OE[n] - MJ - (-1)**n*mp.fsum(Wterm(j, n) for j in range(Jp))
    amp = (V/(6*mp.pi**2))**0.25*mp.mpf(n)**-0.75*mp.exp(mp.sqrt(V*n))
    quo = abs(R)/(amp*abs(bcf[Jp])*(V/(2*n))**(Jp/2.0))
    line += f"; Cor 73 (b), J' = 2: |OE - M_J - (-1)^n W_2| / (amp |b_2| V/(2n)) = {mp.nstr(quo, 4)}"
    if n >= 1600: ok &= quo < 1.05
    print(line + f'   [{time.time()-T0:.0f} s]'); sys.stdout.flush()
report('Theorem 221 at n = 400, 900, 1600 (M* by quadrature); Corollary 73 (b) with J\' = 2 at n = 1600, 2500 against exact OE(n) (quotient below 1.05)', ok)

print(f'\n{sum(ALL)}/{len(ALL)} checks passed; {time.time()-T0:.0f} s')
print('ALL OK' if all(ALL) else 'SOME FAILED')
