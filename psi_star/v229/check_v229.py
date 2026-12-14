"""Independent check of addendum v229 (Claude Opus, 14 Dec 2026). Own code: cert_v229.py (P+- by interval Newton, the enclosures of
Lemma P296 (c) on both rays and both directions, python-flint); ../v227/num_part.py (K+-, e1, o1, e2, o2 from their series); beta_j
from my own recipe_ball of psi_star/v214/check_v214.py, and from them the coefficients b_{i,j} of the Borel function by the identity of
Lemma P247 (a) of v211 / Theorem 226 of v213; the Laplace integral by quadrature. Nothing from factorial.py or large_orders.py.
 A. Lemma P296: (b) the two points by interval Newton (radius 1e-35), their values, the distances of the rays from e^{i psi0} R;
    (c) for phi = psi0, pi/2 and both rays: g' >= 0.05 on [0, 0.15], g > 0.01 r on [0.15, 6], g'(6) >= 0.01, the bound 0.173 for g'';
    the smallest g/r on Gamma_- at phi = psi0 (text 0.0395 near r = 0.9); (a) the lifts sampled: distance >= 0.004 from e^{i psi0} R
    and >= 0.17 from 2 pi + e^{i psi0} R, inside G''.
 B. Lemma P297: eps = (K+ + iK-)/(c0 e^{iV/(2 tau)}) - int_0^{v0} e^{-xi/tau} xi^{-1/2} b_i(xi) dxi at five rows of the table of §5;
    |eps| e^{gamma0 k}/|tau|; the coefficients |b_{i,j}| 0.48^j <= 1.52.
 C. Theorem 239: the constants 0.3621, -0.4609, 5.4; the quotient |r_J|/(e^{-gamma0 k} + J M_J(k)) for J <= 59 at the five rows;
    (c) the remainder at J0 = floor(0.9 gamma0 k) against e^{-gamma0 k}, and the smallest remainder at |tau| = 0.05.
 D. Corollary 94 (b) at one point on the horocycle |p| = 0.5."""
import os, sys, io, contextlib, time
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', 'v227'))
from cert_v229 import *
from num_part import *
from flint import acb as facb, arb as farb, ctx as fctx
t00 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
print('A. Lemma P296')
mp.mp.dps = 40
psi0 = mp.atan(mp.mpf(5)/2); v0 = mp.mpf('0.39')*mp.expj(psi0)
Vh = mp.clsin(2, pi/3)                     # V at the working precision (num_part's V has 25 digits)
def fm(u):
    uh = u + pi/2; L2, _ = Li2c_m(uh); return I*Vh/2 - (-u*u/2 + L2/2)
from num_part import Li2c as Li2c_m
Pm = {}
for nm, st in (('+', mp.mpc('1.929986432176', '0.374690687491')), ('-', mp.mpc('0.151106926803', '-0.168042783355'))):
    u = mp.findroot(lambda w: fm(w) - v0, st - pi/2)
    N, good = newton_ball(acb(arb(str(mp.re(u))), arb(str(mp.im(u)))), arb(10)**-35)
    ok &= good; Pm[nm] = u
    d = abs(mp.im((u + pi/2)*mp.expj(-psi0)))          # distance of uh from the line e^{i psi0} R
    print(f'  (b) P^{nm} = {mp.nstr(u + pi/2, 13)}: interval Newton proves one solution in the ball of radius 1e-35: {good}; distance of the ray from e^(i psi0) R = {mp.nstr(d, 5)}')
w = 0
for k in range(1, 30):
    phi = PSI + (PI/2 - PSI)*k/30
    a = (PI/2 - phi).sin()/(PI/2 - PSI).sin(); b = (phi - PSI).sin()/(PI/2 - PSI).sin()
    w = max(w, float(abs(a*PSI.cos() - phi.cos()).upper()), float(abs(a*PSI.sin() + b - phi.sin()).upper()), float((1 - a - b).upper()))
report('  (c) reduction to phi = psi0, pi/2 (largest violation of the combination and of a + b >= 1)', w, 1e-30)
Pb = {nm: acb(arb(str(mp.re(Pm[nm]))), arb(str(mp.im(Pm[nm])))) for nm in Pm}
for nm, sg in (('+', 1), ('-', -1)):
    for phi, pn in ((PSI, 'psi0'), (PI/2, 'pi/2')):
        ray = lambda r: Pb[nm] + sg*r*E
        gp = lambda a, b: (acb(phi.cos(), -phi.sin())*fp(ray(iv(a, b)))*sg*E).real
        r1 = cert(lambda a, b: gp(a, b) - arb('0.05'), arb(0), arb('0.15'))
        r2 = cert(lambda a, b: g(ray(iv(a, b)), phi) - arb('0.01')*b, arb('0.15'), arb(6))
        g6 = gp(arb(6), arb(6))
        good = r1[0] and r2[0] and g6.lower() > 0.01; ok &= good
        print(f'  (c) Gamma_{nm}, phi = {pn}: g\' >= 0.05 on [0, 0.15] ({r1[1]} boxes), g > 0.01 r on [0.15, 6] ({r2[1]} boxes, smallest {r2[2]:.3g}), g\'(6) = {g6.mid().str(4)}  {"ok" if good else "FAIL"}')
lb = PSI.cos()*(arb(3)/4 - (arb(2).cosh()/arb(2).sinh())/4) - 1/(4*(arb(4).cosh() - 1))
print(f'  (c) (iv) cos(psi0)(3/4 - coth(2)/4) - 1/(4(cosh 4 - 1)) = {lb.mid().str(4)} (text 0.173); |Im uh| at r = 6: Gamma_+ {mp.nstr(mp.im(Pm["+"] + 6*mp.expj(psi0)), 4)}, Gamma_- {mp.nstr(mp.im(Pm["-"] - 6*mp.expj(psi0)), 4)}')
mn = min((mp.re(mp.expj(-psi0)*(fm(Pm['-'] - r*mp.expj(psi0)) - v0))/r, r) for r in mp.linspace(0.05, 3, 296))
print(f'  smallest g/r on Gamma_- at phi = psi0 (grid): {mp.nstr(mn[0], 4)} at r = {mp.nstr(mn[1], 3)} (text 0.0395 near 0.9)')
# (a) the lifts, sampled: u_+-(xi), xi in [0, v0] on the ray, by continuation from x0 = -pi/6
x0 = -pi/6; dmin = mp.inf; d2min = mp.inf; inG = True
for nm, sgn in (('+', 1), ('-', -1)):
    u = x0
    for k in range(1, 201):
        xi = v0*k/200; s = sgn*mp.sqrt(2*xi)
        guess = u if k > 1 else x0 + sgn*mp.sqrt(2*xi/ (mp.sqrt(3)/2*mp.expj(-pi/6)))   # f ~ (sqrt3/4) e^{-i pi/6}... local start
        u = mp.findroot(lambda w: fm(w) - xi, guess)
        uh = u + pi/2
        dmin = min(dmin, abs(mp.im(uh*mp.expj(-psi0)))); d2min = min(d2min, abs(mp.im((uh - 2*pi)*mp.expj(-psi0))))
        inG &= (-1.54 <= mp.re(u) <= 0.75 and -1.2 <= mp.im(u) <= 1.2)
    print(f'  (a) lift u_{nm}: end point {mp.nstr(u + pi/2, 10)} (= P^{nm}: {mp.nstr(abs(u - Pm[nm]), 2)})')
good = dmin >= 0.004 and d2min >= 0.17 and inG; ok &= good
print(f'  (a) on the lifts (400 points): smallest distance from e^(i psi0) R {mp.nstr(dmin, 4)} (>= 0.004), from 2 pi + e^(i psi0) R {mp.nstr(d2min, 4)} (>= 0.17), inside G\'\': {inG}  {"ok" if good else "FAIL"}')
print('B. Lemma P297')
src = open(os.path.join(here, '..', 'v214', 'check_v214.py')).read(); cut = src.index("t = time.time(); al = recipe_ball")
ns = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir(os.path.join(here, '..', 'v214'))
with contextlib.redirect_stdout(io.StringIO()): exec(src[:cut], ns)
os.chdir(cwd); fctx.prec = 400
bet = ns['recipe_ball'](facb(farb(-1)/2, -farb(3).sqrt()/2), 60)
mp.mp.dps = 60
bm = [mp.mpc(mp.mpf(b.real.mid().str(70, radius=False)), mp.mpf(b.imag.mid().str(70, radius=False))) for b in bet]
c = mp.sqrt(2/mp.sqrt(3))
# (2/sqrt3)^(1/2) sum beta_j tau^j = (2 pi)^(-1/2) e^{tau/8} sum b_j Gamma(j + 1/2) tau^j
em = [(-mp.mpf(1)/8)**k/mp.factorial(k) for k in range(60)]
cser = [c*mp.fsum(bm[j]*em[n - j] for j in range(n + 1)) for n in range(60)]
bb = [mp.sqrt(2*pi)*cser[j]/mp.gamma(j + mp.mpf(1)/2) for j in range(60)]
print(f'  max_j |b_(i,j)| 0.48^j = {mp.nstr(max(abs(bb[j])*mp.mpf("0.48")**j for j in range(60)), 4)} (text 1.52); |b_(i,59)| 0.48^59 = {mp.nstr(abs(bb[59])*mp.mpf("0.48")**59, 3)}; |b_(i,59)|^(-1/59) = {mp.nstr(abs(bb[59])**(-mp.mpf(1)/59), 4)} (radius about 1.05)')
def bfun(xi): return mp.polyval(bb[::-1], xi)
rows = [(mp.mpf('0.3'), 70), (mp.mpf('0.2'), 80), (mp.mpf('0.2'), mp.mpf('87.33')), (mp.mpf('0.1'), mp.mpf('88.66')), (mp.mpf('0.05'), mp.mpf('89.33'))]
gam0 = mp.mpf('0.39'); R = mp.mpf('0.48')
for r, deg in rows:
    tau = r*mp.expj(mp.radians(deg)); kk = mp.cos(mp.radians(deg) - psi0)/r
    mp.mp.dps = 40 + int(float(pi**2/(12*mp.re(tau)) + V/r)/2.3)
    P = Pt(r, deg); s = P.series(); Kp, Km = s[-2], s[-1]
    mp.mp.dps = 40
    lap = mp.quad(lambda x: mp.exp(-x*mp.expj(psi0)/tau)*(x*mp.expj(psi0))**mp.mpf(-0.5)*bfun(x*mp.expj(psi0))*mp.expj(psi0), [0, mp.mpf('0.05'), gam0])
    eps = (Kp + I*Km)/(P.c0*mp.exp(I*V/(2*tau))) - lap
    q = abs(eps)*mp.exp(gam0*kk)/r
    rp = Kp/(c*mp.exp(I*V/(2*tau)))
    def MJ(J):
        lo = min(J, 0.9*gam0*kk); js = [lo + (J - lo)*t/20 for t in range(21)]
        return max(mp.gamma(j + 0.5)*(R*kk)**(-j) for j in js)
    quots = [abs(rp - mp.fsum(bm[j]*tau**j for j in range(J)))/(mp.exp(-gam0*kk) + J*MJ(J)) for J in range(1, 60)]
    J0 = int(mp.floor(0.9*gam0*kk)); rJ0 = abs(rp - mp.fsum(bm[j]*tau**j for j in range(J0))) if J0 >= 1 else mp.nan
    rem = [abs(rp - mp.fsum(bm[j]*tau**j for j in range(J))) for J in range(1, 60)]; jm = min(range(59), key=lambda i: rem[i])
    good = q < 3.5 and max(quots) < 0.1; ok &= good
    print(f'  |tau| = {r}, phi = {deg}: |p| = {mp.nstr(abs(P.p), 2)}, k = {mp.nstr(kk, 4)}, e^(-gamma0 k) = {mp.nstr(mp.exp(-gam0*kk), 3)}, |eps| = {mp.nstr(abs(eps), 3)}, |eps| e^(gamma0 k)/|tau| = {mp.nstr(q, 3)}; Theorem 239 (a): max_J |r_J|/(e^(-gamma0 k) + J M_J) = {mp.nstr(max(quots), 3)}; (c) J0 = {J0}: |r_J0| = {mp.nstr(rJ0, 3)}; smallest remainder {mp.nstr(rem[jm], 2)} at J = {jm + 1}  {"ok" if good else "FAIL"}', flush=True)
print('C. the constants')
g0 = mp.mpf('0.39')
report(f'  gamma0 sin(psi0) = {mp.nstr(g0*mp.sin(psi0), 5)}, 0.9 gamma0 (log(0.9 gamma0/R) - 1) = {mp.nstr(0.9*g0*(mp.log(0.9*g0/R) - 1), 5)}, 1/(1 - gamma0/R) = {mp.nstr(1/(1 - g0/R), 4)}, sin(psi0) = {mp.nstr(mp.sin(psi0), 4)} (0.3621, -0.4609, 5.4 (rounded up: 5.33), 0.9285)',
       abs(g0*mp.sin(psi0) - mp.mpf('0.3621')) + abs(0.9*g0*(mp.log(0.9*g0/R) - 1) + mp.mpf('0.4609')) + (1/(1 - g0/R) > 5.4) + abs(mp.sin(psi0) - mp.mpf('0.9285')), 1e-4)
print('D. Corollary 94 (b)')
r = mp.mpf('0.1'); ph = mp.acos(r*mp.log(2)/pi**2); tau = r*mp.expj(ph); kk = mp.cos(ph - psi0)/r; J0 = int(mp.floor(0.9*g0*kk))
mp.mp.dps = 40 + int(float(pi**2/(12*mp.re(tau)) + V/r)/2.3)
P = Pt(r, mp.degrees(ph)); gi, gm, e1, o1, e2, o2, Kp, Km = P.series(); Oq = (1 + I)/2*gi + (1 - I)/2*gm
S = c*mp.exp(I*V/(2*tau))*mp.fsum(bm[j]*tau**j for j in range(J0))
eO = abs((Oq - (1 - I)/2*(e2 - I*o2)*Km)/((1 + I)/2*(e1 + I*o1)*c*mp.exp(I*V/(2*tau))) - S/(c*mp.exp(I*V/(2*tau))))
report(f'  |tau| = 0.1, |p| = 0.5, J0 = {J0}: |eps| for O(-q) = {mp.nstr(eO, 3)} against e^(-gamma0 k) = {mp.nstr(mp.exp(-g0*kk), 3)} (ratio)', eO/mp.exp(-g0*kk), 1)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t00:.0f} s)')
