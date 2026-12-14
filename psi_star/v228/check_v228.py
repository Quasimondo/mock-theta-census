"""Independent check of addendum v228 (Claude Opus, 14 Dec 2026). Own code: cert_v228.py (my certificate of Lemma P293 in python-flint
balls, h itself enclosed from the dilogarithm with the continuation below the axis); ../v227/num_part.py (G(+-i; q), e1, o1, e2, o2, the
integrand M from its products, quadrature); beta_j from my own recipe_ball of psi_star/v214/check_v214.py. Nothing from dominant.py,
lateral.py or large_orders.py.
 A. Lemma P293: the reduction to two directions (a + b >= 1); for phi = pi/12, pi/2: (i) h'' >= 0.1 on |lambda| <= 1/2, (ii) h >= 0.05
    min(lambda^2, |lambda|) on 1/2 <= |lambda| <= 13, (iii) h'(+-13) by convexity from h(+-13) - h(+-12), (iv) the lower bound for h''
    at |Y| = 3.106 and h'' >= 0 on 12 <= |lambda| <= 60 enclosed; the smallest quotient h/min(lambda^2, |lambda|) at phi = 15 deg.
 B. The saddle pi/3 (Phi' = 0, Phi = iV/2, Phi''), beta = (sqrt3/2) e^{i pi/3}, a(0) = e^{i pi/12}, gamma'_0 = (2/sqrt3)^{1/2}; Lemma P294 and
    Theorem 238 (a): the integral over the line L against K+ + iK- from the series at five rows of the first table of §7, and
    max |B_theta - 1|/|tau| on L (B_theta := M/(e^{iu/2}(1 - z)^{-1/2} e^{Phi/tau})).
 C. Theorem 238 (b), (c): d_J = |r+ - sum_{j<J} beta_j tau^j|/|tau|^J, J = 1 ... 4, on the ray 60 deg and on the horocycles |p| = 0.1, 0.5.
 D. Corollary 93: (a) at one point; (b) the table B5 at four rows; (d) the maximum 0.006519 at sigma = 38.92, |o1| <= 1.38|p|, |e2| <= 1.39.
 E. Observation M95 at one point of its table (|tau| = 0.2, 85 deg) by my own Pade-Borel sum from beta_j, j < 60, along 135 deg."""
import os, sys, io, contextlib, time
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', 'v227'))
from cert_v228 import *
from num_part import *
from flint import acb as facb, arb as farb, ctx as fctx
t00 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3) if not isinstance(val, bool) else val}  {"ok" if good else "FAIL"}', flush=True)
print('A. Lemma P293')
w = 0
for k in range(1, 50):
    phi = PI/12 + (PI/2 - PI/12)*k/50
    a = (PI/2 - phi).sin()/(PI/2 - PI/12).sin(); b = (phi - PI/12).sin()/(PI/2 - PI/12).sin()
    w = max(w, float(abs((a*(PI/12).cos() + b*(PI/2).cos()) - phi.cos()).upper()), float(abs((a*(PI/12).sin() + b*(PI/2).sin()) - phi.sin()).upper()), float((1 - (a + b)).upper()))
report('  reduction: (cos, sin)(phi) = a (cos, sin)(pi/12) + b (cos, sin)(pi/2), a, b >= 0, a + b >= 1 (largest violation, 49 directions)', max(w, 0), 1e-25)
for phi, nm in ((PI/12, 'pi/12'), (PI/2, 'pi/2')):
    r1 = cert_interval(lambda a, b: h2(phi, iv(a, b)) - farb('0.1'), farb(-0.5), farb(0.5))
    def g_pos(a, b): return h(phi, iv(a, b)) - farb('0.05')*(b*b if b <= 1 else b)
    def g_neg(a, b): m = -a; return h(phi, iv(a, b)) - farb('0.05')*(m*m if m <= 1 else m)
    r2 = cert_interval(g_pos, farb(0.5), farb(13)); r3 = cert_interval(g_neg, farb(-13), farb(-0.5))
    d13 = h(phi, farb(13)) - h(phi, farb(12)); dm13 = h(phi, farb(-13)) - h(phi, farb(-12))
    r4 = cert_interval(lambda a, b: h2(phi, iv(a, b)), farb(12), farb(60)); r5 = cert_interval(lambda a, b: h2(phi, iv(a, b)), farb(-60), farb(-12))
    good = r1[0] and r2[0] and r3[0] and d13.lower() > 0.05 and dm13.lower() > 0.05 and r4[0] and r5[0]; ok &= good
    print(f'  phi = {nm}: (i) {r1[1]} box(es); (ii) {r2[1]} + {r3[1]} boxes (smallest {min(r2[2], r3[2]):.3g}); (iii) h(13) - h(12) = {d13.mid().str(4)}, h(-13) - h(-12) = {dm13.mid().str(4)} (lower bounds for h\'(13), -h\'(-13) by convexity); (iv) h\'\' >= 0 on 12 <= |lambda| <= 60: {r4[0] and r5[0]} ({r4[1] + r5[1]} boxes)  {"ok" if good else "FAIL"}')
Ys = farb('3.106')
for al, nm in ((PI/12, 'alpha = pi/12'), (-PI/3, 'alpha = -pi/3')):
    lb = al.cos()*(farb(3)/4 - ((Ys/2).cosh()/(Ys/2).sinh())/4) - abs(al.sin())/(4*(Ys.cosh() - 1))
    print(f'  (iv) the lower bound cos(a)(3/4 - coth(|Y|/2)/4) - |sin a|/(4(cosh Y - 1)) at |Y| = 3.106, {nm}: {lb.mid().str(4)} (text 0.454, 0.217); |Y| >= 12 sin(pi/12) = {(12*(PI/12).sin()).mid().str(4)}')
fctx.prec = 60
mn = min((float((h(PI/12, farb(l)/100)/min((farb(l)/100)**2, abs(farb(l))/100)).mid()), l/100) for l in range(-1300, 1301) if l != 0)
print(f'  smallest h/min(lambda^2, |lambda|) at phi = 15 deg on a grid of step 0.01: {mn[0]:.4f} at lambda = {mn[1]} (text: 0.074 at -1.9)')
fctx.prec = 100
print('B. the saddle and the integral over L')
mp.mp.dps = 25
TH_ = pi/12
def Phim(u): uh = u + pi/2; L2, _ = Li2c_m(uh); return -u*u/2 + L2/2
Li2c_m = Li2c
us = -pi/6
F2 = -mp.diff(Phim, us, 2)
report('  Phi\'(u_s), Phi(u_s) - iV/2, Phi\'\'(u_s) + 3/4 + (sqrt3/4)i', abs(mp.diff(Phim, us)) + abs(Phim(us) - I*V/2) + abs(F2 - mp.mpf(3)/4 - mp.sqrt(3)/4*I), 1e-15)
be = F2*mp.expj(2*TH_); a0 = mp.exp(I*us/2)*(1 - mp.expj(pi/3))**mp.mpf(-0.5)
report('  beta = (sqrt3/2) e^(i pi/3), a(0) = e^(i pi/12), e^(i theta) beta^(-1/2) a(0) = (2/sqrt3)^(1/2)', abs(be - mp.sqrt(3)/2*mp.expj(pi/3)) + abs(a0 - mp.expj(pi/12)) + abs(mp.expj(TH_)*be**mp.mpf(-0.5)*a0 - mp.sqrt(2/mp.sqrt(3))), 1e-20)
def Lline(P, f, L=14):
    d = mp.expj(TH_)
    return mp.quad(lambda l: f(pi/3 - pi/2 + l*d)*d, mp.linspace(-L, L, 2*L + 1))
def Btheta(P, lam):
    u = pi/3 - pi/2 + lam*mp.expj(TH_); uh = u + pi/2; _, root = Li2c(uh)
    return P.M(u)/(mp.exp(I*u/2)*root*mp.exp(Phim(u)/P.tau))
for r, deg in ((mp.mpf('0.25'), 15), (mp.mpf('0.2'), 60), (mp.mpf('0.35'), 70), (mp.mpf('0.2'), mp.mpf('87.33')), (mp.mpf('0.3'), 89)):
    tr = r*mp.expj(mp.radians(deg)); mp.mp.dps = 25 + int(float(pi**2/(12*mp.re(tr)) + V/r)/2.3)
    P = Pt(r, deg); s = P.series(); Kp, Km = s[-2], s[-1]
    mp.mp.dps = 20; P = Pt(r, deg)
    J = P.c0*Lline(P, P.M)
    mx = max(abs(Btheta(P, l) - 1) for l in mp.linspace(-14, 14, 113))/r
    report(f'  |tau| = {r}, phi = {deg} deg, |p| = {mp.nstr(abs(P.p), 3)}: (K+ + iK-) e^(-iV/(2 tau)) = {mp.nstr((Kp + I*Km)*mp.exp(-I*V/(2*P.tau)), 6)}, |K-/K+| = {mp.nstr(abs(Km/Kp), 2)}, max |B_theta - 1|/|tau| = {mp.nstr(mx, 3)}; integral over L against K+ + iK- (relative)', abs(J/(Kp + I*Km) - 1) + (mx > 1), 1e-13)
print('C. Theorem 238 (b), (c)')
src = open(os.path.join(here, '..', 'v214', 'check_v214.py')).read(); cut = src.index("t = time.time(); al = recipe_ball")
ns = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir(os.path.join(here, '..', 'v214'))
with contextlib.redirect_stdout(io.StringIO()): exec(src[:cut], ns)
os.chdir(cwd); fctx.prec = 400
bet = ns['recipe_ball'](facb(farb(-1)/2, -farb(3).sqrt()/2), 60)
bm = [mp.mpc(mp.mpf(b.real.mid().str(60, radius=False)), mp.mpf(b.imag.mid().str(60, radius=False))) for b in bet]
fctx.prec = 100
print(f'  beta_1 .. beta_4 moduli: {", ".join(mp.nstr(abs(bm[j]), 3) for j in range(1, 5))} (text 0.136, 0.139, 0.290, 0.869)')
c = mp.sqrt(2/mp.sqrt(3))
def taus_on(pabs, rs):
    out = []
    for r in rs:
        # |p| = exp(-pi^2 cos(phi)/r) -> cos(phi) = r log(1/pabs)/pi^2
        out.append((r, mp.acos(r*mp.log(1/mp.mpf(pabs))/pi**2)))
    return out
rows = [('60 deg', [(mp.mpf(r), pi/3) for r in ('0.2', '0.1', '0.05')]), ('|p| = 0.1', taus_on('0.1', [mp.mpf(r) for r in ('0.2', '0.1', '0.05')])), ('|p| = 0.5', taus_on('0.5', [mp.mpf(r) for r in ('0.2', '0.1', '0.05')]))]
for nm, pts in rows:
    out = []
    for r, ph in pts:
        tau = r*mp.expj(ph); mp.mp.dps = 30 + int(float(pi**2/(12*mp.re(tau)) + V/r)/2.3)
        P = Pt(r, mp.degrees(ph)); Kp = P.series()[-2]
        rp = Kp/(c*mp.exp(I*V/(2*tau)))
        out.append([abs(rp - mp.fsum(bm[j]*tau**j for j in range(J)))/r**J for J in range(1, 5)])
    good = all(out[-1][J] < 3*abs(bm[J + 1]) + 0.05 for J in range(4)); ok &= good
    print(f'  {nm}, |tau| = 0.2, 0.1, 0.05: ' + '; '.join(f'd{J + 1} = ' + ', '.join(mp.nstr(o[J], 3) for o in out) for J in range(4)) + f'  {"ok" if good else "FAIL"}', flush=True)
print('D. Corollary 93')
mp.mp.dps = 40
P = Pt(mp.mpf('0.25'), 75); gi, gm, e1, o1, e2, o2, Kp, Km = P.series(); Oq = (1 + I)/2*gi + (1 - I)/2*gm
report('  (a) G(i) = e1 K+ - o2 K-, G(-i) = -o1 K+ + e2 K-, O(-q) = (1+i)/2 O(-p) K+ + (1-i)/2 A3(p) K-', max(abs(gi - (e1*Kp - o2*Km)), abs(gm - (-o1*Kp + e2*Km)), abs(Oq - ((1 + I)/2*(e1 + I*o1)*Kp + (1 - I)/2*(e2 - I*o2)*Km))), 1e-30)
for r, pabs in (('0.2', '0.1'), ('0.1', '0.1'), ('0.1', '0.5'), ('0.2', '0.65')):
    (rr, ph), = taus_on(pabs, [mp.mpf(r)]); tau = rr*mp.expj(ph)
    mp.mp.dps = 30 + int(float(pi**2/(12*mp.re(tau)) + V/rr)/2.3)
    P = Pt(rr, mp.degrees(ph)); gi, gm, e1, o1, e2, o2, Kp, Km = P.series(); Oq = (1 + I)/2*gi + (1 - I)/2*gm
    base = c*mp.exp(I*V/(2*tau))*mp.fsum(bm[j]*tau**j for j in range(5))
    F = Oq/((1 + I)/2*base)
    print(f'  (b) |tau| = {r}, |p| = {pabs}: |O(-p) - 1| = {mp.nstr(abs(e1 + I*o1 - 1), 3)}, |F - O(-p)| = {mp.nstr(abs(F - (e1 + I*o1)), 3)}, |G(i)/(...) - e1| = {mp.nstr(abs(gi/base - e1), 3)}, |G(-i)/(...) + o1| = {mp.nstr(abs(gm/base + o1), 3)}')
mp.mp.dps = 30
f = lambda s: (V*s/2 - pi**2)/(1 + s*s); smax = mp.findroot(lambda s: mp.diff(f, s), 39)
pp = mp.mpf(1)/2; o1s = mp.fsum(pp**(n*(n + 1)//2)/mp.fprod(1 - pp**(2*k) for k in range(1, n + 1)) for n in range(1, 40, 2))
e2s = mp.fsum(pp**(n*(n + 3)//2)/mp.fprod(1 - pp**(2*k) for k in range(1, n + 1)) for n in range(0, 40, 2))
report(f'  (d) max of (V sigma/2 - pi^2)/(1 + sigma^2) = {mp.nstr(f(smax), 5)} at sigma = {mp.nstr(smax, 4)}; sum |o1| coefficients at |p| = 1/2 divided by |p| = {mp.nstr(o1s/pp, 4)} <= 1.38, |e2| <= {mp.nstr(e2s, 4)} <= 1.39', abs(f(smax) - mp.mpf('0.006519')) + (o1s/pp > 1.38) + (e2s > 1.39), 1e-6)
print('E. Observation M95 at one point')
mp.mp.dps = 60
tau = mp.mpf('0.2')*mp.expj(mp.radians(85))
P = Pt(mp.mpf('0.2'), 85); s = P.series(); Kp, Km = s[-2], s[-1]
def borel(coef, tau, psi, M):
    bc = [coef[j]/mp.factorial(j) for j in range(2*M + 1)]
    pn, pd = mp.pade(bc, M, M); w = mp.expj(psi)
    g = lambda rr: mp.exp(-rr*w/tau)*mp.polyval(pn[::-1], rr*w)/mp.polyval(pd[::-1], rr*w)*w
    return mp.quad(g, [0, abs(tau), 4*abs(tau), 16*abs(tau), mp.inf])/tau
sums = [c*mp.exp(I*V/(2*tau))*borel(bm, tau, mp.radians(ps), M) for ps, M in ((135, 29), (135, 26), (125, 29), (145, 29))]
spread = max(abs(x/sums[0] - 1) for x in sums)
q135 = (sums[0] - Kp)/Km
s45 = c*mp.exp(I*V/(2*tau))*borel(bm, tau, mp.radians(45), 29)
report(f'  |tau| = 0.2, 85 deg: spread of my sums along 125, 135, 145 deg {mp.nstr(spread, 2)}; (S^(B,135) - K+)/K- = {mp.nstr(q135, 8)}; |(S^(B,45) - K+)/K-| = {mp.nstr(abs((s45 - Kp)/Km), 2)}; |(S^(B,135) - K+)/K- - i|', abs(q135 - I), 1e-6)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t00:.0f} s)')
