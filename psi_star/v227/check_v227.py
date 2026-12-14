"""Independent check of addendum v227 (Claude Opus, 14 Dec 2026). Own code: cert_part.py (my own enclosure of F of Lemma P290 (b) in
python-flint balls, cos and sin of the box enclosed by their values at its ends, bisection of the longer relative side) and num_part.py
(G(+-i; q), e1, o1, e2, o2 from their series; the integrands i, M, N from their products; mpmath quadrature on H and on L'; the
continuation of Li2 and (1 - z)^(-1/2) of Lemma P289 (b) typed in). Nothing from recessive.py or large_orders.py; beta_1 from its
closed form -17 sqrt3 i/216 (my recipe_ball of psi_star/v214 gives the same).
 A. Lemma P290: (a) the formula for h'' against the second derivative of h from Psi; (b) the certificate; (c) at sample points and the
    constant eta; (d) h >= 0.1 min(lambda^2, |lambda|) on a grid of 9 directions and |lambda| <= 200.
 B. Lemma P288 (a), (b), (c) at one tau; Lemma P291 / Theorem 237 (a): the integral over L' against K- from the series at four of the
    six rows of the first table of §7; Lemma P289 (b), (c): B_phi := N/(e^{iu/2}(1 - z)^{-1/2} e^{Psi/tau}) on L' with the continued
    branches, its continuity across Im uh = 0 and max |B - 1|/|tau|.
 C. Theorem 237 (c): the saddle (Psi'(u_s) = 0, Psi(u_s) - pi^2 = -iV/2, Psi'' = -3/4 + (sqrt3/4) i), the constant -i a_s F2^(-1/2) =
    (2/sqrt3)^(1/2); r = K-/((2/sqrt3)^(1/2) e^{-iV/(2 tau)}) at rows of the second table, |r - 1|/|tau| and |r - 1 - conj(beta1) tau|/|tau|^2.
 D. Corollary 92 (a) (the exact relations), the bounds for |p| <= 1/2, (c) and (d) at t = 0.02 on both sides of sigma = pi^2/V;
    remark 3 of §7 (the determinant -2)."""
import time, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert_part import certify
from num_part import *
t00 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
mp.mp.dps = 25
print('A. Lemma P290')
def h(phi, lam):
    us = 7*pi/6; return mp.re(mp.expj(-phi)*(Psi(us) - Psi(us + lam*mp.expj(phi))))
def h2(phi, lam):
    Y = lam*mp.sin(phi); X = 5*pi/3 + lam*mp.cos(phi)
    return 3*mp.cos(phi)/4 + (mp.cos(phi)*mp.sinh(Y) - mp.sin(phi)*mp.sin(X))/(4*(mp.cosh(Y) - mp.cos(X)))
w = 0
for phi in (pi/12, pi/4, mp.radians(80), pi/2):
    for lam in (-6.3, -1.1, 0.4, 2.7, 9.0):
        w = max(w, abs(mp.diff(lambda l: h(phi, l), lam, 2) - h2(phi, lam)))
report('  (a) |h\'\' (numerical, from Psi) - the formula| at 4 directions, 5 lambda', w, 1e-12)
report('  (a) h(0) and h\'(0) at 3 directions', max(abs(h(phi, 0)) + abs(mp.diff(lambda l: h(phi, l), 0)) for phi in (pi/12, pi/3, pi/2)), 1e-15)
t = time.time(); res = certify()
good = res[0]; ok &= good
print(f'  (b) certificate: F > 0 on [pi/12, pi/2] x [-20, 20]: {res[0]}, {res[1]} boxes evaluated, {res[2]} certified, smallest side {res[3]:.2g} ({time.time() - t:.1f} s)  {"ok" if good else "FAIL"}')
w = mp.inf
for phi in mp.linspace(pi/12, pi/2, 15):
    for lam in mp.linspace(-60, 60, 241):
        Y = lam*mp.sin(phi)
        if abs(Y) >= 0.7: w = min(w, h2(phi, lam) + mp.exp(-abs(Y))/(2*(1 - mp.exp(-abs(Y)))**2))
y = 20*mp.sin(pi/12); eta = mp.exp(-y)/(2*mp.sin(pi/12)*(1 - mp.exp(-y))**2)
report(f'  (c) min of h\'\' + e^(-|Y|)/(2(1 - e^(-|Y|))^2) on |Y| >= 0.7 (grid of 15 x 241) is >= 0 [value {mp.nstr(w, 3)}]; eta = {mp.nstr(eta, 4)} (text 0.01104)', (w < -1e-20) + abs(eta - mp.mpf('0.01104'))*100, 1e-2)
w = mp.inf
for phi in mp.linspace(pi/12, pi/2, 9):
    for lam in list(mp.linspace(-200, 200, 801)):
        if lam != 0: w = min(w, h(phi, lam)/(mp.mpf('0.1')*min(lam*lam, abs(lam))))
report(f'  (d) min of h/(0.1 min(lambda^2, |lambda|)) over 9 directions, |lambda| <= 200: {mp.nstr(w, 4)} (must be >= 1)', max(1 - w, 0), 1e-12)
print('B. the integrals')
mp.mp.dps = 20
P = Pt(mp.mpf('0.3'), 55)
gi, gm, e1, o1, e2, o2, Kp, Km = P.series()
w = max(abs(P.H(lambda u: P.frak_i(u)*P.zt0(u)**n)/((-I)**n*P.p**(-n*(n - 1)//2)/P.c0*Gs(I*(-1)**n, P.tau)) - 1) for n in range(3))
report('  Lemma P288 (a) at tau = 0.3 e^(55 deg i), n = 0, 1, 2 (relative)', w, 1e-18)
w = max(abs(P.c0*P.H(lambda u: P.frak_i(u)*qprod(P.zt0(u)*P.p**2, P.p**2))/Kp - 1), abs(P.c0*P.H(lambda u: P.frak_i(u)*I*P.zt0(u)*qprod(P.zt0(u)*P.p**2, P.p**2))/Km - 1), abs(P.c0*P.H(P.M)/(Kp + I*Km) - 1))
report('  Lemma P288 (b): K+, K-, K+ + iK- as integrals over H (relative)', w, 1e-18)
report('  Lemma P288 (c): K- = -i p c0 int_H N (relative)', abs(-I*P.p*P.c0*P.H(P.N)/Km - 1), 1e-17)
def Bphi(P, lam):
    u = 5*pi/3 - pi/2 + lam*mp.expj(P.phi); uh = u + pi/2
    _, root = Li2c(uh)
    return P.N(u)/(mp.exp(I*u/2)*root*mp.exp(Psi(u)/P.tau))
for r, deg, L in ((mp.mpf('0.25'), 15, 14), (mp.mpf('0.2'), 60, 14), (mp.mpf('0.35'), 70, 14), (mp.mpf('0.2'), mp.mpf('87.3'), 16)):
    mp.mp.dps = 20 + int(float(pi**2/(12*mp.re(r*mp.expj(mp.radians(deg)))) + V/r)/2.3)
    P = Pt(r, deg); Km = P.series()[-1]                                  # the series needs the high precision (cancellation)
    mp.mp.dps = 20; P = Pt(r, deg)                                         # the integral does not
    J = -I*P.p*P.c0*P.Lp(P.N, L)
    lams = list(mp.linspace(-L, L, 113)); Bs = [Bphi(P, l) for l in lams]
    jump = abs(Bphi(P, mp.mpf(10)**-15) - Bphi(P, -mp.mpf(10)**-15))                      # Im uh = 0 at lambda = 0: no jump of the branches
    mx = max(abs(b - 1) for b in Bs)/r
    report(f'  |tau| = {r}, phi = {deg} deg, |p| = {mp.nstr(abs(P.p), 2)}: K- e^(iV/(2 tau)) = {mp.nstr(Km*mp.exp(I*V/(2*P.tau)), 6)}; max |B - 1|/|tau| on L\' = {mp.nstr(mx, 3)}, jump at Im uh = 0: {mp.nstr(jump, 2)}; the integral over L\' against the series (relative)', abs(J/Km - 1) + (mx > 1) + jump, 1e-13)
print('C. Theorem 237 (c)')
mp.mp.dps = 25
us = 7*pi/6
report('  Psi\'(u_s), Psi(u_s) - pi^2 + iV/2, Psi\'\'(u_s) + 3/4 - (sqrt3/4) i', abs(mp.diff(Psi, us)) + abs(Psi(us) - pi**2 + I*V/2) + abs(mp.diff(Psi, us, 2) + mp.mpf(3)/4 - mp.sqrt(3)/4*I), 1e-15)
F2 = -mp.diff(Psi, us, 2); a_s = mp.exp(I*us/2)*(1 - mp.exp(I*5*pi/3))**mp.mpf(-0.5)
report(f'  F2 = (sqrt3/2) e^(-i pi/6), a_s = e^(5 pi i/12), -i a_s F2^(-1/2) = (2/sqrt3)^(1/2)', abs(F2 - mp.sqrt(3)/2*mp.expj(-pi/6)) + abs(a_s - mp.expj(5*pi/12)) + abs(-I*a_s*F2**mp.mpf(-0.5) - mp.sqrt(2/mp.sqrt(3))), 1e-15)
cb1 = 17*mp.sqrt(3)/216*I
for r, deg in ((mp.mpf('0.4'), 60), (mp.mpf('0.1'), 60), (mp.mpf('0.05'), 60), (mp.mpf('0.2'), mp.mpf('87.33')), (mp.mpf('0.05'), mp.mpf('89.33')), (mp.mpf('0.3'), 89), (mp.mpf('0.5'), 15)):
    tr = r*mp.expj(mp.radians(deg))
    mp.mp.dps = 25 + int(float(pi**2/(12*mp.re(tr)) + V/r)/2.3)
    P = Pt(r, deg); Km = P.series()[-1]; Kp = P.series()[-2]
    rr = Km/(mp.sqrt(2/mp.sqrt(3))*mp.exp(-I*V/(2*P.tau)))
    a1, a2 = abs(rr - 1)/r, abs(rr - 1 - cb1*P.tau)/r**2
    good = a1 < 0.2 and a2 < 0.2; ok &= good
    print(f'  |tau| = {r}, phi = {deg} deg: |p| = {mp.nstr(abs(P.p), 3)}, |K-/K+| = {mp.nstr(abs(Km/Kp), 2)}, |r - 1|/|tau| = {mp.nstr(a1, 4)}, |r - 1 - conj(beta1) tau|/|tau|^2 = {mp.nstr(a2, 4)}  {"ok" if good else "FAIL"}', flush=True)
print('D. Corollary 92 and remark 3')
mp.mp.dps = 40
P = Pt(mp.mpf('0.25'), 75); gi, gm, e1, o1, e2, o2, Kp, Km = P.series()
O = (1 + I)/2*gi + (1 - I)/2*gm
w = max(abs(gm - (-(o1/e1)*gi + Km/e1)), abs(O - ((1 + I)/2*(e1 + I*o1)/e1*gi + (1 - I)/2*Km/e1)), abs(Kp - (gi/e1 + o2/e1*Km)),
        abs(gi - (e1*Kp - o2*Km)), abs(gm - (-o1*Kp + e2*Km)), abs(O - ((1 + I)/2*(e1 + I*o1)*Kp + (1 - I)/2*(e2 - I*o2)*Km)), abs(e1*e2 - o1*o2 - 1))
report('  (a) the exact relations at tau = 0.25 e^(75 deg i)', w, 1e-30)
r = mp.mpf(1)/2; s_e = s_o1 = s_o2 = mp.mpf(0); poch = mp.mpf(1)
for n in range(1, 60):
    poch *= 1 - r**(2*n)
    if n % 2 == 0: s_e += r**(n*(n + 1)//2)/poch
    else: s_o1 += r**(n*(n + 1)//2)/poch; s_o2 += r**(n*(n + 3)//2)/poch
report(f'  (a) the bounds at |p| = 1/2: {mp.nstr(s_e, 4)} <= 0.18, {mp.nstr(s_o1, 4)} <= 0.69, {mp.nstr(s_o2, 4)} <= 0.39', (s_e > 0.18) + (s_o1 > 0.69) + (s_o2 > 0.39), 0.5)
c = mp.sqrt(2/mp.sqrt(3))
rows = []
for sg, ts in ((5, ('0.02', '0.01')), (15, ('0.004', '0.002'))):
    for tt in ts:
        tau = mp.mpf(tt)*(1 + I*sg); mp.mp.dps = 30 + int(float(pi**2/(12*mp.re(tau)))/2.3)
        g = Gs(-I, tau); p = mp.exp(-pi**2/tau)
        a = abs(g/(c*mp.exp(-I*V/(2*tau))) - 1); b = abs(g/(-I*p*c*mp.exp(I*V/(2*tau))) - 1)
        e = a if sg < 9.72 else b; rows.append((sg, abs(tau), e))
        print(f'  (c), (d) t = {tt}, sigma = {sg} (pi^2/V = 9.724), |tau| = {mp.nstr(abs(tau), 3)}: |G(-i)/(c e^(-iV/(2tau))) - 1| = {mp.nstr(a, 3)}, |G(-i)/(-i p c e^(iV/(2tau))) - 1| = {mp.nstr(b, 3)}; the relevant error / |tau| = {mp.nstr(e/abs(tau), 3)}', flush=True)
good = all(e/tau_ < 1.5 for _, tau_, e in rows) and rows[1][2] < rows[0][2] and rows[3][2] < rows[2][2]; ok &= good
print(f'  (c), (d): the error is O(|tau|) on both sides  {"ok" if good else "FAIL"}')
mp.mp.dps = 60
tau = mp.mpf('0.2')*mp.expj(pi/3); q = mp.exp(-tau); p = mp.exp(-pi**2/tau)
def Gq(s):
    tot = mp.mpc(1); tt = mp.mpc(1); m = 0
    while True:
        m += 1; tt *= s*q**(m + 1)/(1 - q**(2*m)); tot += tt
        if abs(tt) < mp.mpf(10)**-70 and m > 20: return tot
e1, o1, e2, o2 = parts(p, 60); gi, gm = Gs(I, tau), Gs(-I, tau); giq, gmq = Gq(I), Gq(-I)
Kp, Km = e2*gi + o2*gm, o1*gi + e1*gm; Kpp, Kmm = e2*giq - o2*gmq, o1*giq - e1*gmq
report(f'  remark 3: K+ K"- - K- K"+ + 2 at tau = 0.2 e^(60 deg i) (products {mp.nstr(Kp*Kmm, 3)}, {mp.nstr(Km*Kpp, 3)})', abs(Kp*Kmm - Km*Kpp + 2), 1e-50)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t00:.0f} s)')
