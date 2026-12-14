"""Second, complete check of v70 (Claude Opus, 14 Dec 2026): the results my spot check of 30 Nov left out.
Own code (as in check_v70_71.py and psi_star/v69/check_v67_69.py: eta, E2, Weber's functions, theta3, Rogers-Ramanujan; Ramanujan's
fifth-order functions from their q-series; the Mordell integral L(r, alpha) by quadrature); nothing from psi_star/v57-v71.
 1. Lemma P31 (a), (b), (c); E(gamma tau) = (c tau + d)^2 E(tau) on Gamma_0(2); E(tau0) = 0, E'(tau0) != 0.
 2. Lemma P32 for (A_h, B_h): the formulas for alpha_j, beta_j, their relation, the leading coefficients b/12, 5b; alpha_1/h_1 and
    alpha_0/(E h_1) constant (c1 = -30 c0).
 3. Theorem 60: (F) and (Psi) with Theorem 17's M = (60t/pi)^{1/2} (L(2/5, 10t), L(1/5, 10t)) at three tau, also with c (A_h, B_h)
    added (c = 0.7 - 0.2i); the leading coefficients of A^f, B^F, A^psi, B^phi.
 4. Corollary K (a): diag(1, -1) B_h(sigma) = (1/12) D0 u(sigma + 1) and B^phi(sigma) = D0 Phi~(sigma + 1) at three sigma.
 5. Lemma P33: the turned integral against L, the bound |alpha L| <= C_r and alpha L -> C_r; the constant vector of Theorem 61 (b)."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, diff, sin, cos, cosh, matrix, quad, inf, sec
import time
mp.dps = 30
I = mpc(0, 1); t0 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
def qp(a, q, tol=mpf(10)**-40):
    r = mpc(1); x = mpc(a)
    while abs(x) > tol: r *= 1 - x; x *= q
    return r
def qpn(a, q, n):
    r = mpc(1)
    for j in range(n): r *= 1 - a*q**j
    return r
def ra(a, tau): return exp(pi*I*a*tau)
def eta(z): return ra(mpf(1)/12, z)*qp(ra(2, z), ra(2, z))
def E2(z): q = ra(2, z); return 1 - 24*fsum(n*q**n/(1 - q**n) for n in range(1, 2000) if abs(q)**n > mpf(10)**-40)
def gfr(z): q = ra(2, z); return ra(-mpf(1)/30, z)/(qp(q, q**5)*qp(q**4, q**5))
def hfr(z): q = ra(2, z); return ra(mpf(11)/30, z)/(qp(q**2, q**5)*qp(q**3, q**5))
D = lambda f, z: diff(f, z)/(2*pi*I)
s1, s2 = sin(pi/5), sin(2*pi/5)
K = matrix([[s2, -s1], [s1, s2]])*2/sqrt(5); S = matrix([[s2, s1], [s1, -s2]])*2/sqrt(5); Dm = matrix([[1, 0], [0, -1]])
def Ecal(t): return 2*E2(2*t) - E2(t)
def Et(s): return 2*E2(s) - E2(s/2)
def h1(t): return eta(2*t)**3/eta(t)**6
def h1t(s): return eta(s/2)**3/eta(s)**6
def Ah(t): return matrix([mpf(2)/3*h1(t)*(Ecal(t)*(-hfr(t)) - 30*D(lambda z: -hfr(z), t)), mpf(2)/3*h1(t)*(Ecal(t)*gfr(t) - 30*D(gfr, t))])
def Bh(s): return matrix([h1t(s)*(Et(s)*hfr(s) + 60*D(hfr, s))/12, h1t(s)*(Et(s)*gfr(s) + 60*D(gfr, s))/12])
taus = [mpc(0.3, 0.8), mpc(-1.2, 0.7), mpc(2.1, 1.1)]
print('1. Lemma P31')
for tau in taus:
    sg = -1/tau
    report(f'  tau = {mp.nstr(tau, 3)}: (a) E(tau) + sigma^2 Et(sigma)/2', abs(Ecal(tau) + sg**2*Et(sg)/2), 1e-27)
    report(f'      (a) h1(tau) - 2^(-3/2)(-i sigma)^(-3/2) h1t(sigma) (relative)', abs(h1(tau)/(2**mpf(-1.5)*(-I*sg)**mpf(-1.5)*h1t(sg)) - 1), 1e-27)
    v = K*matrix([hfr(sg), gfr(sg)]); w = matrix([-hfr(tau), gfr(tau)])
    dv = K*matrix([D(hfr, sg), D(gfr, sg)]); dw = tau**2*matrix([D(lambda z: -hfr(z), tau), D(gfr, tau)])
    report('      (c) K (h, g)(sigma) - (-h, g)(tau); K D(h, g)(sigma) - tau^2 D(-h, g)(tau)', max(mp.norm(v - w), mp.norm(dv - dw)), 1e-25)
    for (a, b, c, d) in ((1, 0, 2, 1), (1, 1, 2, 3), (3, -1, 4, -1)):
        g = (a*tau + b)/(c*tau + d)
        report(f'      E((a tau + b)/(c tau + d)) = (c tau + d)^2 E(tau) for {(a, b, c, d)} in Gamma_0(2) (relative)', abs(Ecal(g)/((c*tau + d)**2*Ecal(tau)) - 1), 1e-25)
tau0 = mpc(-0.5, 0.5)
report(f'  (b) E(tau0) at tau0 = (-1 + i)/2 (E\'(tau0) = {mp.nstr(abs(diff(Ecal, tau0)), 5)}, |h1(tau0)| = {mp.nstr(abs(h1(tau0)), 5)})', abs(Ecal(tau0)), 1e-27)
T = mpc(0, 4); q = ra(2, T); p = ra(1, T)
report(f'  (b) the expansions: (E - 1)/q -> 24, (h1 - 1)/q -> 6 at tau = 4i, (Et - 1)/p -> 24, (p^(3/8) h1t - 1)/p -> -3 at sigma = 4i', max(abs((Ecal(T) - 1)/q - 24), abs((h1(T) - 1)/q - 6), abs((Et(T) - 1)/p - 24), abs((p**mpf(0.375)*h1t(T) - 1)/p + 3)), 1e-3)
print('2. Lemma P32 for (A_h, B_h)')
for tau in taus[:2]:
    sg = -1/tau; A = Ah(tau); B = Bh(sg)
    e4t, e4s = eta(tau)**4, eta(sg)**4
    al0 = 5*(A[0]*D(gfr, tau) + A[1]*D(hfr, tau))/e4t; al1 = -5*(hfr(tau)*A[1] + gfr(tau)*A[0])/e4t
    be0 = 5*(B[1]*D(hfr, sg) - B[0]*D(gfr, sg))/e4s; be1 = 5*(gfr(sg)*B[0] - hfr(sg)*B[1])/e4s
    rec = matrix([al0*(-hfr(tau)) + al1*D(lambda z: -hfr(z), tau), al0*gfr(tau) + al1*D(gfr, tau)])
    rb = matrix([be0*hfr(sg) + be1*D(hfr, sg), be0*gfr(sg) + be1*D(gfr, sg)])
    report(f'  tau = {mp.nstr(tau, 3)}: A, B rebuilt from alpha_j, beta_j', max(mp.norm(rec - A), mp.norm(rb - B)), 1e-25)
    report('      alpha_0 = sqrt2 (-i tau)^(-1/2) beta_0(sigma), alpha_1 = sqrt2 (-i tau)^(-1/2) tau^2 beta_1(sigma)', max(abs(al0 - sqrt(2)*(-I*tau)**-0.5*be0), abs(al1 - sqrt(2)*(-I*tau)**-0.5*tau**2*be1)), 1e-25)
    report(f'      alpha_1/h1 = c1 = {mp.nstr(al1/h1(tau), 8)}, alpha_0/(E h1) = c0 = {mp.nstr(al0/(Ecal(tau)*h1(tau)), 8)}: |c1 + 30 c0|', abs(al1/h1(tau) + 30*al0/(Ecal(tau)*h1(tau))), 1e-25)
sg = mpc(0, 5); B = Bh(sg); p = ra(1, sg)
be0 = 5*(B[1]*D(hfr, sg) - B[0]*D(gfr, sg))/eta(sg)**4; be1 = 5*(gfr(sg)*B[0] - hfr(sg)*B[1])/eta(sg)**4
b = B[0]/ra(-mpf(1)/120, sg)
report(f'  leading coefficients at sigma = 5i: b = {mp.nstr(b, 6)}, p^(3/8) beta_0 = {mp.nstr(p**mpf(0.375)*be0, 6)} (b/12), p^(3/8) beta_1 = {mp.nstr(p**mpf(0.375)*be1, 6)} (5b)', max(abs(p**mpf(0.375)*be0 - b/12), abs(p**mpf(0.375)*be1 - 5*b)), 1e-4)
print('3. Theorem 60')
def ser(f, N=400): return f
def f0(q): return fsum(q**(n*n)/qpn(-q, q, n) for n in range(80))
def f1(q): return fsum(q**(n*n + n)/qpn(-q, q, n) for n in range(80))
def F0(q): return fsum(q**(2*n*n)/qpn(q, q**2, n) for n in range(80))
def F1(q): return fsum(q**(2*n*n + 2*n)/qpn(q, q**2, n + 1) for n in range(80))
def ph0(q): return fsum(q**(n*n)*qpn(-q, q**2, n) for n in range(80))
def ph1(q): return fsum(q**((n + 1)**2)*qpn(-q, q**2, n) for n in range(80))
def ps0(q): return fsum(q**((n + 1)*(n + 2)//2)*qpn(-q, q, n) for n in range(120))
def ps1(q): return fsum(q**(n*(n + 1)//2)*qpn(-q, q, n) for n in range(120))
def Lint(r, al):
    f = lambda x: exp(-3*al*x*x/2)*(cosh((3*r - 2)*al*x) + cosh((3*r - 1)*al*x))/cosh(3*al*x/2)
    return quad(f, [0, 1/abs(al), 4/abs(al), 20/abs(al), inf])
def Mv(tau):
    t = -2*pi*I*tau; c = sqrt(60*t/pi)
    return matrix([c*Lint(mpf(2)/5, 10*t), c*Lint(mpf(1)/5, 10*t)])
for tau in taus:
    t = -2*pi*I*tau; sg = -1/tau; q = ra(2, tau); p = ra(1, sg)
    Af = matrix([ra(mpf(11)/30, tau)*f1(q), ra(-mpf(1)/30, tau)*f0(q)])
    BF = matrix([ra(-mpf(1)/120, sg)*(F0(p) - 1), ra(mpf(71)/120, sg)*F1(p)])
    Aps = matrix([2*ra(mpf(11)/30, tau)*ps1(q), 2*ra(-mpf(1)/30, tau)*ps0(q)])
    Bph = matrix([ra(-mpf(1)/120, sg)*ph0(-p), ra(-mpf(49)/120, sg)*ph1(-p)])
    M = Mv(tau); fac = 2*sqrt(pi/t)
    eF = mp.norm(Af - M - fac*(K*BF)); eP = mp.norm(Aps + M - fac*(S*Bph))
    c = mpc(0.7, -0.2); Ahv = Ah(tau); Bhv = Bh(sg)
    eF2 = mp.norm(Af + c*Ahv - M - fac*(K*(BF + c*Bhv))); eP2 = mp.norm(Aps + c*Ahv + M - fac*(S*(Bph + c*(Dm*Bhv))))
    report(f'  tau = {mp.nstr(tau, 3)}: (F), (Psi), and both with c (A_h, B_h) added (|M| = {mp.nstr(mp.norm(M), 3)})', max(eF, eP, eF2, eP2), 1e-25)
T = mpc(0, 5); q = ra(2, T); p = ra(1, T)
lead = [f1(q), f0(q), (F0(p) - 1)/1, F1(p), 2*ps1(q), 2*ps0(q), ph0(-p), ph1(-p)/(-p)]
print(f'  leading coefficients (A^f: {mp.nstr(lead[0].real, 4)}, {mp.nstr(lead[1].real, 4)}; B^F: {mp.nstr(abs(lead[2]), 2)} (no constant term), {mp.nstr(lead[3].real, 4)}; A^psi: {mp.nstr(lead[4].real, 4)}, {mp.nstr(abs(lead[5]), 2)} (psi_0 = q + ...); B^phi: {mp.nstr(lead[6].real, 4)}, phi_1(-p)/(-p) = {mp.nstr(lead[7].real, 4)}) -> 1, 1, 0, 1 and 2, 0, 1, -1 (B^phi_2 starts with p^(-49/120) (-p) = -p^(71/120))')
print('4. Corollary K (a)')
def weber(tau):
    r = ra(1, tau)
    return ra(-mpf(1)/24, tau)*qp(-r, r*r), ra(-mpf(1)/24, tau)*qp(r, r*r), sqrt(2)*ra(mpf(1)/12, tau)*qp(-r*r, r*r)
def th3(tau): r = ra(1, tau); return fsum(r**(n*n) for n in range(-60, 61))
def chi0(tau): f, f1_, f2 = weber(tau); return (f1_**8 - f2**8)/f**8
def ugen(t):
    f = weber(t)[0]; al, be = th3(t)*chi0(t)*f**9, th3(t)**-3*f**9
    return matrix([al*hfr(t) + 60*be*D(hfr, t), -al*gfr(t) - 60*be*D(gfr, t)])
D0 = matrix([[exp(pi*I/120), 0], [0, exp(49*pi*I/120)]])
for sg in (mpc(0.2, 0.9), mpc(-0.6, 1.3), mpc(1.4, 0.7)):
    tp = sg + 1; r = ra(1, tp)
    Phit = matrix([ra(-mpf(1)/120, tp)*ph0(r), ra(-mpf(49)/120, tp)*ph1(r)])
    p = ra(1, sg); Bph = matrix([ra(-mpf(1)/120, sg)*ph0(-p), ra(-mpf(49)/120, sg)*ph1(-p)])
    report(f'  sigma = {mp.nstr(sg, 3)}: diag(1,-1) B_h(sigma) - D0 u(sigma+1)/12; B^phi(sigma) - D0 Phi~(sigma+1)', max(mp.norm(Dm*Bh(sg) - D0*ugen(tp)/12), mp.norm(Bph - D0*Phit)), 1e-25)
print('5. Lemma P33 and the constant of Theorem 61 (b)')
for r in (mpf(1)/5, mpf(2)/5):
    Cr = pi/3*(sec((3*r - 2)*pi/3) + sec((3*r - 1)*pi/3))
    for al in (mpc(2, 3), mpc(0.5, -4), mpc(40, 25)):
        g = lambda y: exp(-3*y*y/(2*al))*(cosh((3*r - 2)*y) + cosh((3*r - 1)*y))/cosh(3*y/2)
        turned = quad(g, [0, 1, 5, 20, inf])
        report(f'  r = {r}, alpha = {mp.nstr(al, 3)}: alpha L(r, alpha) - turned integral (|alpha L| = {mp.nstr(abs(al*Lint(r, al)), 5)} <= C_r = {mp.nstr(Cr, 5)})', abs(al*Lint(r, al) - turned) + (abs(turned) > Cr), 1e-15)   # alpha = 0.5 - 4i oscillates: about 1e-19
    al = mpc(1e4, 3e3); g = lambda y: exp(-3*y*y/(2*al))*(cosh((3*r - 2)*y) + cosh((3*r - 1)*y))/cosh(3*y/2)
    print(f'  r = {r}: (alpha L - C_r)/(pi/3) at |alpha| = 1.04e4: {mp.nstr(abs(quad(g, [0, 1, 5, 20, 60, inf]) - Cr)/(pi/3), 3)}')
v = sqrt(15)/30*(S*matrix([sec(4*pi/15) + sec(pi/15), sec(7*pi/15) + sec(2*pi/15)]))
report('  Theorem 61 (b): (sqrt15/30) S (sec 4pi/15 + sec pi/15, sec 7pi/15 + sec 2pi/15) - (1, -1)', mp.norm(v - matrix([1, -1])), 1e-27)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
