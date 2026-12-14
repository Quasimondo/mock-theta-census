"""Independent check of Lemma P63 and Theorem 91 of v89 (Claude Opus, 14 Dec 2026): the parts that need the integrals below the axis.
Own code: ../v88/check_lib_v88.py (I, J0 by quadrature with the product for 1/Phi_b); R_mu, K1, lambda, n, S_B, the regularised sums
U_mu, G~_mu, G° typed in from the notation section of v89; z d/dz and mu d/dmu by mpmath's numerical differentiation; B0'(1/2) by
Cauchy's formula on a circle of radius 0.04 around c0 = 1/2 (16 points), as in my check of M4 (psi_star/v86/check_v86.py).
Nothing from limit_q.py, flat_q.py or the scripts of v90.
 0. K/(-E;B)_inf against my q-Borel sums of Theorem 78 (the normalization of K), and L_{-1} R = 0, L_{-1} U = L_{-1} G~ = 1.
 1. Lemma P63: |B0(1/2)| at four a, two x.
 2. Theorem 91 at x = 0.3 - 0.6i, -0.4 - 0.7i, two a, two alpha: (a) R^Q_mu = x L_h[R^P_nu]; (b) U^Q_mu = L[U^P_nu], G~^Q_mu = L[G~^P_nu];
    controls with nu = e^{-2 pi i alpha/x}; (c) L_h[n^P] = J_{P^2} n^Q/(x^2 J_Q) and G°_Q = L[G°_P] + (i/(2 pi x J_Q)) n^Q."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v88'))
from check_lib_v88 import *
t0 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
def jB(t, B): return qp(t, B)*qp(B/t, B)*qp(B, B)
def phihat(xi, B, E, dE=False, J=70):
    out = mp.mpc(0); pj = mp.mpc(1)
    for j in range(J):
        if j: pj *= 1 - B**j
        if dE and j == 0: continue
        out += (j*E**(j - 1) if dE else E**j)*B**(j*(j + 1)//2)/pj/(1 - xi*B**(j - 1))
    return -out
def Ksum(z, mu, E, B, dE=False, N=40):
    return mp.fsum(phihat(mu*B**(-n), B, E, dE)/jB(-mu*B**(-n)*z, B) for n in range(-N, N + 1))/z
def lam(t, B, K=200):
    out = mp.mpc(0)
    for k in range(K):
        u = t*B**k; v = B**(k + 1)/t
        out += -u/(1 - u) + v/(1 - v)
        if abs(u) < mp.mpf(10)**(-mp.mp.dps - 3) and abs(v) < mp.mpf(10)**(-mp.mp.dps - 3): break
    return out
class Base:
    def __init__(self, B): self.B = B; self.J = qp(B, B)
    def R(self, z, mu): return Ksum(z, mu, mp.mpc(-1), self.B)/self.J
    def K1(self, z, mu): return Ksum(z, mu, mp.mpc(-1), self.B, dE=True)/self.J
    def zdR(self, z, mu): return z*mp.diff(lambda zz: self.R(zz, mu), z)
    def mudR(self, z, mu): return mu*mp.diff(lambda m: self.R(z, m), mu)
    def U(self, z, mu): return self.K1(z, mu) - self.zdR(z, mu) - (lam(-mu*z, self.B) - lam(mu, self.B) + mp.mpf(1)/2)*self.R(z, mu)
    def Gt(self, z, mu): return self.K1(z, mu) - self.zdR(z, mu) + self.mudR(z, mu) - lam(-z, self.B)*self.R(z, mu)
    def n(self, z): return rho(1/z, self.B, mp.mpc(-1))/jB(-z, self.B)
    def S(self, nu, N=60): return mp.fsum(nu*self.B**k/(1 - nu*self.B**k)**2 for k in range(-N, N + 1))
    def Go(self, z, mu): return self.Gt(z, mu) + self.S(mu)*self.n(z)/self.J
    def L1(self, f, z): B = self.B; return f(z) - (z/B)*f(z/B) + (z/B**2)*f(z/B**2)
mp.mp.dps = 22
print('0. normalization and the equations')
B = mp.mpc(0.3, 0.25); z = mp.mpc(0.7, -0.4); mu = mp.mpc(0.5, 0.9); E = mp.mpc(0.2, -0.3); bs = Base(B)
report('  K/(-E;B) against the q-Borel sum of Theorem 78 (E = 0.2 - 0.3i)', abs(Ksum(z, mu, E, B)/qp(-E, B) - gsum(z, B, E, mu)), 1e-20)
report('  L_{-1} R_mu', abs(bs.L1(lambda w: bs.R(w, mu), z)), 1e-18)
report('  L_{-1} U_mu - 1', abs(bs.L1(lambda w: bs.U(w, mu), z) - 1), 1e-16)
report('  L_{-1} G~_mu - 1', abs(bs.L1(lambda w: bs.Gt(w, mu), z) - 1), 1e-16)
def B0(x, c0, a):
    p = Pt(x, c0); a1 = a - c0; T = p.T(a)
    return p.J0(a1, eta=0) - p.wt*p.I(a1 - 1, eta=0) + p.wt*T/p.P*p.I(a1, eta=0)
print('1. Lemma P63')
for x in (mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7)):
    vals = [abs(B0(x, mp.mpf(0.5), a)) for a in (mp.mpc(0.37, 0.1), mp.mpc(0.6, -0.05), mp.mpf(0.5), mp.mpc(-0.2, 0.3))]
    ref = abs(Pt(x, mp.mpf(0.5)).J0(mp.mpc(0.37, 0.1) - 0.5, eta=0))
    report(f'  x = {mp.nstr(x, 2)}: max |B0(1/2)| at four a (|J0| = {mp.nstr(ref, 3)})', max(vals), 1e-18)
print('2. Theorem 91')
for x in (mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7)):
    b = mp.sqrt(x); P = mp.exp(1j*pi/x); Q = mp.exp(-2j*pi*x)
    BQ, BP = Base(Q), Base(P**2)
    for a in (mp.mpc(0.37, 0.1), mp.mpc(0.6, -0.05)):
        z = mp.exp(2j*pi*a); T = mp.exp(1j*pi*(2*a - 1)/x); a1 = a - mp.mpf(0.5)
        pt = Pt(x, mp.mpf(0.5)); I0 = pt.I(a1 - 1, eta=0); I1 = pt.I(a1, eta=0)
        N = -(1/(2*pi*b))*qp(P**2, P**2)*mp.exp(-1j*pi*a + 1j*pi/(4*x) - 1j*pi*a/x)/(mp.exp(1j*pi*x/4)*qp(Q, Q))
        r = mp.mpf('0.04'); M = 16
        Bp = mp.fsum(B0(x, mp.mpf(0.5) + r*mp.expj(2*pi*k/M), a)*mp.expj(-2*pi*k/M) for k in range(M))/(M*r)
        Ks = lambda u: T/P*I0*u(-T/P**2) - T**2/P**4*I1*u(-T/P**4)
        Lh = lambda u: -(2j*pi/x)*N*Ks(u)
        Lf = lambda u: N*(Bp - (2j*pi/x)*Ks(u))
        print(f'  x = {mp.nstr(x, 2)}, a = {mp.nstr(a, 3)}', flush=True)
        for al in (mp.mpc(0.2, 0.1), mp.mpc(-0.33, 0.27)):
            mu = mp.exp(2j*pi*al); nu = mp.exp(2j*pi*al/x); nuc = mp.exp(-2j*pi*al/x)
            L = BQ.R(z, mu); Rr = x*Lh(lambda w: BP.R(w, nu)); Rc = x*Lh(lambda w: BP.R(w, nuc)); ca = rel(L, Rc)
            report(f'    (a) alpha = {mp.nstr(al, 3)}: |R| = {mp.nstr(abs(L), 3)}, control {mp.nstr(rel(L, Rc), 2)}; relative', rel(L, Rr), 1e-17)
            L = BQ.U(z, mu); Rr = Lf(lambda w: BP.U(w, nu)); Rc = Lf(lambda w: BP.U(w, nuc)); cb = rel(L, Rc)
            report(f'    (b) U: |U| = {mp.nstr(abs(L), 3)}, control {mp.nstr(rel(L, Rc), 2)}; relative', rel(L, Rr), 1e-15)
            if min(ca, cb) < 1e-3: ok = False; print('    a control did not fail: FAIL')
            L = BQ.Gt(z, mu); Rr = Lf(lambda w: BP.Gt(w, nu))
            report(f'    (b) G~: |G~| = {mp.nstr(abs(L), 3)}; relative', rel(L, Rr), 1e-15)
        report('    (c) L_h[n^P] - J_P2 n^Q/(x^2 J_Q) (relative)', rel(Lh(BP.n), BP.J*BQ.n(z)/(x**2*BQ.J)), 1e-17)
        al = mp.mpc(0.2, 0.1); mu = mp.exp(2j*pi*al); nu = mp.exp(2j*pi*al/x)
        L = BQ.Go(z, mu); Rr = Lf(lambda w: BP.Go(w, nu)) + 1j/(2*pi*x*BQ.J)*BQ.n(z)
        report(f'    (c) G°_Q = L[G°_P] + (i/(2 pi x J_Q)) n^Q (|G°| = {mp.nstr(abs(L), 3)}; without the correction {mp.nstr(rel(L, Lf(lambda w: BP.Go(w, nu))), 2)}); relative', rel(L, Rr), 1e-15)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
