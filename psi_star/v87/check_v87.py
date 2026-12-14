"""Independent check of addendum v87 (Claude Opus, 14 Dec 2026). Own code: ../v88/check_lib_v88.py (integrals by quadrature with the
product for 1/Phi_b, q-Borel sums from Theorem 78 of v81, flat solutions from their definition); the formulas of v87 typed in
from the text, in its own notation (nu_c, j0, i0, i1, Phi-natural, kappa-natural). Nothing from psi_star/v87 or stress12a.
 1. Theorem 88 at x = 0.3 - 0.6i, -0.4 - 0.7i, three a, four alpha (one of them 1/2); the sign of v84 (nu = e^{-2 pi i alpha/x})
    as a control; at the lattice points a = 1/2, 1/2 + x both signs.
 2. Lemma P54 (a): L_R j0 = 1, L_R i0 = L_R i1 = 0; (b) the three relations under a -> a + 1.
 3. Lemma P55: K[n_P] = kappa n_R with kappa = x rho_+ Pi_R J_Q^3/(Pi_P J_{P^2}^3), rho_+ = -(ix)^{-1/2} (R/P)^{1/6}; and against
    the closed form (wt P; P^2)_inf/(x (-E; Q)_inf) of v91 at wt = -1, E = R.
 4. Corollary (§0 item 2): U_R = Phi[U_P] at general z with U_t = (g^t_{-1} + g^t_t)/2; the directions mu = -1, R, -R and
    nu = P, -1, -P correspond."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v88'))
from check_lib_v88 import *
t0 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
class Pair:
    def __init__(self, x):
        self.x = x = mp.mpc(x); self.pt = Pt(x, -x/2)          # the line between the kernel poles (heights -1, 0)
        self.b = mp.sqrt(x); self.Q = mp.exp(-2j*pi*x); self.R = mp.exp(-1j*pi*x); self.P = mp.exp(1j*pi/x)
        self.nuc = 1j*(qp(-self.P, self.P**2)/qp(-self.R, self.Q))/self.b
    def T(self, a): return mp.exp(1j*pi*(2*a - 1)/self.x)
    def parts(self, a):
        a1 = a + self.x/2; T = self.T(a); p = self.pt
        return (self.nuc*p.integ(a1, True, wt=mp.mpc(-1)), self.nuc*p.I(a1 - 1), -self.nuc*T/self.P*p.I(a1))
    def Phi(self, a, g, pa=None):
        j0, i0, i1 = pa or self.parts(a); T = self.T(a)
        return j0 + i0*g(-T) + i1*g(-T/self.P**2)
    def gR(self, z, mu): return gsum(z, self.Q, self.R, mu)
    def gP(self, w, nu): return gsum(w, self.P**2, self.P, nu)
for x in (mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7)):
    pr = Pair(x)
    print(f'x = {mp.nstr(x, 2)}')
    for a in (mp.mpc(0.37, 0.1), mp.mpc(0.6, -0.05), mp.mpc(0.45, 0.2)):
        pa = pr.parts(a); z = mp.exp(2j*pi*a)
        for al in (mp.mpc(0.2, 0.1), mp.mpc(-0.33, 0.27), mp.mpc(0.71, -0.05), mp.mpf(0.5)):
            L = pr.gR(z, mp.exp(2j*pi*al))
            Rr = pr.Phi(a, lambda w: pr.gP(w, mp.exp(2j*pi*al/x)), pa)
            Rc = pr.Phi(a, lambda w: pr.gP(w, mp.exp(-2j*pi*al/x)), pa)
            report(f'  1. Theorem 88, a = {mp.nstr(a, 3)}, alpha = {mp.nstr(al, 3)}: |g_mu| = {mp.nstr(abs(L), 4)}, sign of v84 off by {mp.nstr(rel(L, Rc), 3)}; relative difference', rel(L, Rr), 1e-18)
            if al != 0.5 and rel(L, Rc) < 1e-3: ok = False; print('  control did not fail: FAIL')
    for a in (mp.mpf(0.5), mp.mpf(0.5) + x):
        pa = pr.parts(a); z = mp.exp(2j*pi*a); al = mp.mpc(0.2, 0.1)
        L = pr.gR(z, mp.exp(2j*pi*al))
        report(f'  1. lattice a = {mp.nstr(a, 3)}: both signs', max(rel(L, pr.Phi(a, lambda w: pr.gP(w, mp.exp(sg*2j*pi*al/x)), pa)) for sg in (1, -1)), 1e-18)
    a = mp.mpc(0.45, -0.1); z = mp.exp(2j*pi*a); Q, R = pr.Q, pr.R
    rows = [pr.parts(a + k*x) for k in range(3)]
    for k, nm, rhs in ((0, 'j0', 1), (1, 'i0', 0), (2, 'i1', 0)):
        r = rows[0][k] - (z/Q)*rows[1][k] - R*(z/Q**2)*rows[2][k]
        report(f'  2. Lemma P54 (a): |L_R {nm} - {rhs}|', abs(r - rhs), 1e-17)
    j0, i0, i1 = rows[0]; j0p, i0p, i1p = pr.parts(a + 1); T = pr.T(a)
    report('  2. Lemma P54 (b): j0(a+1) + i0(a+1) - j0(a)', abs(j0p + i0p - j0), 1e-17)
    report('     -T i0(a+1) + i1(a+1) - i0(a)', abs(-T*i0p + i1p - i0), 1e-17)
    report('     -(T/P) i0(a+1) - i1(a)', abs(-(T/pr.P)*i0p - i1), 1e-17)
    P = pr.P
    rhop = -(1j*x)**mp.mpf(-0.5)*mp.exp(-1j*pi*(x + 1/x)/6)
    kap = x*rhop*qp(-R, Q)*qp(Q, Q)**3/(qp(-P, P**2)*qp(P**2, P**2)**3)
    ks = []
    for a in (mp.mpc(0.37, 0.1), mp.mpc(0.6, -0.05), mp.mpc(0.45, 0.2)):
        j0, i0, i1 = pr.parts(a); T = pr.T(a); z = mp.exp(2j*pi*a)
        nP = lambda w: flat(w, P**2, P)
        ks.append((i0*nP(-T) + i1*nP(-T/P**2))/flat(z, Q, R))
    report('  3. Lemma P55: spread of K[n_P]/n_R over three a (relative)', max(rel(k, ks[0]) for k in ks), 1e-18)
    report(f'     against kappa = x rho_+ Pi_R J_Q^3/(Pi_P J_P2^3) = {mp.nstr(kap, 8)} (relative)', rel(ks[0], kap), 1e-18)
    report('     kappa against (-P;P^2)/(x (-R;Q)) of v91 (relative)', rel(kap, qp(-P, P**2)/(x*qp(-R, Q))), 1e-18)
    U = lambda f, t, w: (f(w, mp.mpc(-1)) + f(w, t))/2
    for a in (mp.mpc(0.37, 0.1), mp.mpc(0.6, -0.05)):
        z = mp.exp(2j*pi*a)
        L = U(pr.gR, R, z); Rr = pr.Phi(a, lambda w: U(pr.gP, P, w))
        report(f'  4. Corollary: U_R(z) = Phi[U_P](a) at a = {mp.nstr(a, 3)} (relative)', rel(L, Rr), 1e-18)
    a = mp.mpc(0.37, 0.1); z = mp.exp(2j*pi*a); pa = pr.parts(a)
    for mu, nu, nm in ((mp.mpc(-1), P, '-1 -> P'), (R, mp.mpc(-1), 'R -> -1'), (-R, -P, '-R -> -P')):
        report(f'  4. points of order two, mu = {nm} (relative)', rel(pr.gR(z, mu), pr.Phi(a, lambda w: pr.gP(w, nu), pa)), 1e-18)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
