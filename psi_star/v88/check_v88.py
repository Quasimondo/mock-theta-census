"""Independent check of addendum v88 (Claude Opus, 14 Dec 2026). Own code: check_lib_v88.py (integrals by direct quadrature with
the product for 1/Phi_b, q-Borel sums from Theorem 78, flat solutions from their definition). Nothing from family.py or v55/v56/v80-v90.
 1. Theorem 89 at two x and the seven c0 of the text (generic, y = -q, -q^{1/2}, q^{1/2} (Corollary 3), c0 = 1), two directions;
    the other pairing nu = e^{-2 pi i alpha/x} as a control.
 2. Lemma P56: nu_y (J0 - J1) = 1 with J1 the integral on the line at height eta + 1 (one row of kernel poles crossed), and the
    shift relation J1 = e^{pi i x} (z/E) [J0(v + b) + e^{pi i x} J0(v + 2b)]; L_E j0 = 1.
 3. Lemma P57 (a): L_E i0 = L_E i1 = 0; (b) the three relations under a -> a + 1.
 4. Lemma P58: I and J0 on the line turned by theta = 0.15 against theta = 0; L = 8 against L = 12.
 5. Lemma P59: K_y[n_P] / n_Q at three a, against the closed form kappa_y = (wt P; P^2)_inf/(x (-E; Q)_inf) of v91 and against
    kappa_0 r(a) with kappa_0 from the case c0 = 0; Step 2: kappa_y e_P(-T) = e_Q(z), i.e. lambda = 1.
 6. Lemma P60: the recursion of the coefficients (algebra only; read)."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_lib_v88 import *
t0 = time.time()
ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
XS = [mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7)]
def c0s(x): return [('0.13+0.1i', mp.mpc(0.13, 0.1)), ('-0.21+0.05i', mp.mpc(-0.21, 0.05)), ('0.4-0.1i', mp.mpc(0.4, -0.1)),
                    ('0 (y=-q)', mp.mpc(0)), ('-x/2 (y=-q^1/2)', -x/2), ('1/2-x/2 (y=q^1/2)', mp.mpf(0.5) - x/2), ('1', mp.mpc(1))]
which = sys.argv[1:] or ['1', '2', '3', '4', '5']
if '1' in which:
    print('1. Theorem 89: |f_mu(z) - Phi_y[g_nu](a)| relative; control with nu = e^{-2 pi i alpha/x}')
    for x in XS:
        for name, c0 in c0s(x):
            p = Pt(x, c0)
            for a, al in ((mp.mpc(0.37, 0.1), mp.mpc(0.2, 0.1)), (mp.mpc(0.6, -0.05), mp.mpc(-0.33, 0.27))):
                parts = p.j0i0i1(a); z = mp.exp(2j*pi*a); mu = mp.exp(2j*pi*al)
                L = p.left(z, mu)
                R = p.Phi(a, lambda w: p.dual(w, mp.exp(2j*pi*al/x)), parts)
                Rc = p.Phi(a, lambda w: p.dual(w, mp.exp(-2j*pi*al/x)), parts)
                report(f'  x = {mp.nstr(x, 2)}, c0 = {name}, khat = {mp.nstr(p.kh, 3)}, a = {mp.nstr(a, 3)}, alpha = {mp.nstr(al, 3)}: |f| = {mp.nstr(abs(L), 4)}, control {mp.nstr(rel(L, Rc), 3)}; Theorem 89', rel(L, R), 1e-18)
                if rel(L, Rc) < 1e-3: ok = False; print('  control did not fail: FAIL')
if '2' in which or '3' in which:
    for x in XS:
        for name, c0 in (('0.13+0.1i', mp.mpc(0.13, 0.1)), ('1/2-x/2', mp.mpf(0.5) - x/2)):
            p = Pt(x, c0); a = mp.mpc(0.45, -0.1); z = mp.exp(2j*pi*a); E, Q = p.E, p.Q
            jj_ = {k: p.j0i0i1(a + k*x) for k in range(3)}
            if '2' in which:
                v1 = a - c0
                J0 = p.J0(v1); J1 = p.J0(v1, eta=p.eta + 1)
                report(f'2. Lemma P56 at x = {mp.nstr(x, 2)}, c0 = {name}: |nu_y (J0 - J1) - 1|', abs(p.nu_y(a)*(J0 - J1) - 1), 1e-18)
                sh = mp.exp(1j*pi*x)*(z/E)*(p.J0(v1 + x) + mp.exp(1j*pi*x)*p.J0(v1 + 2*x))
                report(f'   shift relation J1 = e^(pi i x)(z/E)[J0(v+b) + e^(pi i x) J0(v+2b)] (relative)', rel(J1, sh), 1e-18)
                r = jj_[0][0] - (z/Q)*jj_[1][0] - E*(z/Q**2)*jj_[2][0]
                report(f'   L_E j0 - 1', abs(r - 1), 1e-17)
            if '3' in which:
                for k, nm in ((1, 'i0'), (2, 'i1')):
                    r = jj_[0][k] - (z/Q)*jj_[1][k] - E*(z/Q**2)*jj_[2][k]
                    report(f'3. Lemma P57 (a) at x = {mp.nstr(x, 2)}, c0 = {name}: |L_E {nm}| (|{nm}| = {mp.nstr(abs(jj_[0][k]), 3)})', abs(r), 1e-16)
                j0, i0, i1 = jj_[0]; j0p, i0p, i1p = p.j0i0i1(a + 1); T = p.T(a)
                report('   Lemma P57 (b) j0(a+1) + i0(a+1) - j0(a)', abs(j0p + i0p - j0), 1e-17)
                report('   Lemma P57 (b) -T i0(a+1) + i1(a+1) - i0(a)', abs(-T*i0p + i1p - i0), 1e-17)
                report('   Lemma P57 (b) (wt T/P) i0(a+1) - i1(a)', abs(p.wt*T/p.P*i0p - i1), 1e-17)
if '4' in which:
    for x in XS:
        p = Pt(x, mp.mpc(0.13, 0.1)); a1 = mp.mpc(0.37, 0.1) - p.c0
        report(f'4. Lemma P58 at x = {mp.nstr(x, 2)}: I on the line turned by 0.15 against the line of v55 (relative)', rel(p.I(a1, rot=0.15), p.I(a1)), 1e-18)
        report(f'   J0 on the line turned by 0.15 against the line of v56 (relative)', rel(p.J0(a1, rot=0.15), p.J0(a1)), 1e-18)
        p8 = Pt(x, mp.mpc(0.13, 0.1), L=8)
        report(f'   J0 with L = 8 against L = 12 (relative)', rel(p8.J0(a1), p.J0(a1)), 1e-19)
if '5' in which:
    for x in XS:
        k0 = None
        for name, c0 in (('0', mp.mpc(0)), ('0.13+0.1i', mp.mpc(0.13, 0.1)), ('1/2-x/2', mp.mpf(0.5) - x/2)):
            p = Pt(x, c0); P, Q, E, wt = p.P, p.Q, p.E, p.wt
            closed = qp(wt*P, P**2)/(x*qp(-E, Q))
            ratios = []
            for a in (mp.mpc(0.37, 0.1), mp.mpc(0.6, -0.05), mp.mpc(0.45, 0.2)):
                j0, i0, i1 = p.j0i0i1(a); T = p.T(a); z = mp.exp(2j*pi*a)
                nP = lambda w: flat(w, P**2, -wt*P)
                ratios.append((i0*nP(-T) + i1*nP(-T/P**2))/flat(z, Q, E))
            report(f'5. Lemma P59 at x = {mp.nstr(x, 2)}, c0 = {name}: spread of K_y[n_P]/n_Q over three a (relative)', max(rel(r, ratios[0]) for r in ratios), 1e-18)
            report(f'   against the closed form (wt P;P^2)/(x(-E;Q)) (relative)', rel(ratios[0], closed), 1e-18)
            if k0 is None: k0 = ratios[0]
            else: report(f'   against kappa_0 (wt P;P^2)(-1;Q)/((P;P^2)(-E;Q)) (relative)', rel(ratios[0], k0*qp(wt*P, P**2)*qp(-1, Q)/(qp(P, P**2)*qp(-E, Q))), 1e-18)
            # lambda = 1: kappa_y e_P(-T) = e_Q(z) with e = (f_mu - f_mu')/n, at two directions
            al, al2 = mp.mpc(0.2, 0.1), mp.mpc(-0.33, 0.27); a = mp.mpc(0.52, 0.03); z = mp.exp(2j*pi*a); T = p.T(a)
            eQ = (p.left(z, mp.exp(2j*pi*al)) - p.left(z, mp.exp(2j*pi*al2)))/flat(z, Q, E)
            eP = (p.dual(-T, mp.exp(2j*pi*al/x)) - p.dual(-T, mp.exp(2j*pi*al2/x)))/flat(-T, P**2, -wt*P)
            report(f'   step 2: kappa_y e_P(-T) - e_Q(z) (relative, |e_Q| = {mp.nstr(abs(eQ), 3)})', rel(closed*eP, eQ), 1e-17)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
