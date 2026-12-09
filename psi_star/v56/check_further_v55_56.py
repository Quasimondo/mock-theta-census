"""Further check of addenda v55, v56 (Claude Opus, 9 Dec 2026): Lemmas P9, P10 (v55) and Corollaries E, F (v56). The setting,
the product form of 1/Phi_b, the line L*, mu and the series of Theorems 37, 38 are those of my check_v55_56.py (the definitions
are exec'd from there; the series are split into their parts here). Quadrature, 25 digits.
P9: J(a/b), I(a/b) by quadrature of the full integrand against b sum_j c_j K(a + jx), b sum_j c_j K''(a + jx), K, K'' by quadrature.
P10 (i): the two partial fractions at three w; (ii): K(c), K''(c) by quadrature against the mu-sums.
Corollary F at two (x, a); Corollary E: the formula for mu(a1 - 1/2) and for mu(a) at a + 1/2, and the 'Hence' formula for
J(a1/b; w~) at a generic y, with I and J by quadrature."""
import os, sys, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'check_v55_56.py')).read()
exec(src.split("if 'b' not in sys.argv")[0])
exec('def lhs38' + src.split('def lhs38')[1].split("if 'c' in sys.argv")[0])
ok = True
def rep(name, err, tol=mp.mpf(10)**-20):
    global ok
    good = err < tol; ok &= good
    print(f'{name}: {mp.nstr(err, 3)}  {"ok" if good else "FAIL"}', flush=True)
def parts(x, a, K=14, Jm=45):                      # the I-line series of Theorem 37 at a: C'', E'', N_Q(1/z), Q_1
    b, Q, P, sig = setup(x)
    Qp = lambda al: mp.exp(-2j*pi*x*al); Pp = lambda al: mp.exp(1j*pi*al/x)
    z = mp.exp(2j*pi*a); gam = lambda c: (1j*x)**(-0.5)*mp.exp(-1j*pi*c*c/x)
    P2inf = qp(P*P, P*P)
    rho2 = [(-1)**k*Pp(k*k + k)/(P2inf*qpn(P*P, P*P, k)) for k in range(K)]
    C2 = mp.fsum((-1)**k*rho2[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a*(k + 0.5)/x) for k in range(K))
    E2 = mp.fsum(rho2[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a*(k + 0.5)/x)*mp.fsum((-1)**(k - i)*gam(a - 0.5 - i) for i in range(1, k + 1)) for k in range(1, K))
    c = [Qp(mp.mpf(j*j)/2)/qpn(Q, Q, j) for j in range(Jm)]
    NQ = mp.fsum(Qp(j*j)*z**(-j)/qpn(Q, Q, j) for j in range(Jm))
    ex = lambda j, m: Qp(mp.mpf(2*j*m + j - 1 - m - m*m)/2)
    Q1 = -Qp(mp.mpf(3)/8)*mp.exp(-1j*pi*a)*mp.fsum((-1)**j*c[j]*(-z)**(-m)*ex(j, m) for j in range(Jm) for m in range(j))
    return dict(C2=C2, E2=E2, NQ=NQ, Q1=Q1, gam=gam, b=b)
def mu_wide(x, c):                                 # mu with breakpoints out to |s| = 40: for c far from 0 the integrand peaks far out
    return mp.quad(lambda s: mp.exp(-1j*pi*x*s*s + 2*pi*c*s)/(1 + mp.exp(2*pi*s)), [-mp.inf] + list(range(-40, 41, 4)) + [mp.inf])
def Kint(x, c, kernel):                            # K(c) (kernel) and K''(c) along L*
    b, Q, P, sig = setup(x)
    def f(t):
        s = t*sig; w = mp.exp(2*pi*s)
        v = mp.exp(-1j*pi*x*s*s + 2*pi*c*s)/qp(-P*w, P*P)
        if kernel: v /= 1 + w
        return v*sig
    return mp.quad(f, [-mp.inf, -3, 0, 3, mp.inf])
for x, a in ((mp.mpc(0.3, -0.8), mp.mpf(0.37)), (mp.mpc(-0.5, -0.6), mp.mpc(0.2, 0.1))):
    b, Q, P, sig = setup(x)
    Qp = lambda al: mp.exp(-2j*pi*x*al); Pp = lambda al: mp.exp(1j*pi*al/x)
    print(f'x = {mp.nstr(x, 3)}, a = {mp.nstr(a, 3)}  (|Q| = {mp.nstr(abs(Q), 2)}, |P| = {mp.nstr(abs(P), 2)})', flush=True)
    # P10 (i)
    r0 = 1/qp(P, P*P); P2inf = qp(P*P, P*P)
    rho = [(-1)**(k+1)*Pp(k*k + 3*k + 1)/(P2inf*qpn(P*P, P*P, k)*(1 - Pp(2*k + 1))) for k in range(40)]
    rho2 = [(-1)**k*Pp(k*k + k)/(P2inf*qpn(P*P, P*P, k)) for k in range(40)]
    e = 0
    for w in (mp.mpc(0.3, 0.8), mp.mpc(-2.5, 1.1), mp.mpc(7, -3)):
        l1 = 1/((1 + w)*qp(-P*w, P*P)); r1 = r0/(1 + w) + mp.fsum(rho[k]/(1 + Pp(2*k + 1)*w) for k in range(40))
        l2 = 1/qp(-P*w, P*P); r2 = mp.fsum(rho2[k]/(1 + Pp(2*k + 1)*w) for k in range(40))
        e = max(e, abs(l1 - r1)/abs(l1), abs(l2 - r2)/abs(l2))
    rep('  Lemma P10 (i), the two partial fractions at three w', e)
    # P10 (ii)
    for cc in (a, a + x/3):
        Kq, K2q = Kint(x, cc, True), Kint(x, cc, False)
        Ks = r0*mu_wide(x, cc) + mp.fsum(rho[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*cc*(k + 0.5)/x)*mu_wide(x, cc - k - 0.5) for k in range(14))
        K2s = mp.fsum(rho2[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*cc*(k + 0.5)/x)*mu_wide(x, cc - k - 0.5) for k in range(14))
        rep(f'  Lemma P10 (ii) at c = {mp.nstr(cc, 3)}: K and K\'\'', max(abs(Kq - Ks)/abs(Kq), abs(K2q - K2s)/abs(K2q)))
    # P9
    cj = [Qp(mp.mpf(j*j)/2)/qpn(Q, Q, j) for j in range(40)]
    jmax = next(j for j in range(40) if abs(cj[j]) < mp.mpf(10)**-27)
    Jq, Iq = lhs(x, a, True), lhs(x, a, False)
    Js = b*mp.fsum(cj[j]*Kint(x, a + j*x, True) for j in range(jmax))
    Is = b*mp.fsum(cj[j]*Kint(x, a + j*x, False) for j in range(jmax))
    rep(f'  Lemma P9: J(a/b) and I(a/b) as sum_j c_j K(a + jx), K\'\'(a + jx) ({jmax} terms)', max(abs(Jq - Js)/abs(Jq), abs(Iq - Is)/abs(Iq)))
    # Corollary F
    pa, pm = parts(x, a), parts(x, a - 1)
    lhsF = pa['C2']*lhs(x, a - 1, False) + pm['C2']*Iq
    rhsF = b*pa['NQ']*(pa['C2']*pm['C2']*pa['gam'](a - 1.5) + pa['C2']*pm['E2'] + pm['C2']*pa['E2'])
    rep('  Corollary F', abs(lhsF - rhsF)/abs(lhsF))
# Corollary E at a generic y (c0 = 0.21 + 0.13i, as in my check of Theorem 38) and at a second point
for x, a, c0 in ((mp.mpc(0.3, -0.8), mp.mpc(0.1, 0.2), mp.mpc(0.21, 0.13)), (mp.mpc(-0.5, -0.6), mp.mpf(0.33), mp.mpc(-0.1, 0.25))):
    b, Q, P, sig = setup(x)
    Qp = lambda al: mp.exp(-2j*pi*x*al); Pp = lambda al: mp.exp(1j*pi*al/x)
    a1 = a - c0; z = mp.exp(2j*pi*a); z1 = mp.exp(2j*pi*a1); wt = mp.exp(2j*pi*c0/x)
    p1, ph = parts(x, a1), parts(x, a + 0.5)
    I1, Ih = lhs(x, a1, False), lhs(x, a + 0.5, False)
    muA = (I1/b - p1['C2']*p1['Q1'])/(p1['NQ']*p1['C2']) - p1['E2']/p1['C2']
    muB = (Ih/b - ph['C2']*ph['Q1'])/(ph['NQ']*ph['C2']) - ph['E2']/ph['C2']
    rep(f'Corollary E at x = {mp.nstr(x, 3)}, a = {mp.nstr(a, 3)}, c0 = {mp.nstr(c0, 3)}: mu(a1 - 1/2) and mu(a) from I', max(abs(muA - mu(x, a1 - 0.5))/abs(muA), abs(muB - mu(x, a))/abs(muB)))
    # the series of Theorem 38 at w~ (as in rhs38 of check_v55_56.py)
    K = 14; Jm = 45; gam = p1['gam']; P2inf = qp(P*P, P*P)
    rho = [(-1)**(k+1)*wt*Pp(k*k + 3*k + 1)/(P2inf*qpn(P*P, P*P, k)*(1 - wt*Pp(2*k + 1))) for k in range(K)]
    Cw = mp.fsum((-1)**k*rho[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a1*(k + 0.5)/x) for k in range(K))
    Ew = mp.fsum(rho[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a1*(k + 0.5)/x)*mp.fsum((-1)**(k - i)*gam(a1 - 0.5 - i) for i in range(1, k + 1)) for k in range(1, K))
    c = [Qp(mp.mpf(j*j)/2)/qpn(Q, Q, j) for j in range(Jm)]
    ex = lambda j, m: Qp(mp.mpf(2*j*m + j - 1 - m - m*m)/2)
    Q0c = 1j*Qp(mp.mpf(3)/8)*mp.exp(-1j*pi*a)*mp.fsum(c[j]*mp.exp(2j*pi*j*c0)*z**(-m)*ex(j, m) for j in range(Jm) for m in range(j))
    r0h = mp.exp(1j*pi*c0*c0/x + 2j*pi*a1*c0/x)/qp(P*wt, P*P)
    S = p1['NQ']*(Ew - Cw*p1['E2']/p1['C2'] - r0h*ph['E2']/ph['C2']) + r0h*(Q0c - p1['NQ']*ph['Q1']/ph['NQ'])
    Jhence = (Cw/p1['C2'])*I1 + (r0h*p1['NQ']/(ph['NQ']*ph['C2']))*Ih + b*S
    kap = mp.im(c0 + x/2)/mp.im(x); eta = (max(kap - 1, -0.5) + min(kap, 0.5))/2
    Jq = lhs38(x, a, c0, eta)
    rep(f'  Corollary E, the formula for J(a1/b; w~) (kappa^ = {mp.nstr(kap, 3)}, |J| = {mp.nstr(abs(Jq), 3)})', abs(Jq - Jhence)/abs(Jq))
print('ALL OK' if ok else 'SOME FAILED')
