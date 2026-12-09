"""Further check of addendum v51 (Claude Opus, 9 Dec 2026): Lemma P2, Corollary C and Lemma P3, by quadrature. The characters,
S, kappa, the theta sums ghat, g^AB and the period integral are those of my psi_star/v52/check_v51_52.py (exec'd up to part (b));
the Mordell integrals L(r, alpha) of v24 are integrated directly. 20-30 digits.
Lemma P2 at two (sigma, c); the theta series below y = 0.004 is dropped (it is < 4e-16 there and falls to 0).
Corollary C: D1^-1 e^{pi i n^2/120} chihat(n) = chi^AB(n) for all n mod 240; and L(alpha) = (pi e^{-pi i/4}/(6 sqrt2 alpha)) S
  int_0^{i inf} g^AB(z)(z + 20 pi i/alpha)^{-1/2} dz at three alpha.
Lemma P3 (i), (ii) at three tau with Im tau < 0 and Re tau > 0 (there the principal root in P(tau) has no jump on the path)."""
import os, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, '..', 'v52', 'check_v51_52.py')).read()
src = src.split('# (a)')[0] + '# theta' + src.split('# theta')[1].split('# (c), (c\')')[0]
exec(src)
ok = True
def rep(name, err, tol):
    global ok
    good = err < tol; ok &= good
    print(f'{name}: {mp.nstr(err, 3)}  {"ok" if good else "FAIL"}', flush=True)
# ---------- Lemma P2
mp.mp.dps = 20
def theta_c(c, y):
    s = mp.mpf(0); n = 0
    while True:
        a = n + mp.mpf(1)/2; e = mp.exp(-pi*a*a*y)
        s += (-1)**n*a*mp.cos(2*pi*c*a)*e
        if e*a < mp.mpf(10)**-25 and n > 3: return s
        n += 1
Y0 = mp.mpf('0.004')
for sigma, c in ((mp.mpc(0.3, 0.7), mp.mpf(0.2)), (mp.mpc(-0.5, 1.2), mp.mpf(4)/15)):
    lhs = mp.quad(lambda w: mp.exp(1j*pi*sigma*w*w)*mp.cosh(2*pi*c*w)/mp.cosh(pi*w), [-mp.inf, -3, 0, 3, mp.inf])
    rhs = 2*mp.expjpi(-mp.mpf(1)/4)*mp.quad(lambda y: theta_c(c, y)*(1j*y + sigma)**mp.mpf(-0.5)*1j, [Y0, 0.05, 0.3, 1, mp.inf])
    rep(f'Lemma P2, sigma = {mp.nstr(sigma, 2)}, c = {mp.nstr(c, 3)} (|lhs| = {mp.nstr(abs(lhs), 3)}; theta(i Y0) = {mp.nstr(theta_c(c, Y0), 2)})', abs(lhs - rhs), mp.mpf(10)**-14)
# ---------- Corollary C
mp.mp.dps = 25
D1i = [mp.expjpi(-mp.mpf(1)/120), mp.expjpi(-mp.mpf(49)/120)]
err = max(abs(D1i[k]*mp.expjpi(mp.mpf(n*n)/120)*chihat(n)[k] - chiAB(n)[k]) for n in range(240) for k in (0, 1))
rep('Corollary C: D1^-1 e^{pi i n^2/120} chihat(n) = chi^AB(n), n mod 240', err, mp.mpf(10)**-20)
def L(r, alpha):
    f = lambda x: mp.exp(-3*alpha*x*x/2)*(mp.cosh((3*r - 2)*alpha*x) + mp.cosh((3*r - 1)*alpha*x))/mp.cosh(3*alpha*x/2)
    return mp.quad(f, [0, 1, 3, 8, mp.inf])
for alpha in (mp.mpf(1), mp.mpc(0.7, 0.4), mp.mpc(2.0, -1.1)):
    Lv = vec(L(mp.mpf(2)/5, alpha), L(mp.mpf(1)/5, alpha))
    tau = 20*pi*1j/alpha
    Pi_ = per(gAB_iv, tau)
    rhs = (pi*mp.expjpi(-mp.mpf(1)/4)/(6*mp.sqrt(2)*alpha))*(S*Pi_)
    rep(f'Corollary C at alpha = {mp.nstr(alpha, 3)} (|L| = {mp.nstr(mp.norm(Lv), 3)})', mp.norm(Lv - rhs)/mp.norm(Lv), mp.mpf(10)**-18)
# ---------- Lemma P3
Thetahat = lambda tau, nmax=1500: vec(*[mp.fsum(chihat(n)[k]*mp.exp(-I*pi*n*n*tau/120) for n in range(1, nmax) if chihat(n)[k]) for k in (0, 1)])
for tau in (mp.mpc(0.6, -0.7), mp.mpc(1.1, -0.5), mp.mpc(0.2, -1.3)):
    half = Thetahat(tau)/2
    integ = kappa*2*I*mp.expjpi(-mp.mpf(1)/4)*vec(*[mp.quad(lambda t: ghat(-tau + I*t*t)[k], [0, 0.7, 1.7, mp.inf]) for k in (0, 1)])   # s = t^2 removes s^(-1/2)
    rep(f'Lemma P3 (i) at tau = {mp.nstr(tau, 3)}', mp.norm(half - integ)/mp.norm(half), mp.mpf(10)**-18)
    lhs = Thetahat(tau) - mp.exp(I*pi/4)*tau**(-0.5)*(S*Thetahat(-1/tau))
    P2 = 2*kappa*per(ghat_iv, tau)
    rep(f'Lemma P3 (ii) at tau = {mp.nstr(tau, 3)} (|lhs| = {mp.nstr(mp.norm(lhs), 3)})', mp.norm(lhs - P2)/mp.norm(lhs), mp.mpf(10)**-18)
print('ALL OK' if ok else 'SOME FAILED')
