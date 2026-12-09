"""Further check of addenda v89, v90 (Claude Opus, 9 Dec 2026): the lemmas that the first check (check_v89_90.py) left out and
that need no integrals. Own code from the text; the q-Borel sums of Theorem 78 (v81) as in my v82 check. 30 digits.
v89 Lemma P61 (neighbouring members), Lemma P62 (the q-logarithm); v90 Lemma P64 (R_mu as a bilateral series), Lemma P66 (the
recursion for the Laurent coefficients, symbolically, and the equation in d it comes from, numerically).
Not checked here: Lemma P63 and Theorem 91 of v89 (they need the integrals)."""
from mpmath import mp, mpc, mpf, fsum, nstr, diff
import sympy as sp
mp.dps = 30
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-40) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
B = mpc('0.3', '0.25'); J = qp(B, B)
th1 = lambda x: jj(-x, B)
def lam(t, q=B, K=200):
    return fsum(-t*q**k/(1 - t*q**k) for k in range(K)) + fsum((q**k/t)/(1 - q**k/t) for k in range(1, K))
def phi(xi, s, Jn=70):          # Theorem 78 (b)
    return -fsum(B**(j*(j + 1)//2)*s**j/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(Jn))/qp(-s, B)
def g(z, nu, s, N=40): return fsum(phi(nu*B**(-n), s)/th1(nu*B**(-n)*z) for n in range(-N, N + 1))/z
ok = True
def rep(name, err, scale, tol=mpf(10)**-25):
    global ok
    good = err <= tol*max(1, scale); ok &= good
    print(f'{name}: {nstr(err, 3)}  (size {nstr(scale, 3)})  {"ok" if good else "FAIL"}')
# Lemma P61: g^s_nu(z) = 1 + (1 + s/B)(z/B) g^{s/B}_nu(z/B)
for s, nu, z in ((mpc('0.4', '-0.3'), mpc('0.37', '0.52'), mpc('-0.8', '0.45')), (mpc('-1.7', '0.6'), mpc('-1.1', '0.9'), mpc('0.7', '-0.4'))):
    lhs = g(z, nu, s); rhs = 1 + (1 + s/B)*(z/B)*g(z/B, nu, s/B)
    rep(f'v89 Lemma P61, s = {nstr(s, 2)}', abs(lhs - rhs), abs(lhs))
# R_mu (v89 notation, as in check_v89_90.py) and Lemma P62
def phihat(xi, E, Jn=70): return -fsum(B**(j*(j + 1)//2)*E**j/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(Jn))
R = lambda z, mu, N=40: fsum(phihat(mu*B**(-n), -1)/jj(-mu*B**(-n)*z, B) for n in range(-N, N + 1))/z/J
Lm1 = lambda f, z: f(z) - (z/B)*f(z/B) + (z/B**2)*f(z/B**2)
zz = mpc('0.7', '-0.4')
for mu, c in ((mpc('0.55', '0.8'), mpc('1.3', '-0.2')), (mpc('-1.3', '0.45'), mpc('0.4', '0.9'))):
    u = lambda w: R(w, mu)
    rep('v89 Lemma P62: L u = 0 for u = R_mu', abs(Lm1(u, zz)), abs(u(zz)))
    v = lambda w: w*diff(u, w) + lam(-c*w)*u(w)
    rep(f'v89 Lemma P62, c = {nstr(c, 2)}: L[(z d_z + lam(-cz))u] - (z/B^2) u(z/B^2)', abs(Lm1(v, zz) - zz/B**2*u(zz/B**2)), abs(u(zz)), mpf(10)**-20)
# a solution of L u = 0 that is not an R_mu: n (the flat solution), as a second test of P62
rho = lambda t: fsum((-1)**j*B**(j*j)*t**j/qp(B, B, j) for j in range(60))
nflat = lambda w: rho(1/w)/jj(-w, B)
rep('v89 Lemma P62: L n = 0', abs(Lm1(nflat, zz)), abs(nflat(zz)))
c = mpc('-0.6', '1.1'); v = lambda w: w*diff(nflat, w) + lam(-c*w)*nflat(w)
rep('v89 Lemma P62 with u = n', abs(Lm1(v, zz) - zz/B**2*nflat(zz/B**2)), abs(nflat(zz)), mpf(10)**-20)
# the remark after P62: j(-tau c z) u(tau z)/j(-cz), tau = -1/E, solves the equation of the parameter E without the 1
E = mpc('0.35', '-0.7'); tau = -1/E; mu = mpc('0.55', '0.8'); c = mpc('1.3', '-0.2')
w_ = lambda z: jj(-tau*c*z, B)*R(tau*z, mu)/jj(-c*z, B)
LE = lambda f, z: f(z) - (z/B)*f(z/B) - E*(z/B**2)*f(z/B**2)
rep('v89 remark after P62: the family of solutions without the 1', abs(LE(w_, zz)), abs(w_(zz)))
# v90 Lemma P64: R_mu(z) = -mu Psi(mu, mu z)/(theta1(mu z) (mu;Q)_inf), base Q = B
def poch(m, mu, q):            # (mu;q)_m = (mu;q)_inf/(mu q^m;q)_inf for all integers m
    return qp(mu, q)/qp(mu*q**m, q)
Psi = lambda mu, w, M=45: fsum(poch(m, mu, B)*B**(m*(m + 1)//2)*w**m for m in range(-M, M + 1))
for mu, z in ((mpc('0.55', '0.8'), zz), (mpc('-1.3', '0.45'), mpc('1.07', '0.73'))):
    lhs = R(z, mu); rhs = -mu*Psi(mu, mu*z)/(th1(mu*z)*qp(mu, B))
    rep(f'v90 Lemma P64, mu = {nstr(mu, 2)}', abs(lhs - rhs), abs(lhs))
# v90 Lemma P66: the equation in d and the recursion of its Laurent coefficients (symbolic)
d, w, r, k = sp.symbols('d w r k')
Qs = r**2
Dt = d**k
eq = sp.expand(d**2*Dt + (w/(r*Qs))*Dt.subs(d, r*d) - (w/(r*Qs**2))*Dt.subs(d, r**2*d))
# coefficient form: c_k d^(k+2) + c_{k+2}[(w/(rQ)) r^(k+2) - (w/(rQ^2)) r^(2k+4)] d^(k+2) = 0  =>  c_k = (w/(rQ)) r^(k+2)(r^k - 1) c_{k+2}
coef = sp.simplify((w/(r*Qs))*r**(k + 2) - (w/(r*Qs**2))*r**(2*k + 4) + (w/(r*Qs))*r**(k + 2)*(r**k - 1))
print('v90 Lemma P66: c_k = (w/(rQ)) r^(k+2)(r^k - 1) c_(k+2) from the equation in d:', 'ok' if coef == 0 else f'FAIL {coef}'); ok &= coef == 0
ratio = sp.simplify(1/((w/(r*Qs))*r**(k + 2)*(r**k - 1)) - Qs/(w*r**(k + 1)*(r**k - 1)))
print('v90 Lemma P66: |c_(k+2)/c_k| = |Q|/(|w| |r|^(k+1) |r^k - 1|):', 'ok' if ratio == 0 else 'FAIL'); ok &= ratio == 0
# numerically: L_{-1} D = 0 in z with D(rd, z) = D(d, z) gives the equation in d on the curve z = -w/(r d^2); test with
# D(d, z) = R_{d^2 r}(z) (period r in d since R_{Q mu} = R_mu? check) -- only the reduction, not the lemma's conclusion
rr = mp.sqrt(B); mu0 = mpc('0.55', '0.8')
rep('v90 Lemma P66 setting: R_{Q mu} = R_mu (so D(d,z) built from R_{d^2 r} has period r in d)', abs(R(zz, B*mu0) - R(zz, mu0)), abs(R(zz, mu0)))
print('ALL OK' if ok else 'SOME FAILED')
