"""Independent spot check of addenda v89, v90 (Claude Opus, 2 Dec 2026): the parts without integrals. Own code from the
text (the q-Borel sums as in psi_star/v82/check_v79_82.py, also own code; Hi, Tt as in psi_star/v85/check_v85.py); nothing from
limit_q.py, flat_q.py or the scripts of v90. 30 digits, base B = Q = 0.3 + 0.25i, generic z and directions.
v89 Theorem 90: (a) the pole of the sums at E = -1 and its finite part; (b) L R = 0, L G~ = 1, L U = 1; (c) G~_mu = G~_{1/mu} and the
direction-free G° = G~_mu + S_B(mu) n/J; (d) the closed form of mu d/dmu R_mu.  v90: Theorem 92 (M7) at three d; Lemma P65.
Not checked: Theorem 91 (it needs the integrals), Lemmas P61-P64, P66 as statements."""
from mpmath import mp, mpc, mpf, fsum, nstr, diff, sqrt
mp.dps = 30
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-40) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def m_AL(x, q, z, R=80): return fsum((-1)**r*q**(r*(r - 1)//2)*z**r/(1 - q**(r - 1)*x*z) for r in range(-R, R + 1))/jj(z, q)
B = mpc('0.3', '0.25'); J = qp(B, B)
def lam(t, q=B, K=200):                          # t d/dt log j(t; q)
    return fsum(-t*q**k/(1 - t*q**k) for k in range(K)) + fsum((q**k/t)/(1 - q**k/t) for k in range(1, K))
def phihat(xi, E, dE=False, Jn=70):
    if dE: return -fsum(j*B**(j*(j + 1)//2)*E**(j - 1)/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(1, Jn))
    return -fsum(B**(j*(j + 1)//2)*E**j/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(Jn))
def K(z, mu, E, dE=False, N=40): return fsum(phihat(mu*B**(-n), E, dE)/jj(-mu*B**(-n)*z, B) for n in range(-N, N + 1))/z
R = lambda z, mu: K(z, mu, -1)/J
K1 = lambda z, mu: K(z, mu, -1, True)/J
def zdz(f, z): return z*diff(f, z)
Gt = lambda z, mu: K1(z, mu) - zdz(lambda w: R(w, mu), z) + mu*diff(lambda m: R(z, m), mu) - lam(-z)*R(z, mu)
U = lambda z, mu: K1(z, mu) - zdz(lambda w: R(w, mu), z) - (lam(-mu*z) - lam(mu) + mpf(1)/2)*R(z, mu)
Lm1 = lambda f, z: f(z) - (z/B)*f(z/B) + (z/B**2)*f(z/B**2)
rho = lambda u: fsum((-1)**j*B**(j*j)*u**j/qp(B, B, j) for j in range(60))
nflat = lambda z: rho(1/z)/jj(-z, B)
S = lambda nu: fsum(nu*B**n/(1 - nu*B**n)**2 for n in range(-80, 81))
zz = mpc('0.7', '-0.4'); mu1, mu2 = mpc('0.55', '0.8'), mpc('-1.3', '0.45')
# (a)
for d in (mpf('1e-6'), mpf('1e-8')):
    E = -1 + d
    f = K(zz, mu1, E)/qp(-E, B)
    c1 = fsum(B**k/(1 - B**k) for k in range(1, 200))
    print(f'Thm 90 (a): (1+E) = {nstr(d, 2)}: |f - R/(1+E) - (K1 - c1 R)| = {nstr(abs(f - R(zz, mu1)/d - (K1(zz, mu1) - c1*R(zz, mu1))), 3)}  (|R/(1+E)| = {nstr(abs(R(zz, mu1)/d), 3)})')
# (b)
print('Thm 90 (b): L R =', nstr(abs(Lm1(lambda w: R(w, mu1), zz)), 3), '  L G~ - 1 =', nstr(abs(Lm1(lambda w: Gt(w, mu1), zz) - 1), 3), '  L U - 1 =', nstr(abs(Lm1(lambda w: U(w, mu1), zz) - 1), 3))
# (c)
g1, g1i, g2 = Gt(zz, mu1), Gt(zz, 1/mu1), Gt(zz, mu2)
print('Thm 90 (c): |G~_mu - G~_{1/mu}| =', nstr(abs(g1 - g1i), 3), '  |G°(mu1) - G°(mu2)| =', nstr(abs(g1 + S(mu1)*nflat(zz)/J - g2 - S(mu2)*nflat(zz)/J), 3), f'  (|G~| = {nstr(abs(g1), 3)})')
# (d)
mdR = mu1*diff(lambda m: R(zz, m), mu1)
closed = -mu1*J**5*jj(-mu1**2*zz, B)*jj(-zz, B)*nflat(zz)/(jj(-mu1*zz, B)**2*jj(mu1, B)**2)
print('Thm 90 (d): mu d/dmu R_mu against the closed form:', nstr(abs(mdR - closed), 3), f'  (|mu dR| = {nstr(abs(mdR), 3)})')
print('Thm 90 (d): U = G~ + [lam(-z) - lam(-mu z) + lam(mu) - 1/2] R - mu dR:', nstr(abs(U(zz, mu1) - (g1 + (lam(-zz) - lam(-mu1*zz) + lam(mu1) - mpf(1)/2)*R(zz, mu1) - mdR)), 3))
# v90: Theorem 92 and Lemma P65
r = sqrt(B); Q4 = sqrt(r)                         # Q^(1/2), Q^(1/4)
Hi = lambda zt: fsum((-zt)**n*Q4**(n*n + 2*n)/qp(B, B, n) for n in range(80))
tn = lambda n: fsum((-1)**j*B**(j*(j + 1)//2)/qp(B, B, j) for j in range(n + 1, n + 80))
TT = [tn(n) for n in range(60)]
Tt = lambda zt: fsum(zt**n*Q4**(-(n*n + 2*n))*TT[n] for n in range(60))
Theta = lambda zt, d: m_AL(-zt/Q4, r, d)
def Ghat(z, d):
    zt = sqrt(-z)                                  # z = -zeta^2; Ghat is even in zeta
    T = lambda s: J*Theta(s, d) - Tt(s)
    return (Hi(-zt)*T(zt) + Hi(zt)*T(-zt))/2
for d in (mpc('0.8', '0.5'), mpc('-1.2', '0.3'), mpc('0.3', '-1.1')):
    mu = d*d*r
    tau = lam(d, r) - mpf(1)/2 - lam(mu)
    print(f'Thm 92 (M7), d = {nstr(d, 3)}: |Ghat_d - U_mu - tau(d) R_mu| =', nstr(abs(Ghat(zz, d) - U(zz, mu) - tau*R(zz, mu)), 3), f'  (|Ghat| = {nstr(abs(Ghat(zz, d)), 3)})')
zt = sqrt(-zz); jr = lambda t: jj(t, r)
print('Lemma P65: R_{Q^1/2} = J/2 [Hi(-zeta)/j_r(-zeta Q^-1/4) + Hi(zeta)/j_r(zeta Q^-1/4)]:', nstr(abs(R(zz, r) - J/2*(Hi(-zt)/jr(-zt/Q4) + Hi(zt)/jr(zt/Q4))), 3))
