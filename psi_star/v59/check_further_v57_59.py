"""Further check of the sign twist below the axis (Claude Opus, 9 Dec 2026): Observations S1, S2 of v57, Proposition T'
and Theorems 40, 41 of v59, Theorem 50 of v65 and Theorem 52 of v66, all against the independent kernel and state
integrals N(tau), M(tau) of my psi_star/v39/check_v39.py (direct quadrature and continuation below the axis; exec'd
from there). The q-series sides are my own code typed in from the addenda: A_1, B_1, A_0, B_0, the tails t (= frak t)
and s_0, the partial sums theta_j, psi_j, the rho-sums S[g], frak N, Zwegers' m(x, q, z) in its defining form, g_2 and
the period integral Pi_2, the Mordell integral mu(1/2; tau) by quadrature.  Fractional powers R^a = e^{-pi i a tau},
P^a = e^{pi i a/tau} as in v59.  Points: tau = 0.6 - 0.7i, -0.3 - 0.9i, 1.3 - 0.6i (|Re tau| > 1), 0.15 - 0.35i
(|Re 1/tau| > 1)."""
import os, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, '..', 'v39', 'check_v39.py')).read().split("mx = lambda")[0])
I = mp.mpc(0, 1); pi = mp.pi
mx = lambda X: max(abs(X[i, j]) for i in range(X.rows) for j in range(X.cols))
ok_all = True
def rep(name, val, tol=mp.mpf(10)**-17):
    global ok_all
    ok = val < tol; ok_all &= ok
    print(('ok  ' if ok else 'FAIL') + f' {name}: {mp.nstr(val, 3)}', flush=True)
K = 70
def pq(a, q, n):                      # (a;q)_n
    r = mp.mpc(1)
    for j in range(n): r *= 1 - a*q**j
    return r
def qpi(a, q): return mp.qp(a, q)      # (a;q)_inf (the name pinf is taken by check_v34_36.py, where it is prod(1 + a q^k))
B1 = lambda t: mp.fsum(epsp[m % 4]*t**(m*(m+1)//2)/pq(t*t, t*t, m) for m in range(K))
B0 = lambda t: mp.fsum(eps[m % 4]*t**(m*(m-1)//2)/pq(t*t, t*t, m) for m in range(K))
Vp = lambda t: mp.matrix([A1(t), t*A0(t)])
Vm = lambda t: mp.matrix([B1(t), -t*B0(t)])
def tail(s, t):                       # frak T_s(t) = -sum_n s_n t^{-n(n+1)/2} sum_{m>n} t^{m^2}/(t^2;t^2)_m
    terms = [t**(m*m)/pq(t*t, t*t, m) for m in range(K + 1)]
    tails = [mp.fsum(terms[n + 1:]) for n in range(K)]
    return -mp.fsum(s[n % 4]*t**(-(n*(n + 1)//2))*tails[n] for n in range(K - 10))
frakt = lambda t: tail(epsp, t)
s0 = lambda t: tail(eps, t)
def mZ(x, q, z, Rn=60):               # Zwegers: m(x,q,z) = j(z;q)^{-1} sum_n (-1)^n q^{n(n-1)/2} z^n/(1 - x z q^{n-1})
    j = qpi(z, q)*qpi(q/z, q)*qpi(q, q)
    return mp.fsum((-1)**n*q**(n*(n - 1)//2)*z**n/(1 - x*z*q**(n - 1)) for n in range(-Rn, Rn + 1))/j
frakm = lambda q: mZ(1, q, -1)
W = lambda t: s0(t) + qpi(-t, t*t)*frakm(-t)
# g_2 and Pi_2
kr = lambda m: {1: 1, 3: 1, 5: -1, 7: -1}.get(m % 8, 0)
def g2(w): return mp.fsum(m*kr(m)*mp.exp(pi*I*m*m*w/8) for m in range(1, 400, 2))
def g2_iv(v):
    v = mp.mpf(v)
    return g2(I*v) if v >= 1 else v**(-1.5)*g2(I/v)
k2 = mp.exp(-I*pi/4)/(2*mp.sqrt(2))
for w in (mp.mpc(0.3, 0.9), mp.mpc(-0.8, 1.3)):
    rep(f'0. the law g2(-1/w) = (-iw)^(3/2) g2(w) at w = {mp.nstr(w, 3)}', abs(g2(-1/w) - (-I*w)**1.5*g2(w)), mp.mpf(10)**-20)
Pi2 = lambda tau: mp.quad(lambda v: g2_iv(v)*(I*v - tau)**(-0.5)*I, [0, 0.25, 1, 4, mp.inf])
mu_half = lambda tau: mp.quad(lambda s: mp.exp(-pi*I*tau*s*s)/mp.cosh(pi*s), [0, 1, 3, 8, mp.inf])
# Theorem 40 pieces
def thetaj(j, t): return 1 + 2*mp.fsum(t**(-(n*n)) for n in range(1, j + 1))
def psij(j, t): return mp.fsum((-1)**n*t**(-(n*(n + 1))) for n in range(0, j + 1)) if j >= 0 else mp.mpc(0)
def S_(g, t): return mp.fsum((-1)**k*t**(2*k*k + 3*k + 1)*g(k)/(pq(t*t, t*t, k)*(1 + t**(2*k + 1))) for k in range(K))
def frakN(v, t): return mp.fsum((-1)**j*t**(2*j*j)*v**j/pq(t*t, t*t, j) for j in range(K))
for tau in (mp.mpc(0.6, -0.7), mp.mpc(-0.3, -0.9), mp.mpc(1.3, -0.6), mp.mpc(0.15, -0.35)):
    print(f'tau = {mp.nstr(tau, 3)}', flush=True)
    Rp = lambda a: mp.exp(-pi*I*a*tau); Pp = lambda a: mp.exp(pi*I*a/tau)
    R, P = Rp(1), Pp(1)
    c = mp.exp(I*pi/4)*tau**(-0.5)
    rp = I*c*Rp(mp.mpf(1)/6)*Pp(-mp.mpf(1)/6); rm = c*Rp(mp.mpf(1)/6)*Pp(-mp.mpf(1)/6)
    N, M = NM(tau); N1, M1 = NM(-1/tau)
    scale = mx(N)
    # Proposition T' (and T for the record)
    rep('  v59 Proposition T\': |M V-(P) - rho- V-(R)|/|V-|', mx(M*Vm(P) - rm*Vm(R))/mx(Vm(R)))
    rep('      (Proposition T of v39: |M V+(P) - rho+ V+(R)|/|V+|)', mx(M*Vp(P) - rp*Vp(R))/mx(Vp(R)))
    # components of N
    B = mp.matrix([[Vp(R)[0], Vm(R)[0]], [Vp(R)[1], Vm(R)[1]]])
    npm = mp.lu_solve(B, N); npl, nmi = npm[0], npm[1]
    tR, tP = frakt(R), frakt(P)
    # S1
    rep('  v57 Observation S1: |N + M N\' - t(R) V-(R)|/|N|', mx(N + M*N1 - tR*Vm(R))/scale)
    # Theorem 41 / 50: n-, n+ and N = G(R) - M G(P)
    rep('  v59 Theorem 41: |n- - (t(R) - rho- t(P))/2|/|N|', abs(nmi - (tR - rm*tP)/2)/scale)
    WR, WP = W(R), W(P)
    rep('  v59 Theorem 41 / v65 Theorem 50: |n+ - (W(R) - rho+ W(P))/2|/|N|', abs(npl - (WR - rp*WP)/2)/scale)
    G = lambda t, tt, Wt: (tt*Vm(t) + Wt*Vp(t))/2
    GR, GP = G(R, tR, WR), G(P, tP, WP)
    rep('  v65 Theorem 50: |N - G(R) + M G(P)|/|N|', mx(N - GR + M*GP)/scale)
    # S2 / Theorem 52 (with Pi_2 by quadrature: independent of the m-function)
    s2rhs = s0(R)/2 - rp*s0(P)/2 + Rp(mp.mpf(1)/8)*qpi(-R, R*R)*k2*Pi2(tau)/2
    rep('  v57 Observation S2 = v66 Theorem 52: |n+ - [s0(R)/2 - rho+ s0(P)/2 + R^(1/8)(-R;R^2) k2 Pi2/2]|/|N|', abs(npl - s2rhs)/scale)
    # Theorem 40
    nub = I*Rp(-mp.mpf(1)/24)*Pp(mp.mpf(1)/24)
    nvec = mp.matrix([frakN(R, R), -R**2*frakN(R**3, R)])
    q0 = mp.matrix([-mp.fsum((-1)**j*R**(2*j*j + j)*psij(j - 1, R)/pq(R*R, R*R, j) for j in range(K)),
                    R**2*mp.fsum((-1)**j*R**(2*j*j + 3*j)*psij(j, R)/pq(R*R, R*R, j) for j in range(K))])
    q1 = mp.matrix([mp.fsum((-1)**j*R**(2*j*j + j)*(thetaj(j, R) - 1)/pq(R*R, R*R, j) for j in range(K)),
                    -R**2*mp.fsum((-1)**j*R**(2*j*j + 3*j)*(thetaj(j + 1, R) - 1)/pq(R*R, R*R, j) for j in range(K))])/2
    SP1 = S_(lambda k: 1, P); SPth = S_(lambda k: thetaj(k, P), P)
    CP = -I*Pp(-mp.mpf(1)/4)*SP1/qpi(P*P, P*P)
    Lam = -I*Rp(mp.mpf(1)/4)*mu_half(tau)/qpi(-P, P*P) + Rp(mp.mpf(1)/4)*Pp(-mp.mpf(1)/4)*(SP1 - c*SPth)/(2*qpi(P*P, P*P))
    N40 = nub*(Lam*nvec - I*q0/qpi(-P, P*P) + I*Rp(mp.mpf(1)/4)*CP*q1)
    rep('  v59 Theorem 40: |N - nu b {Lambda n - i q0/(-P;P^2) + i R^(1/4) C(P) q1}|/|N|', mx(N - N40)/scale)
print('ALL OK' if ok_all else 'SOME FAILED')
