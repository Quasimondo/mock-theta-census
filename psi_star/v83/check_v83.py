"""Independent spot check of addendum v83 (Claude Opus, 1 Dec 2026): the q-series parts. Own code (the sums g of
psi_star/v82/check_v79_82.py, also own code); nothing from general_z.py. Checks Lemma P51 (i) at generic arguments, (ii) for the sums of
(E_{Q,1}) and of the pair (E_{B,R}) at generic directions and z, and that n_Q, n_P solve the homogeneous equations.
Not checked: Lemmas P49, P50 and Theorem 82 (they need the integrals J, I below the axis)."""
import runpy, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import sys; sys.argv = ['x']
    src = open('../v82/check_v79_82.py').read().split("B, s, nu = ")[0]
    exec(src)
x0, q0 = mpc('0.4', '0.3'), mpc('0.3', '-0.2')
z0, z1 = mpc('0.7', '0.5'), mpc('-1.1', '0.4')
J = qp(q0, q0)
lhs = m_AL(x0, q0, z1) - m_AL(x0, q0, z0)
rhs = z0*J**3*jj(z1/z0, q0)*jj(x0*z0*z1, q0)/(jj(z0, q0)*jj(z1, q0)*jj(x0*z0, q0)*jj(x0*z1, q0))
print('Lemma P51 (i):', nstr(abs(lhs - rhs), 3), ' (|lhs| =', nstr(abs(lhs), 3), ')')
Q = mpc('0.3', '0.25'); R = mpc('0.35', '-0.3'); B = R*R; Pi = qp(-R, B)
rho = lambda y: fsum(Q**(j*j)*y**j/qp(Q, Q, j) for j in range(60))
rhoR = lambda y: fsum(R**j*B**(j*j)*y**j/qp(B, B, j) for j in range(60))
nQ = lambda z: rho(1/z)/jj(-z, Q)
nP = lambda w: rhoR(1/w)/jj(-w, B)
for zz in (mpc('1.3', '-0.6'), mpc('-0.25', '1.9')):
    print(f'z = {complex(zz)}: n_Q homogeneous (E_Q,1): {nstr(abs(nQ(zz) - (zz/Q)*nQ(zz/Q) - (zz/Q**2)*nQ(zz/Q**2)), 3)};'
          f'  n_P homogeneous (E_B,R): {nstr(abs(nP(zz) - (zz/B)*nP(zz/B) - R*(zz/B**2)*nP(zz/B**2)), 3)}  (|n_Q| = {nstr(abs(nQ(zz)), 3)}, |n_P| = {nstr(abs(nP(zz)), 3)})')
    mu, mup = mpc('0.6', '-0.9'), mp.sqrt(Q)
    eQ = mup*qp(Q, Q)**3*jj(mu/mup, Q)*jj(-mu*mup*zz, Q)*jj(-zz, Q)/(2*qp(-Q, Q)*jj(-mu*zz, Q)*jj(-mup*zz, Q)*jj(mu, Q)*jj(mup, Q))
    d2 = g(zz, Q, 1, mu) - g(zz, Q, 1, mup)
    print(f'   P51 (ii) f: |f_mu - f_mu\' - e_Q n_Q| = {nstr(abs(d2 - eQ*nQ(zz)), 3)} (with f = g at z; |f_mu - f_mu\'| = {nstr(abs(d2), 3)})')
    nu, nup = mpc('0.4', '0.7'), mpc(-1)
    eP = nup*qp(B, B)**3*jj(-nu*nup*zz, B)*jj(nu/nup, B)*jj(-zz, B)/(Pi*jj(-nu*zz, B)*jj(-nup*zz, B)*jj(nu, B)*jj(nup, B))
    dg = g(zz, B, R, nu) - g(zz, B, R, nup)
    print(f'   P51 (ii) g: |g_nu - g_nu\' - e_P n_P| = {nstr(abs(dg - eP*nP(zz)), 3)} (|g_nu - g_nu\'| = {nstr(abs(dg), 3)})')
