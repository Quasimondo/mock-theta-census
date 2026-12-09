"""Further check of addendum v111 (Claude Opus, 9 Dec 2026): Observation M20, without integrals. Own code: the regularised sums
U_mu of v89 at the base Q (q-Borel sums of Theorem 78 at E = -1, as in my check_v89_90.py), and the lattice values u_j from the
cone sums P1, P3 of k = 1 (u_0 = -P1, u_-1 = -Q P3, Theorem 103 of v96) and the three-term recursion. 30 digits, Q = 0.3 + 0.25i.
M20: U_mu(-Q^j) + U_{Q/mu}(-Q^j) = 2 u_j for generic mu, while U_mu(-Q^j) itself is not u_j; and U_{mu Q} = U_mu."""
from mpmath import mp, mpc, mpf, fsum, nstr, diff
mp.dps = 30
ok = True
def rep(name, err, scale, tol=mpf(10)**-25):
    global ok
    good = err <= tol*max(1, scale); ok &= good
    print(f'{name}: {nstr(err, 3)}  (size {nstr(scale, 3)})  {"ok" if good else "FAIL"}')
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-40) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
B = mpc('0.3', '0.25'); J = qp(B, B)
def lam(t, q=B, K=200):
    return fsum(-t*q**k/(1 - t*q**k) for k in range(K)) + fsum((q**k/t)/(1 - q**k/t) for k in range(1, K))
def phihat(xi, E, dE=False, Jn=70):
    if dE: return -fsum(j*B**(j*(j + 1)//2)*E**(j - 1)/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(1, Jn))
    return -fsum(B**(j*(j + 1)//2)*E**j/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(Jn))
def K(z, mu, E, dE=False, N=40): return fsum(phihat(mu*B**(-n), E, dE)/jj(-mu*B**(-n)*z, B) for n in range(-N, N + 1))/z
R = lambda z, mu: K(z, mu, -1)/J
K1 = lambda z, mu: K(z, mu, -1, True)/J
U = lambda z, mu: K1(z, mu) - z*diff(lambda w: R(w, mu), z) - (lam(-mu*z) - lam(mu) + mpf(1)/2)*R(z, mu)
def cone(alpha, beta, Q, Rr=60):
    s = mpc(0)
    for n in range(-Rr, Rr + 1):
        X = abs(10*n + alpha)
        for nu in range(-Rr, Rr + 1):
            Y = abs(6*nu + beta)
            if X > Y: continue
            e2 = -(n*(alpha + 5*n) - nu*(beta + 3*nu))
            s += (1 if X < Y else mpf(1)/2)*(-1)**((n + nu) % 2)*Q**(e2//2)
    return s
Q = B
u = {0: -cone(3, 1, Q), -1: -Q*cone(1, 1, Q)}
for m in range(1, 3): u[m] = 1 - Q**(m - 1)*u[m - 1] + Q**(m - 2)*u[m - 2]
u[-2] = Q**2*(u[0] - 1 + Q**-1*u[-1])
# the special directions reproduce u_j (Theorem 87 of v86 with Theorem 92 of v90): a test of the conventions
for mu0, name in ((mpc(-1), '-1'), (mp.sqrt(Q), 'Q^1/2'), (-mp.sqrt(Q), '-Q^1/2')):
    rep(f'conventions: U_{name}(-Q^j) = u_j, j = 0, -1, 1', max(abs(U(-Q**j, mu0) - u[j]) for j in (0, -1, 1)), 1)
for mu in (mpc('0.55', '0.8'), mpc('-1.3', '0.45'), mpc('0.2', '-0.9')):
    for j in (0, -1, 1, 2, -2):
        z = -Q**j
        a, b = U(z, mu), U(z, Q/mu)
        rep(f'M20, mu = {nstr(mu, 2)}, j = {j:+d}: U_mu + U_(Q/mu) - 2 u_j   [U_mu - u_j = {nstr(abs(a - u[j]), 2)}]', abs(a + b - 2*u[j]), abs(u[j]))
    rep(f'M20: U_(mu Q) = U_mu at a generic z, mu = {nstr(mu, 2)}', abs(U(mpc('0.7', '-0.4'), mu*Q) - U(mpc('0.7', '-0.4'), mu)), 1)
print('ALL OK' if ok else 'SOME FAILED')
