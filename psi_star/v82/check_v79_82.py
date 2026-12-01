"""Independent spot check of the q-Borel sums of addenda v79, v81, v82 (Claude Opus, 1 Dec 2026). Own code from the text,
30 digits; nothing from qborel.py, duality.py or the scripts of v82. The sum in a direction nu, for a base B and parameter s:
  phi(xi) = -(1/(-s;B)_inf) sum_j B^{j(j+1)/2} s^j/((B;B)_j (1 - xi B^{j-1})),  g_nu(z) = z^{-1} sum_n phi(nu B^{-n})/theta1(nu B^{-n} z),
  theta1(w) = (B/w) j(-w/B; B)  (from theta1(Q z/mu) = (mu/z) j(-z/mu) in the proof of Theorem 77).
Checks: Theorem 78 (g_nu solves (E_{B,s})) at generic B, s, nu, z; Theorem 79 (b) (g_nu as a sum of Appell-Lerch functions);
Theorem 77 (b) / 79 (a) on the lattice at s = 1 against Psi_n - m(1, B, nu) nu_n from their definitions; for the pair (B, s) = (R^2, R):
the structure of Theorem 80, (g_nu - g_nu')(-1), (g_nu - g_nu')(-1/R^2) proportional to one vector with the ratios given by m(1, R^2, nu),
and the closed-form claim eps(-1) + eps(R) = 0, i.e. m(1, R^2, R) - m(R^2) = -Pi^8 J/4.
Not checked: v80 (needs the integrals J, I below the axis), D2 / Theorem 81, eps(-R) = -s^h/8, G = (g_-1 + g_R)/2 against W, t."""
from mpmath import mp, mpc, mpf, fsum, nstr
mp.dps = 30
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-40) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def m_AL(x, q, z, R=60): return fsum((-1)**r*q**(r*(r - 1)//2)*z**r/(1 - q**(r - 1)*x*z) for r in range(-R, R + 1))/jj(z, q)
def frakm(q): return (1 + 4*fsum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, 80)))/(4*qp(-q, q)**2*qp(q, q))
def phi(xi, B, s, J=70): return -fsum(B**(j*(j + 1)//2)*s**j/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(J))/qp(-s, B)
def th1(w, B): return (B/w)*jj(-w/B, B)
def g(z, B, s, nu, N=40): return fsum(phi(nu*B**(-n), B, s)/th1(nu*B**(-n)*z, B) for n in range(-N, N + 1))/z
B, s, nu = mpc('0.3', '0.25'), mpc('0.7', '-0.4'), mpc('0.55', '0.8')
for zz in (mpc('1.3', '-0.6'), mpc('-0.2', '2.1')):
    E = g(zz, B, s, nu) - 1 - (zz/B)*g(zz/B, B, s, nu) - s*(zz/B**2)*g(zz/B**2, B, s, nu)
    alt = -fsum(B**(j*(j + 1)//2)*s**j/qp(B, B, j)*m_AL(-B**j/zz, B, -nu*zz) for j in range(70))/(zz*qp(-s, B))
    print(f'z = {complex(zz)}: Thm 78 (E_B,s) residual {nstr(abs(E), 3)};  Thm 79 (b) |g - sum_j ... m(-B^j/z, B, -nu z)| = {nstr(abs(g(zz, B, s, nu) - alt), 3)}  (|g| = {nstr(abs(g(zz, B, s, nu)), 3)})')
# s = 1, B = Q: lattice values against Psi, nu of v76/v77
def poch_inv(q, n): return 0 if n < 0 else 1/qp(q, q, n)
def nu_(i, q, J=60): return fsum((-1)**j*q**(j*j + i*j)*poch_inv(q, j) for j in range(J))
def alpha(n, q):
    if n == -1: return 0
    if n < -1: return alpha(-n - 2, q)
    return fsum((-1)**m*q**(-(m*(m + 1)//2)) for m in range(n + 1))
def Psi(i, q, J=60): return fsum((-1)**j*q**(j*j + i*j)*alpha(j + i - 1, q)*poch_inv(q, j) for j in range(J))
Q = mpc('0.3', '0.25')
for mu in (mp.sqrt(Q), -mp.sqrt(Q), mpc('0.6', '-0.9')):
    worst = max(abs(g(-Q**(-n), Q, 1, mu) + (-1)**n*Q**(n*(n + 1)//2)*(Psi(n, Q) - m_AL(1, Q, mu)*nu_(n, Q))/qp(-1, Q)) for n in range(-3, 4))
    print(f'Thm 77 (b) / 79 (a), s = 1, B = Q, mu = {nstr(mu, 4)}: g(-B^-n) vs -(-1)^n B^(n(n+1)/2) [Psi_n - m(1,B,mu) nu_n]/(-1;B), n = -3..3: {nstr(worst, 3)}')
# the pair: B = R^2, s = R
R = mpc('0.35', '-0.3'); B2 = R*R
dirs = [mpc(-1), R, mpc('0.4', '0.7'), mpc('-1.3', '0.5')]
vals = {d: (g(mpc(-1), B2, R, d), g(-1/B2, B2, R, d)) for d in dirs}
Pi = qp(-R, B2); Jp = qp(B2, B2)
d0 = dirs[0]
print('pair (B, s) = (R^2, R), R =', R)
for d in dirs[1:]:
    D = (vals[d][0] - vals[d0][0], vals[d][1] - vals[d0][1])
    ratio = D[1]/D[0]
    eps_diff = (m_AL(1, B2, d) - m_AL(1, B2, d0))/Pi**2
    print(f'  nu = {nstr(d, 4)}: (g_nu - g_-1)(-1/R^2)/(g_nu - g_-1)(-1) = {nstr(ratio, 12)};  (g_nu - g_-1)(-1)/[eps(nu) - eps(-1)] = {nstr(D[0]/eps_diff, 12)}')
print('  (both columns constant in nu = Theorem 80 up to the vector V+ and the value of eps(-1); the second column is V+ first component)')
print('  eps(-1) + eps(R) = 0  <=>  m(1, R^2, R) - m(R^2) = -Pi^8 J/4:', nstr(abs(m_AL(1, B2, R) - frakm(B2) + Pi**8*Jp/4), 3))
print('  m(1, R^2, -1) = m(R^2):', nstr(abs(m_AL(1, B2, -1) - frakm(B2)), 3))
