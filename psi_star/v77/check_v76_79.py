"""Independent spot check of addenda v76-v79 (Claude Opus, 1 Dec 2026). Own code from the text, numerics at 30 digits at
complex q and z in the annulus |q| < |z| < 1; the exact series of 2 Psi1, 2 Psi0 from psi_star/v73/check_v73.py (own code).
Nothing from lattice.py, signed.py, image.py, qborel.py.
v76: Theorem 72 (a) for i = -6..6, the generating functions of nu_i and Upsilon_i (72 (c)) and Lemma P45 (a).
v77: Theorem 74 (both equalities), Theorem 75 (a) against the exact series of v72/v73, 75 (b) (the mean at +-q^(1/2)).
v78: the recurrence (R) for Psi* = Psi (and with a, b added), Proposition V.
v79: Theorem 77 (b), the product form, and the constants at the points of order two.
Not checked: Theorem 73 (the half-integer lattice), Theorem 76 (b)-(d) beyond (R), the q-Borel sums of v79-v81, D1, D2 of v81."""
from mpmath import mp, mpc, mpf, fsum, nstr
mp.dps = 40
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-40) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def poch_inv(q, n): return 0 if n < 0 else 1/qp(q, q, n)
def nu(i, q, J=60): return fsum((-1)**j*q**(j*j + i*j)*poch_inv(q, j) for j in range(J))
def beta(n, q):
    if n == -1: return 0
    if n < -1: return -beta(-n - 2, q)                      # beta_{-n-2} = -beta_n (v76)
    return fsum(q**(-(m*(m + 1)//2)) for m in range(n + 1))
def alpha(n, q):
    if n == -1: return 0
    if n < -1: return alpha(-n - 2, q)
    return fsum((-1)**m*q**(-(m*(m + 1)//2)) for m in range(n + 1))
def Ups(i, q, J=60): return fsum((-1)**j*q**(j*j + i*j)*beta(j + i - 1, q)*poch_inv(q, j) for j in range(J))
def Psi(i, q, J=60): return fsum((-1)**j*q**(j*j + i*j)*alpha(j + i - 1, q)*poch_inv(q, j) for j in range(J))
def m_AL(x, q, z, R=60): return fsum((-1)**r*q**(r*(r - 1)//2)*z**r/(1 - q**(r - 1)*x*z) for r in range(-R, R + 1))/jj(z, q)
def frakm(q): return (1 + 4*fsum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, 60)))/(4*qp(-q, q)**2*qp(q, q))
q = mpc('0.25', '0.2'); zz = mpc('0.45', '-0.3')
print(f'q = {q}, z = {zz}')
w = lambda i: q**(i*(i - 1)//2)
I = 150; IP = 160   # the terms decay like |q/z|^|i| for i < 0 and |z|^i for i > 0
worst = max(abs(w(i)*nu(i, q) - qp(q, q*q)*fsum((-1)**k*q**(k*k + k)*poch_inv(q, i + 2*k) for k in range(-10, 30))) for i in range(-6, 7))
print(' v76 Thm 72 (a), nu_i, i = -6..6:', nstr(worst, 3))
worst = max(abs(w(i)*Ups(i, q) - qp(q*q, q*q)*fsum((-1)**k*q**(k*k)*poch_inv(q, i - 1 + 2*k) for k in range(-10, 30))) for i in range(-6, 7))
print(' v76 Thm 72 (a), Upsilon_i, i = -6..6:', nstr(worst, 3))
E = qp(q/zz, q)*jj(-zz, q)
gen = lambda f: fsum(zz**i*w(i)*f(i, q) for i in range(-I, IP + 1))   # the terms decay like |z|^i for i > 0
print(' v76 sum z^i q^{i(i-1)/2} nu_i = E(z):', nstr(abs(gen(nu) - E), 3))
Bz = fsum(zz**r*q**(r*(r + 1)//2)/(1 - zz*q**r) for r in range(-60, 61))
print(' v76 Thm 72 (c), Upsilon: = z (q/z;q) B(z):', nstr(abs(gen(Ups) - zz*qp(q/zz, q)*Bz), 3))
print(' v76 Lemma P45 (a), B(z) = (q;q)(q^2;q^2) j(q z^2; q^2)/j(z; q):', nstr(abs(Bz - qp(q, q)*qp(q*q, q*q)*jj(q*zz*zz, q*q)/jj(zz, q)), 3))
gP = gen(Psi); M = m_AL(1, q, -zz)
J1 = qp(q, q); psi = qp(q*q, q*q)/qp(q, q*q); T = lambda x: jj(x, q)/jj(-x, q)
print(' v77 Thm 74: sum z^i q^{i(i-1)/2} Psi_i = E(z) m(1, q, -z):', nstr(abs(gP - E*M), 3))
print(' v77 Thm 74: m(1, q, -z) = m(q) - J1^3/(4 psi^2) T(z)^2:', nstr(abs(M - (frakm(q) - J1**3/(4*psi**2)*T(zz)**2)), 3))
sq = mp.sqrt(q)                                           # any fixed root; both signs are used
th = lambda s: fsum(s**(n*n) for n in range(-40, 41))      # phi(s) = sum s^{n^2}
phev = (th(sq)**4 + th(-sq)**4)/2; chat = phev/(4*J1**3)
print(' v77 Thm 75 (b): m - chat = (m(1,q,q^1/2) + m(1,q,-q^1/2))/2:', nstr(abs(frakm(q) - chat - (m_AL(1, q, sq) + m_AL(1, q, -sq))/2), 3))
print(' v77 Thm 75 (b): chat = J1^3/(4 psi^2) (T(q^1/2)^2 + T(-q^1/2)^2)/2:', nstr(abs(chat - J1**3/(4*psi**2)*(T(sq)**2 + T(-sq)**2)/2), 3))
# Theorem 75 (a) against the exact series (Q = q here)
import runpy, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path('../v73/check_v73.py')
X, Y, he, ho, hpe, hpo = (g[k] for k in ('X', 'Y', 'he', 'ho', 'hpe', 'hpo'))
P1 = g['sc'](2, g['add'](g['mul'](X, he), g['mul'](Y, g['sh'](ho, 1)))); P0 = g['sc'](2, g['add'](g['sc'](-1, g['mul'](X, g['sh'](hpo, 3))), g['mul'](Y, g['sh'](hpe, 4))))
q2 = mpc('0.06', '0.05')                                    # small |Q|: the exact series are valid to Q^19 only
ev = lambda s: fsum(mpc(float(s[4*k]))*q2**k for k in range(20))
sq2 = mp.sqrt(q2); chat2 = (th(sq2)**4 + th(-sq2)**4)/2/(4*qp(q2, q2)**3)
Psihat = lambda i: Psi(i, q2) - (frakm(q2) - chat2)*nu(i, q2); mQ2 = qp(-q2, q2)
print(' v77 Thm 75 (a), at Q =', q2, ': 2 Psi1 = -Psihat_0/(-Q;Q):', nstr(abs(ev(P1) + Psihat(0)/mQ2), 3), '  2 Psi0 = Q Psihat_1/(-Q;Q):', nstr(abs(ev(P0) - q2*Psihat(1)/mQ2), 3),
      f'  (truncation of the series ~ 10^6 |Q|^20 = {nstr(1e6*abs(q2)**20, 2)})')
mQ = qp(-q, q)
# v78: (R) G_{i+2} + Q^{i+1} G_{i+1} + Q^i G_i = 1 for G_i = -(-1)^i Q^{i(i-1)/2} Psi*_{-i}/(2(-Q;Q))
for a, b in ((0, 0), (mpc(0.7, -0.2), mpc(-1.3, 0.4))):
    Ps = lambda i: Psi(i, q) + a*nu(i, q) + b*Ups(i, q)
    G = {i: -(-1)**i*q**(i*(i - 1)//2)*Ps(-i)/(2*mQ) for i in range(-6, 9)}
    print(f' v78 (R) with a = {complex(a)}, b = {complex(b)}, i = -6..6:', nstr(max(abs(G[i + 2] + q**(i + 1)*G[i + 1] + q**i*G[i] - 1) for i in range(-6, 7)), 3))
sigh = -psi*((qp(-sq, q))**8 + (qp(sq, q))**8)/(4*mQ**4)
print(' v78 Prop. V: 2(-Q;Q)^2 sigma^h = -4 chat:', nstr(abs(2*mQ**2*sigh + 4*chat), 3))
# v79 Theorem 77 (b)
for mu in (mpc(0.6, 0.5), mpc(-1.7, 0.2)):
    Ps = lambda i: Psi(i, q) - m_AL(1, q, mu)*nu(i, q)
    lhs = fsum(zz**i*w(i)*Ps(i) for i in range(-I, IP + 1))
    mid = E*(M - m_AL(1, q, mu)); c = J1**3/(4*psi**2)
    prodf = mu*qp(q/zz, q)*J1**3*jj(-zz*mu, q)*jj(-zz/mu, q)/(jj(-zz, q)*jj(mu, q)**2)
    print(f' v79 Thm 77 (b), mu = {complex(mu)}: |lhs - E[m - m(mu)]| = {nstr(abs(lhs - mid), 3)}, |E c [T(-mu)^2 - T(z)^2] - mid| = {nstr(abs(E*c*(T(-mu)**2 - T(zz)**2) - mid), 3)}, product form: {nstr(abs(prodf - mid), 3)}')
