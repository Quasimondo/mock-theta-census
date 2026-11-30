"""Independent spot check of v51 (Theorem 33, (F0)) and v52 (Lemma P4, Lemma P5 (i) with Theorem 16, Theorem 34)
(Claude Opus, 30 Nov 2026). Own code throughout: characters typed in from v38 §2 / Garvan's chi_60, own series for
phi0, phi1, psi0, psi1, own theta sums, mpmath quadrature; no script of v38, v51, v52.
 (a) (F0): (-i/sqrt120) sum_a chihat(a) e^{2 pi i m a/120} = -S chihat(m), all m mod 120 (floating point, 30 digits).
 (b) Theorem 33: N(tau) = Phi~(tau) - c(tau) S Phi~(-1/tau), computed from the q-series of phi0, phi1 alone,
     against P(tau) = kappa int_0^{i inf} ghat(z)(z + tau)^{-1/2} dz by quadrature.
 (c) Lemma P4 for g^{AB} by brute-force series.
 (d) above the axis: M(x) := 2 c0 S Phihat(x) - Psihat(x) (Theorem 16, from the q-series alone) against
     2 kappa c0 S Pi(-1/x) (Lemma P5 (i)).
 (e) below the axis (Theorem 34): the continuation 2 kappa c0(x) S Pi^rho(-1/x) (Re x > 0; Pi^rho with the branch
     0 < arg < 2 pi, holomorphic on Re tau' < 0 and equal to Pi above) against c0 S Theta^AB(-1/x) + (Theta_B, Theta_A)(4x)."""
import mpmath as mp
mp.mp.dps = 30
I = mp.mpc(0, 1); pi = mp.pi
s1, s2 = mp.sin(pi/5), mp.sin(2*pi/5)
S = mp.matrix([[s2, s1], [s1, -s2]])*(2/mp.sqrt(5))
J0 = mp.matrix([[0, -1], [1, 0]])
c1 = {1: 1, 59: 1, 11: -1, 19: -1, 29: -1, 31: -1, 41: -1, 49: -1}           # chi_1 mod 120 (v38 §2), n < 60
c7 = {7: 1, 17: 1, 23: 1, 37: 1, 43: 1, 53: 1, 13: -1, 47: -1}               # chi_7
def odd120(d, n):
    n %= 120
    return d.get(n, 0) if n < 60 else -d.get(120 - n, 0)
chihat = lambda n: (odd120(c1, n), -odd120(c7, n))
X60 = {}
for m in (1, 11, 19, 29): X60[m] = 1
for m in (7, 13, 17, 23): X60[m] = 1j
for m in (31, 41, 49, 59): X60[m] = -1
for m in (37, 43, 47, 53): X60[m] = -1j
chiAB = lambda n: (complex(X60.get(n % 60, 0)).real, -complex(X60.get(n % 60, 0)).imag)
kappa = mp.exp(-I*pi/4)/(2*mp.sqrt(120))
def vec(a, b): return mp.matrix([a, b])
# (a)
worst = 0
for m in range(120):
    lhs = [(-I/mp.sqrt(120))*mp.fsum(chihat(a)[k]*mp.exp(2j*pi*m*a/120) for a in range(120)) for k in (0, 1)]
    rhs = -(S*vec(*chihat(m)))
    worst = max(worst, abs(lhs[0] - rhs[0]), abs(lhs[1] - rhs[1]))
print('(a) (F0), all m mod 120: max difference', mp.nstr(worst, 3))
# theta-type sums
def series(coef, z, nmax):                                   # sum_{n>=1} n coef(n) e^{pi i n^2 z/120}
    a = b = mp.mpc(0)
    for n in range(1, nmax):
        c = coef(n)
        if c[0] or c[1]:
            e = n*mp.exp(I*pi*n*n*z/120); a += c[0]*e; b += c[1]*e
    return vec(a, b)
def ghat(z): return series(chihat, z, 1200)
def gAB(z):  return series(chiAB, z, 1200)
def ghat_iv(v):                                               # ghat(iv), via Lemma P1 (ii) for v < 1 (checked in (c'))
    v = mp.mpf(v)
    return ghat(I*v) if v >= 1 else -(v**(-1.5))*(S*ghat(I/v))
def gAB_iv(v):                                                # via Lemma P4 for v < 1 (checked in (c))
    v = mp.mpf(v)
    return gAB(I*v) if v >= 1 else (v/2)**(-1.5)*(S*J0*gAB(4*I/v))
def per(gfun, tau, branch=None):                              # int_0^{i inf} g(z) (z + tau)^{-1/2} dz along z = iv
    def root(w): return 1/mp.sqrt(w) if branch is None else (1/mp.sqrt(w) if mp.im(w) > 0 else -1/mp.sqrt(w))
    f = lambda v, k: gfun(v)[k]*root(I*v + tau)*I
    return vec(*[mp.quad(lambda v: f(v, k), [0, 0.25, 1, 4, mp.inf]) for k in (0, 1)])
# (c), (c')
for z in (mp.mpc(0.5, 1.2), mp.mpc(-1.1, 1.6)):
    d = gAB(z) - (-I*z/2)**(-1.5)*(S*J0*gAB(-4/z))
    e = ghat(-1/z) + (-I*z)**1.5*(S*ghat(z))
    print(f'(c) Lemma P4 at z = {mp.nstr(z, 3)}: {mp.nstr(mp.norm(d), 3)};  (c\') Lemma P1 (ii): {mp.nstr(mp.norm(e), 3)}')
# (b)
def poch(a, q, n):
    p = mp.mpc(1)
    for j in range(n): p *= 1 + a*q**j
    return p
def phis(r, M=60):
    f0 = mp.fsum(r**(n*n)*poch(r, r*r, n) for n in range(M)); f1 = mp.fsum(r**((n+1)**2)*poch(r, r*r, n) for n in range(M))
    return f0, f1
def Phit(tau):
    f0, f1 = phis(mp.exp(I*pi*tau)); return vec(mp.exp(-I*pi*tau/120)*f0, mp.exp(-49*I*pi*tau/120)*f1)
for tau in (I, mp.mpc(0.3, 0.8), mp.mpc(-0.4, 0.6)):
    N = Phit(tau) - mp.exp(I*pi/4)*tau**(-0.5)*(S*Phit(-1/tau))
    P = kappa*per(ghat_iv, tau)
    print(f'(b) Theorem 33 at tau = {mp.nstr(tau, 3)}: N = ({mp.nstr(N[0], 12)}, {mp.nstr(N[1], 12)}), |N - P| = {mp.nstr(mp.norm(N - P), 3)}')
# (d)
def psis(q, M=80):
    p0 = mp.fsum(q**((n+1)*(n+2)//2)*poch(q, q, n) for n in range(M)); p1 = mp.fsum(q**(n*(n+1)//2)*poch(q, q, n) for n in range(M))
    return p0, p1
c0 = lambda x: mp.exp(I*pi/4)/mp.sqrt(2*x)
for x in (mp.mpc(0.4, 0.5), mp.mpc(-0.3, 0.6)):
    q = mp.exp(2*pi*I*x); p = mp.exp(-pi*I/x)
    p0, p1 = psis(q); f0, f1 = phis(-p)
    Psi = vec(2*mp.exp(2*pi*I*x*11/60)*p1, 2*mp.exp(-2*pi*I*x/60)*p0)
    Phi = vec(mp.exp(pi*I/(120*x))*f0, mp.exp(49*pi*I/(120*x))*f1)
    M = 2*c0(x)*(S*Phi) - Psi
    R = 2*kappa*c0(x)*(S*per(gAB_iv, -1/x))
    print(f'(d) Lemma P5 (i) with Theorem 16 at x = {mp.nstr(x, 3)}: |M - 2 kappa c0 S Pi(-1/x)| = {mp.nstr(mp.norm(M - R), 3)}  (|M| = {mp.nstr(mp.norm(M), 4)})')
# (e)
def ThetaAB(tau, nmax=1500):
    a = b = mp.mpc(0)
    for n in range(1, nmax):
        c = chiAB(n)
        if c[0] or c[1]:
            e = mp.exp(-I*pi*n*n*tau/120); a += c[0]*e; b += c[1]*e
    return vec(a, b)
for x in (mp.mpc(0.6, -0.5), mp.mpc(1.2, -0.7), mp.mpc(0.1, -0.8)):
    lhs = 2*kappa*c0(x)*(S*per(gAB_iv, -1/x, branch='rho'))
    T4 = ThetaAB(4*x)
    rhs = c0(x)*(S*ThetaAB(-1/x)) + vec(-T4[1], T4[0])        # (Theta_B, Theta_A)(4x) with Theta^AB = (Theta_A, -Theta_B)
    print(f'(e) Theorem 34 at x = {mp.nstr(x, 3)}: |continued M - [c0 S Theta^AB(-1/x) + (Theta_B, Theta_A)(4x)]| = {mp.nstr(mp.norm(lhs - rhs), 3)}  (|M| = {mp.nstr(mp.norm(lhs), 4)})')
