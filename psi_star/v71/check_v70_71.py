"""Independent spot check of v70, v71 and of docs/related-tmin.md (e) (Claude Opus, 30 Nov 2026). Own code from the text
(Rogers-Ramanujan, eta, E2, the homogeneous pair of Theorem 59, the series of Theorem 62); nothing from psi_star/v57-v71, tmin."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, log, diff, sin, matrix, mpf
mp.dps = 30
I = mpc(0, 1)
def qp(a, q, tol=mpf(10)**-38):
    r = mpc(1); x = mpc(a)
    while abs(x) > tol: r *= 1 - x; x *= q
    return r
def eta(z): q = exp(2*pi*I*z); return exp(2*pi*I*z/24)*qp(q, q)
def E2(z):
    q = exp(2*pi*I*z); return 1 - 24*fsum(n*q**n/(1 - q**n) for n in range(1, 400))
def gfr(z): q = exp(2*pi*I*z); return exp(-2*pi*I*z/60)/(qp(q, q**5)*qp(q**4, q**5))
def hfr(z): q = exp(2*pi*I*z); return exp(22*pi*I*z/60)/(qp(q**2, q**5)*qp(q**3, q**5))
D = lambda f, z: diff(f, z)/(2*pi*I)
s1, s2 = sin(pi/5), sin(2*pi/5)
K = matrix([[s2, -s1], [s1, s2]])*2/sqrt(5); S = matrix([[s2, s1], [s1, -s2]])*2/sqrt(5)
def Ah(t):
    h1 = eta(2*t)**3/eta(t)**6; E = 2*E2(2*t) - E2(t)
    return matrix([mpf(2)/3*h1*(E*(-hfr(t)) - 30*D(lambda z: -hfr(z), t)), mpf(2)/3*h1*(E*gfr(t) - 30*D(gfr, t))])
def Bh(s):
    h1 = eta(s/2)**3/eta(s)**6; E = 2*E2(s) - E2(s/2)
    return matrix([h1*(E*hfr(s) + 60*D(hfr, s))/12, h1*(E*gfr(s) + 60*D(gfr, s))/12])
print('== v70 ==')
for tau in (mpc(0.3, 0.8), mpc(-1.2, 0.7), mpc(2.1, 1.1)):
    t = -2*pi*I*tau; sg = -1/tau; A = Ah(tau); B = Bh(sg)
    HF = mp.norm(A - 2*sqrt(pi/t)*(K*B)); HP = mp.norm(A - 2*sqrt(pi/t)*(S*matrix([B[0], -B[1]])))
    print(f'tau={complex(tau)}: (H_F) |A_h - 2(pi/t)^1/2 K B_h| = {float(HF):.0e};  (H_Psi) with diag(1,-1) B_h: {float(HP):.0e}')
tau = mpc(0, 6); A = Ah(tau); q = exp(2*pi*I*tau)
print(f'A_h at tau = 6i: (A1/q^(11/60), A2/q^(-1/60)) = ({complex(A[0]/exp(2*pi*I*tau*11/60)):.6f}, {complex(A[1]/exp(-2*pi*I*tau/60)):.6f})  (claimed 3, 1)')
sg = mpc(0, 6); B = Bh(sg)
print(f'B_h at sigma = 6i: (B1/p^(-1/120), B2/p^(71/120)) = ({complex(B[0]/exp(-pi*I*sg/120)):.6f}, {complex(B[1]/exp(71*pi*I*sg/120)):.6f})  (claimed 1, 2)')
def phi0(r, N=3000): return fsum(r**(n*n)*qp(-r, r*r)/qp(-r**(2*n + 1), r*r) for n in range(N) if abs(r)**(n*n) > mpf(10)**-35)
def phi1(r, N=3000): return fsum(r**((n + 1)**2)*qp(-r, r*r)/qp(-r**(2*n + 1), r*r) for n in range(N) if abs(r)**((n + 1)**2) > mpf(10)**-35)
for eps in (mpf('0.05'), mpf('0.01')):
    r = -exp(-eps)
    print(f'Thm 61: r = -e^-{float(eps)}: phi0 = {complex(phi0(r)):.6f}, phi1 = {complex(phi1(r)):.6f}  (limits 1, -1)')
print('== v71 ==')
def frakm(q, N=20000):
    return (1 + 4*fsum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, N) if abs(q)**(n*(n + 1)//2) > mpf(10)**-35))/(4*qp(-q, q)**2*qp(q, q))
for eps in (mpf('0.1'), mpf('0.05')):
    R = exp(-eps); pred = -sqrt(pi/eps)*exp(-eps/8)*exp(pi**2/(8*eps))/4
    print(f'Thm 62, m(-R) at R = e^-{float(eps)}: m(-R)/prediction = {complex(frakm(-R)/pred):.10f}')
def s0(R):                                                               # -sum_n eps_n R^{-n(n+1)/2} sum_{m>n} R^{m^2}/(R^2;R^2)_m, eps = (+,+,-,-)
    epsn = lambda n: (1, 1, -1, -1)[n % 4]
    tot = mpf(0); n = 0; Q = R*R
    terms = []; m = 1; inner = {}
    # tail sums T_n = sum_{m>n} R^{m^2}/(Q;Q)_m
    vals = []; m = 0; poch = mpf(1)
    while True:
        m += 1; poch *= 1 - Q**m; v = R**(m*m)/poch; vals.append(v)
        if abs(v) < mpf(10)**-40 and m > 10: break
    tails = [fsum(vals[k:]) for k in range(len(vals))]                   # tails[n] = sum_{m >= n+1}
    return -fsum(epsn(n)*R**(-n*(n + 1)//2)*tails[n] for n in range(len(tails)))
phi_g = (sqrt(5) - 1)/2
for eps in (mpf('0.05'), mpf('0.025')):
    R = -exp(-eps); v = s0(R)
    print(f'Thm 62, s0 at R = -e^-{float(eps)}: s0/e^(pi^2/(20 eps)) = {complex(v/exp(pi**2/(20*eps))):.5f}  (constant claimed sqrt2*phi/5^(1/4) = {float(sqrt(2)*phi_g/mpf(5)**0.25):.6f}, up to powers of eps)')
print('== related-tmin (e): sum_{n in Z} z^n q^{n(n+1)/2}(y;q)_n = sum_{k in Z} w^k q^{k^2}/(q/y;q)_k, w = -1/(zy) ==')
def poch(a, q, n):                                                       # (a;q)_n for n in Z
    if n >= 0:
        r = mpc(1)
        for j in range(n): r *= 1 - a*q**j
        return r
    r = mpc(1)
    for j in range(1, -n + 1): r *= 1 - a*q**(-j)
    return 1/r
for (z, y, q) in ((mpc(0.7, 0.2), mpc(-0.3, 0.5), mpc(0.2, 0.3)), (mpc(-1.1, 0.4), mpc(0.6, -0.2), mpc(-0.35, 0.1))):
    L = fsum(z**n*q**(n*(n + 1)//2)*poch(y, q, n) for n in range(-60, 61))
    w = -1/(z*y); Rr = fsum(w**k*q**(k*k)/poch(q/y, q, k) for k in range(-60, 61))
    print(f'  |difference| = {float(abs(L - Rr)):.0e}')
