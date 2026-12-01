"""Independent spot check of addendum v74 (Claude Opus, 1 Dec 2026). Own code from the text: W from its definition
(s0 + (-R;R^2) m(-R), as in psi_star/v71/check_v70_71.py), rho_eps and its integral by quadrature; nothing from radial.py, laplace.py,
cusp1.py. Checks: Theorem 68 on the radius in the form W = C(eps) rho0_hat (1 + delta) with |delta| <= 2.1 e^{-pi^2/eps};
Theorem 69 (a), (b): T(eps) = W e^{-pi^2/(20 eps)}/(sqrt2 phi/5^{1/4}) against the table of section 3 d and against b0..b4;
the golden-ratio saddle of f(u) = Li2(-e^u) - u^2/2 and 11 pi^2/30. Not checked: the general-x form of Theorem 68, b_k beyond k = 4
(only through the fit), the Borel analysis, the claim on frak t."""
from mpmath import mp, mpf, exp, pi, sqrt, fsum, log, quad, polylog, findroot, inf, nstr
mp.dps = 32
def qp(a, q):
    r = mpf(1); x = a
    while abs(x) > mpf(10)**-40: r *= 1 - x; x *= q
    return r
def frakm(q):
    s = 1 + 4*fsum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, 100000) if abs(q)**(n*(n + 1)//2) > mpf(10)**-40)
    return s/(4*qp(-q, q)**2*qp(q, q))
def s0(R):
    epsn = lambda n: (1, 1, -1, -1)[n % 4]
    Q2 = R*R; vals = []; m = 0; po = mpf(1)
    while True:
        m += 1; po *= 1 - Q2**m; v = R**(m*m)/po; vals.append(v)
        if abs(v) < mpf(10)**-45 and m > 10: break
    tails = [fsum(vals[k:]) for k in range(len(vals))]
    return -fsum(epsn(n)*R**(-n*(n + 1)//2)*tails[n] for n in range(len(tails)))
def W(eps):
    R = -exp(-eps); return s0(R) + qp(-R, R*R)*frakm(-R)
def rho(s, eps):
    w = exp(2*pi*s)
    return exp(-pi**2*s*s/eps + pi*s)/((1 + w)*qp(-w*exp(-eps), exp(-2*eps)))
def rho0(eps):                     # the integrand is below e^{-pi^2 s^2/eps} times bounded factors: a finite window suffices
    h = 4*sqrt(eps) + 1
    return quad(lambda s: rho(s, eps), [-h + k*h/6 for k in range(13)])
Cc = lambda eps: sqrt(2)*sqrt(pi/eps)*exp(pi**2/(12*eps) - 5*eps/24)
print('Theorem 68 on the radius: W/(C rho0_hat) - 1 against the bound 2.1 e^{-pi^2/eps}')
for e in ('2', '1', '0.5'):
    eps = mpf(e); w = W(eps); r = w/(Cc(eps)*rho0(eps)) - 1
    print(f'  eps = {e}: W = {nstr(w, 12)}, W/(C rho0) - 1 = {nstr(r, 3)}, bound {nstr(2.1*exp(-pi**2/eps), 2)}')
phi = (sqrt(5) - 1)/2; C0 = sqrt(2)*phi/mpf(5)**0.25
b = [mpf(1), mpf(3)/5 - 17*sqrt(5)/40, mpf(12389)/3200 - 67*sqrt(5)/40, mpf(468999)/16000 - 5046773*sqrt(5)/384000, mpf('0.069101')]
print('b1..b3 from the stated closed forms:', [nstr(x, 7) for x in b[1:4]], ' (stated -0.350329, 0.126149, -0.075395)')
print('Theorem 69: T(eps) = W e^{-pi^2/(20 eps)}/C0 against the table of section 3 d and against b0 + ... + b3 eps^3 (remainder / eps^4 -> b4 = 0.0691)')
for e in ('0.4', '0.2', '0.1', '0.05', '0.025', '0.0125'):
    eps = mpf(e); T = W(eps)*exp(-pi**2/(20*eps))/C0
    S3 = fsum(b[k]*eps**k for k in range(4))
    print(f'  eps = {e}: T = {nstr(T, 7)}, (T - S3)/eps^4 = {nstr((T - S3)/eps**4, 6)}')
f = lambda u: polylog(2, -exp(u)) - u*u/2
u0 = findroot(lambda u: -log(1 + exp(u)) - u, 0)
print(f'saddle of f: e^u0 = {nstr(exp(u0), 15)} (phi = {nstr(phi, 15)}), f(u0) + pi^2/15 = {nstr(f(u0) + pi**2/15, 3)}')
print(f'(f(i pi) - f(u0))/2 - 11 pi^2/30 = {nstr((polylog(2, 1) + pi**2/2 - f(u0))/2 - 11*pi**2/30, 3)}')
