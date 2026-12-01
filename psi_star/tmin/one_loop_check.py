# T6 of docs/related-tmin.md: the one-loop terms of the one-chiral state integrals, numerically.
#   I_kappa(u) = int e^{-kappa pi i y^2 + 2 pi u y}/Phi_b(y) dy,  u = c (b + 1/b),  hbar = 2 pi i b^2, b -> 0:
#   I_kappa ~ +- e^{-i pi/4} tau^{-1/2} e^{S0/hbar} (1 + O(hbar)),
#   saddle X^kappa (1 + X) = e^{-2 pi i c} (the root of largest volume, Im X < 0), Y0 = log X,
#   S0 = kappa Y0^2/2 - Li2(-X) + 2 pi i c Y0,  tau = H X^{-2c},  H = kappa + X/(1 + X).
# (kappa, c) = (1, 1/2): the family at z = -q^{1/2} (Vol3; S0 = 5 pi^2/12 - i V, tau = sqrt(-3)); (2, 1): Weeks; (3, 1): Thurston.
from mpmath import *
mp.dps = 25
def pinf(a, q):
    s = mpc(1); x = mpc(a)
    while abs(x) > mpf(10)**(-30):
        s *= 1 + x; x *= q
    return s
def Phi(y, b):
    q = exp(2j*pi*b*b); p = exp(-1j*pi/(b*b))
    return pinf(exp(1j*pi*b*b)*exp(2*pi*b*y), q)/pinf(p*exp(2*pi*y/b), p*p)
def I(kappa, u, b):
    e = exp(-1j*(pi/2 - arg(b))/2); R = 3/abs(b) + 6
    return quad(lambda t: exp(-1j*pi*kappa*(t*e)**2 + 2*pi*u*t*e)/Phi(t*e, b)*e, linspace(-R, R, int(6*R) + 1))
def bw(z): return im(polylog(2, z)) + arg(1 - z)*log(abs(z))
for kappa, c, name in ((1, mpf(1)/2, 'Vol3'), (2, mpf(1), 'Weeks'), (3, mpf(1), 'Thurston')):
    X = max([r for r in polyroots([1, 1] + [0]*(kappa - 1) + [-exp(-2j*pi*c)]) if im(r) < 0], key=lambda r: bw(-r))
    Y0 = log(X); S0 = kappa*Y0**2/2 - polylog(2, -X) + 2j*pi*c*Y0; tau = (kappa + X/(1 + X))*X**(-2*c)
    print(f"kappa = {kappa}, c = {nstr(c, 3)} ({name}):  X = {nstr(X, 12)},  S0 = {nstr(S0, 14)},  tau = H X^(-2c) = {nstr(tau, 12)}", flush=True)
    for x in (mpc(0.2, 0.1), mpc(0.1, 0.05), mpc(0.05, 0.025)) + ((mpc(0.03, 0.015),) if kappa == 1 else ()):
        b = sqrt(x); hb = 2j*pi*x
        ratio = I(kappa, c*(b + 1/b), b)*exp(-S0/hb)/(exp(-1j*pi/4)/sqrt(tau))
        sg = 1 if re(ratio) > 0 else -1
        print(f"   b^2 = {nstr(x, 3)}:  I e^(-S0/hbar)/(e^(-i pi/4) tau^(-1/2)) = {nstr(ratio, 10)};   (+-ratio - 1)/hbar = {nstr((sg*ratio - 1)/hb, 6)}", flush=True)
