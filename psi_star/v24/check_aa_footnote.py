"""Footnote 3 of Andersen-Anderson, arXiv:2509.02777v1: R_{k/N,1/2}(N tau/2) = -e(-k^2/2N) (V_{N,k}(tau) + V_{N,N-k}(tau))
(the exponent is garbled in the text extraction; both e(-k/2N) and e(-k^2/2N) are tried), with Zwegers' R of his thesis,
Definition 4.1, as quoted (read) in Chen-Yin arXiv:2610.00967, Definition 3:
    R_{a,d}(tau) = sum_{nu in a+Z} sgn(nu) beta(2 nu^2 Im tau) e^{-pi i nu^2 tau - 2 pi i nu d},  beta(v) = erfc(sqrt(pi v)),
and V_{N,a} as printed in their §2.2: V_{N,a}(tau) = i sqrt(2N) int_{-conj tau}^{i inf} theta_{N,a}(z)/sqrt(-i(tau+z)) dz.
Claude Opus 5.5, 6 Dec 2026."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, erfc, nstr, quad, inf
mp.dps = 30
e = lambda x: exp(2j*pi*x)
def V(Nn, a, tau):                                     # closed form, as in compare_andersen.py (checked there against quadrature)
    x, y = tau.real, tau.imag; s = mpc(0)
    for k in range(-60, 61):
        n = a + 2*Nn*k
        c = pi*n*n/(2*Nn)
        s += n*e(-n*n*x/(4*Nn))*exp(c*y)*sqrt(pi/c)*erfc(sqrt(2*y*c))
    return -sqrt(2*Nn)*s
def R(a, d, tau):
    y = tau.imag; s = mpc(0)
    for k in range(-80, 81):
        nu = a + k
        if nu == 0: continue
        s += (1 if nu > 0 else -1)*erfc(sqrt(pi*2*nu*nu*y))*exp(-1j*pi*nu*nu*tau - 2j*pi*nu*d)
    return s
for Nn in (60, 42, 6):
    for k in (1, 7, 11):
        if k >= Nn: continue
        tau = mpc('0.17', '0.63')
        lhs = R(mpf(k)/Nn, mpf(1)/2, Nn*tau/2); Vs = V(Nn, k, tau) + V(Nn, Nn - k, tau)
        r1 = lhs/(-e(-mpf(k)/(2*Nn))*Vs); r2 = lhs/(-e(-mpf(k*k)/(2*Nn))*Vs)
        print('N=%2d k=%2d  ratio with e(-k/2N): %s   with e(-k^2/2N): %s' % (Nn, k, nstr(r1, 12), nstr(r2, 12)))
