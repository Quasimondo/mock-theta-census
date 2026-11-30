"""Comparison with Zwegers' thesis (arXiv:0807.4834, §4.4, Proposition 4.13 and the definition of F_{5,2}, G_{5,2};
Claude Opus, 30 Nov 2026). Components 5, 6 of Zwegers' F_{5,2} are (q^{-1/240} phi0(q^{1/2}), q^{-49/240} phi1(q^{1/2}))
= Phi~(tau) of v36 (r = q^{1/2} = e^{pi i tau}). Test: are components 5, 6 of Zwegers' G_{5,2}, built from his R_{a,b}
(Definition 4.1, in the integral form of Proposition 4.2 (2)), equal to v51's R(tau) = kappa int_{-conj tau}^{i inf} ghat(z)(z+tau)^{-1/2} dz?
If so, Zwegers' H_{5,2} (block 5, 6) is v51's completion Phi~ - R, and Corollary B is his Proposition 4.13 in that block."""
import mpmath as mp
mp.mp.dps = 25
I = mp.mpc(0, 1); pi = mp.pi
z = lambda n: mp.exp(2j*pi/n)
c1 = {1: 1, 59: 1, 11: -1, 19: -1, 29: -1, 31: -1, 41: -1, 49: -1}
c7 = {7: 1, 17: 1, 23: 1, 37: 1, 43: 1, 53: 1, 13: -1, 47: -1}
def odd120(d, n):
    n %= 120
    return d.get(n, 0) if n < 60 else -d.get(120 - n, 0)
kappa = mp.exp(-I*pi/4)/(2*mp.sqrt(120))
def ghat(zz):
    a = b = mp.mpc(0)
    for n in range(1, 400):
        e = n*mp.exp(I*pi*n*n*zz/120); a += odd120(c1, n)*e; b -= odd120(c7, n)*e
    return a, b
def R_v51(tau):                                   # path z = -conj(tau) + i s
    y = mp.im(tau)
    f = lambda s, k: ghat(-mp.conj(tau) + I*s)[k]/mp.sqrt(2j*y + I*s)*I
    return [kappa*mp.quad(lambda s: f(s, k), [0, 1, 10, mp.inf]) for k in (0, 1)]
def g(a, b, zz):                                  # Zwegers Def. 1.14: sum_{nu in a+Z} nu e^{pi i nu^2 z + 2 pi i nu b}
    return mp.fsum(nu*mp.exp(I*pi*nu*nu*zz + 2j*pi*nu*b) for nu in (a + k for k in range(-60, 61)))
def Rz(a, b, t):                                  # Prop. 4.2 (2): -i int_{-conj t}^{i inf} g_{a,-b}(z)/sqrt(-i(z+t)) dz
    y = mp.im(t)
    f = lambda s: g(a, -b, -mp.conj(t) + I*s)/mp.sqrt(2*y + s)*I
    return -I*mp.quad(f, [0, 1, 10, mp.inf])
def G56(tau):
    t = 30*tau; h = mp.mpf(5)/2
    G5 = -(z(24)**-5*Rz(mp.mpf(19)/60, h, t) + z(24)**5*Rz(mp.mpf(29)/60, h, t) + z(24)*Rz(mp.mpf(49)/60, h, t) + z(24)**-1*Rz(mp.mpf(59)/60, h, t))/2
    G6 = -(z(24)*Rz(mp.mpf(13)/60, h, t) + z(24)**-1*Rz(mp.mpf(23)/60, h, t) + z(24)**-5*Rz(mp.mpf(43)/60, h, t) + z(24)**5*Rz(mp.mpf(53)/60, h, t))/2
    return G5, G6
for tau in (mp.mpc(0.3, 0.8), mp.mpc(-0.4, 0.6), mp.mpc(0, 1)):
    A = R_v51(tau); B = G56(tau)
    print(f'tau = {mp.nstr(tau, 3)}: v51 R = ({mp.nstr(A[0], 10)}, {mp.nstr(A[1], 10)});  Zwegers G_5,2 [5,6] = ({mp.nstr(B[0], 10)}, {mp.nstr(B[1], 10)});'
          f'  |difference| = {mp.nstr(max(abs(A[0] - B[0]), abs(A[1] - B[1])), 3)}')
