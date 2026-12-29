# S14: the three 'neither' exponents in the form of Mares (hexagon:2612.03158), 'Real periods', p. 3:
# q = -sum n_i R(z_i)/(4 pi^2), 0 < z_i < 1, R(z) = Li2(z) + (1/2) log z log(1-z).
from mpmath import mp, mpf, polyroots, polylog, log, pi, im, re, arg, fabs
mp.dps = 40
R = lambda z: polylog(2, z) + log(z)*log(1-z)/2
D = lambda z: im(polylog(2, z)) + arg(1-z)*log(abs(z))
def roots(c):
    rs = polyroots(c, maxsteps=200, extraprec=200)
    return [re(r) for r in rs if fabs(im(r)) < mpf(10)**-30 and re(r) > 0][0], [r for r in rs if im(r) > mpf(10)**-30][0]
# case 1: y^3+y^2=1; z = y^3 (1 - z = y^2), kappa = 1/48 - R(y^3)/(4 pi^2)
y, c = roots([1, 1, 0, -1])
k1 = (-log(y)**2 + polylog(2, -y) + pi**2/12)/(4*pi**2)
print("case 1: kappa =", mp.nstr(k1, 20), " 1/48 - R(y^3)/4pi^2 =", mp.nstr(mpf(1)/48 - R(y**3)/(4*pi**2), 20),
      " 1-y^3-y^2 =", mp.nstr(1 - y**3 - y**2, 5), " D(y^3) at complex place =", mp.nstr(D(c**3), 20))
# case 2: y^4+y^3=1; z = y^4 (1 - z = y^3), kappa = 1/48 - R(y^4)/(4 pi^2)
y, c = roots([1, 1, 0, 0, -1])
k2 = (-mpf(3)/2*log(y)**2 + polylog(2, -y) + pi**2/12)/(4*pi**2)
print("case 2: kappa =", mp.nstr(k2, 20), " 1/48 - R(y^4)/4pi^2 =", mp.nstr(mpf(1)/48 - R(y**4)/(4*pi**2), 20),
      " D(y^4) at complex place =", mp.nstr(D(c**4), 20))
# case 3: y^3+y=1; z = y^3 = 1 - y, kappa = 2 R(y^3)/(4 pi^2) = 1/12 - 2 R(y)/(4 pi^2)
y, c = roots([1, 0, 1, -1])
k3 = (-3*log(y)**2 + 2*(pi**2/6 - polylog(2, y)))/(4*pi**2)
print("case 3: kappa =", mp.nstr(k3, 20), " 2R(y^3)/4pi^2 =", mp.nstr(2*R(y**3)/(4*pi**2), 20),
      " 1/12 - 2R(y)/4pi^2 =", mp.nstr(mpf(1)/12 - 2*R(y)/(4*pi**2), 20), " D(y^3) at complex place =", mp.nstr(D(c**3), 20))
