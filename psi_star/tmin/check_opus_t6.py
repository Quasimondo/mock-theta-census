"""Independent check of T6, the family side (Claude Opus, 1 Dec 2026): I(u) = int e^{-pi i y^2 + 2 pi u y}/Phi_b(y) dy at
u = (b + 1/b)/2 (z = -q^{1/2}), on a finite window around the saddle (Gaussian decay), against e^{-i pi/4} tau^{-1/2} e^{S0/hbar}, tau = sqrt(-3), S0 = 5 pi^2/12 - i V, hbar = 2 pi i b^2.
Own Faddeev dilogarithm (Im b^2 > 0): Phi_b(y) = (-q^{1/2} e^{2 pi b y}; q)_inf / (-qt^{1/2} e^{2 pi y/b}; qt)_inf,
q = e^{2 pi i b^2}, qt = e^{-2 pi i/b^2}; contour: the straight line through the saddle y* = log X/(2 pi b), X = e^{-2 pi i/3},
in two different directions (the results must agree). Nothing from the other scripts."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, polylog, log, inf, arg
mp.dps = 15
I = mpc(0, 1)
def qp(a, q, tol=mpf(10)**-17):
    r = mpc(1); x = mpc(a); n = 0
    while abs(x) > tol or n < 5: r *= 1 - x; x *= q; n += 1
    return r
def Phi(y, b):
    q = exp(2*pi*I*b*b); qt = exp(-2*pi*I/(b*b))
    return qp(-exp(pi*I*b*b)*exp(2*pi*b*y), q)/qp(-exp(-pi*I/(b*b))*exp(2*pi*y/b), qt)
X = exp(-2*pi*I/3)
Y = log(X)
S0 = Y*Y/2 - polylog(2, -exp(Y)) + 2*pi*I*mpf(1)/2*Y
print('S0 =', complex(S0), ' 5 pi^2/12 =', float(5*pi**2/12), ' V =', float(polylog(2, exp(I*pi/3)).imag))
H = 1 + X/(1 + X); tau = H/X
print('H =', complex(H), ' tau = H/X =', complex(tau), ' sqrt(-3) =', complex(sqrt(-3)))
for b2 in (mpc(0.2, 0.1), mpc(0.1, 0.05), mpc(0.05, 0.025)):
    b = sqrt(b2); u = (b + 1/b)/2; hb = 2*pi*I*b2
    ys = Y/(2*pi*b)
    f = lambda y: exp(-pi*I*y*y + 2*pi*u*y)/Phi(y, b)
    vals = []
    for th in (-pi/8 - arg(b), -pi/5 - arg(b)):                         # directions roughly along the steepest descent
        d = exp(I*th)
        w = 6*sqrt(abs(b2))/abs(b)                                         # the Gaussian width in y is about |hbar|^{1/2}/(2 pi |b|); integrate +-6 of it... generously
        vals.append(quad(lambda s: f(ys + d*s)*d, [-w*k/4 for k in range(8, 0, -1)] + [0] + [w*k/4 for k in range(1, 9)]))
    ratio = vals[0]*exp(-S0/hb)/(exp(-I*pi/4)*tau**(-mpf(1)/2))
    print(f'b^2 = {complex(b2)}: two contours agree to {float(abs(vals[0] - vals[1])/abs(vals[0])):.0e}; ratio = {complex(ratio):.4f}')
