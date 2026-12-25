# Check of Costin-Dunne-Saraeb, arXiv:2604.20034v1: the mf5 law (8) with M (11), L (5), (10),
# for the chi pair (9) and the alternative pairs (67), (68), (69) of Appendix C
# (the latter built from psi0, psi1, f0, f1, phi0, phi1 in the standard definitions,
#  Gordon-McIntosh survey p. 100 = Watson 1937).
from mpmath import mp, mpf, sqrt, pi, sin, quad, exp, cosh, inf, qp
mp.dps = 30
def poch(a, q, n):
    p = mpf(1)
    for k in range(n): p *= (1 - a*q**k)
    return p
N = 400
def chi0(q): return sum(q**n/ poch(q**(n+1), q, n) for n in range(N))
def chi1(q): return sum(q**n/ poch(q**(n+1), q, n+1) for n in range(N))
def psi0(q): return sum(q**((n+1)*(n+2)//2)*poch(-q, q, n) for n in range(N))
def psi1(q): return sum(q**(n*(n+1)//2)*poch(-q, q, n) for n in range(N))
def phi0(q): return sum(q**(n*n)*poch(-q, q*q, n) for n in range(N))
def phi1(q): return sum(q**((n+1)**2)*poch(-q, q*q, n) for n in range(N))
def f0(q): return sum(q**(n*n)/poch(-q, q, n) for n in range(N))
def f1(q): return sum(q**(n*n+n)/poch(-q, q, n) for n in range(N))
def L(r, a):
    g = lambda x: exp(-mpf(3)/2*a*x*x)*(cosh((3*r-2)*a*x)+cosh((3*r-1)*a*x))/cosh(mpf(3)/2*a*x)
    return quad(g, [0, inf])
M = 2/sqrt(5)*mp.matrix([[sin(pi/5), sin(2*pi/5)], [sin(2*pi/5), -sin(pi/5)]])
pairs = {
 '(9) chi':  lambda Q: (2-chi0(Q), -Q*chi1(Q)),
 '(67) psi': lambda Q: (-3*psi0(-sqrt(Q)), 3*sqrt(Q)*psi1(-sqrt(Q))),
 '(68) f':   lambda Q: (mpf(3)/2*f0(-sqrt(Q)), -mpf(3)/2*sqrt(Q)*f1(-sqrt(Q))),
 '(69) phi': lambda Q: (mpf(3)/2*(phi0(-Q)-psi0(sqrt(Q))), -mpf(3)/2*(phi1(-Q)+sqrt(Q)*psi1(sqrt(Q)))),
}
for a in [mpf('0.9'), mpf('1.7'), mpf('2.6')]:
    Q, Q1 = exp(-2*a), exp(-2*pi**2/a)
    Lv = sqrt(135*a/pi)*mp.matrix([L(mpf(1)/5, 10*a), L(mpf(2)/5, 10*a)])
    for name, K in pairs.items():
        k0, k1 = K(Q); l0, l1 = K(Q1)
        lhs = mp.matrix([Q**(-mpf(1)/120)*k0, Q**(-mpf(49)/120)*k1]) + sqrt(pi/a)*M*mp.matrix([Q1**(-mpf(1)/120)*l0, Q1**(-mpf(49)/120)*l1])
        print(f'alpha={float(a)}  {name:10s} residual = {float(mp.norm(lhs-Lv)):.2e}   |L| = {float(mp.norm(Lv)):.3f}')
