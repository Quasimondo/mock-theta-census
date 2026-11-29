"""Addendum v39: the sign twist at the fixed point (a0, kappa) = (0, 0), that is z = -1, y = -q^(1/2).
   r = e^(pi i tau);  u(r) = U(-1; r) = sum (-1)^n r^(n^2+n) (-r;r^2)_n,  v(r) = U(-r^2; r) = sum (-1)^n r^(n^2+3n) (-r;r^2)_n,  w = (u, v).
   Theorem Y' (v35) at (a, c0, x) = (1/2, -tau/2, tau) and at a + tau:   w(r) = N(tau) + M(tau) w(rt),  rt = e^(-pi i/tau),
     N = nu (J(a1/b), J((a1 + tau)/b)),   M = nu [[I((a1 - 1)/b), -p I(a1/b)], [I((a1 + tau - 1)/b), -p I((a1 + tau)/b)]],
   a1 = (1 + tau)/2,  nu = (i/b) q^(1/48) p^(-1/24),  J the kernel integral with kernel 1/(1 - e^(2 pi s/b)),  I the kernel-free state integral.
   N and M are computed at moduli in either half-plane (below the axis as in v38)."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, arg, im, matrix, qp
from common import I
from other import _phi, _pts


def uv(r):
    u = v = mpc(0); po = mpc(1); n = 0
    while abs(r)**(n*n + n) > mpf(10)**(-mp.dps - 8):
        u += (-1)**n*r**(n*n + n)*po; v += (-1)**n*r**(n*n + 3*n)*po; po *= 1 + r**(2*n + 1); n += 1
    return matrix([u, v])

def NM(tau):
    Phi = _phi(tau); b = sqrt(tau)
    d = min(mpf(2)/5, (pi/2 - abs(arg(b)))/2); e = exp(-I*d)
    ht = lambda s: im(s*exp(I*d))
    lo = max(ht(-I*b), ht(-I*(b + 1/b)/2)); h0 = max(lo/2, mpf("-0.6")); y0 = I*e*h0       # between the kernel poles -ib and 0
    pts = _pts(10 if d >= mpf(2)/5 else 16)
    def J(v):
        f = lambda s: exp(-pi*I*s*s + 2*pi*v*s)/(Phi(s)*(1 - exp(2*pi*s/b)))
        return quad(lambda t: f(y0 + t*e)*e, pts)
    def Iu(v):
        f = lambda s: exp(-pi*I*s*s + 2*pi*v*s)/Phi(s)
        return quad(lambda t: f(y0 + t*e)*e, pts)
    nu = I/b*exp(2*pi*I*tau/48)*exp(pi*I/(24*tau)); p = exp(-pi*I/tau); a1 = (1 + tau)/2
    N = matrix([nu*J(a1/b), nu*J((a1 + tau)/b)])
    M = matrix([[nu*Iu((a1 - 1)/b), -p*nu*Iu(a1/b)], [nu*Iu((a1 + tau - 1)/b), -p*nu*Iu((a1 + tau)/b)]])
    return N, M

def nahm(nome, eps, shift):
    """sum_{m >= 0} eps_(m mod 4) nome^(m(m + shift)/2)/(nome^2; nome^2)_m"""
    a = mpc(0); m = 0
    while m < 6 or abs(nome)**(m*(m + shift)//2) > mpf(10)**(-mp.dps - 6):
        a += eps[m % 4]*nome**(m*(m + shift)//2)/qp(nome**2, nome**2, m); m += 1
    return a

PP = (1, 1, -1, -1); PM = (1, -1, -1, 1)

def Dplus(tau):
    """above the axis: D_+ = r^(-1/12) (r^2;r^2)_inf (A1(r), -A2(r)/r),  A1 = sum (+,+,-,-) r^(m(m+1)/2)/(r^2;r^2)_m,  A2 = sum (+,-,-,+) r^(m(m+3)/2)/(r^2;r^2)_m"""
    r = exp(pi*I*tau)
    return exp(-pi*I*tau/12)*qp(r*r, r*r)*matrix([nahm(r, PP, 1), -nahm(r, PM, 3)/r])

def Vlow(R):
    """below the axis: V = (A1(R), R A0(R)),  A0 = sum (+,-,-,+) R^(m(m-1)/2)/(R^2;R^2)_m"""
    return matrix([nahm(R, PP, 1), R*nahm(R, PM, -1)])
