"""Addendum v38: the other side of the real axis for the fifth-order functions.
   Kernel integrals at moduli in the lower half-plane: Faddeev's dilogarithm there is  Phi_b(s) = 1/conj(Phi_bbar(conj s))  (unitarity, continued),
   and Phi_bbar has the product formula.  The lines are those of v35 (between the kernel poles, above the poles of 1/Phi_b)."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, quad, arg, im, conj, matrix
from common import Setup, I


def _phi(x):
    if x.imag > 0: return Setup(x).Phi
    S = Setup(conj(x))
    return lambda s: 1/conj(S.Phi(conj(s)))

def _pts(Lmax):
    return sorted(set([mpf(j)/2 for j in range(-8, 9)] + [mpf(t) for t in (-Lmax, -13, -10, -7, -5.5, 5.5, 7, 10, 13, Lmax) if abs(t) <= Lmax]))

def Smat():
    return 2/sqrt(5)*matrix([[sin(2*pi/5), sin(pi/5)], [sin(pi/5), -sin(2*pi/5)]])

def Nvec(tau):
    """N(tau) of Theorem 28 (v36) from the kernel integrals at kappa = 0, for non-real tau in the cut plane:
       N_0 = (i/b) q^(1/60) p^(-1/24) J(1/b; -1),  N_1 = (i/b) q^(19/60) p^(-1/24) J(b + 1/b; -1),  b = sqrt(tau), q = e^(2 pi i tau), p = e^(-pi i/tau)"""
    Phi = _phi(tau); b = sqrt(tau)
    d = min(mpf(2)/5, (pi/2 - abs(arg(b)))/2); e = exp(-I*d)
    ht = lambda s: im(s*exp(I*d))
    lo = max(ht(-I*b), ht(-I*(b + 1/b)/2)); h0 = max(lo/2, mpf("-0.6")); y0 = I*e*h0       # between the kernel poles -ib and 0
    pts = _pts(10 if d >= mpf(2)/5 else 16)
    def J(v):
        f = lambda s: exp(-pi*I*s*s + 2*pi*v*s)/(Phi(s)*(1 - exp(2*pi*s/b)))
        return quad(lambda t: f(y0 + t*e)*e, pts)
    pre = I/b*exp(pi*I/(24*tau))
    return matrix([pre*exp(2*pi*I*tau/60)*J(1/b), pre*exp(2*pi*I*tau*19/60)*J(b + 1/b)])

def cfac(tau):
    """(-i tau)^(-1/2), continued from the upper half-plane through the positive real axis: e^(pi i/4)/sqrt(tau), principal root"""
    return exp(I*pi/4)/sqrt(tau)

def Gvec(tau):
    """the solution of the continued law on Im tau < 0:  G = (N(tau) + (-i tau)^(-1/2) S N(-1/tau))/2"""
    return (Nvec(tau) + cfac(tau)*(Smat()*Nvec(-1/tau)))/2

# characters modulo 120, odd: chi(120 - n) = -chi(n)
CH1 = {1: 1, 59: 1, 11: -1, 19: -1, 29: -1, 31: -1, 41: -1, 49: -1}
CH7 = {7: 1, 17: 1, 23: 1, 37: 1, 43: 1, 53: 1, 13: -1, 47: -1}
def chi(tab, n):
    m = n % 120
    return tab.get(m, 0) - tab.get(120 - m, 0)

def false_theta(tab, tau, nmax=600):
    """sum_{n >= 1} chi(n) R^(n^2/120), R = e^(-pi i tau), Im tau < 0"""
    return sum(chi(tab, n)*exp(-pi*I*tau*n*n/120) for n in range(1, nmax) if chi(tab, n))

def LZ(q, nmax=600):
    """A(q) = sum chi_A(n) q^((n^2-1)/120),  B(q) = sum chi_B(n) q^((n^2-49)/120),  n > 0;
       chi_A = +1 on 1, 11, 19, 29 and -1 on 31, 41, 49, 59 modulo 60;  chi_B = +1 on 7, 13, 17, 23 and -1 on 37, 43, 47, 53"""
    A = B = mpc(0)
    for n in range(1, nmax):
        m = n % 60
        if m in (1, 11, 19, 29): A += q**((n*n - 1)//120)
        elif m in (31, 41, 49, 59): A -= q**((n*n - 1)//120)
        elif m in (7, 13, 17, 23): B += q**((n*n - 49)//120)
        elif m in (37, 43, 47, 53): B -= q**((n*n - 49)//120)
    return A, B

def psi_formula(x):
    """(psi_1, psi_0) from the formula of Theorem Z at a = 1 and a = 1 + x (z = 1, q; T = 1/p):
         psi_1 = -i P [J(1/b) - I(0) f0 - I(1/b) f1/p],   psi_0 = q^(1/2) (-i P) [J(b + 1/b) - I(b) f0 - I(b + 1/b) f1/p],
       J the kernel integral of the type y = -q, the state integrals I at their closed values (Proposition M of v24).
       Im x > 0: f0 = phi_0(-p), f1 = phi_1(-p), and the result is psi_1(q), psi_0(q).
       Im x < 0: f0, f1 are the other sides  A(1/p)/2,  -B(1/p)/2;  this defines the other side of psi_1, psi_0."""
    Phi = _phi(x); b = sqrt(x)
    d = min(mpf(2)/5, (pi/2 - abs(arg(b)))/2); e = exp(-I*d); pts = _pts(10 if d >= mpf(2)/5 else 16)
    def J(v):
        f = lambda s: exp(-pi*I*s*s + 2*pi*v*s)/(Phi(s)*(1 + exp(2*pi*s/b)))
        return quad(lambda t: f(t*e)*e, pts)
    qq = lambda al: exp(2*pi*I*x*al); pp = lambda al: exp(-pi*I*al/x)
    eps = exp(-I*pi/4); c5 = 2/sqrt(5); s1 = sin(pi/5); s2 = sin(2*pi/5)
    I0 = eps*c5*s2*qq(-mpf(1)/60)*pp(mpf(1)/30); I1 = eps*c5*s1*qq(-mpf(1)/60)*pp(mpf(19)/30)
    Ib = eps*c5*s1*qq(-mpf(19)/60)*pp(mpf(1)/30); Ib1 = -eps*c5*s2*qq(-mpf(19)/60)*pp(mpf(19)/30)
    P = qq(-mpf(1)/6)*pp(-mpf(1)/24)/(sqrt(2)*b); p = pp(1)
    if x.imag > 0: f0, f1 = phis(-p)
    else:
        A, B = LZ(1/p); f0, f1 = A/2, -B/2
    psi1 = -I*P*(J(1/b) - I0*f0 - I1*f1/p)
    psi0 = qq(mpf(1)/2)*(-I*P)*(J((1 + x)/b) - Ib*f0 - Ib1*f1/p)
    return psi1, psi0

def phis(r):
    """phi_0(r) = sum r^(n^2) (-r; r^2)_n,  phi_1(r) = sum r^((n+1)^2) (-r; r^2)_n"""
    p0 = p1 = mpc(0); po = mpc(1); n = 0
    while abs(r)**(n*n) > mpf(10)**(-mp.dps - 8):
        p0 += r**(n*n)*po; p1 += r**((n + 1)**2)*po; po *= 1 + r**(2*n + 1); n += 1
    return p0, p1

def psis(q):
    """psi_1(q) = sum q^(n(n+1)/2) (-q; q)_n,  psi_0(q) = sum q^((n+1)(n+2)/2) (-q; q)_n"""
    a1 = a0 = mpc(0); po = mpc(1); n = 0
    while abs(q)**(n*(n + 1)//2) > mpf(10)**(-mp.dps - 8):
        a1 += q**(n*(n + 1)//2)*po; a0 += q**((n + 1)*(n + 2)//2)*po; po *= 1 + q**(n + 1); n += 1
    return a1, a0
