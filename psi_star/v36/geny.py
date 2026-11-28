"""Addendum v34: the family FF(z, y; q) = sum_n z^n q^(n(n+1)/2) (y;q)_n with a free second argument.
   Point P = (a, c0, x):  z = e^(2 pi i a),  y = -q e^(2 pi i c0),  a1 = a - c0,  wt = e^(2 pi i c0/x),  T = e^(pi i (2a-1)/x),  kappa = c0 + x/2.
   Kernel integral  J(v; w) = int_L e^(-pi i s^2 + 2 pi v s)/(Phi_b(s) (1 + e^(2 pi s/b)/w)) ds   (w = 1: the J of v12).
   nu(a) = i Phi_b(i kappa/b) e^(-pi i a) e^(pi i c0^2/x - 2 pi i a c0/x)/(b q^(1/8)),   Phi_b(i kappa/b) = (y;q)_inf/(p wt; p^2)_inf.
   S . P = ((a - 1/2)/x + 1/2, (c0 + 1/2)/x + 1/2, -1/x):  z -> -T,  y -> wt p,  q -> p^2."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, qp, quad, nstr, matrix
from common import Setup, I
from a1_formula import Hfun


def FF(z, y, q, tiny=None):
    tiny = tiny or mpf(10)**(-mp.dps - 10)
    s = mpc(0); term = mpc(1); n = 0
    while True:
        s += term
        term *= z*q**(n + 1)*(1 - y*q**n); n += 1
        if abs(term) < tiny and abs(q)**(n*(n + 1)//2)*abs(z)**n < tiny and n > 5: break
    return s


def Jw(S, v, w, **kw):
    b = S.b
    return S.line(lambda s: exp(-pi*I*s*s + 2*pi*v*s)/(S.Phi(s)*(1 + exp(2*pi*s/b)/w)), **kw)


class Pt:
    """all the variables of a point P = (a, c0, x), Im x > 0"""
    def __init__(self, a, c0, x):
        self.a = a = mpc(a); self.c0 = c0 = mpc(c0); self.x = x = mpc(x)
        self.S = S = Setup(x); self.b = S.b; self.q = S.q; self.p = S.p
        self.z = exp(2*pi*I*a); self.y = -S.q*exp(2*pi*I*c0); self.a1 = a - c0
        self.wt = exp(2*pi*I*c0/x); self.T = exp(pi*I*(2*a - 1)/x)
        self.zeta1 = exp(pi*I*self.a1); self.zt1 = exp(pi*I*self.a1/x)

    def nu(self, a=None):
        a = self.a if a is None else a
        S = self.S; c0 = self.c0; x = self.x
        return I*qp(self.y, self.q)/qp(self.p*self.wt, self.p**2)*exp(-pi*I*a + pi*I*c0*c0/x - 2*pi*I*a*c0/x)/(self.b*S.qpow(mpf(1)/8))

    def image(self):
        return Pt((self.a - mpf(1)/2)/self.x + mpf(1)/2, (self.c0 + mpf(1)/2)/self.x + mpf(1)/2, -1/self.x)


def frame(P):
    """J(P): rows (1, FF(z,y), FF(zq,y)), (0, H(zeta1), mu H(zeta1 q^(1/2))), (0, H(-zeta1), -mu H(-zeta1 q^(1/2))),  mu = e^(-2 pi i c0) q^(-3/4)/zeta1"""
    S = P.S; q = P.q; qh = S.qpow(mpf(1)/2); q4 = S.qpow(mpf(1)/4)
    H = lambda v: Hfun(v, q, q4)
    mu = exp(-2*pi*I*P.c0)*S.qpow(-mpf(3)/4)/P.zeta1
    return matrix([[1, FF(P.z, P.y, q), FF(P.z*q, P.y, q)],
                   [0, H(P.zeta1), mu*H(P.zeta1*qh)],
                   [0, H(-P.zeta1), -mu*H(-P.zeta1*qh)]])


def Smat(P, **kw):
    """S_y(P) by quadrature: rows nu (J(a1/b; wt), I(a1/b), I((a1-1)/b)) at a and a + x"""
    S = P.S; b = P.b
    if "delta" not in kw:
        kw["delta"] = best_delta(P)
        if kw["delta"] < mpf(2)/5: kw.setdefault("Lmax", 16)
    def col(a):
        a1 = a - P.c0; n = P.nu(a)
        return n*Jw(S, a1/b, P.wt, **kw), n*S.Iu(a1/b, **kw), n*S.Iu((a1 - 1)/b, **kw)
    c0 = col(P.a); c1 = col(P.a + P.x)
    return matrix([[1, c0[0], c1[0]], [0, c0[1], c1[1]], [0, c0[2], c1[2]]])


def margin(P, delta):
    """half the gap between the kernel poles k = -1 and k = 0, minus the offset of the line: positive iff L = e^(-i delta) R passes between them"""
    from mpmath import arg, cos, re
    beta = arg(P.b)
    return abs(P.x)*cos(beta + delta)/2 - abs(re(P.c0*exp(I*(delta - beta))))


def best_delta(P):
    """the largest of the angles 0.4, 0.35, ..., 0.1 that is admissible (|arg b| + delta < 90 degrees) with a clear margin; a small angle means slow Gaussian decay"""
    from mpmath import arg
    top = pi/2 - abs(arg(P.b))
    cands = [mpf(k)/20 for k in range(8, 1, -1) if mpf(k)/20 < top - mpf(1)/20]
    good = [d for d in cands if margin(P, d) > abs(P.x)/20]
    d = good[0] if good else max(cands, key=lambda t: margin(P, t))
    assert margin(P, d) > 0, "no admissible line for this point"
    return d


def Rmat(P):
    return matrix([[1, 0, 0], [0, 0, -P.wt], [0, P.wt*P.p*P.T, 0]])


def Kmat(P):
    k = -1/(2*P.wt*P.S.ppow(mpf(1)/2)*P.zt1)
    return matrix([[1, 0, 0], [0, k, -k], [0, k, k]])


def Deltay(P):
    S = P.S; x = P.x
    c = exp(-I*pi/4)*S.qpow(-mpf(1)/24)*S.ppow(mpf(1)/12)/sqrt(2)
    d = P.nu()*c*exp(-pi*I*P.a1**2/(2*x))
    return matrix([[1, 0, 0], [0, d, 0], [0, 0, d]])


def mnorm(A):
    return max(abs(A[i, j]) for i in range(A.rows) for j in range(A.cols))
