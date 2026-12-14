"""Own code (Claude Opus, 14 Dec 2026) for the independent checks of v80, v86, v87, v88: the integrals I, J0 below the axis by
direct quadrature, the q-Borel sums of (E_{B,s}), the Appell-Lerch sums, the three solutions of v86, the flat solutions.
Nothing from psi_star/v55, v56, v80-v90 or the stress-test scripts; the quadrature follows my own psi_star/v56/check_v55_56.py.
  1/Phi_b(b s) = (-Q^{1/2} e^{2 pi x s}; Q)_inf / (-P e^{2 pi s}; P^2)_inf  (v55 section 1, Im x < 0),
  lines s = i eta + t sigma e^{i rot}, sigma = -i/(2x), t in [-L, L] (the integrand decays like a Gaussian in t; L = 12 is checked
  against L = 8 in check_v88.py); the height of i eta is eta.
  I(v) = b int e^{-pi i x s^2 + 2 pi v s}/Phi_b(b s) ds,  J0(v; wt) = the same with 1/(1 + e^{2 pi s}/wt), on a line between the
  kernel poles s_{-1} and s_0 (heights khat - 1, khat) and above the poles of 1/Phi_b (height -1/2)."""
import mpmath as mp
mp.mp.dps = 22
pi = mp.pi
def qp(a, q, n=None):
    r = mp.mpc(1); x = mp.mpc(a); k = 0
    while (n is None and (abs(x) > mp.mpf(10)**-(mp.mp.dps + 5) or k < 3)) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
# ---------- q-Borel sums of F(z) = 1 + (z/B) F(z/B) + s (z/B^2) F(z/B^2) (Theorem 78 of v81) ----------
_pc = {}
def phi(xi, B, s, J=70):
    key = (B, s, mp.mp.dps)
    if key not in _pc:
        cs = []; pj = mp.mpc(1)
        for j in range(J):
            if j: pj *= 1 - B**j
            cs.append(B**(j*(j + 1)//2)*s**j/pj)
        _pc[key] = (cs, qp(-s, B))
    cs, den = _pc[key]
    return -mp.fsum(c/(1 - xi*B**(j - 1)) for j, c in enumerate(cs))/den
def th1(w, B): return (B/w)*jj(-w/B, B)
def gsum(z, B, s, nu, N=45): return mp.fsum(phi(nu*B**(-n), B, s)/th1(nu*B**(-n)*z, B) for n in range(-N, N + 1))/z
def rho(y, B, s, J=70):
    out = mp.mpc(0); pj = mp.mpc(1)
    for j in range(J):
        if j: pj *= 1 - B**j
        out += s**j*B**(j*j)*y**j/pj
    return out
def flat(z, B, s): return rho(1/z, B, s)/jj(-z, B)          # n(z) = rho_s(1/z)/j(-z; B)
# ---------- a point (x, c0) below the axis ----------
class Pt:
    def __init__(self, x, c0, L=12):
        self.x = x = mp.mpc(x); self.c0 = mp.mpc(c0); self.L = L
        self.b = mp.sqrt(x); self.Q = mp.exp(-2j*pi*x); self.P = mp.exp(1j*pi/x)
        self.E = mp.exp(2j*pi*self.c0); self.wt = mp.exp(2j*pi*self.c0/x)
        self.kap = self.c0 + x/2; self.kh = mp.im(self.kap)/mp.im(x)
        self.sig = -1j/(2*x)
        self.eta = (max(mp.mpf(-0.5), self.kh - 1) + self.kh)/2
    def invPhi(self, s):
        return qp(-mp.exp(-1j*pi*self.x)*mp.exp(2*pi*self.x*s), self.Q)/qp(-self.P*mp.exp(2*pi*s), self.P**2)
    def integ(self, v, kernel, eta=None, rot=0, wt=None):
        eta = self.eta if eta is None else eta; wt = self.wt if wt is None else wt
        d = self.sig*mp.expj(rot)
        def f(t):
            s = 1j*eta + t*d
            val = mp.exp(-1j*pi*self.x*s*s + 2*pi*v*s)*self.invPhi(s)
            if kernel: val /= 1 + mp.exp(2*pi*s)/wt
            return val*d
        return self.b*mp.quad(f, mp.linspace(-self.L, self.L, 2*self.L + 1))
    def I(self, a1, **kw): return self.integ(a1, False, **kw)          # I(a1/b): the argument is passed as a1 = v*b
    def J0(self, a1, **kw): return self.integ(a1, True, **kw)
    def Phib(self): return qp(self.P*self.wt, self.P**2)/qp(-self.E, self.Q)
    def nu_y(self, a):
        x, c0 = self.x, self.c0
        return 1j*self.Phib()*mp.exp(-1j*pi*a + 1j*pi*c0**2/x - 2j*pi*a*c0/x)/(self.b*mp.exp(1j*pi*x/4))
    def T(self, a): return mp.exp(1j*pi*(2*a - 1)/self.x)
    def j0i0i1(self, a, **kw):
        a1 = a - self.c0; T = self.T(a); nu = self.nu_y(a)
        return nu*self.J0(a1, **kw), -nu*self.wt*self.I(a1 - 1, **kw), nu*self.wt*T/self.P*self.I(a1, **kw)
    def Phi(self, a, g, parts=None):
        j0, i0, i1 = parts or self.j0i0i1(a); T = self.T(a)
        return j0 + i0*g(-T) + i1*g(-T/self.P**2)
    def left(self, z, mu): return gsum(z, self.Q, self.E, mu)                 # f_mu, the member (Q, E)
    def dual(self, w, nu): return gsum(w, self.P**2, -self.wt*self.P, nu)     # g_nu, the member (P^2, -wt P)
# ---------- v86: Appell-Lerch sums and the three solutions at the nome Q = e^{-2 pi i x} ----------
def mAL(xx, B, d, R=40):
    return mp.fsum((-1)**r*B**(r*(r - 1)//2)*d**r/(1 - B**(r - 1)*xx*d) for r in range(-R, R + 1))/jj(d, B)
class Side:
    def __init__(self, x=None, N=60, logQ=None, R=40):
        self.lQ = -2j*pi*mp.mpc(x) if logQ is None else mp.mpc(logQ)     # all fractional powers from log Q
        self.N = N; self.R = R
        self.Qp = lambda e: mp.exp(self.lQ*e)
        self.Q = Q = self.Qp(1)
        self.poch = [mp.mpc(1)]
        for n in range(1, N + 2): self.poch.append(self.poch[-1]*(1 - Q**n))
        self.Qinf = qp(Q, Q)
        terms = [(-1)**j*self.Qp(mp.mpf(j*(j + 1))/2)/self.poch[j] for j in range(N + 1)]
        self.t = [mp.fsum(terms[n + 1:]) for n in range(N)]
    def Hi(self, ze): return mp.fsum((-ze)**n*self.Qp(mp.mpf(n*n + 2*n)/4)/self.poch[n] for n in range(self.N))
    def Tt(self, ze): return mp.fsum(ze**n*self.Qp(-mp.mpf(n*(n + 2))/4)*self.t[n] for n in range(self.N))
    def Th(self, ze, d): return mAL(-ze*self.Qp(-mp.mpf(1)/4), self.Qp(mp.mpf(1)/2), d, self.R)
    def Tthat(self, ze, d): return self.Qinf*self.Th(ze, d) - self.Tt(ze)
    def Gd(self, z, d):
        ze = mp.sqrt(-z)
        return (self.Hi(-ze)*self.Tthat(ze, d) + self.Hi(ze)*self.Tthat(-ze, d))/2
    def sets(self):
        q4 = self.Qp(mp.mpf(1)/4)
        return {1: (mp.mpc(0, 1), mp.mpc(0, -1)), 2: (mp.mpc(-1),), 3: (1j*q4, -1j/q4)}
    def G(self, z, k): S = self.sets()[k]; return mp.fsum(self.Gd(z, d) for d in S)/len(S)
def rel(u, v): return abs(u - v)/max(abs(u), abs(v), mp.mpf(10)**-30)
