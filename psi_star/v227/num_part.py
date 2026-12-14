import mpmath as mp
mp.mp.dps = 25
pi = mp.pi; I = mp.mpc(0, 1)
V = mp.clsin(2, pi/3)
def qprod(a, q):
    r = mp.mpc(1); x = mp.mpc(a); k = 0
    while True:
        r *= 1 - x; x *= q; k += 1
        if abs(x) < mp.mpf(10)**(-mp.mp.dps - 5): return r
def Gs(s, tau):
    q = mp.exp(-tau); tot = mp.mpc(1); t = mp.mpc(1); m = 0; peak = 1
    while True:
        m += 1; t *= s*q**m/(1 - q**(2*m)); tot += t; peak = max(peak, abs(t))
        if m > 20 and abs(t) < peak*mp.mpf(10)**(-mp.mp.dps - 5): return tot
def parts(p, N=80):
    e1 = o1 = e2 = o2 = mp.mpc(0); poch = mp.mpc(1)
    for n in range(N):
        if n: poch *= 1 - p**(2*n)
        t1 = I**n*p**(n*(n + 1)//2)/poch; t2 = I**n*p**(n*(n + 3)//2)/poch
        if n % 2 == 0: e1 += t1; e2 += t2
        else: o1 += t1; o2 += t2
    return e1, o1, e2, o2
class Pt:
    def __init__(self, r, phi_deg):
        self.phi = mp.radians(phi_deg); self.tau = tau = r*mp.expj(self.phi); self.t = mp.re(tau)
        self.Q = mp.exp(-2*tau); self.p = mp.exp(-pi**2/tau); self.c0 = (2*pi*tau)**mp.mpf(-0.5)*mp.exp(tau/8)
    def frak_i(self, u):
        uh = u + pi/2; z = mp.exp(I*uh)
        return mp.exp(-u*u/(2*self.tau))*mp.exp(I*u/2)/qprod(z, self.Q)
    def zt0(self, u): return mp.exp(-pi*(u + pi/2)/self.tau)
    def M(self, u): return self.frak_i(u)*qprod(self.zt0(u), self.p**2)
    def N(self, u): return self.M(u)/self.zt0(u)
    def H(self, f, L=None):                 # integral over H: u = x + i t/2
        L = L or 12*mp.sqrt(abs(self.tau))*4
        return mp.quad(lambda x: f(x + I*self.t/2), mp.linspace(-L, L, 41))
    def Lp(self, f, L=14):                  # integral over L': uh = 5pi/3 + lambda e^{i phi}
        d = mp.expj(self.phi)
        return mp.quad(lambda l: f(5*pi/3 - pi/2 + l*d)*d, mp.linspace(-L, L, 2*int(L) + 1))
    def series(self):
        tau = self.tau; gi, gm = Gs(I, tau), Gs(-I, tau); e1, o1, e2, o2 = parts(self.p)
        return gi, gm, e1, o1, e2, o2, e2*gi + o2*gm, o1*gi + e1*gm
def Li2c(uh):                               # the continuation of Lemma P289 (b)
    z = mp.exp(I*uh)
    if mp.im(uh) >= 0: return mp.polylog(2, z), (1 - z)**mp.mpf(-0.5)
    zi = mp.exp(-I*uh)
    return -mp.polylog(2, zi) - pi**2/6 + (uh - pi)**2/2, mp.exp(-I*(uh - pi)/2)*(1 - zi)**mp.mpf(-0.5)
def Psi(u):
    uh = u + pi/2; L2, _ = Li2c(uh); return -u*u/2 + L2/2 + pi*uh
