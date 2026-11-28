# Independent check of addenda v34, v35, v36 (Claude Opus, own code: Phi_b by its product formula, the kernel integral J(v; w) and I(v)
# on own lines chosen by heights, own frames, R, K, Delta_y, A_lat from their definitions, own series, own Mordell integral).
import mpmath as mp
mp.mp.dps = 20
E = mp.expjpi
def pinf(a, q):
    s = mp.mpc(1); k = 0
    while True:
        f = a*q**k; s *= 1 + f
        if abs(f) < mp.mpf(10)**(-mp.mp.dps-4): return s
        k += 1
def poch(a, q, n):                                   # (a; q)_n for n >= 0
    r = mp.mpc(1)
    for j in range(n): r *= 1 - a*q**j
    return r
def FF(z, y, q, N=120): return mp.fsum(z**n*q**(n*(n+1)/mp.mpf(2))*poch(y, q, n) for n in range(N)) if False else _FF(z, y, q, N)
def _FF(z, y, q, N):                                 # sum z^n q^{n(n+1)/2} (y;q)_n, recursively
    s = mp.mpc(0); t = mp.mpc(1)
    for n in range(N):
        s += t; t *= z*q**(n+1)*(1 - y*q**n)
        if abs(t) < mp.mpf(10)**(-mp.mp.dps-4) and n > 5: break
    return s
class Pt:
    def __init__(s, a, c0, x):
        s.a, s.c0, s.x = mp.mpc(a), mp.mpc(c0), mp.mpc(x)
        x = s.x; s.b = mp.sqrt(x); s.q = E(2*x); s.p = E(-1/x)
        s.z = E(2*s.a); s.y = -s.q*E(2*s.c0); s.kap = s.c0 + x/2; s.a1 = s.a - s.c0
        s.wt = E(2*s.c0/x); s.T = E((2*s.a - 1)/x)
def Phi(P, sv):
    return pinf(E(P.x)*mp.exp(2*mp.pi*P.b*sv), P.q)/pinf(P.p*mp.exp(2*mp.pi*sv/P.b), P.p**2)
def line(P, k):
    """largest delta in 0.45..0.1 with an admissible window for strip k; returns (delta, h0)"""
    beta = mp.arg(P.b)
    for d in [mp.mpf(v)/100 for v in range(45, 9, -5)]:
        if d >= mp.pi/2 - abs(beta) - 0.05: continue
        h = lambda sv: mp.im(sv*mp.expj(d))
        sk = lambda n: 1j*(P.kap + n*P.x)/P.b
        lo = max(h(sk(k - 1)), h(-1j*(P.b + 1/P.b)/2)); hi = h(sk(k))
        if hi - lo > 0.15: return d, (lo + hi)/2
    return None
def integ(P, v, k=0, kern=True):
    d, h0 = line(P, k); e = mp.expj(-d)
    def f(r):
        sv = e*(1j*h0 + r)
        val = mp.exp(-mp.pi*1j*sv**2 + 2*mp.pi*v*sv)/Phi(P, sv)
        if kern: val /= 1 + mp.exp(2*mp.pi*sv/P.b)/P.wt
        return val*e
    return mp.quad(f, mp.linspace(-10, 10, 41))
def nu(P, a=None):
    a = P.a if a is None else a
    return 1j*Phi(P, 1j*P.kap/P.b)*E(-a)*E(P.c0**2/P.x - 2*a*P.c0/P.x)/(P.b*E(P.x/4))
def rhsY(P, k=0):
    v = P.a1/P.b; T, wt, p = P.T, P.wt, P.p
    return nu(P)*(integ(P, v, k) - wt*integ(P, (P.a1 - 1)/P.b, k, False)*FF(-T, wt*p, p**2) + wt*p*T*integ(P, v, k, False)*FF(-p**2*T, wt*p, p**2))
def lhsY(P, k=0):
    if k >= 0:
        s = mp.mpc(0)
        for n in range(k, 140):
            t = P.z**n*P.q**(n*(n+1)/mp.mpf(2))*poch(P.y, P.q, n)
            s += t
        return s
    full = FF(P.z, P.y, P.q)             # k < 0: add the terms n = k..-1 with (y;q)_n = 1/((yq^n;q)_{-n})
    return full + mp.fsum(P.z**n*P.q**(n*(n+1)/mp.mpf(2))/poch(P.y*P.q**n, P.q, -n) for n in range(k, 0))
def H(v, x, N=90):
    q = E(2*x); q14 = E(x/2); s = 0; qm = mp.mpc(1)
    for m in range(N):
        if m: qm *= 1 - q**m
        s += v**m*q14**(m*m)/qm
    return s
def frame(P):
    x = P.x; z1 = E(P.a1); mu = E(-2*P.c0)*E(-3*x/2)/z1; qh = E(x)
    return mp.matrix([[1, FF(P.z, P.y, P.q), FF(P.z*P.q, P.y, P.q)], [0, H(z1, x), mu*H(z1*qh, x)], [0, H(-z1, x), -mu*H(-z1*qh, x)]])
def Smap(P): return Pt((P.a - 0.5)/P.x + 0.5, (P.c0 + 0.5)/P.x + 0.5, -1/P.x)
def Stil(P): return Pt((P.a - 0.5)/P.x + 0.5, (P.c0 + 0.5)/P.x - 0.5, -1/P.x)
def Tmap(P): return Pt(P.a, P.c0, P.x + 1)
def rho(P): return Pt(-mp.conj(P.a), -mp.conj(P.c0), -mp.conj(P.x))
def Sy(P):
    nu0 = nu(P); nu1 = nu(P, P.a + P.x)
    col = lambda nv, A1: (nv*integ(P, A1/P.b), nv*integ(P, A1/P.b, 0, False), nv*integ(P, (A1 - 1)/P.b, 0, False))
    j0, i0, k0 = col(nu0, P.a1); j1, i1, k1 = col(nu1, P.a1 + P.x)
    return mp.matrix([[1, j0, j1], [0, i0, i1], [0, k0, k1]])
def Rm(P): return mp.matrix([[1, 0, 0], [0, 0, -P.wt], [0, P.wt*P.p*P.T, 0]])
def Km(P):
    k = -1/(2*P.wt*E(-1/(2*P.x))*E(P.a1/P.x)); return mp.matrix([[1, 0, 0], [0, k, -k], [0, k, k]])
def Dy(P):
    c = 1/mp.sqrt(2)*E(-mp.mpf(1)/4)*E(-P.x/12)*E(-1/(12*P.x)); d = nu(P)*c*E(-P.a1**2/(2*P.x)); return mp.diag([1, d, d])
def Alat(P):
    qy = P.q/P.y; r = qy - 1
    return mp.matrix([[1, qy, qy**2], [0, -r, -r*qy], [0, r*P.z*P.q, r*(P.z*P.q**2/P.y - 1)]])
def Llat(P):
    r = P.q/P.y - 1; return mp.matrix([[1, 0, 0], [0, 0, -1/r], [0, -1/r, 0]])
mx = lambda M: max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))
pts = [Pt(0.25, 0.05+0.02j, 0.3+0.2j), Pt(0.3+0.1j, -0.08+0.03j, 0.45+0.3j), Pt(0.4, 0.1-0.1j, -0.3+0.7j),
       Pt(0.3, -0.35-0.25j, 0.7+0.5j),                          # y = q^(1/2)-type region: kappa = 0.5 - ... check below
       Pt(0.6, -1.2+0.3j - (0.25+0.2j), 0.5+0.4j)]              # kappa = -1.2 + 0.3i: inside the sector for k = 0
print('(1) Theorem Y (k = 0) and Theorem Y\' (tails k = 1, 2, -1; the sector point)')
for P in pts:
    for k in ((0,) if P is not pts[4] else (0, 1, 2)) + ((1, -1) if P is pts[0] else ()):
        if line(P, k) is None: print(f'   x = {mp.nstr(P.x,3)}, a = {mp.nstr(P.a,3)}, kappa = {mp.nstr(P.kap,3)}, k = {k}: no admissible line'); continue
        print(f'   x = {mp.nstr(P.x,3)}, a = {mp.nstr(P.a,3)}, kappa = {mp.nstr(P.kap,3)}, k = {k}: {mp.nstr(abs(lhsY(P, k) - rhsY(P, k)),2)}  (|lhs| {mp.nstr(abs(lhsY(P, k)),3)})', flush=True)
print('(2) Theorem 26 (S), (T); the dual point; group relations')
for P in pts[:3] + [Pt(0.3, -0.15, 0.3+0.2j)]:
    SP = Smap(P)
    r = Km(P)*frame(SP)*Rm(P)*Sy(P) - Dy(P)*frame(P)
    dual = max(abs(SP.z + P.T), abs(SP.y - P.wt*P.p), abs(SP.q - P.p**2))
    print(f'   x = {mp.nstr(P.x,3)}, a = {mp.nstr(P.a,3)}, kappa = {mp.nstr(P.kap,3)}: (S) {mp.nstr(mx(r),2)} (|J| {mp.nstr(mx(frame(P)),3)});  dual point {mp.nstr(dual,2)}', flush=True)
CT = mp.matrix([[1, 0, 0], [0, (1+1j)/2, (1-1j)/2], [0, (1-1j)/2, (1+1j)/2]])
P = pts[0]; print(f'   (T): {mp.nstr(mx(frame(Tmap(P)) - CT*frame(P)),2)}')
S2 = Smap(Smap(P)); print(f'   S^2: |z - 1/z| {mp.nstr(abs(S2.z - 1/P.z),2)}, |y - q/y| {mp.nstr(abs(S2.y - P.q/P.y),2)}, |x - x| {mp.nstr(abs(S2.x - P.x),2)}')
Q = P
for _ in range(3): Q = Smap(Tmap(Q))
print(f'   (S T)^3: |x\' - x| {mp.nstr(abs(Q.x - P.x),2)}, |z\' - 1/z| {mp.nstr(abs(Q.z - 1/P.z),2)}, |y\' - 1/y| {mp.nstr(abs(Q.y - 1/P.y),2)}')
print('(3) v35: the frame under the lattice shift (all rows); the scalar identity; Theorem 27')
for P in [Pt(0.25, -0.15, 0.3+0.2j), Pt(0.25, 0, 0.3+0.2j), Pt(0.6-0.1j, 0.2+0.3j - (0.25+0.2j), 0.5+0.4j), Pt(0.4, -0.15+0.35j - (-0.15+0.35j), -0.3+0.7j)]:
    Qp = Pt(P.a + P.x - 1, P.c0 - P.x, P.x)
    lat = mx(frame(Qp) - Llat(P)*frame(P)*Alat(P))
    Q2 = rho(Stil(P)); kP = Km(P)[1, 1]; kQ = Km(Q2)[1, 1]
    sc = abs(Dy(P)[1, 1]*mp.conj(Dy(Q2)[1, 1])/(2*kP*mp.conj(kQ)) - 1/(1 - P.q/P.y))
    W = Rm(P)*Sy(P); Wc = (Rm(Q2)*Sy(Q2)).apply(mp.conj)
    print(f'   x = {mp.nstr(P.x,3)}, a = {mp.nstr(P.a,3)}, kappa = {mp.nstr(P.kap,3)}, kappa(Q\') = {mp.nstr(Q2.kap,3)}: lattice {mp.nstr(lat,2)};  scalar {mp.nstr(sc,2)};  Theorem 27 {mp.nstr(mx(Wc*W*Alat(P) - mp.eye(3)),2)}  (|W| {mp.nstr(mx(W),3)}, |W(Q\')| {mp.nstr(mx(Wc),3)})', flush=True)
print('(4) v36, Theorem 28: N(tau) := Phi~(tau) - (-i tau)^(-1/2) S Phi~(-1/tau) from the series, against (i) the kernel integrals and (ii) the Mordell form')
s1, s2 = mp.sin(mp.pi/5), mp.sin(2*mp.pi/5); Sm = 2/mp.sqrt(5)*mp.matrix([[s2, s1], [s1, -s2]])
def phis(tau):
    r = E(tau); f0 = mp.fsum(r**(n*n)*poch(-r, r*r, n) for n in range(60)); f1 = mp.fsum(r**((n+1)**2)*poch(-r, r*r, n) for n in range(60))
    return mp.matrix([E(-tau/120)*f0, E(-49*tau/120)*f1])
def Lmord(rr, al):
    return mp.quad(lambda u: mp.exp(-3*al*u*u/2)*(mp.cosh((3*rr - 2)*al*u) + mp.cosh((3*rr - 1)*al*u))/mp.cosh(3*al*u/2), [0, 1, 3, 8, mp.inf])
for tau in (mp.mpc(0.3, 0.8), mp.mpc(-0.4, 0.6), mp.mpc(0, 1), mp.mpc(0.2, 0.35)):
    N = phis(tau) - (-1j*tau)**mp.mpf(-0.5)*Sm*phis(-1/tau)
    P = Pt(1 - tau/2, -tau/2, tau); P2 = Pt(1 + tau/2, -tau/2, tau)        # kappa = 0, y = -r, wt = -1
    q, p, b = P.q, P.p, P.b
    Ni = mp.matrix([(1j/b)*q**(mp.mpf(1)/60)*p**0*E(1/(24*tau))*integ(P, 1/b), (1j/b)*E(2*tau*19/60)*E(1/(24*tau))*integ(P2, b + 1/b)])
    t = 2j*mp.pi/(tau - 1); D = mp.diag([E(-mp.mpf(22)/60), E(mp.mpf(2)/60)]); D1 = mp.diag([E(mp.mpf(1)/120), E(mp.mpf(49)/120)])
    Lv = lambda al: mp.matrix([Lmord(mp.mpf(2)/5, al), Lmord(mp.mpf(1)/5, al)])
    Nm = (mp.sqrt(15)*t/mp.pi)*Sm*D1*Sm*(E(mp.mpf(1)/4)*D*Lv(10*t) - 1j*(-1j*tau)**mp.mpf(0.5)*Lv(10*tau*t))
    print(f'   tau = {mp.nstr(tau,3)}: N = ({mp.nstr(N[0],10)}, {mp.nstr(N[1],10)});  |N - kernel form| = {mp.nstr(mx(N - Ni),2)};  |N - Mordell form| = {mp.nstr(mx(N - Nm),2)}', flush=True)
print(f'   matrix identity: max|D1 S D S D1 - e^(-pi i/4) S| = {mp.nstr(mx(D1*Sm*D*Sm*D1 - E(-mp.mpf(1)/4)*Sm),2)}')
