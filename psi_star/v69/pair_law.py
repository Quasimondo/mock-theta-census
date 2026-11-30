"""Addendum v69: the law of the pair (phi_0, phi_1) on the theta group (2x2 matrix): all solutions (Theorem 57), the one of slowest growth (Theorem 58).
Notation: Im tau > 0, r = e^(pi i tau), q = r^2; S = (2/sqrt5) [s2, s1; s1, -s2], s_j = sin(j pi/5);
   gg = q^(-1/60) G(q), hh = q^(11/60) H(q) (Rogers-Ramanujan);  gt = (hh, -gg);  D = (1/(2 pi i)) d/dtau;
   alpha = theta3 chi0 f^9,  beta = theta3^(-3) f^9  (Weber f; chi0 = (f1^8 - f2^8)/f^8);  Z = f^(-24);
   v0 = alpha gt,  v1 = beta D gt,  u = v0 + 60 v1,  ut = -v0/2 + 60 v1.
 Checks (30 digits):
   Rogers-Ramanujan:    (gg, hh)(-1/tau) = S (gg, hh)(tau);   gg D hh - hh D gg = eta^4/5
   homogeneous law:     v(tau) = (-i tau)^(-1/2) S v(-1/tau)  for v = v0, v1, u, Z ut
   shapes:              r^(1/120) u_1 -> 12,  r^(-71/120) u_2 -> finite;  the same for Z ut
   determinant:         det(v0, v1) = theta3^(-2) chi0 f^18 eta^4/5
   at the cusp 1:       u ~ khat N (-18 qw^(11/60), -6 qw^(-1/60)),  ut ~ khat N (-24 qw^(11/60), 0),  khat = e^(-3 pi i/8) (-i w)^(1/2) sqrt2, N = -T S
   bounds:              phi_0(|r|), phi_1(|r|) <= (1 + sqrt(pi/eps)) exp((log 2)^2/(4 eps))
   the law of Theorem 28 for Phi + E1(Z) u + E2(Z) Z ut:  the homogeneous part
Usage: python3 pair_law.py"""
from mpmath import mp, mpf, mpc, qp, exp, pi, sqrt, nstr, log, sin, matrix, diff
mp.dps = 30
I = mpc(0, 1)
ns = lambda x: nstr(abs(x), 3)
s1, s2 = sin(pi/5), sin(2*pi/5)
S = matrix([[s2, s1], [s1, -s2]])*2/sqrt(5)
def Gs(q): return 1/(qp(q, q**5)*qp(q**4, q**5))
def Hs(q): return 1/(qp(q**2, q**5)*qp(q**3, q**5))
def gg(t): return exp(-2*I*pi*t/60)*Gs(exp(2*I*pi*t))
def hh(t): return exp(2*I*pi*t*11/60)*Hs(exp(2*I*pi*t))
def gt(t): return matrix([hh(t), -gg(t)])
def Dgt(t): return matrix([diff(hh, t), -diff(gg, t)])/(2*I*pi)
def phi(r):
    N = int(4 + sqrt(mp.dps*2.4/abs(log(abs(r)))))
    return 1 + 2*sum(r**(n*n) for n in range(1, N))
def logf(t):
    r = exp(I*pi*t); N = int(10 + mp.dps*2.4/abs(log(abs(r))))
    return -I*pi*t/24 + sum(mp.log1p(r**(2*n + 1)) for n in range(N))
def weber(t):
    r = exp(I*pi*t)
    return exp(-I*pi*t/24)*qp(-r, r*r), exp(-I*pi*t/24)*qp(r, r*r), sqrt(2)*exp(I*pi*t/12)*qp(-r*r, r*r)
def chi0(t):
    f, f1, f2 = weber(t); return (f1**8 - f2**8)/f**8
def eta(t): return exp(2*I*pi*t/24)*qp(exp(2*I*pi*t), exp(2*I*pi*t))
def alpha(t): return phi(exp(I*pi*t))*chi0(t)*exp(9*logf(t))
def beta(t): return phi(exp(I*pi*t))**(-3)*exp(9*logf(t))
def Zf(t): return exp(-24*logf(t))
def v0(t): return alpha(t)*gt(t)
def v1(t): return beta(t)*Dgt(t)
def u(t): return v0(t) + 60*v1(t)
def ut(t): return -v0(t)/2 + 60*v1(t)
def nrm(v): return max(abs(v[0]), abs(v[1]))

print("Rogers-Ramanujan:")
for t in (mpc('-0.3', '0.8'), mpc('0.45', '1.1')):
    a = matrix([gg(-1/t), hh(-1/t)]) - S*matrix([gg(t), hh(t)])
    wr = (gg(t)*diff(hh, t) - hh(t)*diff(gg, t))/(2*I*pi) - eta(t)**4/5
    print("  tau =", nstr(t, 3), ":  |(gg,hh)(-1/tau) - S (gg,hh)| =", ns(nrm(a)), "   |gg D hh - hh D gg - eta^4/5| =", ns(wr))
print("homogeneous law  |v(tau) - (-i tau)^(-1/2) S v(-1/tau)|  for v0, v1, u, Z ut;  |det(v0,v1) - theta3^(-2) chi0 f^18 eta^4/5|:")
for t in (mpc('-0.3', '0.8'), mpc('0.45', '1.1'), mpc('0.9', '0.5')):
    out = []
    for name, v in (("v0", v0), ("v1", v1), ("u", u), ("Z ut", lambda x: Zf(x)*ut(x))):
        out.append(ns(nrm(v(t) - (-I*t)**(-mpf(1)/2)*S*v(-1/t))))
    a, b = v0(t), v1(t)
    dt = a[0]*b[1] - a[1]*b[0] - phi(exp(I*pi*t))**(-2)*chi0(t)*exp(18*logf(t))*eta(t)**4/5
    print("  tau =", nstr(t, 3), ":", ", ".join(out), ";", ns(dt))
print("shapes at tau = 9i (|r| = 5e-13):  r^(1/120) u_1,  r^(-71/120) u_2;   r^(-119/120) (Z ut)_1,  r^(-71/120) (Z ut)_2;  r^(49/120) v0_2:")
t = mpc(0, 9); r = lambda a: exp(I*pi*a*t)
U = u(t); V = Zf(t)*ut(t)
print("  ", nstr(U[0]*r(mpf(1)/120), 12), nstr(U[1]*r(-mpf(71)/120), 12), "  ", nstr(V[0]*r(-mpf(119)/120), 12), nstr(V[1]*r(-mpf(71)/120), 12), "  ", nstr(v0(t)[1]*r(mpf(49)/120), 12))
print("at the cusp 1, tau = 1 - 1/w:  the two coordinates of N^(-1) u/khat and N^(-1) ut/khat, divided by qw^(11/60) and qw^(-1/60):")
T = matrix([[exp(2*I*pi*11/60), 0], [0, exp(-2*I*pi/60)]])
N = -T*S
for w in (mpc('0', '3'), mpc('0.3', '5'), mpc('-0.5', '7')):
    t = 1 - 1/w; qw = exp(2*I*pi*w)
    kh = exp(-3*I*pi/8)*sqrt(-I*w)*sqrt(2)
    cu = N**-1*u(t)/kh; cut = N**-1*ut(t)/kh
    print("   w =", nstr(w, 3), ":  u:", nstr(cu[0]/qw**(mpf(11)/60), 10), nstr(cu[1]/qw**(-mpf(1)/60), 10), "   ut:", nstr(cut[0]/qw**(mpf(11)/60), 10), nstr(abs(cut[1]/qw**(-mpf(1)/60)), 3))
print("bounds: phi_0(rho), phi_1(rho) against (1 + sqrt(pi/eps)) exp((log 2)^2/(4 eps)):")
def phi0(x):
    s = 0; n = 0
    while True:
        tt = x**(n*n)*qp(-x, x*x, n); s += tt
        if abs(x)**(n*n) < mpf(10)**(-mp.dps - 8): return s
        n += 1
def phi1(x):
    s = 0; n = 0
    while True:
        tt = x**((n + 1)**2)*qp(-x, x*x, n); s += tt
        if abs(x)**((n + 1)**2) < mpf(10)**(-mp.dps - 8): return s
        n += 1
for rho in (mpf('0.5'), mpf('0.9'), mpf('0.97'), mpf('0.99')):
    eps = -log(rho); bd = (1 + sqrt(pi/eps))*exp(log(2)**2/(4*eps))
    print("   rho =", nstr(rho, 3), ":", nstr(phi0(rho), 6), nstr(phi1(rho), 6), "<=", nstr(bd, 6))
print("solutions Phi + E1(Z) u + E2(Z) Z ut: homogeneous part of the law, (E1, E2) = (1, 0), (0, 1), (Z, exp(Z)):")
for t in (mpc('-0.3', '0.8'), mpc('0.45', '1.1')):
    out = []
    for E1, E2 in ((lambda z: 1, lambda z: 0), (lambda z: 0, lambda z: 1), (lambda z: z, exp)):
        v = lambda x: E1(Zf(x))*u(x) + E2(Zf(x))*Zf(x)*ut(x)
        out.append(ns(nrm(v(t) - (-I*t)**(-mpf(1)/2)*S*v(-1/t))))
    print("   tau =", nstr(t, 3), ":", ", ".join(out))
print("Theorem 28 itself (v36), for reference:  N(tau) = Phi(tau) - (-i tau)^(-1/2) S Phi(-1/tau) at tau = 0.2 + 0.9i:")
t = mpc('0.2', '0.9')
Ph = lambda x: matrix([exp(-I*pi*x/120)*phi0(exp(I*pi*x)), exp(-I*pi*x*49/120)*phi1(exp(I*pi*x))])
Nv = Ph(t) - (-I*t)**(-mpf(1)/2)*S*Ph(-1/t)
print("   N =", nstr(Nv[0], 12), nstr(Nv[1], 12))
