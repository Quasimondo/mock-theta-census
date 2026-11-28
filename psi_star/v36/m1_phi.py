"""Addendum v36: the transformation law of the fifth-order pair phi_0, phi_1 into itself, from the family at y = -q^(1/2).
   tau in the upper half-plane,  r = e^(pi i tau),  rt = e^(-pi i/tau),  q = r^2,  p = rt,  b = sqrt(tau);
   Phi~(tau) = ( r^(-1/120) phi_0(r),  r^(-49/120) phi_1(r) ),   S = (2/sqrt 5) [[s2, s1], [s1, -s2]],  s_j = sin(j pi/5).
   (a) the law      Phi~(tau) = (-i tau)^(-1/2) S Phi~(-1/tau) + N(tau)
       with         N_0 = (i/b) q^(1/60) p^(-1/24) J(1/b; -1),   N_1 = (i/b) q^(19/60) p^(-1/24) J(b + 1/b; -1),
       J(v; -1) = int e^(-pi i s^2 + 2 pi v s)/(Phi_b(s) (1 - e^(2 pi s/b))) ds over a line between the kernel poles -i b and 0;
   (b) N by Mordell integrals:  N = (sqrt 15 t/pi) S D1 S [ e^(pi i/4) D LL(10 t) - i (-i tau)^(1/2) LL(10 tau t) ],   t = 2 pi i/(tau - 1),
       LL(alpha) = (L(2/5, alpha), L(1/5, alpha)),  D = diag(zeta^-11, zeta),  zeta = e^(2 pi i/60),  D1 = diag(e^(pi i/120), e^(49 pi i/120)),
       and the matrix identity  D1 S D S D1 = e^(-pi i/4) S;
   (c) the relation  N(tau) = -(-i tau)^(-1/2) S N(-1/tau)  with both sides from kernel integrals.
Usage: python3 m1_phi.py [a b c] [digits]"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, cosh, quad, nstr, arg, linspace, fabs, matrix
from geny import Pt, mnorm
from lines import choose, Jk
I = mpc(0, 1)
args = sys.argv[1:]
mp.dps = int(args[-1]) if args and args[-1].isdigit() else 25
parts = [s for s in args if not s.isdigit()] or ["a", "b", "c"]


def phis(r):                      # phi_0(r) = sum r^(n^2) (-r;r^2)_n,  phi_1(r) = sum r^((n+1)^2) (-r;r^2)_n
    p0 = p1 = mpc(0); po = mpc(1); n = 0
    while abs(r)**(n*n) > mpf(10)**(-mp.dps - 8):
        p0 += r**(n*n)*po; p1 += r**((n + 1)**2)*po; po *= 1 + r**(2*n + 1); n += 1
    return p0, p1

def L(r, a):                      # Mordell integral of v24, ray turned: x = e^(-i arg(a)/2) rho
    e = exp(-I*arg(a)/2); A = fabs(a)
    f = lambda rho: exp(-1.5*A*rho*rho)*(cosh((3*r - 2)*a*e*rho) + cosh((3*r - 1)*a*e*rho))/cosh(1.5*a*e*rho)
    return e*quad(f, linspace(0, 14/sqrt(A), 29))

s1 = sin(pi/5); s2 = sin(2*pi/5)
Sm = 2/sqrt(5)*matrix([[s2, s1], [s1, -s2]])
z60 = exp(2*pi*I/60)
D = matrix([[z60**(-11), 0], [0, z60]]); D1 = matrix([[exp(pi*I/120), 0], [0, exp(49*pi*I/120)]])

def Phit(w):                      # Phi~ at the modulus w
    p0, p1 = phis(exp(pi*I*w))
    return matrix([exp(-pi*I*w/120)*p0, exp(-49*pi*I*w/120)*p1])

def Nser(tau): return Phit(tau) - Sm*Phit(-1/tau)/sqrt(-I*tau)

def Nint(tau):                    # from the kernel integrals at the point (a, c0, x) = (1 - tau/2, -tau/2, tau): z = 1/r, y = -r
    P = Pt(1 - tau/2, -tau/2, tau); b = P.b; S = P.S; line = choose(P, 0)
    return matrix([I/b*S.qpow(mpf(1)/60)*S.ppow(-mpf(1)/24)*Jk(P, 1/b, 0, line), I/b*S.qpow(mpf(19)/60)*S.ppow(-mpf(1)/24)*Jk(P, b + 1/b, 0, line)])

def Nmor(tau):
    t = 2*pi*I/(tau - 1)
    LL = lambda al: matrix([L(mpf(2)/5, al), L(mpf(1)/5, al)])
    return sqrt(15)*t/pi*(Sm*D1*Sm*(exp(I*pi/4)*D*LL(10*t) - I*sqrt(-I*tau)*LL(10*tau*t)))

taus = [mpc("0.3", "0.8"), mpc("-0.4", "0.6"), mpc("0.9", "0.5"), mpc("0", "1"), mpc("0.2", "0.35")]
print(f"{mp.dps} digits")
if "a" in parts:
    print("(a) |Phi~(tau) - (-i tau)^(-1/2) S Phi~(-1/tau) - N(tau)|, N from the kernel integrals (two components)")
    for tau in taus:
        d = Nser(tau) - Nint(tau)
        print(f"   tau = {nstr(tau, 3)}: N = ({nstr(Nser(tau)[0], 12)}, {nstr(Nser(tau)[1], 12)});  {nstr(abs(d[0]), 3)}, {nstr(abs(d[1]), 3)}")
if "b" in parts:
    print("(b) max|D1 S D S D1 - e^(-pi i/4) S| =", nstr(mnorm(D1*Sm*D*Sm*D1 - exp(-I*pi/4)*Sm), 3))
    print("    |N(tau) - Mordell form|, N from the series")
    for tau in taus:
        d = Nser(tau) - Nmor(tau)
        print(f"   tau = {nstr(tau, 3)}: {nstr(abs(d[0]), 3)}, {nstr(abs(d[1]), 3)}")
if "c" in parts:
    print("(c) |N(tau) + (-i tau)^(-1/2) S N(-1/tau)|, both from kernel integrals")
    for tau in taus[:3]:
        d = Nint(tau) + Sm*Nint(-1/tau)/sqrt(-I*tau)
        print(f"   tau = {nstr(tau, 3)}: {nstr(abs(d[0]), 3)}, {nstr(abs(d[1]), 3)}")
