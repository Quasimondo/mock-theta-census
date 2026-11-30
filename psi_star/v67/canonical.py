"""Addendum v67: all solutions of the continued law of the sign twist below the axis, and the one of slowest growth (Theorems 53, 54).
Notation: Im u > 0, R = e^(pi i u), P = e^(-pi i/u); tau = -u; rho+ = i c(tau) (R/P)^(1/6) = -(-iu)^(-1/2) (R/P)^(1/6).
   Weber:  f = R^(-1/24) (-R;R^2), f1 = R^(-1/24) (R;R^2), f2 = sqrt(2) R^(1/12) (-R^2;R^2);  X = f^24,  Z = 1/X = R/(-R;R^2)^24
   sh(R) = phi(R) [(R;R^2)^8 - 16 R (-R^2;R^2)^8]/(-R;R^2)^4          (= R^(1/6) theta3 (f1^8 - f2^8)/f^4)
   W(R)  = s0(R) + (-R;R^2) m(-R),   m(q) = m(1,q,-1)
 Part a (30 digits):
   classical:      f^8 = f1^8 + f2^8;  f f1 f2 = sqrt(2);  (f1^8 - f2^8)^2 = (X - 64)/f^8;  X(i) = 64
   homogeneous:    sh(R) = rho+ sh(P);   Z invariant under u -> -1/u
   at the cusp 1:  u = 1 - 1/w:  |sh| e^(pi Im u/6)/(|w|^(1/2) e^(5 pi Im w/12)) -> 1,   Z (-2^12 e^(2 pi i w)) -> 1
   bounds:         |s0(R)| <= exp(2/eps),  |(-R;R^2) m(-R)| <= (5/4) (1-rho)^(-2) exp((1 + pi^2/12)/eps),  rho = |R|, eps = log(1/rho), at sample points
   growth:         log|W|, log|sh| on the radius R = -e^(-pi y), times y
 Part b (22 digits; needs ../v57/w1_twist.py with ../v56, ../v55, ../v39):
   n+ = [W1(R) - rho+ W1(P)]/2 for W1 = W + E(Z) sh with E(Z) = 1, Z, e^Z - 3 Z^2
Usage: python3 canonical.py [a b]"""
import sys, os
parts = [x for x in sys.argv[1:] if x in ('a', 'b')] or ['a', 'b']
from mpmath import mp, mpf, mpc, qp, exp, pi, sqrt, nstr, matrix, log
I = mpc(0, 1)
def frakm(q, N=None):
    N = N or int(8 + sqrt(2*mp.dps*2.4/abs(log(abs(q)))))
    return (1 + 4*sum(q**(mpf(n*(n + 1))/2)/(1 + q**n) for n in range(1, N)))/(4*qp(-q, q)**2*qp(q, q))
def phi(r):
    N = int(4 + sqrt(mp.dps*2.4/abs(log(abs(r)))))
    return 1 + 2*sum(r**(n*n) for n in range(1, N))
def s0f(R):
    p = -R; Q = p*p; M = int(6 + sqrt(2*mp.dps*2.4/abs(log(abs(R)))))
    s = 0; sig = 0
    for m in range(1, M):
        sig += (-1)**(m - 1)*p**(-mpf((m - 1)*m)/2)
        s -= (-1)**m*p**(m*m)*sig/qp(Q, Q, m)
    return s
def Wf(R): return s0f(R) + qp(-R, R*R)*frakm(-R)
def sh(R): return phi(R)*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
def Zf(R): return R/qp(-R, R*R)**24

def part_a():
    mp.dps = 30
    ns = lambda x: nstr(abs(x), 3)
    print("part a, 30 digits:")
    for u in (mpc('-0.3', '0.8'), mpc('0.45', '1.1'), mpc('0.9', '0.35')):
        R = exp(I*pi*u); P = exp(-I*pi/u)
        Rp = lambda a, uu=u: exp(I*pi*a*uu)
        f = Rp(-mpf(1)/24)*qp(-R, R*R); f1 = Rp(-mpf(1)/24)*qp(R, R*R); f2 = sqrt(2)*Rp(mpf(1)/12)*qp(-R*R, R*R)
        rho = -(-I*u)**(-mpf(1)/2)*exp(I*pi*u/6)/exp(-I*pi/(6*u))
        print("  u =", nstr(u, 3), ":  f^8 - f1^8 - f2^8:", ns(f**8 - f1**8 - f2**8), "  f f1 f2 - sqrt 2:", ns(f*f1*f2 - sqrt(2)),
              "  (f1^8 - f2^8)^2 - (X - 64)/f^8:", ns((f1**8 - f2**8)**2 - (f**24 - 64)/f**8),
              "  sh - R^(1/6) theta3 (f1^8 - f2^8)/f^4:", ns(sh(R) - Rp(mpf(1)/6)*phi(R)*(f1**8 - f2**8)/f**4))
        print("       sh(R) - rho+ sh(P):", ns(sh(R) - rho*sh(P)), "  Z(R) - Z(P):", ns(Zf(R) - Zf(P)))
    Ri = exp(-pi); print("  X(i) - 64:", ns(1/Zf(Ri) - 64), "  sh at u = i:", ns(sh(Ri)))
    print("  at the cusp 1, u = 1 - 1/w:")
    for w in (mpc('0', '4'), mpc('0.3', '6'), mpc('-0.5', '9')):
        u = 1 - 1/w; R = exp(I*pi*u)
        print("    w =", nstr(w, 3), ":  |sh| e^(pi Im u/6)/(|w|^(1/2) e^(5 pi Im w/12)) =", nstr(abs(sh(R))*exp(pi*u.imag/6)/(sqrt(abs(w))*exp(5*pi*w.imag/12)), 12),
              "   -2^12 e^(2 pi i w) Z =", nstr(-2**12*exp(2*I*pi*w)*Zf(R), 12))
    print("  bounds at sample points (value, bound):")
    for R in (mpc('-0.7', '0'), mpc('0.5', '0.6'), mpc('-0.3', '0.8'), mpc('0', '-0.9'), mpc('-0.93', '0'), mpc('0.95', '0'), mpc('0.2', '0.1')):
        r = abs(R); eps = -log(r)
        print("    R =", nstr(R, 3), ":  |s0| =", nstr(abs(s0f(R)), 5), "<=", nstr(exp(2/eps), 5), ";  |(-R;R^2) m(-R)| =", nstr(abs(qp(-R, R*R)*frakm(-R)), 5), "<=", nstr(mpf(5)/4/(1 - r)**2*exp((1 + pi**2/12)/eps), 5))
    print("  on the radius R = -e^(-pi y):  y log|W|,  y log|s0|,  y log|sh|   (5 pi/12 = %s, pi/24 = %s)" % (nstr(5*pi/12, 6), nstr(pi/24, 6)))
    for y in (mpf('0.2'), mpf('0.1'), mpf('0.05'), mpf('0.025')):
        R = -exp(-pi*y)
        print("    y =", nstr(y, 3), ":", nstr(y*log(abs(Wf(R))), 6), nstr(y*log(abs(s0f(R))), 6), nstr(y*log(abs(sh(R))), 6))

def part_b():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "v57"))
    import w1_twist as W
    from w1_twist import Pt, Vp, Vm
    mp.dps = 22
    print(f"part b, {mp.dps} digits:")
    Es = (("1", lambda Z: mpf(1)), ("Z", lambda Z: Z), ("e^Z - 3Z^2", lambda Z: exp(Z) - 3*Z*Z))
    for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
        R = exp(-pi*I*tau); P = exp(pi*I/tau)
        Q = Pt(tau)
        VR = matrix([[Vp(R)[0], Vm(R)[0]], [Vp(R)[1], Vm(R)[1]]])
        npl = mp.lu_solve(VR, Q.N)[0]
        out = []
        for name, E in Es:
            W1 = lambda t: Wf(t) + E(Zf(t))*sh(t)
            out.append(f"E = {name}: {nstr(abs(npl - (W1(R) - Q.rp*W1(P))/2), 3)}")
        print(f"   tau = {nstr(tau, 3)}:  |n+ - (W1(R) - rho+ W1(P))/2|:  " + ";  ".join(out), flush=True)

if 'a' in parts: part_a()
if 'b' in parts: part_b()
