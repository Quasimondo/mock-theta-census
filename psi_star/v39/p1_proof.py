"""Addendum v39, section 4: the steps of the proof of Proposition T (the homogeneous direction below the axis).
   Im tau < 0, x = 1/tau (above the axis), b* = sqrt(x);  nomes at the modulus x:  Q = e^(2 pi i x) = Rt^2,  P = e^(-pi i/x) = R.
   alpha = (1 - x)/2,  a = alpha + 1 = (3 - x)/2.  Notation of v30 at the modulus x:
     h(a)  = [[H(z; Q), mu H(z Q^(1/2); Q)], [H(-z; Q), -mu H(-z Q^(1/2); Q)]],  z = e^(pi i a),  mu = Q^(-3/4)/z;
     Mt(a) = inverse of [[He(zt P^2), zt^-1 P^(-1/2) Ho(zt P)], [Ho(zt P^2), zt^-1 P^(-1/2) He(zt P)]],  zt = e^(pi i a/x),  He, Ho the even and odd parts of H(.; P^2).
   (a) series identities:  h(a) diag(1, -1) V(Rt) = (1 - i) (1, i)^T;   swap . Mt(a) (1, i)^T = V(R)/R;   V(t) = (A1(t), t A0(t))
   (b) the factorisation  M(tau) = c1 delta . swap . Mt(a) . h(a) . diag(1, -1),  c1 = nu(tau)/(i P(x) e^(-pi i a)),  delta = delta(a; x) of v30;
       the closed forms  c1 delta = -(b*/sqrt 2) Q^(-1/12) P^(7/6),  rho = (1 - i) c1 delta/R = e^(3 pi i/4) tau^(-1/2) R^(1/6) Rt^(-1/6),
       det M(tau) = -x R^(4/3) Rt^(-4/3)
Usage: python3 p1_proof.py [a b]"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp, det
from common import I
from twist import NM, Vlow
parts = sys.argv[1:] or ["a", "b"]
res = lambda A: max(abs(v) for v in A)


def H(y, nome, n4, parity=None):
    """sum y^m nome^(m^2/4)/(nome; nome)_m  (n4 = nome^(1/4)); parity 0 or 1 restricts to even or odd m"""
    s = mpc(0); m = 0
    while m < 8 or abs(y)**m*abs(n4)**(m*m) > mpf(10)**(-mp.dps - 8):
        if parity is None or m % 2 == parity: s += y**m*n4**(m*m)/qp(nome, nome, m)
        m += 1
    return s

def hblock(x):
    a = (3 - x)/2; Q = exp(2*pi*I*x); Q4 = exp(pi*I*x/2); z = exp(pi*I*a); mu = exp(-3*pi*I*x/2)/z; zq = z*exp(pi*I*x)
    return matrix([[H(z, Q, Q4), mu*H(zq, Q, Q4)], [H(-z, Q, Q4), -mu*H(-zq, Q, Q4)]])

def Mtil(x):
    a = (3 - x)/2; P = exp(-pi*I/x); P2 = P*P; n4 = exp(-pi*I/(2*x)); zt = exp(pi*I*a/x); c = 1/(zt*n4)
    inv = matrix([[H(zt*P2, P2, n4, 0), c*H(zt*P, P2, n4, 1)], [H(zt*P2, P2, n4, 1), c*H(zt*P, P2, n4, 0)]])
    return inv**-1

swap = matrix([[0, 1], [1, 0]]); sig = matrix([[1, 0], [0, -1]]); c_plus = matrix([1, I])

if "a" in parts:
    mp.dps = 30
    print("(a) series identities, 30 digits")
    for x in (mpc("0.3", "0.6"), mpc("-0.7", "0.4"), mpc("1.4", "0.9")):
        Rt = exp(pi*I*x); R = exp(-pi*I/x)
        e1 = res(hblock(x)*sig*Vlow(Rt) - (1 - I)*c_plus)
        e2 = res(swap*Mtil(x)*c_plus - Vlow(R)/R)
        print(f"   x = {nstr(x, 3)} (|Rt| = {nstr(abs(Rt), 3)}, |R| = {nstr(abs(R), 3)}): |h diag(1,-1) V(Rt) - (1 - i)(1, i)| = {nstr(e1, 3)};  |swap Mt (1, i) - V(R)/R| = {nstr(e2, 3)}")

if "b" in parts:
    mp.dps = 20
    print("(b) the factorisation of M(tau) below the axis, 20 digits")
    for tau in (mpc("0.6", "-0.7"), mpc("-0.3", "-0.9"), mpc("1.1", "-0.5")):
        x = 1/tau; bs = sqrt(x); a = (3 - x)/2
        qx = lambda al: exp(2*pi*I*x*al); px = lambda al: exp(-pi*I*al/x)
        N, M = NM(tau)
        nu = I/sqrt(tau)*exp(2*pi*I*tau/48)*exp(pi*I/(24*tau)); Pel = qx(-mpf(1)/6)*px(-mpf(1)/24)/(sqrt(2)*bs)
        c1 = nu/(I*Pel*exp(-pi*I*a))
        delta = exp(I*pi/4)*qx(-mpf(5)/24)*px(mpf(1)/24)*exp(-pi*I*a - pi*I*a*a/(2*x))/(2*bs)
        fac = c1*delta*(swap*Mtil(x)*hblock(x)*sig)
        R = exp(-pi*I*tau); Rt = exp(pi*I/tau)
        closed = -(bs/sqrt(2))*qx(-mpf(1)/12)*px(mpf(7)/6)
        rho = exp(3*pi*I/4)/sqrt(tau)*exp(-pi*I*tau/6)*exp(-pi*I/(6*tau))
        dM = -x*exp(-4*pi*I*tau/3)*exp(-4*pi*I/(3*tau))
        print(f"   tau = {nstr(tau, 3)}: |M - c1 delta swap Mt h diag(1,-1)| = {nstr(res(M - fac), 3)} (|M| {nstr(res(M), 3)});  |c1 delta - closed form| = {nstr(abs(c1*delta - closed), 3)};"
              f"  |(1 - i) c1 delta/R - rho| = {nstr(abs((1 - I)*c1*delta/R - rho), 3)};  |det M + x R^(4/3) Rt^(-4/3)| = {nstr(abs(det(M) - dM), 3)}")
