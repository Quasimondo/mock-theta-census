"""Addendum v53: the other side of chi_0, chi_1, F_0, F_1, f_0, f_1; the Mordell term as a period integral at 4x.
   Notation of v52: chi^AB = (chi_A, -chi_B), g^AB(z) = sum n chi^AB(n) e^(pi i n^2 z/120), Theta^AB, J0 = [[0,-1],[1,0]], kappa = e^(-pi i/4)/(2 sqrt 120),
   c0(x) = e^(pi i/4)/sqrt(2x),  Pi(tau') = int_0^(i inf) g^AB(z) (z + tau')^(-1/2) dz  (continued to the cut plane by turning the ray).
   h(w) = J0 g^AB(2w) = sum n (chi_B, chi_A)(n) e^(2 pi i n^2 w/120),   rho = S J0,   k = -3 sqrt 2 kappa.
   Xi(u) = (qq^(71/120) chi_1(qq), qq^(-1/120) (chi_0(qq) - 2)),  qq = e^(2 pi i u).
   (a) h(-1/w) = -(-i w)^(3/2) rho h(w)
   (b) Lemma P6:  M(x) = 2 kappa J0 Pi(4x);  above the axis M from the q-series (M = 2 c0 S Phihat - Psihat, Theorem 16), below from the kernel integrals
   (c) the law of (chi_1, chi_0 - 2) from the q-series:  Xi(u) - (-i u)^(-1/2) rho Xi(-1/u) = k int_0^(i inf) h(w) (w + u)^(-1/2) dw   (= -(3/2) M(u/2))
   (d) below the axis: the unique solution (1/2)[N + c rho N(-1/u)] of the continued law, N from the period integral, against -(3/2) (Theta_B(2u), Theta_A(2u))
   (e) f_0, f_1 below the axis through lines 1, 3 of Theorem 16 with the kernel integrals:  M(x) - c0 S Theta^AB(-1/x)  against  (Theta_B(4x), Theta_A(4x))
Usage: python3 x1_chi.py [a b c d e]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v38"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, nstr, matrix, arg
from other import Smat, CH1, CH7, chi, I, _phi, _pts, phis, psis, cfac
mp.dps = 22
parts = sys.argv[1:] or ["a", "b", "c", "d", "e"]
S = Smat(); J0 = matrix([[0, -1], [1, 0]]); K0 = S*J0; rho = K0; kap = exp(-I*pi/4)/(2*sqrt(120)); kchi = -3*sqrt(2)*kap
def cab(n):
    a, b = chi(CH1, n), chi(CH7, n)
    return (a*(-1)**((n*n - 1)//120) if a else 0, -b*(-1)**((n*n - 49)//120) if b else 0)
def vquad(f, pts): return matrix([quad(lambda s: f(s)[0], pts), quad(lambda s: f(s)[1], pts)])
def graw(z):
    s = [mpc(0), mpc(0)]
    for n in range(1, 8000):
        t = exp(pi*I*n*n*z/120)
        if abs(t) < mpf(10)**(-mp.dps - 20) and n > 130: break
        c = cab(n); s[0] += n*c[0]*t; s[1] += n*c[1]*t
    return matrix(s)
def gab(z): return graw(z) if abs(z) >= 2 else (-I*z/2)**mpf("-1.5")*(K0*graw(-4/z))        # Lemma P4 of v52
def hh(w): return J0*gab(2*w)
def ThAB(tau): return matrix([sum(cab(n)[j]*exp(-pi*I*n*n*tau/120) for n in range(1, 900)) for j in range(2)])
def ThBA(tau): t = ThAB(tau); return matrix([-t[1], t[0]])                                    # (Theta_B, Theta_A) = J0 Theta^AB
c0 = lambda x: exp(I*pi/4)/sqrt(2*x)
PTS = [0, mpf(1)/20, mpf(1)/4, 1, 4, 20, 100, 400, 1500, 6000, 20000]
def per(f, tp, theta=None):
    """int_0^(ray) f(z) (z + tp)^(-1/2) dz along the ray e^(i theta) [0, inf) passing to the right of -tp"""
    if theta is None: theta = pi/2 if tp.imag >= 0 else 3*arg(-tp)/4
    ray = exp(I*theta)
    return vquad(lambda s: f(ray*s)/(sqrt(ray)*sqrt(s + tp/ray))*ray, PTS)
def chis(q):
    """chi_0(q) = sum q^n/(q^(n+1); q)_n,  chi_1(q) = sum q^n/(q^(n+1); q)_(n+1)"""
    c0s = c1s = mpc(0); n = 0
    while abs(q)**n > mpf(10)**(-mp.dps - 8):
        po = mpc(1)
        for j in range(n + 1, 2*n + 1): po *= 1 - q**j
        c0s += q**n/po; c1s += q**n/(po*(1 - q**(2*n + 1))); n += 1
    return c0s, c1s
def Xi(u):
    qq = exp(2*pi*I*u); a, b = chis(qq)
    return matrix([exp(2*pi*I*u*mpf(71)/120)*b, exp(-2*pi*I*u/120)*(a - 2)])
def Mser(x):                       # M = 2 c0 S Phihat - Psihat  (Theorem 16, lines 2 and 4), Im x > 0
    q = exp(2*pi*I*x); p = exp(-pi*I/x); f0, f1 = phis(-p); a1, a0 = psis(q)
    Ph = matrix([exp(pi*I/(120*x))*f0, exp(49*pi*I/(120*x))*f1]); Ps = matrix([2*exp(2*pi*I*x*mpf(11)/60)*a1, 2*exp(-2*pi*I*x/60)*a0])
    return 2*c0(x)*(S*Ph) - Ps
def Mker(x):                       # (M_1, M_0) from the kernel integrals of the type y = -q (as in v52/f2_other.py)
    Phi = _phi(x); b = sqrt(x)
    d = min(mpf(2)/5, (pi/2 - abs(arg(b)))/2); e = exp(-I*d); pts = _pts(10 if d >= mpf(2)/5 else 16)
    def J(v):
        f = lambda s: exp(-pi*I*s*s + 2*pi*v*s)/(Phi(s)*(1 + exp(2*pi*s/b)))
        return quad(lambda t: f(t*e)*e, pts)
    qq = lambda al: exp(2*pi*I*x*al); P = qq(-mpf(1)/6)*exp(pi*I/(24*x))/(sqrt(2)*b)
    return matrix([2*I*qq(mpf(11)/60)*P*J(1/b), 2*I*qq(mpf(29)/60)*P*J((1 + x)/b)])
mx = lambda v: nstr(max(abs(v[0]), abs(v[1])), 3)
print(f"{mp.dps} digits")
if "a" in parts:
    print("(a) |h(-1/w) + (-i w)^(3/2) rho h(w)|:", ", ".join(mx(J0*graw(-2/w) + (-I*w)**mpf("1.5")*(rho*(J0*graw(2*w)))) for w in (mpc("0.3", "0.9"), mpc("-0.6", "1.1"), mpc("0.1", "1.4"))))
if "b" in parts:
    print("(b) Lemma P6, M(x) against 2 kappa J0 Pi(4x):")
    for x in (mpc("0.4", "0.5"), mpc("-0.3", "0.6"), mpc("1.1", "0.3")):
        print(f"   x = {nstr(x, 3)} (M from the q-series): {mx(Mser(x) - 2*kap*(J0*per(gab, 4*x)))}", flush=True)
    for x in (mpc("0.6", "-0.5"), mpc("0.1", "-0.8")):
        print(f"   x = {nstr(x, 3)} (M from the kernel integrals): {mx(Mker(x) - 2*kap*(J0*per(gab, 4*x)))}", flush=True)
if "c" in parts:
    print("(c) the law of (chi_1, chi_0 - 2) from the q-series against k int_0^(i inf) h(w)(w + u)^(-1/2) dw:")
    for u in (mpc("0.3", "0.9"), mpc("-0.4", "0.8"), mpc(0, 1)):
        N = Xi(u) - (rho*Xi(-1/u))/sqrt(-I*u)
        print(f"   u = {nstr(u, 3)}: N = ({nstr(N[0], 12)}, {nstr(N[1], 12)}), difference {mx(N - kchi*per(hh, u))}", flush=True)
if "d" in parts:
    print("(d) below the axis: (1/2)[N + c rho N(-1/u)] against -(3/2)(Theta_B(2u), Theta_A(2u)):")
    for u in (mpc("0.5", "-0.6"), mpc("-0.3", "-0.8"), mpc("1.2", "-0.9")):
        G = (kchi*per(hh, u) + cfac(u)*(rho*(kchi*per(hh, -1/u))))/2
        print(f"   u = {nstr(u, 3)}: G = ({nstr(G[0], 12)}, {nstr(G[1], 12)}), difference {mx(G + mpf(3)/2*ThBA(2*u))}", flush=True)
if "e" in parts:
    print("(e) f_1, f_0 below the axis: M(x) - c0 S Theta^AB(-1/x) (kernel integrals) against (Theta_B(4x), Theta_A(4x)):")
    for x in (mpc("0.6", "-0.5"), mpc("0.1", "-0.8")):
        print(f"   x = {nstr(x, 3)}: {mx(Mker(x) - c0(x)*(S*ThAB(-1/x)) - ThBA(4*x))}", flush=True)
