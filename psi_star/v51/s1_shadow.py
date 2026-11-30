"""Addendum v51: the kernel integrals N(tau) of Theorem 28 (v36) as the period integral of a weight-3/2 theta pair.
   g_1(z) = sum_{n>=1} n chi_1(n) e^(pi i n^2 z/120),  g_7 likewise with chi_7 (the characters mod 120 of v38);  ghat = (g_1, -g_7);
   kappa = e^(-pi i/4)/(2 sqrt 120);  S = (2/sqrt 5) [[s2, s1], [s1, -s2]];  c(tau) = e^(pi i/4) tau^(-1/2).
   (a) ghat(-1/z) = -(-i z)^(3/2) S ghat(z)                                                           (weight 3/2, matrix -S)
   (b) N(tau) = kappa int_0^(i inf) ghat(z) (z + tau)^(-1/2) dz   on the cut plane, both half-planes;  N from the kernel state integrals (v38/other.py)
       (the ray of integration is turned to e^(i theta) so that -tau is to its left; principal root of s + tau/ray)
   (c) above the axis, from the series of phi_0, phi_1 alone:  with R(tau) = kappa int_(-conj tau)^(i inf) ghat(z) (z + tau)^(-1/2) dz,
       Phi~ - R transforms like a modular form:  (Phi~ - R)(tau) = c(tau) S (Phi~ - R)(-1/tau)
   (d) below the axis:  Theta^/2 = kappa int_(-tau)^(i inf) ghat(z) (z + tau)^(-1/2) dz   (termwise), and
       Theta^(tau) - c(tau) S Theta^(-1/tau) = 2 kappa int_0^(i inf) ghat(z) (z + tau)^(-1/2) dz
Usage: python3 s1_shadow.py [a b c d]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v38"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, nstr, matrix, conj
from other import Nvec, Smat, cfac, CH1, CH7, chi, false_theta, phis, I
mp.dps = 22
parts = sys.argv[1:] or ["a", "b", "c", "d"]
S = Smat(); kap = exp(-I*pi/4)/(2*sqrt(120))
def graw(z):
    out = []
    for tab, sg in ((CH1, 1), (CH7, -1)):
        s = mpc(0)
        for n in range(1, 6000):
            c = chi(tab, n)
            if c:
                t = exp(pi*I*n*n*z/120)
                if abs(t) < mpf(10)**(-45) and n > 130: break
                s += n*c*t
        out.append(sg*s)
    return matrix(out)
def ghat(z):
    """ghat(z), by the series for |z| >= 1 and through (a) for |z| < 1"""
    if abs(z) >= 1: return graw(z)
    w = -1/z
    return -(-I*w)**mpf("1.5")*(S*graw(w))
def vquad(f, pts): return matrix([quad(lambda s: f(s)[0], pts), quad(lambda s: f(s)[1], pts)])
PTS = [0, mpf(1)/20, mpf(1)/4, 1, 4, 20, 100, 400, 1500, 6000, 20000]
def P(tau, theta):
    ray = exp(I*theta)
    return kap*vquad(lambda s: ghat(ray*s)/(sqrt(ray)*sqrt(s + tau/ray))*ray, PTS)
def Eich(tau, z0):
    """kappa int_(z0)^(i inf) ghat(z) (z + tau)^(-1/2) dz along the vertical line; substitution s = t^2 when z0 = -tau"""
    if abs(z0 + tau) < mpf(10)**-15:
        return kap*vquad(lambda t: graw(z0 + I*t*t)*exp(I*pi/4)*2, [0, 1, 4, 12, 40, 150])
    return kap*vquad(lambda s: graw(z0 + I*s)/sqrt(z0 + I*s + tau)*I, [0, 1, 4, 20, 100, 400, 1500, 6000, 20000])
def Phit(tau):
    r = exp(pi*I*tau); p0, p1 = phis(r)
    return matrix([exp(-pi*I*tau/120)*p0, exp(-49*pi*I*tau/120)*p1])
print(f"{mp.dps} digits")
if "a" in parts:
    print("(a) |ghat(-1/z) + (-i z)^(3/2) S ghat(z)|:")
    for z in (mpc("0.2", "1.1"), mpc("-0.3", "0.9"), mpc("0.5", "0.7"), mpc("1.7", "0.4")):
        d = graw(-1/z) + (-I*z)**mpf("1.5")*(S*graw(z))
        print(f"   z = {nstr(z, 3)}: {nstr(max(abs(d[0]), abs(d[1])), 3)}")
if "b" in parts:
    print("(b) N(tau) from the kernel integrals against kappa int_0^(ray) ghat(z)(z + tau)^(-1/2) dz:")
    for tau, th in ((mpc(0, 1), pi/2), (mpc(0, 1), mpf("0.6")), (mpc("0.9", "0.3"), mpf("0.8")), (mpc("-0.4", "0.8"), mpf("0.5")), (mpc("1.4", "0.2"), mpf("1.2")),
                    (mpc("0.6", "-0.7"), pi/2), (mpc("0.6", "-0.7"), mpf("0.5")), (mpc("-0.3", "-0.9"), mpf("0.4")), (mpc("2.3", "-0.8"), mpf("1.0")), (mpc("0.2", "-0.4"), mpf("1.3"))):
        N = Nvec(tau); Pv = P(tau, th)
        print(f"   tau = {nstr(tau, 3)}, ray angle {nstr(th, 3)}: N = ({nstr(N[0], 12)}, {nstr(N[1], 12)});  |N - P| = {nstr(abs(N[0] - Pv[0]), 3)}, {nstr(abs(N[1] - Pv[1]), 3)}", flush=True)
if "c" in parts:
    print("(c) above the axis, series only:  Phi~(tau) - c S Phi~(-1/tau)  against  R(tau) - c S R(-1/tau):")
    for tau in (mpc("0.3", "0.8"), mpc("-0.4", "0.6"), mpc(0, 1), mpc("0.2", "0.35")):
        Nser = Phit(tau) - cfac(tau)*(S*Phit(-1/tau))
        Rd = Eich(tau, -conj(tau)) - cfac(tau)*(S*Eich(-1/tau, -conj(-1/tau)))
        print(f"   tau = {nstr(tau, 3)}: Phi~ - c S Phi~' = ({nstr(Nser[0], 12)}, {nstr(Nser[1], 12)});  difference {nstr(abs(Nser[0] - Rd[0]), 3)}, {nstr(abs(Nser[1] - Rd[1]), 3)}", flush=True)
if "d" in parts:
    print("(d) below the axis: |Theta^/2 - kappa int_(-tau)^(i inf)|, and |Theta^ - c S Theta^' - 2 kappa int_0^(i inf)|:")
    for tau, th in ((mpc("0.6", "-0.7"), pi/2), (mpc("0.2", "-0.4"), mpf("1.3")), (mpc("-0.3", "-0.9"), mpf("0.4"))):
        th1 = matrix([false_theta(CH1, tau), -false_theta(CH7, tau)]); th2 = matrix([false_theta(CH1, -1/tau), -false_theta(CH7, -1/tau)])
        E = Eich(tau, -tau); lz = th1 - cfac(tau)*(S*th2); Pv = P(tau, th)
        print(f"   tau = {nstr(tau, 3)}: {nstr(max(abs(th1[0]/2 - E[0]), abs(th1[1]/2 - E[1])), 3)};  {nstr(max(abs(lz[0] - 2*Pv[0]), abs(lz[1] - 2*Pv[1])), 3)}", flush=True)
