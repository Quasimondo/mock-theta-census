"""Addendum v40: the scalar f of the sign twist (v39) through the left eigen-covector of E = M M'.
   l(tau) = (1/2) r^(1/12) (A3(r), -r B1(r))/(r^2;r^2)_inf,  r = e^(pi i tau)   (A3, B1 as in sig.py)
   g(tau) = l(tau) w(r) = (1/2) r^(1/12) sigma(r),    n(tau) = l(tau) N(tau)
   checks at three tau above the axis:
     l D_+ = 1,  l E = l,  l M = l(-1/tau);   E D_- = -D_- for D_- = (B1(r), A3(r)/r);   w = (N + M N')/2 + g D_+;   the scalar law g(tau) = g(-1/tau) + n(tau);   n(-1/tau) = -n(tau);
     f = g - n/2 against the value of f from v39 (through w_c);   the defect of n under tau -> tau + 2.
Usage: python3 f1_scalar.py [digits]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v39"))
from mpmath import mp, mpf, mpc, exp, pi, nstr, matrix, qp
from twist import uv, NM, nahm, PP, PM, Dplus, I
mp.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 20
res = lambda v: max(abs(x) for x in v)

def lvec(tau):
    r = exp(pi*I*tau)
    return exp(pi*I*tau/12)/(2*qp(r*r, r*r))*matrix([[nahm(r, PP, 3), -r*nahm(r, PM, 1)]])
def g(tau): return (lvec(tau)*uv(exp(pi*I*tau)))[0]

print(f"{mp.dps} digits")
for tau in (mpc("0.3", "0.8"), mpc("-0.4", "0.6"), mpc("0.9", "0.5")):
    N, M = NM(tau); N2, M2 = NM(-1/tau); E = M*M2
    l = lvec(tau); l2 = lvec(-1/tau); D = Dplus(tau); w = uv(exp(pi*I*tau))
    n = (l*N)[0]; n2 = (l2*N2)[0]
    wc = (3*N + E*N)/4 + M*N2/2; f39 = (w - wc)[0]/D[0]; f = g(tau) - n/2
    r = exp(pi*I*tau); Dm = matrix([nahm(r, PM, 1), nahm(r, PP, 3)/r])
    N3, M3 = NM(tau + 2); n3 = (lvec(tau + 2)*N3)[0]
    print(f"   tau = {nstr(tau, 3)}:  |l D_+ - 1| {nstr(abs((l*D)[0] - 1), 3)};  |l E - l| {nstr(res(l*E - l), 3)};  |l M - l'| {nstr(res(l*M - l2), 3)}  (|l| {nstr(res(l), 3)});  |E D_- + D_-| {nstr(res(E*Dm + Dm), 3)};  |w - (N + M N')/2 - g D_+| {nstr(res(w - (N + M*N2)/2 - g(tau)*D), 3)}")
    print(f"      g = {nstr(g(tau), 15)},  n = {nstr(n, 15)};  |g - g' - n| {nstr(abs(g(tau) - g(-1/tau) - n), 3)};  |n + n'| {nstr(abs(n + n2), 3)}")
    print(f"      f = g - n/2 = {nstr(f, 15)};  |f - f(v39)| {nstr(abs(f - f39), 3)};  |g(tau+2) - e^(pi i/6) g| {nstr(abs(g(tau + 2) - exp(pi*I/6)*g(tau)), 3)};  |n(tau+2) - e^(pi i/6) n| {nstr(abs(n3 - exp(pi*I/6)*n), 3)}")
