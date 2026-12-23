"""L9 (Q1): Duke, Continued fractions and modular functions, Bull. AMS 42 (2005), (4.10), p. 9 (page image):
r(-1/tau) = (-(1+sqrt5) r(tau) + 2)/(2 r(tau) + 1 + sqrt5), r = q^{1/5} H(q)/G(q).
Check (4.10) as printed, and that it is the ratio of (Q1) of docs/addendum-v24.md: v(-1/tau) = S v(tau),
v = (q^{-1/60} G, q^{11/60} H), S = (2/sqrt5)[[s2, s1], [s1, -s2]], s_j = sin(j pi/5)."""
from mpmath import mp, mpc, exp, pi, sqrt, sin, nsum, inf, qp
mp.dps = 30
I = mpc(0, 1)
def GH(tau):
    q = exp(2*pi*I*tau)
    G = 1/(qp(q, q**5)*qp(q**4, q**5)); H = 1/(qp(q**2, q**5)*qp(q**3, q**5))
    return exp(-2*pi*I*tau/60)*G, exp(22*pi*I*tau/60)*H
s1, s2, r5 = sin(pi/5), sin(2*pi/5), sqrt(5)
ok = True
for tau in [mpc('0.1', '0.9'), mpc('-0.3', '1.4'), mpc('0.45', '0.6')]:
    g, h = GH(tau); G2, H2 = GH(-1/tau)
    r, rS = h/g, H2/G2
    d410 = abs(rS - (-(1+r5)*r + 2)/(2*r + 1 + r5))
    dQ1 = max(abs(G2 - 2/r5*(s2*g + s1*h)), abs(H2 - 2/r5*(s1*g - s2*h)))
    print(f"tau = {tau}: Duke (4.10) |diff| {float(d410):.1e};  (Q1) |diff| {float(dQ1):.1e}")
    ok &= d410 < 1e-25 and dQ1 < 1e-25
g, h = GH(I); print("v(i) =", mp.nstr(g, 12), mp.nstr(h, 12), "(both positive: fixes the sign of S)")
print("PASS" if ok else "FAIL")

# The vector form from Duke's theta constants (4.8): g = e(-1/20) th[1/5;1](5tau)/eta, h = e(-3/20) th[3/5;1](5tau)/eta
def e(x): return exp(2*pi*I*x)
def th(eps, epsp, tau, N=400):
    q = e(tau); P = e(eps*epsp/4)*exp(2*pi*I*tau*eps**2/8)
    for n in range(1, N):
        P *= (1-q**n)*(1+e(epsp/2)*e(tau*(n-(1+eps)/2)))*(1+e(-epsp/2)*e(tau*(n-(1-eps)/2)))  # q^a := e(a tau), not the principal power
    return P
def eta(tau): q = e(tau); return exp(2*pi*I*tau/24)*qp(q)
from mpmath import mpf
ok2 = True
for tau in [mpc('0.1', '0.9'), mpc('-0.3', '1.4')]:
    g, h = GH(tau)
    dg = abs(g - e(-mpf(1)/20)*th(mpf(1)/5, 1, 5*tau)/eta(tau)); dh = abs(h - e(-mpf(3)/20)*th(mpf(3)/5, 1, 5*tau)/eta(tau))
    print(f"tau = {tau}: theta form of g, h: |diff| {float(dg):.1e}, {float(dh):.1e}"); ok2 &= dg < 1e-25 and dh < 1e-25
print("PASS theta form" if ok2 else "FAIL theta form")
