"""Independent spot check of v67, v68, v69 (Claude Opus, 30 Nov 2026). Own code from the text: Weber's functions, theta,
eta, Rogers-Ramanujan, the Lambert series of frak m, the generators of v67-v69; exact power series for the leading
coefficients. Convention r^a = e^{pi i a tau} throughout. Nothing from psi_star/v57-v69."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, quad, cosh, inf, diff, log, linspace
mp.dps = 35
I = mpc(0, 1)
def qp(a, q, tol=mpf(10)**-42):
    r = mpc(1); x = mpc(a)
    while abs(x) > tol: r *= 1 - x; x *= q
    return r
def ra(a, tau): return exp(pi*I*a*tau)
def weber(tau):
    r = ra(1, tau)
    f = ra(-mpf(1)/24, tau)*qp(-r, r*r); f1 = ra(-mpf(1)/24, tau)*qp(r, r*r); f2 = sqrt(2)*ra(mpf(1)/12, tau)*qp(-r*r, r*r)
    return f, f1, f2
def th3(tau): r = ra(1, tau); return fsum(r**(n*n) for n in range(-60, 61))
def chi0(tau): f, f1, f2 = weber(tau); return (f1**8 - f2**8)/f**8
def Zf(tau): return weber(tau)[0]**(-24)
def frakm(q, Nn=600): return (1 + 4*fsum(q**(n*(n + 1)//2)/(1 + q**n) for n in range(1, Nn)))/(4*qp(-q, q)**2*qp(q, q))
def eta(tau): return ra(mpf(1)/12, tau)*qp(ra(2, tau), ra(2, tau))
taus = [mpc(0.3, 0.8), mpc(-1.4, 0.6), mpc(2.3, 0.9)]
print('== v67 ==')
for u in taus:
    f, f1, f2 = weber(u); fm, f1m, f2m = weber(-1/u)
    w1 = abs(f**8 - f1**8 - f2**8); w2 = abs(f*f1*f2 - sqrt(2)); w3 = abs(fm - f) + abs(f1m - f2) + abs(f2m - f1)
    sh = lambda t: ra(mpf(1)/6, t)*th3(t)*chi0(t)*weber(t)[0]**4        # s^h = R^{1/6} theta3 (f1^8 - f2^8)/f^4
    rho = -(-I*u)**(-mpf(1)/2)*ra(mpf(1)/6, u)/ra(mpf(1)/6, -1/u)       # rho+ = -(-iu)^{-1/2} (R/P)^{1/6}, P^a = e^{-pi i a/u}
    Z, Zm = Zf(u), Zf(-1/u)
    law = max(abs(E(Z)*sh(u) - rho*E(Zm)*sh(-1/u)) for E in (lambda z: 1, lambda z: z, lambda z: exp(z) - 3*z*z))
    print(f'u={complex(u)}: (W) {float(w1):.0e} {float(w2):.0e}; f, f1, f2 under -1/u {float(w3):.0e}; Z(R) = Z(P) {float(abs(Z - Zm)):.0e}; '
          f'E(Z) s^h(R) = rho+ E(Z) s^h(P) for E = 1, Z, e^Z - 3Z^2: {float(law):.0e}')
f, f1, f2 = weber(I); print(f'X(i) - 64: {float(abs(f**24 - 64)):.0e};  s^h(i): {float(abs(th3(I)*chi0(I))):.0e}')
# exact series: s^h = 1 - 26R + 78R^2, Z = R - 24R^2, Lemma P28 constants
from fractions import Fraction
NS = 12
def ser_mul(a, b): return [sum(a[i]*b[k - i] for i in range(k + 1)) for k in range(NS)]
def ser_prod(start, step, sgn):                                         # prod_{j>=0} (1 + sgn R^{start+step j})
    a = [1] + [0]*(NS - 1); j = 0
    while start + step*j < NS:
        e = start + step*j; a = [a[k] + (sgn*a[k - e] if k >= e else 0) for k in range(NS)]; j += 1
    return a
def ser_inv(a):
    b = [1] + [0]*(NS - 1)
    for n in range(1, NS): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))
    return b
def ser_pow(a, n):
    r = [1] + [0]*(NS - 1)
    for _ in range(abs(n)): r = ser_mul(r, a)
    return r if n >= 0 else ser_inv(r)
phiS = [1 if k == 0 else (2 if int(k**0.5)**2 == k else 0) for k in range(NS)]
m_odd, p_odd, p_ev = ser_prod(1, 2, 1), ser_prod(1, 2, -1), ser_prod(2, 2, 1)
br = [a - b for a, b in zip(ser_pow(p_odd, 8), [0] + [16*x for x in ser_pow(p_ev, 8)][:NS - 1])]
sh_ser = ser_mul(ser_mul(phiS, br), ser_pow(m_odd, -4))
Z_ser = [0] + ser_pow(m_odd, -24)[:NS - 1]
print(f's^h = {sh_ser[:4]} (claimed 1, -26, 78);  Z = {Z_ser[:3]} (claimed 0, 1, -24)')
for w in (mpc(0, 4), mpc(0.3, 6), mpc(-0.5, 9)):
    u = 1 - 1/w; Y = w.imag
    sh = ra(mpf(1)/6, u)*th3(u)*chi0(u)*weber(u)[0]**4
    print(f'P28 at w={complex(w)}: |s^h| e^(pi Im u/6)/(|w|^1/2 e^(5 pi Y/12)) = {float(abs(sh)*exp(pi*u.imag/6)/(abs(w)**0.5*exp(5*pi*Y/12))):.10f};  '
          f'-2^12 e^(2 pi i w) Z = {complex(-2**12*exp(2*pi*I*w)*Zf(u)):.10f}')
print('== v68 ==')
for (lam, sg) in ((-mpf(1)/6, -1), (-mpf(1)/8, -1), (mpf(2)/3, -1), (mpf(3)/10, 1), (-mpf(2)/5, 1)):
    d = (1 - sg)//2
    y = lambda t: th3(t)*chi0(t)**d*weber(t)[0]**(-24*lam)              # f^a = R^{-a/24} (-R;R^2)^a, branch 1 at R = 0 (pure power of the product)
    def y(t):
        r = ra(1, t); return th3(t)*chi0(t)**d*ra(lam, t)*qp(-r, r*r)**(-24*lam)
    err = max(abs(y(t) - sg*(-I*t)**(-mpf(1)/2)*y(-1/t)) for t in taus)
    print(f'y_(lambda={float(lam):.3f}, sigma={sg:+d}): law {float(err):.0e}')
# Theorem 56 (i): q^{-1/8} m(q) + (-i tau)^{-1/2} (same at -1/tau) = int_0^inf e^{pi i tau s^2}/cosh(pi s) ds + q^{-1/8} phi(q^{1/2})^4/(4(q;q)^3)
for t in taus:
    q = ra(2, t); y = lambda tt: ra(-mpf(1)/4, tt)*frakm(ra(2, tt))
    rhs = quad(lambda s: exp(pi*I*t*s*s)/cosh(pi*s), [0, 2, 6, inf]) + ra(-mpf(1)/4, t)*th3(t)**4/(4*qp(q, q)**3)
    print(f'Thm 56 (i) law at tau={complex(t)}: {float(abs(y(t) + (-I*t)**(-mpf(1)/2)*y(-1/t) - rhs)):.0e}')
for R in (mpf('0.95'), mpf('-0.9'), mpc(0, '0.9')):
    e_ = log(1/abs(R)); b = mpf(5)/4*(1 - abs(R))**-2*exp((mpf(1)/2 + pi**2/12)/e_)
    print(f'Cor. I bound at R={complex(R)}: |m(-R)| = {float(abs(frakm(-R, 4000))):.2e} <= {float(b):.2e}')
print('== v69 ==')
s1, s2 = sin1, sin2 = [mp.sin(pi/5), mp.sin(2*pi/5)]
S = mp.matrix([[s2, s1], [s1, -s2]])*2/sqrt(5)
def gh(t):
    q = ra(2, t)
    G = 1/(qp(q, q**5)*qp(q**4, q**5)); H = 1/(qp(q**2, q**5)*qp(q**3, q**5))
    return ra(-mpf(1)/30, t)*G, ra(mpf(11)/30, t)*H                    # q^{-1/60} G, q^{11/60} H
D = lambda F, t: diff(F, t)/(2*pi*I)
for t in taus:
    g, h = gh(t); gm, hm = gh(-1/t)
    rr = abs(gm - (S[0, 0]*g + S[0, 1]*h)) + abs(hm - (S[1, 0]*g + S[1, 1]*h))
    wr = abs(g*D(lambda x: gh(x)[1], t) - h*D(lambda x: gh(x)[0], t) - eta(t)**4/5)
    print(f'tau={complex(t)}: (RR) S-law {float(rr):.0e}; g Dh - h Dg - eta^4/5 {float(wr):.0e}')
def gens(t):
    f = weber(t)[0]; g, h = gh(t)
    Dg, Dh = D(lambda x: gh(x)[0], t), D(lambda x: gh(x)[1], t)
    al, be = th3(t)*chi0(t)*f**9, th3(t)**-3*f**9
    v0 = mp.matrix([al*h, -al*g]); v1 = mp.matrix([be*Dh, -be*Dg])
    return v0, v1, v0 + 60*v1, -v0/2 + 60*v1
for t in taus:
    a = gens(t); b = gens(-1/t); Z = Zf(t)
    H = max(mp.norm(a[k] - (-I*t)**(-mpf(1)/2)*(S*b[k])) for k in range(4))
    Hz = mp.norm(Z*a[3] - (-I*t)**(-mpf(1)/2)*(S*(Zf(-1/t)*b[3])))
    det = a[0][0]*a[1][1] - a[0][1]*a[1][0]; f = weber(t)[0]
    print(f'tau={complex(t)}: (H) for v0, v1, u, u~: {float(H):.0e}; for Z u~: {float(Hz):.0e}; det(v0, v1) - theta3^-2 chi0 f^18 eta^4/5: {float(abs(det - th3(t)**-2*chi0(t)*f**18*eta(t)**4/5)):.0e}')
t = mpc(0, 9); a = gens(t); Z = Zf(t)
print(f'tau = 9i: u = ({complex(a[2][0]/ra(-mpf(1)/120, t)):.6f}, {complex(a[2][1]/ra(mpf(71)/120, t)):.6f}) (claimed 12, 24);  '
      f'Z u~ = ({complex(Z*a[3][0]/ra(mpf(119)/120, t)):.6f}, {complex(Z*a[3][1]/ra(mpf(71)/120, t)):.6f}) (claimed 21/2, 3/2)')
for rho in (mpf('0.5'), mpf('0.9'), mpf('0.99')):
    e_ = log(1/rho); bd = (1 + sqrt(pi/e_))*exp(log(2)**2/(4*e_))
    phi0 = fsum(rho**(n*n)*qp(-rho, rho*rho)/qp(-rho**(2*n + 1), rho*rho) for n in range(0, 400))
    phi1 = fsum(rho**((n + 1)**2)*qp(-rho, rho*rho)/qp(-rho**(2*n + 1), rho*rho) for n in range(0, 400))/rho
    print(f'Thm 58 (a) at rho={float(rho)}: phi0 = {float(phi0.real):.3e}, phi1/r = {float(phi1.real):.3e} <= {float(bd):.3e}')
