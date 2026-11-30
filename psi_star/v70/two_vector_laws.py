# Script of docs/addendum-v70.md: the two laws of Theorem 16 of v24, which relate a vector at q = e^{2 pi i tau}
# to a different vector at p = e^{-pi i/tau}.  Their homogeneous solutions (Theorem 59), the link with the
# generator u of v69 (Corollary K), and the behaviour of phi0, phi1 at r = -1 (Theorem 61).  30 digits.
from mpmath import *
mp.dps = 30
EPS = mpf(10)**(-mp.dps - 5)
def qp(a, q):                       # (a; q)_inf
    s = mpc(1); x = mpc(a)
    while abs(x) > EPS:
        s *= 1 - x; x *= q
    return s
def eta(z): return exp(2j*pi*z/24)*qp(exp(2j*pi*z), exp(2j*pi*z))
def E2(z):
    q = exp(2j*pi*z); s = mpc(0); n = 1
    while n*abs(q)**n > EPS:
        s += n*q**n/(1 - q**n); n += 1
    return 1 - 24*s
def rr(z):                          # gg, hh, D gg, D hh at z (nome e^{2 pi i z}); D = (1/2 pi i) d/dz, from the products
    q = exp(2j*pi*z); G = mpc(1); H = mpc(1); dg = mpc(-1)/60; dh = mpc(11)/60; n = 1
    while n*abs(q)**n > EPS:
        f = n*q**n/(1 - q**n)
        if n % 5 in (1, 4): G /= 1 - q**n; dg += f
        if n % 5 in (2, 3): H /= 1 - q**n; dh += f
        n += 1
    g = exp(-2j*pi*z/60)*G; h = exp(2j*pi*z*mpf(11)/60)*H
    return g, h, dg*g, dh*h
def theta(z):                       # theta2, theta3, theta4 with nome e^{pi i z}
    x = exp(1j*pi*z); t2 = mpc(0); t3 = mpc(1); t4 = mpc(1); n = 0
    while abs(x)**(n*n) > EPS:
        t2 += 2*exp(1j*pi*z*(n + mpf(1)/2)**2)
        if n: t3 += 2*x**(n*n); t4 += 2*(-1)**n*x**(n*n)
        n += 1
    return t2, t3, t4
s1 = sin(pi/5); s2 = sin(2*pi/5)
K = 2/sqrt(5)*matrix([[s2, -s1], [s1, s2]])
SS = 2/sqrt(5)*matrix([[s2, s1], [s1, -s2]])
SG = matrix([[1, 0], [0, -1]])
def EE(tau): return 2*E2(2*tau) - E2(tau)            # weight 2 on Gamma_0(2)
def EEt(sig): return 2*E2(sig) - E2(sig/2)
def h1(tau): return eta(2*tau)**3/eta(tau)**6
def h1t(sig): return eta(sig/2)**3/eta(sig)**6
def Ah(tau):
    g, h, dg, dh = rr(tau)
    return mpf(2)/3*h1(tau)*matrix([-EE(tau)*h + 30*dh, EE(tau)*g - 30*dg])
def Bh(sig):
    g, h, dg, dh = rr(sig)
    return h1t(sig)/12*matrix([EEt(sig)*h + 60*dh, EEt(sig)*g + 60*dg])
def pref(tau): return 2*sqrt(pi/(-2j*pi*tau))        # 2 (pi/t)^{1/2}, t = -2 pi i tau

print("1. Classical facts used")
for tau in (mpc(0.3, 0.2), mpc(-0.4, 0.9), mpc(1.7, 0.6)):
    sig = -1/tau
    a = abs(E2(-1/sig) - sig**2*E2(sig) - 6*sig/(1j*pi))
    b = abs(EE(tau) + sig**2*EEt(sig)/2)
    t2, t3, t4 = theta(sig)
    c = abs(EEt(sig) - t3**4 - t2**4)
    d = abs(h1(tau) - 2**mpf(-1.5)*(-1j*sig)**mpf(-1.5)*h1t(sig))
    g, h, dg, dh = rr(sig); gt, ht, dgt, dht = rr(tau)
    e = norm(K*matrix([h, g]) - matrix([-ht, gt])) + norm(K*matrix([dh, dg]) - tau**2*matrix([-dht, dgt]))
    print(f"  tau = {nstr(tau, 3)}:  E2 law {nstr(a, 3)}   EE(tau) = -sig^2 EEt(sig)/2: {nstr(b, 3)}   EEt = th3^4 + th2^4: {nstr(c, 3)}"
          f"   h1 law {nstr(d, 3)}   K G(sig) = g(tau), K DG(sig) = tau^2 Dg(tau): {nstr(e, 3)}")
print(f"  EE at the elliptic point (-1+i)/2: {nstr(abs(EE(mpc(-0.5, 0.5))), 3)};  derivative there: {nstr(abs(diff(EE, mpc(-0.5, 0.5))), 6)}")

print("2. The homogeneous laws: A_h(tau) = 2 (pi/t)^{1/2} K B_h(sig)  and  A_h(tau) = 2 (pi/t)^{1/2} S [diag(1,-1) B_h](sig)")
for tau in (mpc(0.3, 0.2), mpc(0, 0.3), mpc(-0.4, 0.9), mpc(1.7, 0.6)):
    sig = -1/tau; A = Ah(tau); B = Bh(sig)
    print(f"  tau = {nstr(tau, 3)}:  (H_F) {nstr(norm(A - pref(tau)*K*B), 3)}   (H_Psi) {nstr(norm(A - pref(tau)*SS*SG*B), 3)}   |A_h| = {nstr(norm(A), 6)}")

print("   Wronskian (remark to Theorem 59): det(B_h, D B_h) = (3/5) eta(sig)^8/eta(sig/2)^2, D = (1/2 pi i) d/d sig")
for sig in (mpc(0.3, 0.8), mpc(-1.4, 0.6)):
    B = Bh(sig); dB = diff(Bh, sig)/(2j*pi)
    print(f"  sig = {nstr(sig, 3)}:  {nstr(abs(B[0]*dB[1] - B[1]*dB[0] - mpf(3)/5*eta(sig)**8/eta(sig/2)**2), 3)}")

print("3. Leading coefficients")
tau = mpc(0, 6); A = Ah(tau)
print(f"  A_h at tau = 6i:  q^(-11/60) A_1 = {nstr(A[0]*exp(-2j*pi*tau*mpf(11)/60), 12)},  q^(1/60) A_2 = {nstr(A[1]*exp(2j*pi*tau/60), 12)}")
sig = mpc(0, 12); B = Bh(sig)
print(f"  B_h at sig = 12i: p^(1/120) B_1 = {nstr(B[0]*exp(1j*pi*sig/120), 12)},  p^(-71/120) B_2 = {nstr(B[1]*exp(-1j*pi*sig*mpf(71)/120), 12)}")

def ser(name, q, N=3000):           # Ramanujan's fifth-order functions
    out = mpc(0); A = mpc(1); B = mpc(1)
    for n in range(N):
        if name == 'f1':   term = q**(n*n + n)/A
        if name == 'f0':   term = q**(n*n)/A
        if name == 'psi1': term = q**(n*(n + 1)//2)*A
        if name == 'psi0': term = q**((n + 1)*(n + 2)//2)*A
        if name == 'F0':   term = q**(2*n*n)/B
        if name == 'F1':   term = q**(2*n*n + 2*n)/(B*(1 - q**(2*n + 1)))
        if name == 'phi0': term = q**(n*n)*B
        if name == 'phi1': term = q**((n + 1)**2)*B
        out += term
        if n > 5 and abs(term) < EPS and abs(q)**n < mpf(1)/2: break
        A *= 1 + q**(n + 1)
        B *= (1 + q**(2*n + 1)) if name in ('phi0', 'phi1') else (1 - q**(2*n + 1))
    return out
def L(r, al):                       # Mordell integral of v24, on the ray x = y/al
    f = lambda y: exp(-3*y*y/(2*al))*(cosh((3*r - 2)*y) + cosh((3*r - 1)*y))/cosh(3*y/2)
    return quad(f, [0, 1, 3, 8, 20, 60, 200, 800])/al
def Mvec(tau):
    t = -2j*pi*tau
    return sqrt(60*t/pi)*matrix([L(mpf(2)/5, 10*t), L(mpf(1)/5, 10*t)])
def vecs(tau):
    q = exp(2j*pi*tau); sig = -1/tau; p = exp(1j*pi*sig)
    qa = lambda a: exp(2j*pi*tau*a); pa = lambda a: exp(1j*pi*sig*a)
    Af = matrix([qa(mpf(11)/60)*ser('f1', q), qa(-mpf(1)/60)*ser('f0', q)])
    Apsi = matrix([2*qa(mpf(11)/60)*ser('psi1', q), 2*qa(-mpf(1)/60)*ser('psi0', q)])
    BF = matrix([pa(-mpf(1)/120)*(ser('F0', p) - 1), pa(mpf(71)/120)*ser('F1', p)])
    Bphi = matrix([pa(-mpf(1)/120)*ser('phi0', -p), pa(-mpf(49)/120)*ser('phi1', -p)])
    return Af, Apsi, BF, Bphi

print("4. The laws (F), (Psi) of Theorem 16 of v24 with the Mordell integrals, and the same with c times the homogeneous pair added (c = 0.7 - 0.2i)")
c = mpc(0.7, -0.2)
for tau in (mpc(0.3, 0.2), mpc(0, 0.3), mpc(-0.2, 0.5)):
    sig = -1/tau; Af, Apsi, BF, Bphi = vecs(tau); M = Mvec(tau); A = Ah(tau); B = Bh(sig)
    print(f"  tau = {nstr(tau, 3)}:  (F) {nstr(norm(Af - M - pref(tau)*K*BF), 3)}   (Psi) {nstr(norm(Apsi + M - pref(tau)*SS*Bphi), 3)}"
          f"   with c: {nstr(norm(Af + c*A - M - pref(tau)*K*(BF + c*B)), 3)}, {nstr(norm(Apsi + c*A + M - pref(tau)*SS*(Bphi + c*SG*B)), 3)}")

print("5. Corollary K: diag(1,-1) B_h(sig) = (1/12) diag(e^{pi i/120}, e^{49 pi i/120}) u(sig + 1), u the generator of v69")
def u69(tau):                       # u = v0 + 60 v1 of v69, from Weber's functions; r = e^{pi i tau}
    r = exp(1j*pi*tau)
    lf = lambda sgn: sum(log(1 + sgn*r**(2*n + 1)) for n in range(0, 400) if abs(r)**(2*n + 1) > EPS)
    f = exp(-1j*pi*tau/24 + lf(1)); f1 = exp(-1j*pi*tau/24 + lf(-1))
    f2 = sqrt(2)*exp(1j*pi*tau/12)*qp(-r*r, r*r)
    th3 = theta(tau)[1]; chi0 = (f1**8 - f2**8)/f**8
    g, h, dg, dh = rr(tau)
    f9 = exp(-9j*pi*tau/24 + 9*lf(1))
    return th3*chi0*f9*matrix([h, -g]) + 60*th3**(-3)*f9*matrix([dh, -dg])
for sig in (mpc(0.3, 0.8), mpc(-1.4, 0.6), mpc(0.2, 1.7)):
    D = matrix([[exp(1j*pi/120), 0], [0, exp(49j*pi/120)]])
    print(f"  sig = {nstr(sig, 3)}:  {nstr(norm(SG*Bh(sig) - D*u69(sig + 1)/12), 3)}")

print("6. Theorem 61: phi0(r), phi1(r) at r = e^{pi i tau'}, tau' = 1 - 1/w")
c1 = 1/cos(4*pi/15) + 1/cos(pi/15); c0 = 1/cos(7*pi/15) + 1/cos(2*pi/15)
lim = sqrt(15)/30*SS*matrix([c1, c0])
print(f"  (sqrt(15)/30) S (sec(4pi/15) + sec(pi/15), sec(7pi/15) + sec(2pi/15)) = ({nstr(lim[0], 25)}, {nstr(lim[1], 25)})")
for al in (mpf(50), mpc(400, 150), mpf(10)**4):
    print(f"  alpha = {nstr(al, 4)}:  3 alpha L(2/5, alpha)/pi - (sec + sec) = {nstr(abs(3*al*L(mpf(2)/5, al)/pi - c1), 3)},"
          f"  the same for 1/5: {nstr(abs(3*al*L(mpf(1)/5, al)/pi - c0), 3)};  |alpha L| <= C_r: {abs(al*L(mpf(2)/5, al)) <= pi*c1/3 and abs(al*L(mpf(1)/5, al)) <= pi*c0/3}")
for w in (mpc(0, 2), mpc(0.5, 2), mpc(0, 6), mpc(-0.5, 6), mpc(0, 20), mpc(0.5, 20), mpc(0, 60)):
    taup = 1 - 1/w; r = exp(1j*pi*taup)
    a = ser('phi0', r); b = ser('phi1', r)
    t = -2j*pi*w; Af, Apsi, BF, Bphi = vecs(w)
    inv = sqrt(t/pi)/2*SS*(Apsi + Mvec(w))                 # the law (Psi) solved for B_phi
    print(f"  w = {nstr(w, 3)}, |r| = {nstr(abs(r), 5)}:  phi0(r) = {nstr(a, 8)}, phi1(r) = {nstr(b, 8)};  |B_phi - inverted law| = {nstr(norm(Bphi - inv), 3)}")
for rho in ('0.9', '0.99', '0.999', '0.9999'):
    r = -mpf(rho)
    print(f"  r = -{rho}:  phi0 = {nstr(ser('phi0', r, 40000).real, 12)},  phi1 = {nstr(ser('phi1', r, 40000).real, 12)}")
