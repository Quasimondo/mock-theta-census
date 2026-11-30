"""Addendum v68: scalar laws on the theta group (Theorem 55) and laws without freedom (Proposition W and its corollaries).
Notation: Im tau > 0, R = e^(pi i tau), q = R^2; Weber f, f1, f2; theta3 = phi(R); chi0 = (f1^8 - f2^8)/f^8; Z = f^(-24).
   base solution  y[lam, sig] = theta3 chi0^delta f^(-24 lam),  delta = (1 - sig)/2:   y(-1/tau) = sig (-i tau)^(1/2) y(tau),  y = R^lam (1 + O(R))
 Part a (30 digits):
   the law and the leading term of y[lam, sig] for (lam, sig) = (-1/6, -), (-1/8, -), (2/3, -), (0.3, +), (-0.4, +)
   at the cusp 1 (tau = 1 - 1/w):  |y| / (|w|^(1/2) e^(pi (delta - 1/4 + 2 lam) Im w)) -> 2 8^(-delta) 2^(-12 lam)
   order 2:  |m(-R)| <= (5/4) (1-rho)^(-2) exp((1/2 + pi^2/12)/eps)  at sample points;   the law of Theorem 51 for Yhat + E(Z) y[-1/8, -]
   order 3:  the scalar law  F33(tau) + (-i tau)^(-1/2) F33(-1/tau) = N33(tau),  F33 = 2 R^(2/3) omega(-R)   ((W3), third component)
             |omega(-R)| <= (1-rho)^(-1) exp(2/eps)  at sample points
   order 2, full modular group:  y1 = q^(-1/8) m(q):  y1(sigma) + (-i sigma)^(-1/2) y1(-1/sigma) = mu-integral + theta term   (Theorem 49)
Usage: python3 scalar_laws.py"""
from mpmath import mp, mpf, mpc, qp, quad, exp, pi, sqrt, nstr, log, cosh, inf
mp.dps = 30
I = mpc(0, 1)
ns = lambda x: nstr(abs(x), 3)
def frakm(q):
    N = int(8 + sqrt(2*mp.dps*2.4/abs(log(abs(q)))))
    return (1 + 4*sum(q**(mpf(n*(n + 1))/2)/(1 + q**n) for n in range(1, N)))/(4*qp(-q, q)**2*qp(q, q))
def phi(r):
    N = int(4 + sqrt(mp.dps*2.4/abs(log(abs(r)))))
    return 1 + 2*sum(r**(n*n) for n in range(1, N))
def weber(tau):
    R = exp(I*pi*tau)
    return exp(-I*pi*tau/24)*qp(-R, R*R), exp(-I*pi*tau/24)*qp(R, R*R), sqrt(2)*exp(I*pi*tau/12)*qp(-R*R, R*R)
def logf(tau):                       # a holomorphic logarithm of f on the upper half-plane
    R = exp(I*pi*tau)
    N = int(10 + mp.dps*2.4/abs(log(abs(R))))
    return -I*pi*tau/24 + sum(mp.log1p(R**(2*n + 1)) for n in range(N))
def ybase(tau, lam, sig):
    f, f1, f2 = weber(tau); R = exp(I*pi*tau)
    y = phi(R)*exp(-24*lam*logf(tau))
    if sig < 0: y *= (f1**8 - f2**8)/f**8
    return y
def Zf(tau): return exp(-24*logf(tau))
def omega(q):
    s = 0; n = 0
    while True:
        t = q**(2*n*(n + 1))/qp(q, q*q, n + 1)**2; s += t
        if abs(q)**(2*n*(n + 1)) < mpf(10)**(-mp.dps - 5): return s
        n += 1

print("base solutions y[lam, sig]:  |y(-1/tau) - sig (-i tau)^(1/2) y(tau)|;  |y R^(-lam) - 1| at tau = 8i;  cusp constant / (2 8^(-delta) 2^(-12 lam)) at w = 0.3 + 7i")
for lam, sig in ((-mpf(1)/6, -1), (-mpf(1)/8, -1), (mpf(2)/3, -1), (mpf('0.3'), 1), (mpf('-0.4'), 1)):
    d = (1 - sig)//2
    out = []
    for tau in (mpc('-0.3', '0.8'), mpc('0.45', '1.1')):
        out.append(ns(ybase(-1/tau, lam, sig) - sig*sqrt(-I*tau)*ybase(tau, lam, sig)))
    t8 = mpc(0, 8); lead = ybase(t8, lam, sig)*exp(-I*pi*lam*t8) - 1
    w = mpc('0.3', '7'); tau = 1 - 1/w
    cst = abs(ybase(tau, lam, sig))/(sqrt(abs(w))*exp(pi*(d - mpf(1)/4 + 2*lam)*w.imag))/(2*mpf(8)**(-d)*mpf(2)**(-12*lam))
    print(f"  lam = {nstr(lam, 4)}, sig = {sig:+d}:  {', '.join(out)};  {ns(lead)};  {nstr(cst, 12)}")

print("order 2, theta group:  bound for m(-R) (value, bound):")
for R in (mpc('-0.7', '0'), mpc('0.5', '0.6'), mpc('0', '-0.9'), mpc('-0.93', '0'), mpc('0.95', '0')):
    r = abs(R); eps = -log(r)
    print("   R =", nstr(R, 3), ":", nstr(abs(frakm(-R)), 5), "<=", nstr(mpf(5)/4/(1 - r)**2*exp((mpf(1)/2 + pi**2/12)/eps), 5))
print("order 2: homogeneous part of the law of Theorem 51 for y[-1/8, -] E(Z), E = 1, Z, exp(Z):")
for u in (mpc('-0.3', '0.8'), mpc('0.45', '1.1')):
    c = (-I*u)**(-mpf(1)/2)
    print("   u =", nstr(u, 3), ":", ", ".join(ns(E(Zf(u))*ybase(u, -mpf(1)/8, -1) + c*E(Zf(-1/u))*ybase(-1/u, -mpf(1)/8, -1)) for E in (lambda z: 1, lambda z: z, exp)))

print("order 3:  F33 = 2 R^(2/3) omega(-R):  |F33(tau) + (-i tau)^(-1/2) F33(-1/tau) - N33(tau)|:")
k3 = -2*sqrt(3)*exp(-I*pi/4)
def g2(z): return sum((n + mpf(1)/3)*exp(3*I*pi*(n + mpf(1)/3)**2*z) for n in range(-40, 41))
for tau in (mpc('0.2', '0.9'), mpc('-0.35', '1.1'), mpc('0', '1')):
    F = lambda t: 2*exp(2*I*pi*t/3)*omega(-exp(I*pi*t))
    # N33 = k3 int_0^{i inf} (-g2(z)) (z + tau)^(-1/2) dz,  z = i v;  near v = 0 the theta series needs many terms: use enough
    def gs(v):
        N = int(6 + sqrt(40/(3*v))) if v > 0 else 50
        return sum((n + mpf(1)/3)*exp(-3*pi*(n + mpf(1)/3)**2*v) for n in range(-N, N + 1))
    N33 = k3*quad(lambda v: -gs(v)*(I*v + tau)**(-mpf(1)/2)*I, [mpf('1e-3'), 0.01, 0.1, 1, 4, 12, 40, 120])
    # the piece 0 < v < 1e-3: g2(iv) = O(e^(-c/v)) there (g2 is a cusp form), so it is below 10^-30
    print("   tau =", nstr(tau, 3), ":", ns(F(tau) + (-I*tau)**(-mpf(1)/2)*F(-1/tau) - N33))
print("order 3:  bound for omega(-R) (value, bound):")
for R in (mpc('-0.7', '0'), mpc('0.5', '0.6'), mpc('0', '-0.9'), mpc('-0.93', '0'), mpc('0.95', '0')):
    r = abs(R); eps = -log(r)
    print("   R =", nstr(R, 3), ":", nstr(abs(omega(-R)), 5), "<=", nstr(exp(2/eps)/(1 - r), 5))

print("order 2, full modular group:  y1(sigma) = q^(-1/8) m(q):  |y1(sigma) + (-i sigma)^(-1/2) y1(-1/sigma) - mu - Theta|:")
for sg in (mpc('-0.3', '0.8'), mpc('0.45', '1.1')):
    y1 = lambda s: exp(-I*pi*s/4)*frakm(exp(2*I*pi*s))
    mu = quad(lambda s: exp(I*pi*sg*s*s)/cosh(pi*s), [0, 1, 3, 8, 30])
    Rr = exp(I*pi*sg); Th = exp(-I*pi*sg/4)*phi(Rr)**4/(4*qp(Rr*Rr, Rr*Rr)**3)
    print("   sigma =", nstr(sg, 3), ":", ns(y1(sg) + (-I*sg)**(-mpf(1)/2)*y1(-1/sg) - mu - Th))
