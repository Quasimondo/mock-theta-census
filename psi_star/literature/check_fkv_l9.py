"""L9 question 1: Faddeev-Kashaev-Volkov, hep-th/0006156v1, (21), (30), (31) (p. 15, 17, page images)
against Lemma 4.2 (ii) of papers/zfamily-1-exact-formula/main.tex.
(a) FKV e_b(z) (21), q_F = e^{i pi b^2}, qbar = e^{-i pi/b^2}, equals our Phi_b(z) (q = e^{2 pi i b^2}, p = e^{-pi i/b^2}).
(b) the constants: FKV e^{-i pi(1-4c_b^2)/12} = -ib (q;q)/(p^2;p^2), and e^{+i pi(1-4c_b^2)/12} = (i/b)(p^2;p^2)/(q;q).
(c) the first transform itself, numerically, on the contour C of the paper (rays at angles pi-delta and delta)."""
from mpmath import mp, mpc, exp, pi, qp, quad, inf, mpf, sqrt
mp.dps = 30
I = mpc(0, 1)
def Phi(y, b):
    x = b*b; q = exp(2*pi*I*x); p = exp(-pi*I/x)
    return qp(-exp(pi*I*x)*exp(2*pi*b*y), q)/qp(-p*exp(2*pi*y/b), p*p)  # q^{1/2} = e^{pi i x}, not the principal root
def eFKV(z, b):
    cb = I*(b+1/b)/2; qF = exp(I*pi*b*b); qb = exp(-I*pi/(b*b))
    return qp(exp(2*pi*(z+cb)*b), qF**2)/qp(exp(2*pi*(z-cb)/b), qb**2)
ok = True
for b in [mpc(1.1, 0.3), mpc(0.8, 0.5), mpc(1.3, 0.05)]:
    x = b*b; q = exp(2*pi*I*x); p = exp(-pi*I/x); cb = I*(b+1/b)/2
    for y in [mpc(0.3, 0.1), mpc(-0.7, 0.2), mpc(0.1, -0.4)]:
        d = abs(Phi(y, b)/eFKV(y, b) - 1)
        ok &= d < mpf(10)**-20
    k1 = exp(-I*pi*(1-4*cb**2)/12); k2 = -I*b*qp(q, q)/qp(p*p, p*p)
    k3 = exp(I*pi*(1-4*cb**2)/12); k4 = (I/b)*qp(p*p, p*p)/qp(q, q)
    print(f"b={b}: (a) e_b = Phi_b; (b) {abs(k1/k2-1) < 1e-20} {abs(k3/k4-1) < 1e-20}")
    ok &= abs(k1/k2-1) < 1e-20 and abs(k3/k4-1) < 1e-20
# (c) one numerical transform: int_C Phi_b(y) e^{2 pi i rho y} dy, C = rays e^{i(pi-delta)} t and e^{i delta} t
mp.dps = 20
b = mpc(1.1, 0.3); x = b*b; q = exp(2*pi*I*x); p = exp(-pi*I/x); cb = I*(b+1/b)/2; delta = mpf(0.3)
for rho in [mpc(0.2, -0.5), mpc(-0.3, -0.8)]:
    f = lambda y: Phi(y, b)*exp(2*pi*I*rho*y)
    eR, eL = exp(I*delta), exp(I*(pi-delta))
    grid = [mpf(j)/4 for j in range(0, 41)] + [12, 16, 24, 32]
    val = quad(lambda t: f(eR*t)*eR, grid[:30]) - quad(lambda t: f(eL*t)*eL, grid)
    rhs = -I*b*qp(q, q)/qp(p*p, p*p)*exp(2*pi*I*cb*rho)/Phi(-rho-cb, b)
    good = abs(val/rhs-1) < 1e-8
    print(f"(c) rho={rho}: Im(rho e^-i delta)={float((rho*exp(-I*delta)).imag):.2f}, agree {good}  (|rel diff| {float(abs(val/rhs-1)):.1e})")
    ok &= good
print("PASS" if ok else "FAIL")
