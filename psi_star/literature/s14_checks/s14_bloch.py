# S14 (c): the three 'neither' exponents; [xi] in the Bloch group of Q(y) and the Bloch-Wigner D at the complex embeddings.
from mpmath import mp, mpf, polyroots, polylog, log, arg, im, re, pi, fabs, identify
mp.dps = 40
def D(z):  # Bloch-Wigner
    return im(polylog(2, z)) + arg(1 - z) * log(abs(z))
def L(x):  # Rogers dilogarithm, 0<x<1
    return polylog(2, x) + log(x) * log(1 - x) / 2
cases = [  # (name, coefficients high->low, xi as function of y, kappa formula from S14, printed kappa)
 ("y^3+y^2=1", [1, 1, 0, -1], lambda y: -y, lambda y: (-log(y)**2 + polylog(2, -y) + pi**2/12)/(4*pi**2), "0.0024569"),
 ("y^4+y^3=1", [1, 1, 0, 0, -1], lambda y: -y, lambda y: (-mpf(3)/2*log(y)**2 + polylog(2, -y) + pi**2/12)/(4*pi**2), "0.0017469"),
 ("y^3+y=1",   [1, 0, 1, -1], lambda y: y,  lambda y: (-3*log(y)**2 + 2*(pi**2/6 - polylog(2, y)))/(4*pi**2), "0.0286958"),
]
for name, c, xi, kap, printed in cases:
    rts = polyroots(c, maxsteps=200, extraprec=200)
    real = [r for r in rts if fabs(im(r)) < mpf(10)**-30]
    cplx = [r for r in rts if im(r) > mpf(10)**-30]
    print("==", name, " real roots:", [mp.nstr(re(r), 15) for r in real], " complex pairs:", len(cplx))
    for r in real:
        y = re(r)
        if y > 0:
            k = kap(y); print("   positive real root y =", mp.nstr(y, 20), " kappa =", mp.nstr(k, 12), "(S14:", printed + ")")
            x = xi(y); w = (1 - x) / x**0  # check xi ∧ (1 - xi) = 0 mod torsion via the defining relation
            print("   1 - xi =", mp.nstr(1 - x, 20))
    for r in cplx:
        z = xi(r); print("   complex embedding: xi =", mp.nstr(z, 15), "  D(xi) =", mp.nstr(D(z), 25))
