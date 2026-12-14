# Comparison of the dual factor lemmas (P238 of v210, P268 of v218, P292 of v228) with
# S. Garoufalidis, R. Kashaev, "Resurgence of Faddeev's quantum dilogarithm", arXiv:2008.12465v2.
# Part D: the same for M. Aljanabi, K. Mondal, arXiv:2611.36965v1.
# Numerical checks of the dictionary. Double precision (numpy); Laplace integrals by Gauss-Legendre
# quadrature on panels; the sums over n cut at N = 2000 with the tail of sum 1/n^2 added at s = 0.
import numpy as np, mpmath as mp, sys, time
t0 = time.time(); ok = True
pi = np.pi; N = 2000
n = np.arange(1, N + 1, dtype=float)[:, None]
sg = np.where(n % 2 == 0, 1.0, -1.0)
T0 = pi**2 / 6 - np.sum(1 / n**2); T1 = -pi**2 / 12 - np.sum(sg / n**2)
gx, gw = np.polynomial.legendre.leggauss(40)
def nodes(R, panels=60):
    ed = np.linspace(0, R, panels + 1); h = (ed[1:] - ed[:-1]) / 2; m = (ed[1:] + ed[:-1]) / 2
    return (m[:, None] + h[:, None] * gx[None, :]).ravel(), (h[:, None] * gw[None, :]).ravel()
def y(w): return w / (1 - w)
def rho(z, s, sign):          # sign=+1: rho-hat of Lemma P238; sign=-1: with (-1)^n (the paper's form)
    a = np.exp(1j * s[None, :] / (pi * n)); wt = (1.0 if sign == 1 else sg) / (pi * n)**2
    return np.sum(wt * (y(z * a) + y(z / a)) / 2, axis=0) + (T0 if sign == 1 else T1) / pi**2 * y(z)
def laplace_rho(z, tau, theta, sign):
    e = np.exp(1j * theta); a = (e / tau).real; r, w = nodes(40 / a)
    return e * np.sum(w * np.exp(-r * e / tau) * rho(z, r * e, sign))
def G(xi, zG):                # formula (9) of the paper
    tot = np.sum(sg / n**2 * (1 / (1 + np.exp(xi[None, :] / n - zG)) + 1 / (1 + np.exp(-xi[None, :] / n - zG))), axis=0)
    return (tot + T1 * 2 / (1 + np.exp(-zG))) / (2j * pi)
def laplace_G(zG, tG, theta):
    e = np.exp(1j * theta); a = (e / tG).real; r, w = nodes(40 / a)
    return e * np.sum(w * np.exp(-r * e / tG) * G(r * e, zG))
def poch(a, q):
    r = 1.0 + 0j; x = a
    for k in range(100000):
        r *= (1 - x); x *= q
        if abs(x) < 1e-18: break
    return r
def li2(w): return complex(mp.polylog(2, mp.mpc(w)))
def close(a, b): return abs(np.exp(a - b) - 1)

print("A. The quotient of Lemmas P268/P292 is Faddeev's function; Theorem 1.3 of the paper in our variables")
for tau, uh in [(0.3 * np.exp(1j * pi / 3), 1.2 + 0.2j), (0.25 * np.exp(5j * pi / 12), 2.0 - 0.1j), (0.2 * np.exp(1j * pi / 6), 1.0471975512 + 0.0j)]:
    z = np.exp(1j * uh); Q = np.exp(-2 * tau); p2 = np.exp(-2 * pi**2 / tau); zt0 = np.exp(-pi * uh / tau)
    quot = poch(zt0, p2) / poch(z, Q)
    # (53) with b = beta, beta^2 = i*pi/tau (Im beta^2 > 0), x = beta*(i(uh - pi) + tau)/(2 pi)
    beta = np.sqrt(1j * pi / tau); x = beta * (1j * (uh - pi) + tau) / (2 * pi); cb = 0.5j * (beta + 1 / beta)
    q = np.exp(2j * pi * beta**2); qt = np.exp(-2j * pi / beta**2)
    Phi = poch(np.exp(2 * pi * beta * (x + cb)), q) / poch(np.exp(2 * pi * (x - cb) / beta), qt)
    d1 = abs(Phi / quot - 1)
    # Theorem 1.3 at b^2 = tau_G = -i*tau/pi (b = 1/beta), z_G = i(uh - pi) + tau; Re tau_G = Im tau/pi > 0
    tG = -1j * tau / pi; zG = 1j * (uh - pi) + tau
    d2 = close(li2(-np.exp(zG)) / (2j * pi * tG) + laplace_G(zG, tG, 0.0), np.log(quot))
    # the same in our variables: base point w = z*e^tau, sum with (-1)^n, ray of direction pi/2
    w = z * np.exp(tau)
    d3 = close(li2(w) / (2 * tau) + laplace_rho(w, tau, pi / 2, -1), np.log(quot))
    # Lemma P292 (b): base point z, no sign, rays of directions pi/2, pi/4, pi/12
    d4 = [close(li2(z) / (2 * tau) - np.log(1 - z) / 2 + laplace_rho(z, tau, th, 1), np.log(quot)) for th in (pi / 2, pi / 4, pi / 12)]
    print("  tau = %.4f%+.4fi, u-hat = %.4f%+.4fi, |z~_0| = %.2e" % (tau.real, tau.imag, uh.real, uh.imag, abs(zt0)))
    print("    |Phi_beta(x)/quotient - 1| (products, formula (53))          : %.1e" % d1)
    print("    Theorem 1.3 at b^2 = -i tau/pi, integral over xi >= 0        : %.1e" % d2)
    print("    the same in our variables (base point z e^tau, (-1)^n)       : %.1e" % d3)
    print("    Lemma P292 (b), base point z, directions pi/2, pi/4, pi/12   : %.1e, %.1e, %.1e" % tuple(d4))
    ok = ok and d1 < 1e-12 and d2 < 1e-8 and d3 < 1e-8 and max(d4) < 1e-8

print("B. The one-sided product: formula (24) of the paper and Lemma P238 (a)")
tG = 0.05 + 0.1j; zG = -0.5 + 0.3j
q = np.exp(2j * pi * tG)
lhs = np.log(poch(-np.sqrt(q) * np.exp(zG), q))
L = laplace_G(zG, tG, pi / 2); dil = li2(-np.exp(zG)) / (2j * pi * tG)
dA = abs(lhs - L); dB = close(lhs, dil + L)
print("    |log(-q^(1/2)e^z; q) - L^(pi/2)G|, as printed in (24)            : %.2f" % dA)
print("    with the term Li2(-e^z)/(2 pi i tau) added                       : %.1e" % dB)
ok = ok and dB < 1e-8 and dA > 0.1
tau = 0.3 * np.exp(1j * pi / 5); z = 0.3 + 0.4j
dC = close(li2(z) / (2 * tau) - np.log(1 - z) / 2 + laplace_rho(z, tau, 0.0, 1), -np.log(poch(z, np.exp(-2 * tau))))
print("    Lemma P238 (a) at tau = 0.3e^(i pi/5), z = 0.3 + 0.4i            : %.1e" % dC)
ok = ok and dC < 1e-8
print("C. The residues of G (formula (10) of the paper) and the jump across one line (formula (23))")
zG = -0.5 + 0.3j; tG = 0.05 + 0.1j
for nn, m in [(1, 0), (2, 0), (-1, -1), (3, 1)]:
    xi0 = nn * (zG + (2 * m + 1) * 1j * pi)
    ph = np.exp(2j * pi * (np.arange(400) + 0.5) / 400); rad = 0.05
    res = np.sum(G(xi0 + rad * ph, zG) * rad * ph) / 400
    Cn = (-1)**nn / (2j * pi * nn)
    print("    n = %2d, m = %2d: residue/C_n = %.12f%+.1ei" % (nn, m, (res / Cn).real, (res / Cn).imag))
    ok = ok and abs(res / Cn + 1) < 1e-9
# rays on both sides of the line through -xi_{-1} = -(zG - i pi) (the first line met when turning from 0 to pi/2)
wall = np.angle(-(zG - 1j * pi)); nxt = np.angle(-(zG - 3j * pi))
tG = 0.4 + 0.6j
f0 = laplace_G(zG, tG, wall - 0.2); f1 = laplace_G(zG, tG, (wall + nxt) / 2)
jump = np.log(1 + np.exp((zG - 1j * pi) / tG))
print("    tau = 0.4 + 0.6i; line at %.2f deg, next at %.2f deg; |log(1 + e^(z/tau) q~^(1/2))| = %.4f" % (np.degrees(wall), np.degrees(nxt), abs(jump)))
print("    |f_1 - f_0 - log(...)| = %.1e;  |f_0 - f_1 - log(...)| (as printed in (23)) = %.4f" % (abs(f1 - f0 - jump), abs(f0 - f1 - jump)))
ok = ok and abs(f1 - f0 - jump) < 1e-9 and abs(f0 - f1 - jump) > 0.01
print("D. Aljanabi-Mondal, arXiv:2611.36965v1: Proposition 3.1 and Theorem 3.8, formula (3.10), in their variables")
def e1(x): return np.exp(2j * pi * x)
def BAM(xi, r1, r2):          # their Proposition 3.1, sum over n != 0 cut at N with the tail added at xi = 0
    full = li2(e1(r2)) + li2(e1(-r2)) if r2 % 1 else pi**2 / 3
    tot = np.sum(e1(n * r2) / n**2 / (1 - e1(r1) * np.exp(-xi[None, :] / n)) + e1(-n * r2) / n**2 / (1 - e1(r1) * np.exp(xi[None, :] / n)), axis=0)
    tl = full - np.sum(e1(n * r2) / n**2 + e1(-n * r2) / n**2)
    return (tot + tl / (1 - e1(r1))) / (2j * pi)
def fAM(r1, r2, tA):
    tot = 0j
    for k in range(4000):
        x = e1((k + r2) * tA - r1)
        tot += np.log(1 - x)
        if abs(x) < 1e-18: break
    return tot
for tau, uh, r2 in [(0.3 * np.exp(1j * pi / 3), pi / 3, 0.0), (0.2 * np.exp(1j * pi / 6), 2.0, 0.0), (0.3 * np.exp(1j * pi / 3), pi / 3, 0.5), (0.3 * np.exp(1j * pi / 3), 4.0, 0.3)]:
    tA = 1j * tau / pi; r1 = -uh / (2 * pi)                # Re tA < 0, Im tA > 0; e(-r1) = e^{i u-hat}
    a = (-1 / tA).real; r, w = nodes(40 / a)
    Spi = -np.sum(w * np.exp(r / tA) * BAM(-r, r1, r2))    # Laplace integral over the negative axis
    lhs = li2(e1(-r1)) / (2j * pi * tA) - (r2 - 0.5) * np.log(1 - e1(-r1)) + Spi
    rho1 = r2 % 1; rho2 = -r1 - np.ceil(-r1) + 1           # {-S r}
    rhs = fAM(r1, r2, tA) - fAM(rho1, rho2, -1 / tA)
    d = close(lhs, rhs)
    extra = ""
    if r2 == 0.0:
        z = np.exp(1j * uh)
        quot = poch(np.exp(-pi * uh / tau), np.exp(-2 * pi**2 / tau)) / poch(z, np.exp(-2 * tau))
        dq = close(-rhs, np.log(quot))
        # their Borel transform against rho-hat: -B(psi)(xi) d xi = rho-hat(z, s) ds with xi = i s/pi
        sv = np.array([0.3, 1.1 + 0.4j, 2.5j]); db = np.max(np.abs(-BAM(1j * sv / pi, r1, 0.0) * 1j / pi - rho(z, sv, 1)))
        extra = ";  -(f_r - f_{-Sr}) against log of our quotient: %.1e;  -B(psi) dxi/ds against rho-hat: %.1e" % (dq, db)
        ok = ok and dq < 1e-10 and db < 1e-10
    print("    tau = %.4f%+.4fi, u-hat = %.4f, r2 = %.1f: (3.10): %.1e%s" % (tau.real, tau.imag, uh, r2, d, extra))
    ok = ok and d < 1e-8
print("time %.0f s" % (time.time() - t0))
print("all checks passed: %s" % ok)
sys.exit(0 if ok else 1)
