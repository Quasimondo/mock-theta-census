"""L10 question 1: the value of Phi_b(0).
 - paper (z-family, Lemma 4.1 (i)): Phi_b(0)^2 = q^{1/24} p^{-1/12} = e^{pi i (b^2 + b^-2)/12}
 - FKV hep-th/0006156v1 (16), p. 15: e_b(z) e_b(-z) = e^{i pi z^2 - i pi (1 + 2 c_b^2)/6}
 - Garoufalidis-Kashaev 1304.2705v1, p. 2: Phi_b(x)Phi_b(-x) = e^{pi i x^2} Phi_b(0)^2, Phi_b(0) = q^{1/24} qtilde^{-1/24}
   (q = e^{2 pi i b^2}, qtilde = e^{-2 pi i b^-2}).
Phi_b from the product formula (GK (1) = FKV (21) = paper), at complex b, and from Faddeev's integral (FKV (15)) at b = 1.1+0.3i."""
from mpmath import mp, mpc, mpf, exp, pi, qp, quad, sinh, inf
mp.dps = 25
I = mpc(0, 1)
def Phi(y, b):
    x = b*b; q = exp(2*pi*I*x); p = exp(-pi*I/x)
    return qp(-exp(pi*I*x)*exp(2*pi*b*y), q)/qp(-p*exp(2*pi*y/b), p*p)
def Phi_int(z, b, eps=mpf('0.3')):  # FKV (15): exp(1/4 int e^{-2izx}/(sinh(xb) sinh(x/b) x) dx), singularity at 0 below the contour
    f = lambda t: (lambda x: exp(-2*I*z*x)/(sinh(x*b)*sinh(x/b)*x))(t + I*eps)
    return exp(quad(f, [-inf, -5, -1, 0, 1, 5, inf])/4)
for b in [mpc('1.1', '0.3'), mpc('0.7', '0.4')]:
    x = b*b; q = exp(2*pi*I*x); qt = exp(-2*pi*I/x); p = exp(-pi*I/x); cb = I*(b+1/b)/2
    P0 = Phi(0, b)
    print(f"b = {b}")
    print("  Phi_b(0)^2 / e^{pi i(b^2+b^-2)/12}     =", mp.nstr(P0**2/exp(pi*I*(b*b+1/(b*b))/12), 15), "(paper; FKV (16) gives", mp.nstr(exp(-I*pi*(1+2*cb**2)/6)/exp(pi*I*(b*b+1/(b*b))/12), 15), ")")
    print("  Phi_b(0) / (q^{1/24} qt^{-1/24}) [GK p.2] =", mp.nstr(P0/(exp(2*pi*I*x/24)*exp(2*pi*I/x/24)), 15))
    print("  Phi_b(0)^2 / (q^{1/24} qt^{-1/24})        =", mp.nstr(P0**2/(exp(2*pi*I*x/24)*exp(2*pi*I/x/24)), 15))
    y = mpc('0.3', '-0.2'); print("  inversion Phi(y)Phi(-y)/(Phi(0)^2 e^{pi i y^2}) =", mp.nstr(Phi(y, b)*Phi(-y, b)/(P0**2*exp(pi*I*y*y)), 15))
b = mpc('1.1', '0.3')
for z in [mpc(0, 0), mpc('0.2', '0.1')]:
    print(f"FKV (15) integral vs product at z = {z}: ratio", mp.nstr(Phi_int(z, b)/Phi(z, b), 15))

# L10 question 2: Andersen-Kashaev 1109.6295v2 (65), (67), p. 37 = GK 2008.12465v2 (17), p. 5 (with N = 1):
# log Phi_b(x/(2 pi b)) = Li2(-e^x)/(2 pi i b^2) + (2 pi i b^2) B_2(1/2)/2 * d^2/dx^2 Li2(-e^x) + O(b^6)
from mpmath import polylog, bernpoly, mpf, log
print("expansion (65) with two terms (error should scale like |b|^6):")
prev = None
for s in [mpf('0.4'), mpf('0.3'), mpf('0.2'), mpf('0.15')]:
    b = s*exp(I*mpf('0.35'))      # b^2 in the upper half plane, Re b^2 > 0
    X = mpc('0.4', '1.2')        # |Im X| < pi
    lhs = log(Phi(X/(2*pi*b), b))
    tau2 = 2*pi*I*b*b
    rhs = polylog(2, -exp(X))/tau2 + tau2*bernpoly(2, mpf(1)/2)/2*polylog(0, -exp(X))
    d = lhs-rhs; d -= 2*pi*I*mp.nint(mp.im(d)/(2*pi))   # compare modulo 2 pi i (branch of the principal log)
    err = abs(d)
    print(f"  |b| = {s}: |error| = {mp.nstr(err, 3)}" + (f", log-slope {mp.nstr(log(prev/err)/log(sprev/s), 3)}" if prev else ""))
    prev, sprev = err, s

# L10 question 4: Andersen-Hansen math/0506456v1, p. 3 and Theorem 1, p. 5:
# J'_K(r) = sum_{m<r} xi^{-m r} prod_{l<=m}(1 - xi^{r-l})(1 - xi^{r+l}), xi = e^{2 pi i/r}  (top colour lambda = r)
#         ~ 3^{-1/4} r^{3/2} exp(r Vol/(2 pi)),  Vol(4_1) = 2 D(e^{i pi/3}) = 2.029883...
from mpmath import clsin
Vol = 2*clsin(2, pi/3)   # D(e^{i pi/3}) = Cl_2(pi/3) = 1.0149416...
print("D(e^{i pi/3}) =", mp.nstr(clsin(2, pi/3), 12), " Vol(4_1) =", mp.nstr(Vol, 12))
mp.dps = 30
for r in [100, 200, 400, 800]:
    xi = exp(2*pi*I/r); tot = mpf(0); prod = mpc(1)
    for m in range(r):
        if m: prod *= (1 - xi**(r-m))*(1 - xi**(r+m))
        tot += xi**(-m*r)*prod
    pred = mpf(3)**(-mpf(1)/4)*mpf(r)**(mpf(3)/2)*exp(r*Vol/(2*pi))
    print(f"  r = {r}: J'/prediction = {mp.nstr(tot/pred, 10)}")
