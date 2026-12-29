# The number of odd-even partitions, II -- the exponents in the proof of Theorem 16.1.
#
# Floating point only (math), no arguments, a second. Every number is an "exponent" x of the proof: a bound
# C t^{-C} e^{x/t} for an integrand, |e^{n tau}| included, where t = sqrt(V)/(4 sqrt(n)), so that n t = V/(16 t).
# The limit is V/8: e^{V/(8t)} = e^{(sqrt(V)/2) sqrt(n)}. The program evaluates the closed expressions of the proof,
# those that depend on sigma on a grid of the step 1e-4, and checks that all are below V/8 and that the
# conditions used on the way (bases below 1, positive rates) hold.
import math, sys
ALL = []
def report(name, ok):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name)
# V = Cl_2(pi/3), by the series sum sin(k pi/3)/k^2 with the Euler-Maclaurin-free tail bound 1/N
V = sum(math.sin(k*math.pi/3)/k**2 for k in range(1, 6000001))
A0 = math.pi**2/20; lam = math.sqrt(15); Lam = math.sqrt(224)
kJ = math.sqrt(V)/8; rho1 = 1.95; R = 0.385; g0 = A0; g1 = 0.2; k0 = 0.157
lim = V/8; base = V/16
print("V = %.10f, V/8 = %.5f, V/16 = %.5f, kappa_J = sqrt(V)/8 = %.5f, sqrt(V)/2 = %.5f" % (V, lim, base, kJ, math.sqrt(V)/2))
grid = lambda a, b: [a + (b - a)*k/int(round((b - a)*1e4)) for k in range(int(round((b - a)*1e4)) + 1)]
a = lambda s: V*s/(2*(1 + s*s))
def gam(s):
    w = math.atan(s); return max(0.0, (V/2)*math.sin(w) - V/(16*math.cos(w))) + 0.02

x_rest = base + math.pi**2/180
report("the rest of the circle: V/16 + pi^2/180 = %.5f" % x_rest, x_rest < lim)

# q = 1
x1a = base + max(A0/10, 0.032)
x1b = base + 0.032
c1 = 0.9*(1 + math.log(rho1/(0.9*g0)))
b1 = kJ*10/(math.e*rho1)
x1c = max(base + A0/(1 + s*s) + kJ*(math.log(kJ*(1 + s*s)/rho1) - 1) for s in grid(0, 3))
b1arc = kJ*math.sqrt(10)/(math.e*rho1); r1ray = base - kJ/math.sqrt(10)
report("q = 1: 3 <= |sigma| <= Lambda: %.5f; the term e^{0.032/t}: %.5f; lower end of the maximum: 0.9 (1 + ln(rho_1/(0.9 gamma_0))) = %.3f >= 1; "
       "j = J: base kappa_J (1 + 3^2)/(e rho_1) = %.4f < 1, largest exponent on |sigma| <= 3: %.5f; arcs: base %.4f < 1, exponent %.5f; rays: rate %.4f > 0"
       % (x1a, x1b, c1, b1, x1c, b1arc, base + A0/10, r1ray),
       x1a < lim and x1b < lim and c1 >= 1 and b1 < 1 and x1c < lim and b1arc < 1 and r1ray > 0)

# q = -1
xm_neg = base + 0.035
xm_8 = base + a(8)
G = grid(0.4, 8)
xm_g = max(base + a(s) - gam(s)/math.sqrt(1 + s*s) for s in G)
gmax = max(gam(s) for s in G); gmin = min(gam(s) for s in G)
c2 = 0.9*(1 + math.log(R/(0.9*gmax)))
b2 = kJ*math.sqrt(65)/(math.e*R)
xm_J = max(base + a(s) + kJ*(math.log(kJ*math.sqrt(1 + s*s)/R) - 1) for s in G)
G0 = grid(0, 0.4)
xm_k0 = max(base + a(s) - k0/(1 + s*s) for s in G0)
onlyJ = min(0.9*g1/(1 + s*s) for s in G0)
xm_J0 = max(base + a(s) + kJ*(math.log(kJ*(1 + s*s)/R) - 1) for s in G0)
b_low = 1/(4*math.e**2*R)
der = V/130 - V/2; r2ray = base - kJ/math.sqrt(65); x_upray = V/(2*math.sqrt(65))
report("q = -1: sigma <= 0: %.5f; 8 <= sigma <= Lambda: V/16 + a(8) = %.5f; 0.4 <= sigma <= 8: the term e^{-gamma/|tau|}: %.5f (gamma in [%.4f, %.4f]), "
       "lower end: 0.9 (1 + ln(R/(0.9 gamma))) >= %.4f >= 1, j = J: base kappa_J sqrt(65)/(e R) = %.4f < 1, exponent %.5f; "
       "0 <= sigma <= 0.4: the term e^{-kappa_0 kappa}: %.5f, 0.9 gamma_1/(1 + sigma^2) >= %.4f >= kappa_J (only j = J), exponent %.5f; "
       "lower ray: 1/(4 e^2 R) = %.4f < 1; upper arc: derivative at the start (%.4f)/t < 0, exponent %.5f; upper ray: rate %.4f > 0, exponent at most %.5f"
       % (xm_neg, xm_8, xm_g, gmin, gmax, c2, b2, xm_J, xm_k0, onlyJ, xm_J0, b_low, der, xm_8, r2ray, x_upray),
       max(xm_neg, xm_8, xm_g, xm_J, xm_k0, xm_J0, x_upray) < lim and c2 >= 1 and b2 < 1 and onlyJ >= kJ and b_low < 1 and der < 0 and r2ray > 0)

# q = +-i
x4E = base + 0.00875; x4ray = base + V/(8*lam)
worst = max((1 + s)**2/(1 + s*s) - (2 - (1 - s)**2/16) for s in grid(0, lam))
report("q = +-i: the term E: %.5f; upper ray: V/16 + V/(8 lambda) = %.5f; (1 + sigma)^2/(1 + sigma^2) <= 2 - (1 - sigma)^2/16 on [0, lambda] (largest difference %.1e)"
       % (x4E, x4ray, worst), x4E < lim and x4ray < lim and worst <= 1e-12)

mx = max(x_rest, x1a, x1b, x1c, xm_neg, xm_8, xm_g, xm_J, xm_k0, xm_J0, x_upray, x4E, x4ray)
report("largest exponent of a term that is not kept: %.5f < V/8 = %.5f; in the scale of sqrt(n): %.5f < sqrt(V)/2 = %.5f"
       % (mx, lim, 4*mx/math.sqrt(V), math.sqrt(V)/2), mx < lim)
tail = 2*A0 - 0.5*math.log(rho1/A0)
K4 = (2*V)**0.25/(2*math.sqrt(math.pi)); ap = (3*(2 + math.sqrt(3)))**-0.25; am = (3*(2 - math.sqrt(3)))**-0.25
report("Corollary 16.3: K_4 = %.5f, a_+ = %.7f, a_-= %.7f, a_+^2 + a_-^2 = %.7f (sqrt 2), K_4 (a_+^2 + a_-^2)^{1/2} = %.5f = V^{1/4}/sqrt(2 pi) = %.5f; tail of M: 2 A_0 - ln(rho_1/A_0)/2 = %.5f < sqrt(V)/2"
       % (K4, ap, am, ap*ap + am*am, K4*math.sqrt(ap*ap + am*am), V**0.25/math.sqrt(2*math.pi), tail),
       abs(ap*ap + am*am - math.sqrt(2)) < 1e-12 and abs(K4*math.sqrt(ap*ap + am*am) - V**0.25/math.sqrt(2*math.pi)) < 1e-12 and tail < math.sqrt(V)/2)
print("%d checks, %s" % (len(ALL), "all passed" if all(ALL) else "FAILURES"))
sys.exit(0 if all(ALL) else 1)
