# Addendum v230: the conjugate saddle at q = 1 and the bound |alpha_j| <= K j! R^(-j) with R = 1.95.
#   A (the proof of Lemma P299; ball arithmetic, python-flint): on the boundary of the rectangle
#     G~ = [pi - 2.45, pi + 2.45] x [-3.2, 2.2] (variable u-hat) the function f~ = -A0 - Phi^(-1),
#     Phi^(-1)(u-hat) = -(u-hat - pi)^2/2 + Li2(e^{i u-hat})/2 (continued to the strip 0 < Re u-hat < 2 pi),
#     has |f~| > 2.0, and the winding number of f~ along the boundary is 2; the saddle pi - i log(phi).
#   B (Lemma P298 and Theorem 240 (a); mpmath, power series): the saddle series from the recipe of Lemma P242 of v210
#     at y = e^{2 pi i/3} (beta_1, beta_2), at y = phi against the exact alpha_j of the engine of v214, and at the
#     conjugate point y = -1/phi against e^{-tau/4} T(-tau).
#   C (Theorem 240 (c), numerical): |alpha_j| 1.95^j / j! for j <= 80 from the exact alpha_j.
import sys, os, time
from flint import acb, arb, ctx
import mpmath as mp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
t0 = time.time(); allok = True
def report(name, ok, extra=""):
    global allok
    allok = allok and bool(ok)
    print("%-6s %s  %s" % ("ok" if ok else "FAILED", name, extra)); sys.stdout.flush()

# ---------------------------------------------------------------- A
ctx.prec = 90
PI = arb.pi(); I = acb(0, 1)
A0 = PI * PI / 20
PHI = (1 + arb(5).sqrt()) / 2
def li2c(uh):          # the continuation of Li2(e^{i uh}) from Im uh >= 0 to the strip 0 < Re uh < 2 pi
    if uh.imag.mid() >= 0:
        return (I * uh).exp().polylog(2)
    return -((-I * uh).exp().polylog(2)) - PI * PI / 6 + (uh - PI) * (uh - PI) / 2
def ft(uh): return -A0 - (-(uh - PI) * (uh - PI) / 2 + li2c(uh) / 2)
def up(x): return float(x.upper())
def lo(x): return float(x.lower())
a, b1, b2 = arb("2.45"), arb("3.2"), arb("2.2")
corners = [acb(PI - a, -b1), acb(PI + a, -b1), acb(PI + a, b2), acb(PI - a, b2)]
delta = 2e-4
minabs = 1e9; wind = arb(0); npts = 0; maxstep = 0.0
prev = None; first = None
for e in range(4):
    p, q = corners[e], corners[(e + 1) % 4]
    length = up(abs(q - p)); n = int(length / delta) + 1
    for k in range(n):
        u = p + (q - p) * arb(k) / n
        v = ft(u); npts += 1
        minabs = min(minabs, lo(abs(v)))
        if prev is not None:
            wind += (v / prev).arg(); maxstep = max(maxstep, up(abs(v - prev)))
        else: first = v
        prev = v
wind += (first / prev).arg(); maxstep = max(maxstep, up(abs(first - prev)))
wn = wind / (2 * PI)
LIP = 7.2
report("A1 |f~| on the boundary of G~", minabs - LIP * delta / 2 > 2.0, "min over %d points %.5f; minus %.1f*delta/2: %.5f > 2.0" % (npts, minabs, LIP, minabs - LIP * delta / 2))
report("A2 winding number of f~", abs(wn.mid() - 2) < 1e-6 and float(wn.rad()) < 1e-6 and maxstep < 1.0, "[%.9f +/- %.1e]; largest step of f~ between grid points %.5f" % (float(wn.mid()), float(wn.rad()), maxstep))
us = acb(PI, -PHI.log())
h = arb("1e-12")
v0 = ft(us); z0 = (I * us).exp()
fp = (us - PI) + I / 2 * (I * (us - PI) + (1 - (-I * us).exp()).log())     # f~' = (uh - pi) + (i/2) log(1 - z), continued
fpp = 1 - (PHI / (1 + PHI)) / 2                                              # 1 + y/2 at y = -phi/(1+phi) = -1/phi
report("A3 the saddle", up(abs(v0)) < 1e-20 and up(abs(fp)) < 1e-20 and up(abs(z0 + PHI)) < 1e-20, "u-hat* = pi - i log(phi), z = -phi; |f~| <= %.1e, |f~'| <= %.1e; f~'' = 1 - 1/(2 phi) = %.10f" % (up(abs(v0)), up(abs(fp)), float(fpp.mid())))
dist = PI - a
report("A4 the distance of G~ from 2 pi Z", lo(PI * dist) > 2.0, "pi - 2.45 = %.5f; pi times it = %.5f > 2.0" % (float(dist.mid()), lo(PI * dist)))
# the constants of the Lipschitz bound (proof of Lemma P299)
import math
g_min = min((1 - math.exp(-e))**2 + 4 * math.sin(float(dist.mid()) / 2)**2 * math.exp(-e) for e in [k * 1e-4 for k in range(0, 40000)])
lg = max(abs(math.log(math.sqrt(g_min))), math.log(2.0)) + math.pi / 2
rad = math.sqrt(2.45**2 + 3.2**2)
report("A5 the Lipschitz constant", rad + (rad + lg) / 2 < LIP, "|uh - pi| <= %.4f, |1 - z| >= %.4f, |log| <= %.4f; |f~'| <= %.4f < %.1f" % (rad, math.sqrt(g_min), lg, rad + (rad + lg) / 2, LIP))

# ---------------------------------------------------------------- B
mp.mp.dps = 40
N = 9; D = 2 * N + 3
Im = mp.mpc(0, 1)
def mul(x, y):
    c = [mp.mpc(0)] * D
    for i, xi in enumerate(x):
        if xi == 0: continue
        for j, yj in enumerate(y):
            if i + j >= D: break
            c[i + j] += xi * yj
    return c
def add(x, y): return [p + q for p, q in zip(x, y)]
def scal(c, x): return [c * p for p in x]
def one(): return [mp.mpc(1)] + [mp.mpc(0)] * (D - 1)
def inv(x):
    b = [mp.mpc(0)] * D; b[0] = 1 / x[0]
    for n in range(1, D): b[n] = -sum(x[k] * b[n - k] for k in range(1, n + 1)) / x[0]
    return b
def powr(x, r):
    b = [mp.mpc(0)] * D; b[0] = x[0]**r
    for n in range(1, D): b[n] = sum((r * k - (n - k)) * x[k] * b[n - k] for k in range(1, n + 1)) / (n * x[0])
    return b
def expo(x):
    b = [mp.mpc(0)] * D; b[0] = mp.mpc(1)
    for n in range(1, D): b[n] = sum(k * x[k] * b[n - k] for k in range(1, n + 1)) / n
    return b
def der(x): return [(k + 1) * x[k + 1] for k in range(D - 1)] + [mp.mpc(0)]
def compose(x, s):
    r = [mp.mpc(0)] * D; pw = one()
    for k in range(D):
        r = add(r, scal(x[k], pw)); pw = mul(pw, s)
    return r
def revert(g):
    x = [mp.mpc(0)] * D; x[1] = 1 / g[1]
    for it in range(8):
        gx = compose(g, x); gx[1] -= 1
        x = add(x, scal(-1, mul(gx, inv(compose(der(g), x)))))
    return x
def saddle_series(y0):
    """T_j, j <= N: the coefficients of sum_j b_j Gamma(j+1/2) tau^j / (b_0 Gamma(1/2)) for the saddle with z/(1-z) = y0,
    from the definitions of Lemma P242 of v210 (the coordinate s with f = s^2/2, the amplitude e^{iu/2}(1-z)^{-1/2},
    the function E as the Borel transform of exp(sum B_2k (2 tau)^(2k-1) Li_{2-2k}(z)/(2k)!) - 1)."""
    z0 = y0 / (1 + y0)
    eiX = [Im**k / mp.factorial(k) for k in range(D)]              # x = u-hat - u-hat*
    z = scal(z0, eiX); omz = add(one(), scal(-1, z))
    y = mul(z, inv(omz))
    p = [y]
    for n in range(2 * N + D): p.append(scal(-Im, der(p[-1])))     # Li_{-n}(z) = (z d/dz)^n (z/(1-z)) = (-i d/dx)^n y
    f = [mp.mpc(0)] * D
    f[2] = (1 + y0 / 2) / 2
    for k in range(3, D): f[k] = (Im**(k - 2) * p[k - 2][0] / 2) / mp.factorial(k)
    qq = [2 * f[k + 2] for k in range(D - 2)] + [mp.mpc(0)] * 2
    g = [mp.mpc(0)] + powr(qq, mp.mpf(1) / 2)[:D - 1]                # s as a series in x
    X = revert(g); dX = der(X)
    amp = mul(expo([mp.mpc(0), Im / 2] + [mp.mpc(0)] * (D - 2)), powr(scal(1 / omz[0], omz), -mp.mpf(1) / 2))
    lg = [[mp.mpc(0)] * D for _ in range(N + 1)]
    for k in range(1, N + 1):
        if 2 * k - 1 <= N: lg[2 * k - 1] = scal(mp.bernoulli(2 * k) * 2**(2 * k - 1) / mp.factorial(2 * k), p[2 * k - 2])
    eps = [one()] + [[mp.mpc(0)] * D for _ in range(N)]
    for n in range(1, N + 1):
        acc = [mp.mpc(0)] * D
        for k in range(1, n + 1): acc = add(acc, scal(k, mul(lg[k], eps[n - k])))
        eps[n] = scal(mp.mpf(1) / n, acc)
    aX = compose(amp, X)
    T = []
    for n in range(N + 1):
        tot = mp.mpc(0)
        for j in range(n + 1):
            m = n - j
            G = mul(mul(aX, compose(eps[j], X)), dX)
            tot += (mp.fac2(2 * m - 1) if m > 0 else 1) * G[2 * m]
        T.append(tot)
    return [t / T[0] for t in T]
def times_exp(T, c): return [sum(c**k / mp.factorial(k) * T[n - k] for k in range(n + 1)) for n in range(len(T))]
w = mp.e**(2 * mp.pi * Im / 3)
Tb = times_exp(saddle_series(w), mp.mpf(1) / 8)
b1 = -17 * mp.sqrt(3) / 216 * Im
report("B1 the recipe at y = e^{2 pi i/3}", abs(Tb[1] - b1) < mp.mpf(10)**(-30), "beta_1 = %s (exact -(17 sqrt3/216) i), |beta_2| = %s" % (mp.nstr(Tb[1], 12), mp.nstr(abs(Tb[2]), 8)))
from large_orders import engine
NE = 80
pairs = engine(1, NE)
yq = (mp.sqrt(5) - 1) / 2
alpha = [(mp.mpf(u.numerator) / u.denominator + mp.mpf(v.numerator) / v.denominator * yq) * 2**j for j, (u, v) in enumerate(pairs)]
phi = (1 + mp.sqrt(5)) / 2
T1 = saddle_series(phi); T2 = saddle_series(-1 / phi)
al = times_exp(T1, mp.mpf(1) / 8)
d1 = max(abs(al[j] - alpha[j]) / (1 + abs(alpha[j])) for j in range(N + 1))
report("B2 the recipe at y = phi against the exact alpha_j", d1 < mp.mpf(10)**(-28), "j <= %d: %s; alpha_1 = %s = -sqrt5/40, alpha_2 = %s = 69/3200" % (N, mp.nstr(d1, 3), mp.nstr(alpha[1], 12), mp.nstr(alpha[2], 12)))
rhs = times_exp([(-1)**n * t for n, t in enumerate(T1)], -mp.mpf(1) / 4)
d2 = max(abs(T2[n] - rhs[n]) / (1 + abs(T2[n])) for n in range(N + 1))
report("B3 the conjugate saddle y = -1/phi: T^sigma(tau) = e^{-tau/4} T(-tau)", d2 < mp.mpf(10)**(-28), "j <= %d: %s" % (N, mp.nstr(d2, 3)))
print("       T_j       :", " ".join(mp.nstr(mp.re(x), 6) for x in T1))
print("       T^sigma_j :", " ".join(mp.nstr(mp.re(x), 6) for x in T2))

# ---------------------------------------------------------------- C
R = mp.mpf("1.95")
vals = [abs(alpha[j]) * R**j / mp.factorial(j) for j in range(NE + 1)]
jm = max(range(NE + 1), key=lambda j: vals[j])
roots = [(abs(alpha[j]) / mp.factorial(j))**(mp.mpf(1) / j) for j in (20, 40, 60, 80)]
report("C1 |alpha_j| 1.95^j / j! for j <= %d" % NE, max(vals) < 2, "largest %s at j = %d; at j = 80: %s; (|alpha_j|/j!)^(1/j) at j = 20, 40, 60, 80: %s (5/(2 pi^2) = %s)" % (mp.nstr(max(vals), 5), jm, mp.nstr(vals[NE], 3), ", ".join(mp.nstr(r, 5) for r in roots), mp.nstr(5 / (2 * mp.pi**2), 5)))
old = [abs(alpha[j]) * mp.mpf("0.26")**j / mp.factorial(j) for j in range(NE + 1)]
print("       for comparison, with the radius 0.26 of v210: |alpha_80| 0.26^80/80! = %s" % mp.nstr(old[NE], 3))
print("time %.0f s" % (time.time() - t0))
print("all checks passed: %s" % allok)
sys.exit(0 if allok else 1)
