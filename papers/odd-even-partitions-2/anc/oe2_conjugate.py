# The number of odd-even partitions, II -- program for Lemma 8.1 (a) (the conjugate saddle; computer-assisted).
#
# Ball arithmetic (python-flint; every number printed as a bound is a rigorous bound). No arguments. About 2 minutes.
#
# On the boundary of the rectangle G~ = [pi - 2.45, pi + 2.45] x [-3.2, 2.2] (variable u-hat) the function
#     f~ = -A0 - Phi^sigma,   Phi^sigma(u-hat) = -(u-hat - pi)^2/2 + Li2(e^{i u-hat})/2,   A0 = pi^2/20
# (Li2(e^{i u-hat}) continued from Im u-hat > 0 to the strip 0 < Re u-hat < 2 pi) is evaluated at grid points at most
# delta = 2e-4 apart, the corners among them.
#   A1  the smallest |f~| at the grid points, minus 7.2 * delta/2, is above 2.0   (|f~'| <= 7.2: proof of the lemma, and A5)
#   A2  the sum of the principal arguments of the quotients of consecutive values is 2 * 2 pi (winding number 2),
#       and f~ moves by less than 1.0 between consecutive grid points
#   A3  the saddle u-hat^sigma = pi - i log(phi): z = -phi, f~ = 0, f~' = 0, f~'' = 1 - 1/(2 phi)
#   A4  pi * dist(G~, 2 pi Z) = pi (pi - 2.45) > 2.0
#   A5  the constants in the bound |f~'| <= 7.2 of the proof (floating point; the proof gives them by hand)
# This is part A of psi_star/v230/conjugate.py of the repository, unchanged except for the names of the statements.
import sys, time, math
from flint import acb, arb, ctx
t0 = time.time(); allok = True
def report(name, ok, extra=""):
    global allok
    allok = allok and bool(ok)
    print("%-6s %s  %s" % ("ok" if ok else "FAILED", name, extra)); sys.stdout.flush()
print("Lemma 8.1 (a): the conjugate saddle (python-flint, %d bits)" % 90)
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
# the constants of the Lipschitz bound (proof of Lemma 8.1)
g_min = min((1 - math.exp(-e))**2 + 4 * math.sin(float(dist.mid()) / 2)**2 * math.exp(-e) for e in [k * 1e-4 for k in range(0, 40000)])
lg = max(abs(math.log(math.sqrt(g_min))), math.log(2.0)) + math.pi / 2
rad = math.sqrt(2.45**2 + 3.2**2)
report("A5 the Lipschitz constant", rad + (rad + lg) / 2 < LIP, "|uh - pi| <= %.4f, |1 - z| >= %.4f, |log| <= %.4f; |f~'| <= %.4f < %.1f" % (rad, math.sqrt(g_min), lg, rad + (rad + lg) / 2, LIP))

print("%d checks, %s; %.0f seconds" % (5, "all passed" if allok else "FAILURES", time.time() - t0))
sys.exit(0 if allok else 1)
