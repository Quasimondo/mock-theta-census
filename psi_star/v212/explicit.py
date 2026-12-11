#!/usr/bin/env python3
"""
Addendum v212: explicit constants at q = -1 for the odd-even partitions (Lemmas P248 to P250, Theorems 224, 225).

  Phi_i(u) = -u^2/2 + Li_2(i e^{iu})/2,  x_0 = -pi/6,  A_1 = iV/2,  V = Cl_2(pi/3),  f_i = A_1 - Phi_i,
  G_i = [-1.42, 0.55] x [-1.1, 1.0],  sigma_1 = 0.2,  rho_i = 0.28,  rho_G = 0.30,  kappa = sqrt(V)/8  (J'(n) = floor(sqrt(n)/4)).

Part C (certified, python-flint ball arithmetic at grid points; the Lipschitz constant 6 is proved in the addendum):
  C1  |f_i| > 0.30 on the boundary of G_i, winding number 2
  C2  the points x^-, x^+ of the real axis with |f_i| = sigma_1, the arguments 2 alpha^-+ of f_i there, delta = x_0 - x^-,
      kappa_0 = (3/8) delta^2 = sigma_1 cos(2 alpha^-)
Part D  the exponents in the proof of Theorem 224 (arithmetic)
Usage: python3 explicit.py        (a few seconds; python-flint, numpy)
"""
import math, sys, time
from fractions import Fraction as Fr
import numpy as np
from flint import acb, arb, ctx

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
ctx.prec = 100
PI = arb.pi(); I = acb(0, 1)
Vb = (I*PI/3).exp().polylog(2).imag                     # Cl_2(pi/3)
A1b = I*Vb/2
def pt(x, y): return acb(arb(x.numerator)/x.denominator, arb(y.numerator)/y.denominator)
def fb(u): return A1b + u*u/2 - (I*(I*u).exp()).polylog(2)/2
V = float(Vb.mid()); LIP = 6
print("V = Cl_2(pi/3) = %s" % Vb.str(25))

print("C. certified inequalities")
XL, XR, YB, YT = Fr(-142, 100), Fr(55, 100), Fr(-11, 10), Fr(1); d = Fr(2, 10000)
def frange(a, b, st):
    out = []; x = a
    while x < b: out.append(x); x += st
    return out
bd = [(x, YB) for x in frange(XL, XR, d)] + [(XR, y) for y in frange(YB, YT, d)] + [(XL + XR - x, YT) for x in frange(XL, XR, d)] + [(XL, YB + YT - y) for y in frange(YB, YT, d)]
vals = [fb(pt(x, y)) for x, y in bd]
mn = min(float(abs(v).lower()) for v in vals)
wind = arb(0)
for k in range(len(vals)): wind += (vals[(k + 1) % len(vals)]/vals[k]).arg()
wind = wind/(2*PI)
x0b = -PI/6; z0 = fb(acb(x0b))
report("C1: %d points on the boundary of G_i, spacing 2e-4: min |f_i| = %.4f (needed: above 0.30 + %.0e); winding number %s; |f_i(x_0)| < %.0e; distance of G_i from -pi/2: %.4f"
       % (len(bd), mn, LIP*float(d)/2, wind.str(8), float(abs(z0).upper()) + 1e-25, math.pi/2 - 1.42),
       mn - LIP*float(d)/2 > 0.30 and mn > LIP*float(d) and wind.contains(2) and float(wind.rad()) < 1e-6 and float(abs(z0).upper()) < 1e-20 and math.pi/2 - 1.42 > 0.15)
# C2: the real axis
SIG1 = Fr(2, 10)
def absf(x): return abs(fb(pt(x, Fr(0))))
def root(lo, hi, increasing):
    # |f_i| is monotone on [lo, hi] (Lemma P245 (b) of v211); bisection with certified comparisons
    for _ in range(40):
        mid = (lo + hi)/2; v = absf(mid) - arb(SIG1.numerator)/SIG1.denominator
        if v > 0: big = True
        elif v < 0: big = False
        else: break
        if big == increasing: hi = mid
        else: lo = mid
    return lo, hi
x0r = Fr(-5235987756, 10**10)
xp_lo, xp_hi = root(x0r, Fr(1), True)
xm_lo, xm_hi = root(Fr(-15, 10), x0r, False)
okb = (absf(xp_lo) < arb(SIG1.numerator)/SIG1.denominator) and (absf(xp_hi) > arb(SIG1.numerator)/SIG1.denominator) and (absf(xm_hi) < arb(SIG1.numerator)/SIG1.denominator) and (absf(xm_lo) > arb(SIG1.numerator)/SIG1.denominator)
def ang(lo, hi):
    a = fb(pt(lo, Fr(0))).arg(); b = fb(pt(hi, Fr(0))).arg()
    return max(float(a.upper()), float(b.upper())), min(float(a.lower()), float(b.lower()))
ap_hi, ap_lo = ang(xp_lo, xp_hi); am_hi, am_lo = ang(xm_lo, xm_hi)
delta = float((x0b - arb(xm_hi.numerator)/xm_hi.denominator).lower()); delta_p = float((arb(xp_lo.numerator)/xp_lo.denominator - x0b).lower())
k0 = 0.375*delta*delta
ref = fb(pt(xm_hi, Fr(0))).real
report("C2: x^- in [%.9f, %.9f], x^+ in [%.9f, %.9f] (width %.0e); 2 alpha^- = %.5f, 2 alpha^+ = %.5f; delta = x_0 - x^- >= %.5f (x^+ - x_0 >= %.5f); kappa_0 = (3/8) delta^2 >= %.5f; Re f_i(x^-) = %s; sigma_1 cos(2 alpha^-) = %.5f"
       % (float(xm_lo), float(xm_hi), float(xp_lo), float(xp_hi), float(xp_hi - xp_lo), am_hi, ap_hi, delta, delta_p, k0, ref.str(8), 0.2*math.cos(am_hi)),
       okb and 0 < ap_lo and ap_hi < am_hi < 0.668 and delta > 0.6471 and delta_p > delta and k0 > 0.157 and float(xp_hi - xp_lo) < 1e-9 and float(xm_hi - xm_lo) < 1e-9)

print("D. the exponents of Theorem 224 (in units of 1/t; e^{nt} = e^{V/(4t)} included)")
K0 = 0.157; RHO = 0.28; S1 = 0.2; KAP = math.sqrt(V)/8
ex_const = V/4 + (math.sqrt(K0*K0 + V*V/4) - K0)/2
low = 0.9*S1*(1 + math.log(RHO/(0.9*S1)))
G = lambda s: V/4 + V*s/(2*(1 + s*s)) + KAP*(math.log(KAP*(1 + s*s)/RHO) - 1)
grid = np.linspace(0, 2, 20001); ex_J = max(G(s) for s in grid) + 0.6*1e-4
ex_outer = V/4 + V/5; ex_rest = 3*V/8
mx = max(ex_const, ex_J, ex_outer, ex_rest)
report("kappa = sqrt(V)/8 = %.5f, 4 kappa/(e rho_i) = %.3f < 1, kappa (1 + 2^2)/(e rho_i) = %.3f < 1; lower end of the maximum: %.4f >= kappa_0; "
       "constant gain kappa_0: %.4f; cut J' on 0 <= sigma <= 2: %.4f (at sigma = 1: %.4f); 2 <= sigma <= sqrt 15: %.4f = 0.45 V; sigma <= 0 and the arc: %.4f; all below V/2 = %.4f; "
       "largest %.4f, c_2 = 0.9 sqrt(V) = %.4f; J'(1600) = %d"
       % (KAP, 4*KAP/(math.e*RHO), KAP*5/(math.e*RHO), low, ex_const, ex_J, G(1.0), ex_outer, ex_rest, V/2, mx, 0.9*math.sqrt(V), int(math.sqrt(1600)/4)),
       4*KAP/(math.e*RHO) < 1 and KAP*5/(math.e*RHO) < 1 and low >= K0 and abs(mx - ex_outer) < 1e-12 and mx < V/2)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
