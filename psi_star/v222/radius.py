#!/usr/bin/env python3
"""
Addendum v222: the Borel transform b_i of the series at q = -1 (odd-even partitions) is analytic on the disc of the radius 0.48.

  f(u) = A_1 - Phi_i(u) = iV/2 + u^2/2 - Li_2(i e^{iu})/2,   uhat = u + pi/2,   V = Cl_2(pi/3),   saddle x_0 = -pi/6 (double zero of f)
  G' = [-1.54, 0.75] x [-1.4, 1.2]   (v212, v218: G_i = [-1.42, 0.55] x [-1.1, 1.0])

Part A (certified, ball arithmetic): Lemma P281
  A1  |f| >= 0.482 on the boundary of G' (points of spacing 2e-4, |f'| <= 6), winding number 2
  A2  pi |uhat| + |f(u)| >= 0.5 for u in G' with |uhat| <= 0.16 (grid of step 0.002, Lipschitz constant pi + 6)
Part B (arithmetic): the bound for |f'| on G' as in the proof
Part C (numerical): |beta_j| 0.48^j / j! for j <= 60; other rectangles; the term of the cut in Theorem 231 of v218 with the new radius
Usage: python3 radius.py      (about 20 seconds; python-flint, mpmath)
"""
import sys, os, time, math, cmath
from fractions import Fraction as Fr
from flint import acb, arb, ctx
from mpmath import mp, mpf, mpc, sqrt, clsin, pi, factorial, nstr

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

ctx.prec = 100
PI = arb.pi(); I = acb(0, 1)
Vb = (I*PI/3).exp().polylog(2).imag                      # Cl_2(pi/3)
A1b = acb(0, Vb/2)
def pt(x, y): return acb(arb(x.numerator)/x.denominator, arb(y.numerator)/y.denominator)
def fb(u): return A1b + u*u/2 - (I*(I*u).exp()).polylog(2)/2
LIP = 6
print("V = Cl_2(pi/3) = %s" % Vb.str(25))

# ------------------------------------------------------------------ Part A
print("A. Lemma P281 (certified)")
XL, XR, YB, YT = Fr(-154, 100), Fr(75, 100), Fr(-14, 10), Fr(12, 10); d = Fr(2, 10000); RHO = 0.482
def frange(a, b, st):
    out = []; x = a
    while x < b: out.append(x); x += st
    return out
sides = {"bottom": [(x, YB) for x in frange(XL, XR, d)], "right": [(XR, y) for y in frange(YB, YT, d)],
         "top": [(XL + XR - x, YT) for x in frange(XL, XR, d)], "left": [(XL, YB + YT - y) for y in frange(YB, YT, d)]}
vals = []; mins = {}
for name in ("bottom", "right", "top", "left"):
    v = [fb(pt(x, y)) for x, y in sides[name]]; vals += v; mins[name] = min(float(abs(z).lower()) for z in v)
mn = min(mins.values()); npts = len(vals)
wind = arb(0); step = 0.0
for k in range(npts):
    wind += (vals[(k + 1) % npts]/vals[k]).arg(); step = max(step, float(abs(vals[(k + 1) % npts] - vals[k]).upper()))
wind = wind/(2*PI)
z0 = fb(acb(-PI/6))
report("A1: %d points on the boundary of G' = [-1.54, 0.75] x [-1.4, 1.2], spacing 2e-4: smallest |f| on the sides: left %.4f, bottom %.4f, right %.4f, top %.4f; so |f| >= %.4f - %.0e on the boundary (needed: %.3f); "
       "largest step between neighbours %.5f; winding number %s; |f(x_0)| < %.0e"
       % (npts, mins["left"], mins["bottom"], mins["right"], mins["top"], mn, LIP*float(d)/2, RHO, step, wind.str(8), float(abs(z0).upper()) + 1e-25),
       mn - LIP*float(d)/2 > RHO and mn > LIP*float(d) and step < mn and wind.contains(2) and float(wind.rad()) < 1e-6 and float(abs(z0).upper()) < 1e-20, "[%.0f s]" % (time.time() - T0))
# A2: h(u) = pi |uhat| + |f(u)| on the part of G' with |uhat| <= 0.16
h = Fr(2, 1000); UL = Fr(-154, 100)                     # Re uhat >= pi/2 - 1.54 > 0.0307
piq = Fr(3141592653589793, 2*10**15)                    # a rational just below pi/2
xs = frange(UL, UL + Fr(14, 100), h); ys = frange(Fr(-162, 1000), Fr(164, 1000), h)
hmin = 1e9; arg = None; cnt = 0; fminA = 1e9
for x in xs:
    for y in ys:
        u = pt(x, y); uh = u + PI/2; cnt += 1
        fv = abs(fb(u)); val = float((PI*abs(uh) + fv).lower()); fminA = min(fminA, float(fv.lower()))
        if val < hmin: hmin, arg = val, (float(x), float(y))
slack = (math.pi + LIP)*float(h)/math.sqrt(2)
cover = float(UL + Fr(14, 100)) + math.pi/2             # the grid covers Re uhat up to this value
report("A2: %d points (step 0.002) on Re u in [-1.54, -1.40], |Im u| <= 0.162, which contains the part of G' with |uhat| <= 0.16 (Re uhat there is below %.4f): smallest pi |uhat| + |f(u)| = %.4f at u = %.3f%+.3fi; "
       "minus the variation in a cell (%.4f): %.4f (needed: 0.5); smallest |f| on the grid %.4f; and pi 0.16 = %.4f"
       % (cnt, cover, hmin, arg[0], arg[1], slack, hmin - slack, fminA, math.pi*0.16), hmin - slack >= 0.5 and cover > 0.16 and math.pi*0.16 > 0.5 and math.pi/2 - 1.54 > 0.0307, "[%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part B
print("B. the bound for |f'| on G' (arithmetic of the proof)")
a_lo, a_hi = math.pi/2 - 1.54, math.pi/2 + 0.75; b_lo, b_hi = -1.4, 1.2
smin = math.sin(a_lo/2); smax = math.sqrt(math.sin(min(a_hi/2, math.pi/2))**2 + math.sinh(max(abs(b_lo), abs(b_hi))/2)**2)
lo = 2*smin*math.exp(-b_hi/2); hi = 2*smax*math.exp(-b_lo/2)
lg = math.sqrt(max(abs(math.log(lo)), abs(math.log(hi)))**2 + math.pi**2); umax = math.sqrt(1.54**2 + 1.4**2)
report("%.4f <= Re uhat <= %.4f, %.1f <= Im uhat <= %.1f: %.4f <= |1 - e^{i uhat}| <= %.3f, |log(1 - e^{i uhat})| <= %.3f, |u| <= %.3f, so |f'| <= %.3f < 6"
       % (a_lo, a_hi, b_lo, b_hi, lo, hi, lg, umax, umax + lg/2), umax + lg/2 < 6 and a_hi/2 < math.pi)

# ------------------------------------------------------------------ Part C
print("C. numerics")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45"))
from large_orders import engine
co = engine(-1, 60)
mp.dps = 40
y0 = mpc(-0.5, -sqrt(3)/2)
beta = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y0)*mpf(2)**j for j, (u, v) in enumerate(co)]
R = mpf('0.48'); q = [abs(beta[j])*R**j/factorial(j) for j in range(len(beta))]; jm = max(range(len(q)), key=lambda j: q[j])
q385 = [abs(beta[j])*mpf('0.385')**j/factorial(j) for j in range(len(beta))]
report("|beta_j| 0.48^j / j! for j <= %d: largest %s at j = %d; at j = 10, 20, 40, 60: %s; |beta_j/beta_{j-1}|/j at j = 20, 40, 60: %s (1/V = %s)"
       % (len(beta) - 1, nstr(q[jm], 4), jm, ", ".join(nstr(q[j], 3) for j in (10, 20, 40, 60)), ", ".join(nstr(abs(beta[j]/beta[j - 1])/j, 5) for j in (20, 40, 60)), nstr(1/clsin(2, pi/3), 5)),
       q[jm] < 2 and q[60] < q[20])
ctx.prec = 64
def fval(z):
    w = fb(acb(z.real, z.imag)); return complex(float(w.real.mid()), float(w.imag.mid()))
def rect(xl, xr, yb, yt, n=600):
    E = [[complex(xl, yt + (yb - yt)*k/n) for k in range(n + 1)], [complex(xl + (xr - xl)*k/n, yb) for k in range(n + 1)],
         [complex(xr, yb + (yt - yb)*k/n) for k in range(n + 1)], [complex(xr + (xl - xr)*k/n, yt) for k in range(n + 1)]]
    mins_ = []; allv = []
    for e in E:
        v = [fval(z) for z in e]; allv += v; mins_.append(min(abs(z) for z in v))
    return mins_, sum(cmath.phase(b/a) for a, b in zip(allv, allv[1:] + allv[:1]))/(2*math.pi)
rows = []; okC = True
for (xl, xr, yb, yt) in ((-1.42, 0.55, -1.1, 1.0), (-1.52, 0.55, -1.4, 1.0), (-1.54, 0.75, -1.4, 1.2), (-1.55, 0.85, -1.5, 1.3), (-1.56, 1.2, -1.7, 1.7), (-1.565, 1.2, -1.7, 1.7)):
    m_, w_ = rect(xl, xr, yb, yt); rows.append("[%.3f, %.2f] x [%.1f, %.1f]: %.4f, %.4f, %.4f, %.4f (winding %.3f)" % (xl, xr, yb, yt, m_[0], m_[1], m_[2], m_[3], w_)); okC &= abs(w_ - 2) < 1e-6
bp = abs(fval(complex(-math.pi/2 + 1e-9, 0.0)))
report("smallest |f| on the left, bottom, right, top side of rectangles (600 points a side, not certified): " + " | ".join(rows) + "; |f| at the branch point uhat = 0: %.4f" % bp, okC)
import numpy as np
V = float(Vb.mid()); KJ = math.sqrt(V)/8
sg = np.arange(0.4, 8 + 5e-5, 1e-4); m_ = np.sqrt(1 + sg*sg); a_ = V*sg/(2*m_*m_)
xJ = lambda Rr: (V/16 + a_ + KJ*(np.log(KJ*m_/Rr) - 1)).max()
report("the term of the cut at j = J in Theorem 231 of v218 (units 1/t, t = sqrt(V)/(4 sqrt n), kappa_J = sqrt(V)/8): exponent %.5f with R = 0.385 and %.5f with R = 0.48 (V/8 = %.5f; the bound of the theorem is 0.12589, from the arc 8 <= sigma <= sqrt(224))"
       % (xJ(0.385), xJ(0.48), V/8), abs(xJ(0.385) - 0.12217) < 2e-4 and xJ(0.48) < xJ(0.385))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
